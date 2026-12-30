-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Guest.Mini

namespace Smashies.PerpGuest
open GuestDsl Sbpf Stm Layout AccountWalk Custody Roots Mini SpliffAbi

private def publicHash (aggregates out : Expr) : FrameM Stm :=
  withBytes 32 fun zeros => .all [zeros.clear,
    taggedHash TAG_PERP_STATE [(vaultRw.key,32),(aggregates,48),zeros.slice] out]

def initServerlessFrame : FrameM Stm :=
  let market := freshRw "market" 2 PUBLIC_PERP_LEN
  .all [
    size 1, count 3, requireSigner 0, vaultRw.guard,
    check .eq (orWords (vaultRw.data V_PERP)) 0 ERR_ALREADY_INITIALIZED,
    market.guard, market.put 0 (.lit MAGIC_PERP),
    market.copy 8 (acctKeyAddr 1), market.put P_PUBLIC 1,
    Stm.all ((List.range 6).map fun i => market.put (P_AGGREGATES + 8*i) 0),
    publicHash (market.data P_AGGREGATES) (market.data VENUE_STATE),
    vaultRw.copy V_PERP market.key]

def initServerless := runFrame initServerlessFrame

private def publicStep (market : Acct "market" .rw) (base : Nat) : FrameM Stm :=
  withBytes 32 fun hash => .all [
    size (base+48), typed 7 PUBLIC_PERP_LEN MAGIC_PERP, check .eq (market.get P_PUBLIC) 1,
    check .le (market.get (P_AGGREGATES+8)) (market.get P_AGGREGATES) ERR_RESERVE_UNDERFLOW,
    check .le (ix (base+8)) (ix base) ERR_RESERVE_UNDERFLOW,
    check .eq (ix (base+40)) (rd (statement 2) S_SLOT) ERR_CLOCK_WINDOW_SKEW,
    check .le (market.get (P_AGGREGATES+40)) (ix (base+40)) ERR_CLOCK_WINDOW_SKEW,
    publicHash (market.data P_AGGREGATES) hash.addr,
    equal hash.addr (market.data VENUE_STATE) 208,
    publicHash (ixPtr base) hash.addr, equal hash.addr (ixPtr 1) 208,
    market.copyWords P_AGGREGATES (ixPtr base) 6]

private def market (m : Acct "market" .rw) (lp : Bool) (base : Nat) : FrameM Stm :=
  let link := vaultRw.data V_PERP
  let state := m.data VENUE_STATE
  .all [
    m.guard,
    .ite (test .eq (orWords link) 0)
      (if lp then .all [
        size base, fresh 7 PERP_LEN, check .eq (orWords state) 0,
        check .eq (rd (statement 2) S_ASSET .b1) (num ASSET_MINT_A),
        m.put 0 (.lit MAGIC_PERP), m.copy 8 (acctKeyAddr 1),
        vaultRw.copy V_PERP m.key]
       else check .ne (orWords link) 0 ERR_UNINITIALIZED)
      (.all [.ite (test .eq m.len (num PUBLIC_PERP_LEN)) (publicStep m base)
          (.all [size base, typed 7 PERP_LEN MAGIC_PERP]),
        bindVault 7, equal link m.key,
        check .ne (orWords state) 0]),
    check .ne (orWords (ixPtr 1)) 0, SpliffVerifierAsm.distinctHash state (ixPtr 1) 208]

private def lease (position : Acct "lease" .rw) (act : Nat) : Stm :=
  let id := position.data L_ID
  let cm := position.data L_POSITION
  let beneficiary := position.data L_BENEFICIARY
  if act == ACT_PERP_OPEN then .all [
    fresh 9 LEASE_LEN, check .eq (orWords cm) 0, check .eq (position.get L_MATURITY) 0,
    check .ne (orWords (ixPtr 33)) 0,
    position.put 0 (.lit MAGIC_LEASE), position.copy L_VAULT (acctKeyAddr 1),
    position.copy L_MARKET (acctKeyAddr 7), position.copy L_ID position.key,
    position.copy L_BENEFICIARY (ixPtr 33), position.put L_STATUS 1]
  else .all [
    position.guard, typed 9 LEASE_LEN MAGIC_LEASE, bindVault 9 L_VAULT,
    equal (position.data L_MARKET) (acctKeyAddr 7), equal id position.key,
    check .ne (orWords cm) 0, check .ne (orWords beneficiary) 0,
    check .eq (position.get L_STATUS) 1 ERR_ORDER_NOT_ACTIVE,
    check (if act == ACT_PERP_EXPIRE then .gt else .le) slot (position.get L_MATURITY) ERR_ORDER_EXPIRED]

/-- Bind the complete old lease before replacing the position. The extra
104-byte slice spans id, position commitment, beneficiary and maturity.
The payer may relay a proof without being the private beneficiary. -/
def transitionFrame (act : Nat) : FrameM Stm :=
  let m := writable "market" 7
  let position := writable "lease" 9
  let lp := act == ACT_PERP_LP
  let opening := act == ACT_PERP_OPEN
  let next := if opening then 65 else 33
  let asset := rd (statement 2) S_ASSET .b1
  let state := m.data VENUE_STATE
  let roll := Stm.all [
    check .gt (ix next) slot ERR_FEE_OVERFLOW,
    check .eq (ix next) (rd (statement 2) S_SLOT + num PERP_LEASE_SLOTS),
    position.copy L_POSITION (statement 2 + num S_CM0),
    position.put L_MATURITY (ix next)]
  .all [
    requireCountGe (if lp then 9 else 10),
    ready act 0 2 3, countOrEpoch (if lp then 9 else 10), check .eq (orWords (statement 2 + num S_POLICY)) 0,
    if lp then .ite (test .eq asset (num ASSET_PERP_LP)) Stm.nop (check .eq asset 0)
    else check .eq asset 0,
    clock, market m lp (if lp then 33 else next+8), if lp then Stm.nop else lease position act,
    oracle 8, observation 2,
    context 2 ([(m.key,32),(state,32),(ixPtr 1,32)] ++
      if lp then [] else [(position.data L_ID,104),(ixPtr next,8)]),
    if lp then Stm.nop else if opening then roll else
      .ite (test .eq (rd (statement 2) S_BRANCH .b1) 1)
        (.all [SpliffVerifierAsm.distinctHash (position.data L_POSITION) (statement 2 + num S_CM0) 208, roll])
        (.all [check .eq (ix next) 0, position.put L_STATUS 2]),
    m.copy VENUE_STATE (ixPtr 1), settle 0 2 3 4 6]

def transition (act : Nat) := runFrame (transitionFrame act)

end Smashies.PerpGuest
