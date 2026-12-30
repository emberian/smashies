-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Guest.Mini

namespace Smashies.PerpGuest
open Sbpf Stm Layout AccountWalk Custody Roots Mini SpliffAbi

private def publicHash (aggregates out : Expr) : Stm := .all [
  .all ((List.range 4).map fun i => save (1632 + 8*i) 0),
  digest TAG_PERP_STATE [(acctKeyAddr 1,32),(aggregates,48),(ptr 1632,32)] out]

def initServerless : Stm := .all [
  size 1, count 3, requireSigner 0, vault, requireWritable 1,
  check .eq (orWords (acctDataAddr 1 V_PERP)) 0 ERR_ALREADY_INITIALIZED,
  fresh 2 PUBLIC_PERP_LEN, put 2 0 (.lit MAGIC_PERP),
  copy32 (acctDataAddr 2 8) (acctKeyAddr 1), put 2 P_PUBLIC 1,
  .all ((List.range 6).map fun i => put 2 (P_AGGREGATES + 8*i) 0),
  publicHash (acctDataAddr 2 P_AGGREGATES) (acctDataAddr 2 VENUE_STATE),
  copy32 (acctDataAddr 1 V_PERP) (acctKeyAddr 2)]

private def publicStep (base : Nat) : Stm := .all [
  size (base+48), typed 7 PUBLIC_PERP_LEN MAGIC_PERP, check .eq (get 7 P_PUBLIC) 1,
  check .le (get 7 (P_AGGREGATES+8)) (get 7 P_AGGREGATES) ERR_RESERVE_UNDERFLOW,
  check .le (ix (base+8)) (ix base) ERR_RESERVE_UNDERFLOW,
  check .eq (ix (base+40)) (rd (statement 2) S_SLOT) ERR_CLOCK_WINDOW_SKEW,
  check .le (get 7 (P_AGGREGATES+40)) (ix (base+40)) ERR_CLOCK_WINDOW_SKEW,
  publicHash (acctDataAddr 7 P_AGGREGATES) (ptr 1536),
  equal (ptr 1536) (acctDataAddr 7 VENUE_STATE) 208,
  publicHash (ixPtr base) (ptr 1536), equal (ptr 1536) (ixPtr 1) 208,
  .memcpyWords (acctDataAddr 7 P_AGGREGATES) (ixPtr base) 6]

private def market (lp : Bool) (base : Nat) : Stm :=
  let link := acctDataAddr 1 V_PERP
  let state := acctDataAddr 7 VENUE_STATE
  .all [
    requireWritable 7,
    .ite (test .eq (orWords link) 0)
      (if lp then .all [
        size base, fresh 7 PERP_LEN, check .eq (orWords state) 0,
        check .eq (rd (statement 2) S_ASSET .b1) (num ASSET_MINT_A),
        put 7 0 (.lit MAGIC_PERP), copy32 (acctDataAddr 7 8) (acctKeyAddr 1),
        copy32 link (acctKeyAddr 7)]
       else check .ne (orWords link) 0 ERR_UNINITIALIZED)
      (.all [.ite (test .eq (acctDataLen 7) (num PUBLIC_PERP_LEN)) (publicStep base)
          (.all [size base, typed 7 PERP_LEN MAGIC_PERP]),
        bindVault 7, equal link (acctKeyAddr 7),
        check .ne (orWords state) 0]),
    check .ne (orWords (ixPtr 1)) 0, SpliffVerifierAsm.distinctHash state (ixPtr 1) 208]

private def lease (act : Nat) : Stm :=
  let id := acctDataAddr 9 L_ID
  let cm := acctDataAddr 9 L_POSITION
  let beneficiary := acctDataAddr 9 L_BENEFICIARY
  if act == ACT_PERP_OPEN then .all [
    fresh 9 LEASE_LEN, check .eq (orWords cm) 0, check .eq (get 9 L_MATURITY) 0,
    check .ne (orWords (ixPtr 33)) 0,
    put 9 0 (.lit MAGIC_LEASE), copy32 (acctDataAddr 9 L_VAULT) (acctKeyAddr 1),
    copy32 (acctDataAddr 9 L_MARKET) (acctKeyAddr 7), copy32 id (acctKeyAddr 9),
    copy32 beneficiary (ixPtr 33), put 9 L_STATUS 1]
  else .all [
    requireWritable 9, typed 9 LEASE_LEN MAGIC_LEASE, bindVault 9 L_VAULT,
    equal (acctDataAddr 9 L_MARKET) (acctKeyAddr 7), equal id (acctKeyAddr 9),
    check .ne (orWords cm) 0, check .ne (orWords beneficiary) 0,
    check .eq (get 9 L_STATUS) 1 ERR_ORDER_NOT_ACTIVE,
    check (if act == ACT_PERP_EXPIRE then .gt else .le) slot (get 9 L_MATURITY) ERR_ORDER_EXPIRED]

/-- Bind the complete old lease before replacing the position. The extra
104-byte slice spans id, position commitment, beneficiary and maturity.
The payer may relay a proof without being the private beneficiary. -/
def transition (act : Nat) : Stm :=
  let lp := act == ACT_PERP_LP
  let opening := act == ACT_PERP_OPEN
  let next := if opening then 65 else 33
  let asset := rd (statement 2) S_ASSET .b1
  let state := acctDataAddr 7 VENUE_STATE
  let roll := Stm.all [
    check .gt (ix next) slot ERR_FEE_OVERFLOW,
    check .eq (ix next) (rd (statement 2) S_SLOT + num PERP_LEASE_SLOTS),
    copy32 (acctDataAddr 9 L_POSITION) (statement 2 + num S_CM0),
    put 9 L_MATURITY (ix next)]
  .all [
    requireCountGe (if lp then 9 else 10),
    ready act 0 2 3, countOrEpoch (if lp then 9 else 10), check .eq (orWords (statement 2 + num S_POLICY)) 0,
    if lp then .ite (test .eq asset (num ASSET_PERP_LP)) .nop (check .eq asset 0)
    else check .eq asset 0,
    clock, market lp (if lp then 33 else next+8), if lp then .nop else lease act,
    oracle 8, observation 2,
    context 2 ([(acctKeyAddr 7,32),(state,32),(ixPtr 1,32)] ++
      if lp then [] else [(acctDataAddr 9 L_ID,104),(ixPtr next,8)]),
    if lp then .nop else if opening then roll else
      .ite (test .eq (rd (statement 2) S_BRANCH .b1) 1)
        (.all [SpliffVerifierAsm.distinctHash (acctDataAddr 9 L_POSITION) (statement 2 + num S_CM0) 208, roll])
        (.all [check .eq (ix next) 0, put 9 L_STATUS 2]),
    copy32 state (ixPtr 1), settle 0 2 3 4 6]

end Smashies.PerpGuest
