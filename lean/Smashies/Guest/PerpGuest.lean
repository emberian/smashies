-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Guest.Mini

namespace Smashies.PerpGuest
open Sbpf Stm Layout AccountWalk Custody Roots Mini SpliffAbi

private def market (lp : Bool) : Stm :=
  let link := acctDataAddr 1 V_PERP
  let state := acctDataAddr 7 VENUE_STATE
  .all [
    requireWritable 7,
    .ite (test .eq (orWords link) 0)
      (if lp then .all [
        fresh 7 PERP_LEN, check .eq (orWords state) 0,
        check .eq (rd (statement 2) S_ASSET .b1) (num ASSET_MINT_A),
        put 7 0 (.lit MAGIC_PERP), copy32 (acctDataAddr 7 8) (acctKeyAddr 1),
        copy32 link (acctKeyAddr 7)]
       else check .ne (orWords link) 0 ERR_UNINITIALIZED)
      (.all [typed 7 PERP_LEN MAGIC_PERP, bindVault 7, equal link (acctKeyAddr 7),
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
    requireCountGe (if lp then 9 else 10), size (if lp then 33 else next+8),
    ready act 0 2 3, countOrEpoch (if lp then 9 else 10), check .eq (orWords (statement 2 + num S_POLICY)) 0,
    if lp then .ite (test .eq asset (num ASSET_PERP_LP)) .nop (check .eq asset 0)
    else check .eq asset 0,
    clock, market lp, if lp then .nop else lease act,
    oracle 8, observation 2,
    context 2 ([(acctKeyAddr 7,32),(state,32),(ixPtr 1,32)] ++
      if lp then [] else [(acctDataAddr 9 L_ID,104),(ixPtr next,8)]),
    if lp then .nop else if opening then roll else
      .ite (test .eq (rd (statement 2) S_BRANCH .b1) 1)
        (.all [SpliffVerifierAsm.distinctHash (acctDataAddr 9 L_POSITION) (statement 2 + num S_CM0) 208, roll])
        (.all [check .eq (ix next) 0, put 9 L_STATUS 2]),
    copy32 state (ixPtr 1), settle 0 2 3 4 6]

end Smashies.PerpGuest
