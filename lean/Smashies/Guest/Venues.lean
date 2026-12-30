-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Guest.Mini

namespace Smashies.Venues
open Sbpf Stm Layout AccountWalk Custody Roots Mini SpliffAbi

/-- The old and new commitments are public. The arithmetic opening of
    each state belongs to the private relation. A market has a fixed public
    strike and maturity. Resolution is immutable after the first redeem. -/
def transition (act : Nat) : Stm :=
  let pool := act == ACT_AMM_SWAP
  let redeem := act == ACT_PARTITION_REDEEM
  let len := if pool then POOL_LEN else MARKET_LEN
  let magic := if pool then MAGIC_POOL else MAGIC_MARKET
  let link := acctDataAddr 1 (if pool then V_POOL else V_MARKET)
  let win := if pool then ptr 1104 else acctDataAddr 7 M_WIN
  .all [
    if redeem then requireCountGe 9 else requireCountGe 8, ready act 0 2 3,
    if redeem then countOrEpoch 9 else optionalObservation 8, requireWritable 7, save 1104 0,
    -- YES and NO share a single collateral denomination for the life
    -- of this market, including after resolution.
    if pool then check .le (rd (statement 2) S_ASSET .b1) 1
    else check .eq (rd (statement 2) S_ASSET .b1) 0,
    .ite (test .eq (orWords link) 0)
      (.all [fresh 7 len, size (if pool then 33 else 49),
        put 7 0 (.lit magic), copy32 (acctDataAddr 7 8) (acctKeyAddr 1), copy32 link (acctKeyAddr 7),
        if pool then .nop else .all [clock, check .gt (ix 33) 0, check .gt (ix 41) slot,
          put 7 M_STRIKE (ix 33), put 7 M_END (ix 41)]])
      (.all [size 33, typed 7 len magic, bindVault 7, equal link (acctKeyAddr 7)]),
    if pool then .nop else if redeem then .all [
      clock, check .ge slot (get 7 M_END) 101, oracle 8, observation 2,
      .ite (test .eq (get 7 M_WIN) 0)
        (.ite (test .ge priceLo (get 7 M_STRIKE)) (put 7 M_WIN 2)
          (.all [check .lt priceHi (get 7 M_STRIKE) 101, put 7 M_WIN 3])) .nop]
    else .all [clock, check .lt slot (get 7 M_END) 101, check .eq (get 7 M_WIN) 0],
    check .ne (orWords (ixPtr 1)) 0,
    context 2 [(acctKeyAddr 7,32),(acctDataAddr 7 VENUE_STATE,32),(ixPtr 1,32),(win,8)],
    copy32 (acctDataAddr 7 VENUE_STATE) (ixPtr 1), settle 0 2 3 4 6]

/-- The first LP registers the immutable public limits and matcher. The
bootstrap uses the pinned cone. Subsequent receipts must use exactly the
registered matcher, including on LP burns. Age is measured at settlement. -/
def propTransition : Stm :=
  let link := acctDataAddr 1 V_PROP
  let old := acctDataAddr 7 VENUE_STATE
  let digest := acctDataAddr 7 PROP_CONE
  let policy := statement 2 + num S_POLICY
  let asset := rd (statement 2) S_ASSET .b1
  let branch := rd (statement 2) S_BRANCH .b1
  .all [
    requireCountGe 9, ready ACT_PROP_AMM 0 2 3, countOrEpoch 9, requireWritable 7,
    clock, oracle 8, observation 2, save 1104 (now - published),
    .ite (test .eq branch 1) (check .le asset 1)
      (.ite (test .ne asset 0) (check .eq asset (num ASSET_PROP_LP)) .nop),
    .ite (test .eq (orWords link) 0)
      (.all [size 89, fresh 7 PROP_LEN, check .eq branch 0, check .eq asset 0,
        check .eq (orWords policy) 0 203, check .eq (orWords old) 0,
        check .lt (ix 33) 10000, check .lt (ix 41) 10000, check .le (ix 49) 10000,
        put 7 0 (.lit MAGIC_PROP), copy32 (acctDataAddr 7 8) (acctKeyAddr 1),
        copy32 link (acctKeyAddr 7), .memcpyWords (acctDataAddr 7 PROP_FAIRNESS) (ixPtr 33) 7])
      (.all [size 33, typed 7 PROP_LEN MAGIC_PROP, bindVault 7, equal link (acctKeyAddr 7),
        check .ne (orWords old) 0, equal policy digest 203]),
    check .ne (orWords (ixPtr 1)) 0, SpliffVerifierAsm.distinctHash old (ixPtr 1) 208,
    context 2 [(acctKeyAddr 7,32),(old,32),(ixPtr 1,32),(acctDataAddr 7 PROP_FAIRNESS,56),(ptr 1104,8)],
    copy32 old (ixPtr 1), settle 0 2 3 4 6]

end Smashies.Venues
