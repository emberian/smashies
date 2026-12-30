-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Guest.Mini

namespace Smashies.Venues
open GuestDsl Sbpf Stm Layout AccountWalk Custody Roots Mini SpliffAbi

/-- The old and new commitments are public. The arithmetic opening of
    each state belongs to the private relation. A market has a fixed public
    strike and maturity. Resolution is immutable after the first redeem. -/
def transitionFrame (act : Nat) : FrameM Stm := withWord fun zeroWin =>
  let venue := writable "venue" 7
  let pool := act == ACT_AMM_SWAP
  let redeem := act == ACT_PARTITION_REDEEM
  let len := if pool then POOL_LEN else MARKET_LEN
  let magic := if pool then MAGIC_POOL else MAGIC_MARKET
  let link := vaultRw.data (if pool then V_POOL else V_MARKET)
  let win := if pool then zeroWin.addr else venue.data M_WIN
  .all [
    if redeem then requireCountGe 9 else requireCountGe 8, ready act 0 2 3,
    if redeem then countOrEpoch 9 else optionalObservation 8, venue.guard, zeroWin.set 0,
    -- YES and NO share a single collateral denomination for the life
    -- of this market, including after resolution.
    if pool then check .le (rd (statement 2) S_ASSET .b1) 1
    else check .eq (rd (statement 2) S_ASSET .b1) 0,
    .ite (test .eq (orWords link) 0)
      (.all [fresh 7 len, size (if pool then 33 else 49),
        venue.put 0 (.lit magic), venue.copy 8 (acctKeyAddr 1), vaultRw.copy (if pool then V_POOL else V_MARKET) venue.key,
        if pool then Stm.nop else .all [clock, check .gt (ix 33) 0, check .gt (ix 41) slot,
          venue.put M_STRIKE (ix 33), venue.put M_END (ix 41)]])
      (.all [size 33, typed 7 len magic, bindVault 7, equal link venue.key]),
    if pool then Stm.nop else if redeem then .all [
      clock, check .ge slot (venue.get M_END) 101, oracle 8, observation 2,
      .ite (test .eq (venue.get M_WIN) 0)
        (.ite (test .ge priceLo (venue.get M_STRIKE)) (venue.put M_WIN 2)
          (.all [check .lt priceHi (venue.get M_STRIKE) 101, venue.put M_WIN 3])) Stm.nop]
    else .all [clock, check .lt slot (venue.get M_END) 101, check .eq (venue.get M_WIN) 0],
    check .ne (orWords (ixPtr 1)) 0,
    context 2 [(venue.key,32),(venue.data VENUE_STATE,32),(ixPtr 1,32),(win,8)],
    venue.copy VENUE_STATE (ixPtr 1), settle 0 2 3 4 6]

def transition (act : Nat) := runFrame (transitionFrame act)

/-- A program-owned registration binds a venue to the vault, its matcher
and its live state. Only the original default venue may use the implicit
zero digest and unscoped LP notes. The statement context binds the key. -/
private def registeredPort (i : Nat) : Stm :=
  let digest := acctDataAddr i PROP_SMSH
  .all [typed i PROP_LEN MAGIC_PROP, bindVault i,
    .ite (test .eq (orWords digest) 0) (equal (vaultRw.data V_PROP) (acctKeyAddr i)) .nop,
    check .ne (orWords (acctDataAddr i VENUE_STATE)) 0,
    equal (statement 2 + num S_POLICY) digest 203]

/-- A signed fresh account registers the immutable limits and matcher.
The first registration remains the default. Further registrations must
supply an explicit program digest, even when using the built-in program. -/
def propTransitionFrame : FrameM Stm := withWord fun age =>
  let venue := writable "venue" 7
  let link := vaultRw.data V_PROP
  let old := venue.data VENUE_STATE
  let policy := statement 2 + num S_POLICY
  let asset := rd (statement 2) S_ASSET .b1
  let branch := rd (statement 2) S_BRANCH .b1
  .all [
    requireCountGe 9, ready ACT_PROP_AMM 0 2 3, countOrEpoch 9, venue.guard,
    clock, oracle 8, observation 2, age.set (now - published),
    .ite (test .eq branch 1) (check .le asset 1)
      (.ite (test .ne asset 0) (check .eq asset (num ASSET_PROP_LP)) Stm.nop),
    .ite (test .eq ixLen 89)
      (.all [fresh 7 PROP_LEN, check .eq branch 0, check .eq asset 0,
        check .eq (orWords policy) 0 203, check .eq (orWords old) 0,
        check .lt (ix 33) 10000, check .lt (ix 41) 10000, check .le (ix 49) 10000,
        venue.put 0 (.lit MAGIC_PROP), venue.copy 8 (acctKeyAddr 1),
        .ite (test .eq (orWords link) 0) (vaultRw.copy V_PROP venue.key)
          (check .ne (orWords (ixPtr 57)) 0 203),
        venue.copyWords PROP_FAIRNESS (ixPtr 33) 7])
      (.all [size 33, registeredPort 7]),
    check .ne (orWords (ixPtr 1)) 0, SpliffVerifierAsm.distinctHash old (ixPtr 1) 208,
    context 2 [(venue.key,32),(old,32),(ixPtr 1,32),(venue.data PROP_FAIRNESS,56),age.slice],
    venue.copy VENUE_STATE (ixPtr 1), settle 0 2 3 4 6]

def propTransition := runFrame propTransitionFrame

/-- S_POLICY selects the registered matcher. The contiguous order snapshot
also includes the maker policy, escrow and both replay counters. -/
def crossMiniPropFrame : FrameM Stm := withWord fun age =>
  let order := orderRw 7
  let venue := writable "venue" 9
  let old := venue.data VENUE_STATE
  let branch := rd (statement 2) S_BRANCH .b1
  .all [
    requireCountGe 10, size 33, ready ACT_CROSS_MINI_PROP 0 2 3, countOrEpoch 10,
    activeOrder order, venue.guard, registeredPort 9,
    check .eq (get 1 V_DECIMALS_A .b1) (get 1 V_DECIMALS_B .b1),
    check .le (rd (statement 2) S_ASSET .b1) 1,
    .ite (test .ne branch 128) (check .eq branch 0) Stm.nop,
    check .ne (orWords (ixPtr 1)) 0,
    SpliffVerifierAsm.distinctHash old (ixPtr 1) 208,
    clock, oracle 8, observation 2, age.set (now - published),
    context 2 [(order.data O_ID,112),(venue.key,32),(old,32),(ixPtr 1,32),
      (venue.data PROP_FAIRNESS,56),age.slice],
    venue.copy VENUE_STATE (ixPtr 1), finishOrder 2 order false, settle 0 2 3 4 6]

def crossMiniProp := runFrame crossMiniPropFrame

/-- Check an LP redemption against the exact venue snapshot. Posting
    authenticates the price and age once. The ticket binds that statement
    and cannot authorize a different state, owner, amount or successor. -/
private def exitSnapshot (venue : Nat) : FrameM Stm :=
  let s := statement 2
  .all [ready ACT_PROP_AMM 0 2 3, registeredPort venue,
    check .eq (rd s S_BRANCH .b1) 0, check .eq (rd s S_ASSET .b1) (num ASSET_PROP_LP), clock]

/-- The ticket is append-only. Neither the LP nor a relayer can lock
    another LP's assets. A normal burn remains possible during grace. -/
def requestExitFrame : FrameM Stm := withWord fun age =>
  let ticket := createdPda "exit" 6 7 EXIT_LEN
  .all [
    requireCountGe 8, size 33, exitSnapshot 4, countOrEpoch 8,
    oracle 5, observation 2, age.set (now-published),
    check .ne (orWords (ixPtr 1)) 0, SpliffVerifierAsm.distinctHash (acctDataAddr 4 VENUE_STATE) (ixPtr 1) 208,
    context 2 [(acctKeyAddr 4,32),(acctDataAddr 4 VENUE_STATE,32),(ixPtr 1,32),
      (acctDataAddr 4 PROP_FAIRNESS,56),age.slice],
    check .gt (slot+num EXIT_GRACE) slot ERR_FEE_OVERFLOW,
    derivePda 6 (strToU64LE "spl-exit") 8 (acctKeyAddr 4) (acctDataAddr 2 RC_DIGEST,32) ticket.guard,
    ticket.put 0 (.lit MAGIC_EXIT), ticket.copy X_VAULT (acctKeyAddr 1),
    ticket.copy X_VENUE (acctKeyAddr 4),
    ticket.copy X_STATE (acctDataAddr 4 VENUE_STATE),
    ticket.copy X_REQUESTER (acctDataAddr 2 RC_DIGEST),
    ticket.put X_ID (get 1 V_OFF_LEAF_COUNT), ticket.put X_REQUESTED slot, ticket.put X_DEADLINE (slot+num EXIT_GRACE)]

def requestExit := runFrame requestExitFrame

/-- Permissionless settlement of a ticketed proof after the keeper grace
    period. No new quote or keeper signature is needed. The note must
    still be unspent and the registered state must equal the snapshot. -/
def forceExitFrame : FrameM Stm :=
  let ticket := typedAcctRo "exit" 8 EXIT_LEN MAGIC_EXIT
  let venue := writable "venue" 7
  .all [
    requireCountGe 9, size 41, exitSnapshot 7, countOrEpoch 9, venue.guard,
    ticket.guard, bindVault 8 X_VAULT,
    check .eq (rd (acctPtr 8) World.ACCT_WRITABLE_OFF .b1) 0 ERR_WRONG_OWNER,
    equal (ticket.data X_VENUE) venue.key,
    equal (ticket.data X_STATE) (venue.data VENUE_STATE) 208,
    equal (ticket.data X_REQUESTER) (acctDataAddr 2 RC_DIGEST) 208,
    check .gt slot (ticket.get X_DEADLINE) ERR_CLOCK_WINDOW_SKEW,
    context 2 [(venue.key,32),(venue.data VENUE_STATE,32),(ixPtr 1,32),
      (venue.data PROP_FAIRNESS,56),(ixPtr 33,8)],
    venue.copy VENUE_STATE (ixPtr 1), settle 0 2 3 4 6]

def forceExit := runFrame forceExitFrame

end Smashies.Venues
