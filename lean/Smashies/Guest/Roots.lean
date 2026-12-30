-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Guest.SpliffVerifierAsm
import Smashies.Lang.GuestDsl

namespace Smashies.Roots
open GuestDsl Sbpf Stm Layout AccountWalk Custody SpliffAbi SpliffPages SpliffVerifierAsm

def initVault : Stm :=
  let v := freshRw "vault" 1 VAULT_DATA_LEN
  .all [
    count 7, requireSigner 0, v.guard,
    .ite (test .eq ixLen 33) (v.put V_TACHYON 0 .b1)
      (.all [size 34, check .eq (byte 33) 1, v.put V_TACHYON 1 .b1]),
    authority 2, mint 3, mint 5, check .le (get 3 44 .b1) 18, check .le (get 5 44 .b1) 18,
    check .le (get 3 44 .b1) (get 5 44 .b1 + 12), check .le (get 5 44 .b1) (get 3 44 .b1 + 12),
    v.put V_DECIMALS_A (get 3 44 .b1) .b1,
    v.put V_DECIMALS_B (get 5 44 .b1) .b1,
    reserve 4 3 2, reserve 6 5 2, check .ne (orWords (ixPtr 1)) 0,
    v.put 0 (.lit MAGIC_VAULT_U64), v.copy V_OFF_AUTHORITY (acctKeyAddr 2),
    v.copy V_OFF_PYTH_FEED (ixPtr 1),
    v.copy V_MINT_A (acctKeyAddr 3), v.copy V_MINT_B (acctKeyAddr 5),
    v.copy V_OFF_RESERVE_ATA (acctKeyAddr 4),
    v.copy V_RESERVE_B (acctKeyAddr 6),
    v.copy V_OFF_MERKLE_ROOT (num (32*SPLIFF_TREE_DEPTH)),
    v.copy V_HISTORY (num (32*SPLIFF_TREE_DEPTH))]

def statement (r : Nat) := acctDataAddr r RC_STATEMENT

def context (r : Nat) (extra : List (Expr × Nat)) : FrameM Stm :=
  hashDomainContext vaultRw.key (statement r + num S_DOMAIN) extra

def validEpochRootAt (i : Nat) : Stm :=
  let epoch := typedAcctRo "epoch" i EPOCH_ROOT_LEN MAGIC_EPOCH_ROOT
  .all [epoch.guard,
    check .eq (rd (acctPtr i) World.ACCT_WRITABLE_OFF .b1) 0 ERR_WRONG_OWNER,
    bindVault i E_VAULT,
    check .lt (epoch.get E_EPOCH) (.bin .rsh (vaultRw.get V_OFF_LEAF_COUNT) 34) 209]

def countOrEpoch (n : Nat) : Stm :=
  .ite (test .eq (.loadHeap .b8 H_NUM_ACCTS) (num n)) .nop
    (.all [count (n + 1), validEpochRootAt n])

def anchor (r : Nat) : FrameM Stm := withWord fun index => withWord fun found =>
  let i := index.get
  let a := statement r + num S_ANCHOR
  let b := vaultRw.data V_HISTORY + i*32
  let diff (k : Nat) := Expr.bin .xor (rd a k) (rd b k)
  let lastAcct := index.get
  let lastData := lastAcct + num World.ACCT_DATA_OFF
  pure <| .all [index.set 0, found.set 0,
    .whileLoop (.all [
      .ite (test .eq (.bin .or (.bin .or (diff 0) (diff 8)) (.bin .or (diff 16) (diff 24))) 0)
        (found.set 1) .nop, index.set (i+1)]) (test .lt i (num SPLIFF_ROOT_HISTORY)),
    .ite (test .eq found.get 1) .nop (.all [
      index.set (rd (ptr H_ACCT_PTRS.toNat + (.loadHeap .b8 H_NUM_ACCTS - 1) * 8)),
      .memeq32 209 (lastAcct + num World.ACCT_OWNER_OFF) progIdPtr,
      check .eq (rd lastAcct World.ACCT_DATALEN_OFF .b8) (num EPOCH_ROOT_LEN) 209,
      check .eq (rd lastData 0) (.lit MAGIC_EPOCH_ROOT) 209,
      check .eq (rd lastAcct World.ACCT_WRITABLE_OFF .b1) 0 ERR_WRONG_OWNER,
      .memeq32 ERR_CROSS_VAULT_MISMATCH (lastData + num E_VAULT) (acctKeyAddr 1),
      check .lt (rd lastData E_EPOCH) (.bin .rsh (vaultRw.get V_OFF_LEAF_COUNT) 34) 209,
      .memeq32 209 (lastData + num E_ROOT) a])]

def receiptRw (i : Nat) := typedAcctRw "receipt" i RECEIPT_LEN MAGIC_RECEIPT
def scratchRw (i : Nat) := writable "proof page" i

def ready (act payer r scratch : Nat) : FrameM Stm := do
  let owner := signerRw payer
  let rc := receiptRw r
  let pg := scratchRw scratch
  let authenticate ← anchor r
  withBytes 32 fun hash => pure <| .all (
    vaultRw.guards ++ owner.guards ++ rc.guards ++ [
    check .eq (rc.get RC_STATUS) 2 207, check .eq (rd (statement r) S_ACTION .b1) (num act) 208,
    pg.guard, page scratch, check .eq (pg.get PAGE_SEALED) 2 200,
    equal (pg.data PAGE_OWNER) owner.key, equal (rc.data RC_SCRATCH) pg.key,
    equal (rc.data RC_PROOF_HASH) (pg.data PAGE_HASH),
    sha256Single (statement r) 288 hash.addr, equal hash.addr (rc.data RC_DIGEST) 208,
    authenticate])

def spend (sys i : Nat) (nf : Expr) : FrameM Stm :=
  let spent := createdPda "spent" i sys NULLIFIER_DATA_LEN
  .all [check .ne (orWords nf) 0 108,
    derivePda i 0x746e657073 5 vaultRw.key (nf,32) spent.guard,
    spent.put 0 (.lit MAGIC_NULLIFIER_U64), spent.put N_OFF_SPENT 1, spent.copy N_OFF_NULLIFIER nf]

/-- Only the shard wrapper shortens the instruction while retaining the
original program pointer. It authenticated both receipt nullifiers first. -/
def burnPair (r nf sys : Nat) : FrameM Stm :=
  .ite (test .eq (vaultRw.get V_TACHYON .b1) 1)
    (check .lt (ixPtr 0 + ixLen) progIdPtr ERR_NULLIFIER_SMASHED)
    (.all [check .eq (ixPtr 0 + ixLen) progIdPtr,
      spend sys nf (statement r + num S_NF0), spend sys (nf+1) (statement r + num S_NF1)])

def finishPair (payer : Acct "signer" .rw) (rc : Acct "receipt" .rw)
    (scratch : Acct "proof page" .rw) : Stm := .all [
  .callFn appendIndex vaultRw.data (rc.data RC_STATEMENT + num S_CM0) 0 0,
  scratch.closeTo payer, rc.closeTo payer]

def settle (payer r scratch nf sys : Nat) : FrameM Stm := .all [
  burnPair r nf sys, finishPair (signerRw payer) (receiptRw r) (scratchRw scratch)]

def observation (r : Nat) : FrameM Stm := withWord fun band => withWord fun counter =>
  .all [
    check .eq (rd (statement r) S_PRICE) price ERR_STALE_ORACLE,
    check .eq (rd (statement r) S_CONF) confidence ERR_STALE_ORACLE,
    check .le (rd (statement r) S_SLOT) slot ERR_CLOCK_WINDOW_SKEW,
    check .le (slot - rd (statement r) S_SLOT) (num MAX_STAGING_SLOTS) ERR_CLOCK_WINDOW_SKEW,
    check .gt priceLo 0 ERR_STALE_ORACLE, check .ge priceHi price ERR_STALE_ORACLE,
    regime band.off.toNat counter.off.toNat, check .lt band.get 256]

/-- A nonzero quoted price on a normally unpriced spend always requires
an authenticated observation. This decision depends on public data only.
Covenant.permits rejects zero prices. Call after ready with at least n accounts. -/
def optionalObservation (n : Nat) : FrameM Stm :=
  .ite (test .eq (rd (statement 2) S_PRICE) 0) (countOrEpoch n)
    (.all [countOrEpoch (n+1),clock,oracle n,observation 2])

/-- Initialized classic SPL Token account for `mint 5` without requiring
`owner == acct 0`; the destination address itself is bound in `S_DOMAIN`. -/
def recipientToken (recipient : Acct "token" .rw) : Stm := .all [
  recipient.guard, fixedKey (acctOwnerAddr recipient.idx) tokenId,
  check .eq recipient.len (num SPL_TOKEN_DATA_LEN),
  equal (recipient.data SPL_OFF_MINT) (acctKeyAddr 5),
  tokenState recipient.idx]

private def withdrawLeg (dst : Acct "token" .rw) (amount : Expr) : FrameM Stm :=
  withWord fun fromBefore => withWord fun toBefore =>
  let srcBal := get 4 SPL_OFF_AMOUNT
  let dstBal := dst.get SPL_OFF_AMOUNT
  pure <| .all [
    fromBefore.set srcBal, toBefore.set dstBal, check .ge srcBal amount ERR_RESERVE_UNDERFLOW,
    cAccount 0 4 true false, cAccount 1 5 false false, cAccount 2 dst.idx true false,
    cAccount 3 6 false true,
    .storeHeap .b1 payload.toUInt16 12, save (payload+1) amount,
    .storeHeap .b1 (payload+9).toUInt16 (get 5 44 .b1),
    invoke 7 4 10 3,
    check .le srcBal fromBefore.get ERR_RESERVE_UNDERFLOW,
    check .eq (fromBefore.get - srcBal) amount ERR_RESERVE_UNDERFLOW,
    check .ge dstBal toBefore.get ERR_RESERVE_UNDERFLOW,
    check .eq (dstBal - toBefore.get) amount ERR_RESERVE_UNDERFLOW]

/-- Two-leg PDA `TransferChecked` split (`amountOut - relayerFee` to recipient
`acct 3` and `relayerFee` to relayer `acct 12`) with per-leg and aggregate
natural-number pre/post balance measurements across all three token accounts. -/
def paymasterTransfer (amountOut relayerFee : Expr) : FrameM Stm :=
  withWord fun reserveBefore => withWord fun recipientBefore => withWord fun feeBefore =>
  let recipient := writable "token" 3
  let fee := writable "token" 12
  let net := amountOut - relayerFee
  let res := get 4 SPL_OFF_AMOUNT
  let recBal := recipient.get SPL_OFF_AMOUNT
  let feeBal := fee.get SPL_OFF_AMOUNT
  .all [
    check .le relayerFee amountOut ERR_FEE_OVERFLOW,
    requireWritable 4, fee.guard, fixedKey (acctKeyAddr 7) tokenId,
    mint 5, recipientToken recipient, token 12 5 0, reserve 4 5 6,
    authority 6, equal (acctKeyAddr 6) (acctDataAddr 1 V_OFF_AUTHORITY),
    check .ge res amountOut ERR_RESERVE_UNDERFLOW,
    reserveBefore.set res, recipientBefore.set recBal, feeBefore.set feeBal,
    .ite (test .gt net 0) (withdrawLeg recipient net) Stm.nop,
    .ite (test .gt relayerFee 0) (withdrawLeg fee relayerFee) Stm.nop,
    check .le res reserveBefore.get ERR_RESERVE_UNDERFLOW,
    check .eq (reserveBefore.get - res) amountOut ERR_RESERVE_UNDERFLOW,
    check .ge recBal recipientBefore.get ERR_RESERVE_UNDERFLOW,
    check .eq (recBal - recipientBefore.get) net ERR_RESERVE_UNDERFLOW,
    check .ge feeBal feeBefore.get ERR_RESERVE_UNDERFLOW,
    check .eq (feeBal - feeBefore.get) relayerFee ERR_RESERVE_UNDERFLOW]

def fundedWithPaymasterFrame : FrameM Stm :=
  let asset := rd (statement 2) S_ASSET .b1
  let amountOut := rd (statement 2) S_OUT
  let liabilityPtr := vaultRw.data V_OFF_POOL_BAL + asset * 8
  .all [
    size 9, requireCountGe 13, ready ACT_SHIELD_WITHDRAW 0 2 8, optionalObservation 13,
    context 2 [(acctKeyAddr 3,32),(acctKeyAddr 12,32),(ixPtr 1,8)],
    check .le asset 1, check .gt amountOut 0,
    .ite (test .eq asset 0)
      (.all [equal (acctKeyAddr 4) (vaultRw.data V_OFF_RESERVE_ATA),
             equal (acctKeyAddr 5) (vaultRw.data V_MINT_A)])
      (.all [equal (acctKeyAddr 4) (vaultRw.data V_RESERVE_B),
             equal (acctKeyAddr 5) (vaultRw.data V_MINT_B)]),
    check .ge (rd liabilityPtr) amountOut ERR_RESERVE_UNDERFLOW,
    paymasterTransfer amountOut (ix 1),
    vaultRw.putIndexed V_OFF_POOL_BAL (asset*8) (rd liabilityPtr - amountOut),
    check .ge (get 4 SPL_OFF_AMOUNT) (rd liabilityPtr) ERR_RESERVE_UNDERFLOW,
    settle 0 2 8 9 11]

def fundedLegacy (withdraw : Bool) : FrameM Stm :=
  let asset := rd (statement 2) S_ASSET .b1
  let q := rd (statement 2) (if withdraw then S_OUT else S_IN)
  let liability := vaultRw.data V_OFF_POOL_BAL + asset * 8
  .all [
    requireCountGe 12, size 1, ready (if withdraw then 3 else 1) 0 2 8,
    if withdraw then optionalObservation 12 else countOrEpoch 12,
    context 2 [(acctKeyAddr 0,32)], check .le asset 1, check .gt q 0,
    .ite (test .eq asset 0)
      (.all [equal (acctKeyAddr 4) (vaultRw.data V_OFF_RESERVE_ATA),
             equal (acctKeyAddr 5) (vaultRw.data V_MINT_A)])
      (.all [equal (acctKeyAddr 4) (vaultRw.data V_RESERVE_B),
             equal (acctKeyAddr 5) (vaultRw.data V_MINT_B)]),
    transfer withdraw q,
    if withdraw then .all [check .ge (rd liability) q 118, vaultRw.putIndexed V_OFF_POOL_BAL (asset*8) (rd liability - q)]
    else .all [check .ge (rd liability + q) (rd liability) 106, vaultRw.putIndexed V_OFF_POOL_BAL (asset*8) (rd liability + q)],
    check .ge (get 4 SPL_OFF_AMOUNT) (rd liability) ERR_RESERVE_UNDERFLOW, settle 0 2 8 9 11]

def fundedWithPaymaster := runFrame fundedWithPaymasterFrame

def fundedFrame (withdraw : Bool) : FrameM Stm :=
  if withdraw then .ite (test .eq ixLen 1) (fundedLegacy true) fundedWithPaymasterFrame
  else fundedLegacy false

def funded (withdraw : Bool) := runFrame (fundedFrame withdraw)

def shieldTransferFrame : FrameM Stm := .all [
  requireCountGe 7, size 1, ready ACT_SHIELD_TRANSFER 0 2 3, optionalObservation 7, context 2 [], settle 0 2 3 4 6]

def shieldTransfer := runFrame shieldTransferFrame

/-- Permissionless epoch-tree rollover (`IX_ROLLOVER_TREE = 26`).
Seals a full `4,294,967,296`-leaf active root into immutable PDA `["smash-ep", vaultKey, le8(epochIdx)]`
and resets the active Merkle frontier and ring to the canonical empty tree at `epochIdx + 1`. -/
def rolloverTreeFrame : FrameM Stm := withWord fun epoch => withWord fun offset =>
  let v := vaultRw
  let root := createdPda "epoch" 2 3 EPOCH_ROOT_LEN
  let word := v.get V_OFF_LEAF_COUNT
  let off := offset.get
  .all [
    count 4, size 1, v.guard, (signerRw 0).guard, requireWritable 2,
    check .eq (.bin .and word 0x3ffffffff) (num SPLIFF_TREE_CAPACITY) ERR_INVALID_IX_DATA,
    epoch.set (.bin .rsh word 34), check .lt epoch.get 0x3fffffff ERR_FEE_OVERFLOW,
    derivePda 2 (strToU64LE "smash-ep") 8 v.key epoch.slice root.guard,
    root.put 0 (.lit MAGIC_EPOCH_ROOT), root.copy E_VAULT v.key,
    root.put E_EPOCH (.bin .rsh word 34), root.copy E_ROOT (v.data V_OFF_MERKLE_ROOT),
    v.put V_OFF_LEAF_COUNT (.bin .lsh (.bin .rsh word 34 + 1) 34),
    offset.set (num V_FRONTIER),
    Stm.whileLoop (.all [
      v.putIndexed 0 off 0,
      offset.set (off + 8)]) (test .lt off (num VAULT_DATA_LEN)),
    v.copy V_OFF_MERKLE_ROOT (num (32 * SPLIFF_TREE_DEPTH)),
    v.copy V_HISTORY (num (32 * SPLIFF_TREE_DEPTH))]

def rolloverTree := runFrame rolloverTreeFrame

end Smashies.Roots
