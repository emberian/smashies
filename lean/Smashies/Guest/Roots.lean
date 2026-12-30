-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Guest.SpliffVerifierAsm

namespace Smashies.Roots
open Sbpf Stm Layout AccountWalk Custody SpliffAbi SpliffPages SpliffVerifierAsm

def initVault : Stm := .all [
  count 7, requireSigner 0, fresh 1 VAULT_DATA_LEN,
  .ite (test .eq ixLen 33) (.store .b1 (acctDataAddr 1) V_TACHYON.toUInt16 0)
    (.all [size 34, check .eq (byte 33) 1, .store .b1 (acctDataAddr 1) V_TACHYON.toUInt16 1]),
  authority 2, mint 3, mint 5, check .le (get 3 44 .b1) 18, check .le (get 5 44 .b1) 18,
  check .le (get 3 44 .b1) (get 5 44 .b1 + 12), check .le (get 5 44 .b1) (get 3 44 .b1 + 12),
  .store .b1 (acctDataAddr 1) V_DECIMALS_A.toUInt16 (get 3 44 .b1),
  .store .b1 (acctDataAddr 1) V_DECIMALS_B.toUInt16 (get 5 44 .b1),
  reserve 4 3 2, reserve 6 5 2, check .ne (orWords (ixPtr 1)) 0,
  put 1 0 (.lit MAGIC_VAULT_U64), copy32 (acctDataAddr 1 V_OFF_AUTHORITY) (acctKeyAddr 2),
  copy32 (acctDataAddr 1 V_OFF_PYTH_FEED) (ixPtr 1),
  copy32 (acctDataAddr 1 V_MINT_A) (acctKeyAddr 3), copy32 (acctDataAddr 1 V_MINT_B) (acctKeyAddr 5),
  copy32 (acctDataAddr 1 V_OFF_RESERVE_ATA) (acctKeyAddr 4),
  copy32 (acctDataAddr 1 V_RESERVE_B) (acctKeyAddr 6),
  copy32 (acctDataAddr 1 V_OFF_MERKLE_ROOT) (num (32*SPLIFF_TREE_DEPTH)),
  copy32 (acctDataAddr 1 V_HISTORY) (num (32*SPLIFF_TREE_DEPTH))]

def statement (r : Nat) := acctDataAddr r RC_STATEMENT

def context (r : Nat) (extra : List (Expr × Nat)) : Stm :=
  let fields := [(progIdPtr,32),(acctKeyAddr 1,32)] ++ extra
  .all [.all (fields.zipIdx.map fun ((p,n),i) => descriptor 144 i p (num n)),
    .sha256 144 (num fields.length) (ptr 1024),
    equal (ptr 1024) (statement r + num S_DOMAIN) 208]

def validEpochRootAt (i : Nat) : Stm := .all [
  typed i EPOCH_ROOT_LEN MAGIC_EPOCH_ROOT,
  check .eq (rd (acctPtr i) World.ACCT_WRITABLE_OFF .b1) 0 ERR_WRONG_OWNER,
  bindVault i E_VAULT,
  check .lt (get i E_EPOCH) (.bin .rsh (get 1 V_OFF_LEAF_COUNT) 34) 209]

def countOrEpoch (n : Nat) : Stm :=
  .ite (test .eq (.loadHeap .b8 H_NUM_ACCTS) (num n)) .nop
    (.all [count (n + 1), validEpochRootAt n])

def anchor (r : Nat) : Stm :=
  let i := tmp 1088
  let a := statement r + num S_ANCHOR
  let b := acctDataAddr 1 V_HISTORY + i*32
  let diff (k : Nat) := Expr.bin .xor (rd a k) (rd b k)
  let lastAcct := tmp 1088
  let lastData := lastAcct + num World.ACCT_DATA_OFF
  .all [save 1088 0, save 1096 0,
    .whileLoop (.all [
      .ite (test .eq (.bin .or (.bin .or (diff 0) (diff 8)) (.bin .or (diff 16) (diff 24))) 0)
        (save 1096 1) .nop, save 1088 (i+1)]) (test .lt i (num SPLIFF_ROOT_HISTORY)),
    .ite (test .eq (tmp 1096) 1) .nop (.all [
      save 1088 (rd (ptr H_ACCT_PTRS.toNat + (.loadHeap .b8 H_NUM_ACCTS - 1) * 8)),
      .memeq32 209 (lastAcct + num World.ACCT_OWNER_OFF) progIdPtr,
      check .eq (rd lastAcct World.ACCT_DATALEN_OFF .b8) (num EPOCH_ROOT_LEN) 209,
      check .eq (rd lastData 0) (.lit MAGIC_EPOCH_ROOT) 209,
      check .eq (rd lastAcct World.ACCT_WRITABLE_OFF .b1) 0 ERR_WRONG_OWNER,
      .memeq32 ERR_CROSS_VAULT_MISMATCH (lastData + num E_VAULT) (acctKeyAddr 1),
      check .lt (rd lastData E_EPOCH) (.bin .rsh (get 1 V_OFF_LEAF_COUNT) 34) 209,
      .memeq32 209 (lastData + num E_ROOT) a])]

def ready (act payer r scratch : Nat) : Stm := .all [
  vault, requireWritable 1, requireSigner payer, requireWritable payer,
  requireWritable r, typed r RECEIPT_LEN MAGIC_RECEIPT,
  check .eq (get r RC_STATUS) 2 207, check .eq (rd (statement r) S_ACTION .b1) (num act) 208,
  requireWritable scratch, page scratch, check .eq (get scratch PAGE_SEALED) 2 200,
  equal (acctDataAddr scratch 8) (acctKeyAddr payer),
  equal (acctDataAddr r RC_SCRATCH) (acctKeyAddr scratch),
  equal (acctDataAddr r RC_PROOF_HASH) (acctDataAddr scratch PAGE_HASH),
  sha256Single (statement r) 288 (ptr 1024), equal (ptr 1024) (acctDataAddr r RC_DIGEST) 208,
  anchor r]

def spend (sys i : Nat) (nf : Expr) : Stm := .all [
  check .ne (orWords nf) 0 108, save 13216 0x746e657073,
  seed 0 (ptr 13216) 5, seed 1 (acctKeyAddr 1) 32, seed 2 nf 32, derive i 3,
  createPda i sys NULLIFIER_DATA_LEN, put i 0 (.lit MAGIC_NULLIFIER_U64),
  put i N_OFF_SPENT 1, copy32 (acctDataAddr i N_OFF_NULLIFIER) nf]

/-- Only the shard wrapper shortens the instruction while retaining the
original program pointer. It authenticated both receipt nullifiers first. -/
def burnPair (r nf sys : Nat) : Stm :=
  .ite (test .eq (get 1 V_TACHYON .b1) 1)
    (check .lt (ixPtr 0 + ixLen) progIdPtr ERR_NULLIFIER_SMASHED)
    (.all [check .eq (ixPtr 0 + ixLen) progIdPtr,
      spend sys nf (statement r + num S_NF0), spend sys (nf+1) (statement r + num S_NF1)])

def finishPair (payer r scratch : Nat) : Stm := .all [
  .callFn appendIndex (acctDataAddr 1) (statement r + num S_CM0) 0 0,
  closeAccountAndRefund payer scratch, closeAccountAndRefund payer r]

def settle (payer r scratch nf sys : Nat) : Stm := .all [burnPair r nf sys, finishPair payer r scratch]

def observation (r : Nat) : Stm := .all [
  check .eq (rd (statement r) S_PRICE) price ERR_STALE_ORACLE,
  check .eq (rd (statement r) S_CONF) confidence ERR_STALE_ORACLE,
  check .le (rd (statement r) S_SLOT) slot ERR_CLOCK_WINDOW_SKEW,
  check .le (slot - rd (statement r) S_SLOT) (num MAX_STAGING_SLOTS) ERR_CLOCK_WINDOW_SKEW,
  check .gt priceLo 0 ERR_STALE_ORACLE, check .ge priceHi price ERR_STALE_ORACLE,
  regime 13096, check .lt (tmp 13096) 256]

/-- A nonzero quoted price on a normally unpriced spend always requires
an authenticated observation. This decision depends on public data only.
Covenant.permits rejects zero prices. Call after ready with at least n accounts. -/
def optionalObservation (n : Nat) : Stm :=
  .ite (test .eq (rd (statement 2) S_PRICE) 0) (countOrEpoch n)
    (.all [countOrEpoch (n+1),clock,oracle n,observation 2])

/-- Initialized classic SPL Token account for `mint 5` without requiring
`owner == acct 0`; the destination address itself is bound in `S_DOMAIN`. -/
def recipientToken : Stm := .all [
  requireWritable 3, fixedKey (acctOwnerAddr 3) tokenId,
  check .eq (acctDataLen 3) (num SPL_TOKEN_DATA_LEN),
  equal (acctDataAddr 3 SPL_OFF_MINT) (acctKeyAddr 5),
  tokenState 3]

private def withdrawLeg (dst : Nat) (amount : Expr) : Stm :=
  let srcBal := get 4 SPL_OFF_AMOUNT
  let dstBal := get dst SPL_OFF_AMOUNT
  .all [
    save pre srcBal, save (pre+8) dstBal, check .ge srcBal amount ERR_RESERVE_UNDERFLOW,
    cAccount 0 4 true false, cAccount 1 5 false false, cAccount 2 dst true false,
    cAccount 3 6 false true,
    .storeHeap .b1 payload.toUInt16 12, save (payload+1) amount,
    .storeHeap .b1 (payload+9).toUInt16 (get 5 44 .b1),
    invoke 7 4 10 3,
    check .le srcBal (tmp pre) ERR_RESERVE_UNDERFLOW,
    check .eq (tmp pre - srcBal) amount ERR_RESERVE_UNDERFLOW,
    check .ge dstBal (tmp (pre+8)) ERR_RESERVE_UNDERFLOW,
    check .eq (dstBal - tmp (pre+8)) amount ERR_RESERVE_UNDERFLOW]

/-- Two-leg PDA `TransferChecked` split (`amountOut - relayerFee` to recipient
`acct 3` and `relayerFee` to relayer `acct 12`) with per-leg and aggregate
natural-number pre/post balance measurements across all three token accounts. -/
def paymasterTransfer (amountOut relayerFee : Expr) : Stm :=
  let net := amountOut - relayerFee
  let res := get 4 SPL_OFF_AMOUNT
  let recBal := get 3 SPL_OFF_AMOUNT
  let feeBal := get 12 SPL_OFF_AMOUNT
  .all [
    check .le relayerFee amountOut ERR_FEE_OVERFLOW,
    requireWritable 4, requireWritable 12, fixedKey (acctKeyAddr 7) tokenId,
    mint 5, recipientToken, token 12 5 0, reserve 4 5 6,
    authority 6, equal (acctKeyAddr 6) (acctDataAddr 1 V_OFF_AUTHORITY),
    check .ge res amountOut ERR_RESERVE_UNDERFLOW,
    save (pre+16) res, save (pre+24) recBal, save (pre+32) feeBal,
    .ite (test .gt net 0) (withdrawLeg 3 net) .nop,
    .ite (test .gt relayerFee 0) (withdrawLeg 12 relayerFee) .nop,
    check .le res (tmp (pre+16)) ERR_RESERVE_UNDERFLOW,
    check .eq (tmp (pre+16) - res) amountOut ERR_RESERVE_UNDERFLOW,
    check .ge recBal (tmp (pre+24)) ERR_RESERVE_UNDERFLOW,
    check .eq (recBal - tmp (pre+24)) net ERR_RESERVE_UNDERFLOW,
    check .ge feeBal (tmp (pre+32)) ERR_RESERVE_UNDERFLOW,
    check .eq (feeBal - tmp (pre+32)) relayerFee ERR_RESERVE_UNDERFLOW]

def fundedWithPaymaster : Stm :=
  let asset := rd (statement 2) S_ASSET .b1
  let amountOut := rd (statement 2) S_OUT
  let liabilityPtr := acctDataAddr 1 V_OFF_POOL_BAL + asset * 8
  .all [
    size 9, requireCountGe 13, ready ACT_SHIELD_WITHDRAW 0 2 8, optionalObservation 13,
    context 2 [(acctKeyAddr 3,32),(acctKeyAddr 12,32),(ixPtr 1,8)],
    check .le asset 1, check .gt amountOut 0,
    .ite (test .eq asset 0)
      (.all [equal (acctKeyAddr 4) (acctDataAddr 1 V_OFF_RESERVE_ATA),
             equal (acctKeyAddr 5) (acctDataAddr 1 V_MINT_A)])
      (.all [equal (acctKeyAddr 4) (acctDataAddr 1 V_RESERVE_B),
             equal (acctKeyAddr 5) (acctDataAddr 1 V_MINT_B)]),
    check .ge (rd liabilityPtr) amountOut ERR_RESERVE_UNDERFLOW,
    paymasterTransfer amountOut (ix 1),
    .store .b8 liabilityPtr 0 (rd liabilityPtr - amountOut),
    check .ge (get 4 SPL_OFF_AMOUNT) (rd liabilityPtr) ERR_RESERVE_UNDERFLOW,
    settle 0 2 8 9 11]

private def fundedLegacy (withdraw : Bool) : Stm :=
  let asset := rd (statement 2) S_ASSET .b1
  let q := rd (statement 2) (if withdraw then S_OUT else S_IN)
  let liability := acctDataAddr 1 V_OFF_POOL_BAL + asset * 8
  .all [
    requireCountGe 12, size 1, ready (if withdraw then 3 else 1) 0 2 8,
    if withdraw then optionalObservation 12 else countOrEpoch 12,
    context 2 [(acctKeyAddr 0,32)], check .le asset 1, check .gt q 0,
    .ite (test .eq asset 0)
      (.all [equal (acctKeyAddr 4) (acctDataAddr 1 V_OFF_RESERVE_ATA),
             equal (acctKeyAddr 5) (acctDataAddr 1 V_MINT_A)])
      (.all [equal (acctKeyAddr 4) (acctDataAddr 1 V_RESERVE_B),
             equal (acctKeyAddr 5) (acctDataAddr 1 V_MINT_B)]),
    transfer withdraw q,
    if withdraw then .all [check .ge (rd liability) q 118, .store .b8 liability 0 (rd liability - q)]
    else .all [check .ge (rd liability + q) (rd liability) 106, .store .b8 liability 0 (rd liability + q)],
    check .ge (get 4 SPL_OFF_AMOUNT) (rd liability) ERR_RESERVE_UNDERFLOW, settle 0 2 8 9 11]

def funded (withdraw : Bool) : Stm :=
  if withdraw then .ite (test .eq ixLen 1) (fundedLegacy true) fundedWithPaymaster
  else fundedLegacy false

def shieldTransfer : Stm := .all [
  requireCountGe 7, size 1, ready ACT_SHIELD_TRANSFER 0 2 3, optionalObservation 7, context 2 [], settle 0 2 3 4 6]

/-- Permissionless epoch-tree rollover (`IX_ROLLOVER_TREE = 26`).
Seals a full `4,294,967,296`-leaf active root into immutable PDA `["smash-ep", vaultKey, le8(epochIdx)]`
and resets the active Merkle frontier and ring to the canonical empty tree at `epochIdx + 1`. -/
def rolloverTree : Stm :=
  let word := get 1 V_OFF_LEAF_COUNT
  let ep := tmp 13224
  let off := tmp 13232
  .all [
    count 4, size 1, vault, requireWritable 1,
    requireSigner 0, requireWritable 0, requireWritable 2,
    check .eq (.bin .and word 0x3ffffffff) (num SPLIFF_TREE_CAPACITY) ERR_INVALID_IX_DATA,
    save 13224 (.bin .rsh word 34),
    check .lt ep 0x3fffffff ERR_FEE_OVERFLOW,
    save 13216 (.lit (strToU64LE "smash-ep")),
    seed 0 (ptr 13216) 8, seed 1 (acctKeyAddr 1) 32, seed 2 (ptr 13224) 8, derive 2 3,
    createPda 2 3 EPOCH_ROOT_LEN,
    put 2 0 (.lit MAGIC_EPOCH_ROOT),
    copy32 (acctDataAddr 2 E_VAULT) (acctKeyAddr 1),
    put 2 E_EPOCH (.bin .rsh word 34),
    copy32 (acctDataAddr 2 E_ROOT) (acctDataAddr 1 V_OFF_MERKLE_ROOT),
    put 1 V_OFF_LEAF_COUNT (.bin .lsh (.bin .rsh word 34 + 1) 34),
    save 13232 (num V_FRONTIER),
    .whileLoop (.all [
      .store .b8 (acctDataAddr 1 + off) 0 0,
      save 13232 (off + 8)]) (test .lt off (num VAULT_DATA_LEN)),
    copy32 (acctDataAddr 1 V_OFF_MERKLE_ROOT) (num (32 * SPLIFF_TREE_DEPTH)),
    copy32 (acctDataAddr 1 V_HISTORY) (num (32 * SPLIFF_TREE_DEPTH))]

end Smashies.Roots
