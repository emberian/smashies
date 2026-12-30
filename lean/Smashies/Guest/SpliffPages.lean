-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Guest.Custody
import Smashies.Spliff.SpliffOpening

namespace Smashies.SpliffPages
open Sbpf Layout Stm Custody AccountWalk SpliffAbi

def emptyRoots : ByteArray := Id.run do
  let mut node := ByteArray.mk (Array.replicate 32 0)
  let mut bs := ByteArray.emptyWithCapacity (32*(SPLIFF_TREE_DEPTH+1))
  for b in node do bs := bs.push b
  for _ in [:SPLIFF_TREE_DEPTH] do
    node := sha256 (Spliff.frame #[Spliff.tag TAG_MERKLE_NODE,node,node,node,node])
    for b in node do bs := bs.push b
  return bs

def vkOffset := (SPLIFF_TREE_DEPTH + 1) * 32
def coneOffset := vkOffset + 32
def coneBytes := Spliff.Cone.encode Spliff.Cone.dag
def rowTableOffset := coneOffset + 32
def rowTable : ByteArray := Id.run do
  let mut table := ByteArray.emptyWithCapacity (4*(SPLIFF_M+1))
  let mut off := 8
  for row in Spliff.Cone.dag do
    table := pushU32LE table off.toUInt32
    off := off+1+3*row.length
  return pushU32LE table off.toUInt32

def rodata := emptyRoots ++ Smashies.sha256 Spliff.vkBytes ++ Smashies.sha256 coneBytes ++ rowTable
def vkLen := SPLIFF_NSIS * (SPLIFF_BLK_RINGS + SPLIFF_LEAF_RINGS) * 4
def proofLen := Spliff.Wire.size
def proofOff := SCRATCH_HEADER_LEN
def workOff := (proofOff + proofLen + 7) / 8 * 8
def scratchLen := workOff + WORKSPACE_LEN
def proof (i := 1) := acctDataAddr i proofOff

theorem page_bounds : scratchLen = 1638680 ∧ vkLen = 1949696 ∧
    scratchLen ≤ SPLIFF_MAX_ACCT_DATA_LEN ∧
    SCRATCH_HEADER_LEN + vkLen ≤ SPLIFF_MAX_ACCT_DATA_LEN ∧ proofLen ≤ SPLIFF_MAX_PROOF_BYTES ∧
    workOff ≥ proofOff + proofLen ∧ WORKSPACE_LEN ≥ 65536 := by decide

def pagePda (i payer : Nat) (kind : Expr) : Stm := .all [
  save 13216 (.lit (strToU64LE "spl-page")), save 13224 kind,
  seed 0 (ptr 13216) 8, seed 1 (acctKeyAddr payer) 32, seed 2 (ptr 13224) 1, derive i 3]

def receiptPda (i payer scratch : Nat) : Stm := .all [
  save 13216 (.lit (strToU64LE "spl-rcpt")),
  seed 0 (ptr 13216) 8, seed 1 (acctKeyAddr payer) 32, seed 2 (acctKeyAddr scratch) 32, derive i 3]

def page (i : Nat) : Stm := .all [
  requireOwnedByProgram i, requireDataLenGe i SCRATCH_HEADER_LEN,
  check .eq (get i 0) (.lit MAGIC_SCRATCH_U64) ERR_UNINITIALIZED]

def filled (i : Nat) : Stm := .all [
  check .eq (get i 40 .b4) (get i 44 .b4) ERR_INCOMPLETE_SCRATCH,
  check .ge (acctDataLen i) (get i 40 .b4 + num SCRATCH_HEADER_LEN) ERR_INCOMPLETE_SCRATCH]

def sealedPage (i kind len : Nat) : Stm := .all [
  page i, filled i, check .eq (get i PAGE_SEALED) 1 ERR_INCOMPLETE_SCRATCH,
  check .eq (get i PAGE_KIND) (num kind), check .eq (get i 40 .b4) (num len),
  check .eq (acctDataLen i) (num (if kind == 3 then scratchLen else SCRATCH_HEADER_LEN+len))]

/-- VK and cone use prefunded PDAs. A scratch keypair signs the first
    write to a full-size program account created by the System Program. -/
def writePage : Stm :=
  let kind := byte 1
  let off := ix 2 .b4
  let total := ix 6 .b4
  let n := ixLen - 10
  let stop := off + n
  let len := tmp 13328
  let pos := tmp 13336
  .all [
    count 3, check .ge ixLen 10, check .le ixLen (num V1_PACKET_BYTES),
    requireSigner 0, requireWritable 1, check .ge kind 1, check .le kind 3,
    check .le stop total,
    check .gt n 0, save 13328 (total + num SCRATCH_HEADER_LEN),
    .ite (test .eq kind 1) (check .eq total (num vkLen))
      (.ite (test .eq kind 2) (check .eq total (num coneBytes.size))
        (.all [check .eq total (num proofLen), save 13328 (num scratchLen)])),
    check .le len (num SPLIFF_MAX_ACCT_DATA_LEN),
    .ite (test .eq off 0)
      (.all [.ite (test .eq kind 3) (fresh 1 scratchLen)
          (.all [pagePda 1 0 kind, createPda 1 2 10240]),
        put 1 0 (.lit MAGIC_SCRATCH_U64), copy32 (acctDataAddr 1 8) (acctKeyAddr 0),
        put 1 40 total, put 1 PAGE_KIND kind, put 1 PAGE_SEALED 0])
      (.all [page 1, equal (acctDataAddr 1 8) (acctKeyAddr 0),
        check .eq (get 1 PAGE_SEALED) 0 ERR_ALREADY_INITIALIZED,
        check .eq (get 1 PAGE_KIND) kind, check .eq (get 1 40 .b4) total,
        check .eq (get 1 44 .b4) off ERR_INCOMPLETE_SCRATCH,
        .ite (test .lt (acctDataLen 1) len)
          (.ite (test .gt len (acctDataLen 1 + 10240))
            (.store .b8 (acctPtr 1) 80 (acctDataLen 1 + 10240))
            (.store .b8 (acctPtr 1) 80 len)) .nop]),
    check .le (stop + num SCRATCH_HEADER_LEN) (acctDataLen 1),
    save 13336 0, save 13344 (proof 1 + off), save 13352 (ixPtr 10), save 13360 n,
    .ite (test .gt (tmp 13360) 0) (.whileLoop (.all [
      .store .b1 (tmp 13344 + pos) 0 (rd (tmp 13352 + pos) 0 .b1),
      save 13336 (pos + 1)]) (test .lt pos (tmp 13360))) .nop,
    .store .b4 (acctDataAddr 1) 44 stop]

def ownedPage : Stm := .all [
  requireSigner 0, requireWritable 1, page 1, equal (acctDataAddr 1 8) (acctKeyAddr 0)]

def sealPinned : Stm := .all [
  count 2, size 1, ownedPage, filled 1, check .eq (get 1 PAGE_SEALED) 0 ERR_ALREADY_INITIALIZED,
  sha256Single (proof 1) (get 1 40 .b4) (acctDataAddr 1 PAGE_HASH),
  .ite (test .eq (get 1 PAGE_KIND) 3)
    (check .eq (acctDataLen 1) (num scratchLen))
    (.ite (test .eq (get 1 PAGE_KIND) 1)
      (equal (acctDataAddr 1 PAGE_HASH) (num vkOffset) 203)
      (equal (acctDataAddr 1 PAGE_HASH) (num coneOffset) 203)),
  put 1 PAGE_SEALED 1]

/-- An untrusted matcher must fit every row in the immutable adjoint
offset table. Validate a bounded batch on each [IX_SEAL,1] call. A filled
page cannot accept more writes. The cursor occupies PAGE_HASH until the
last batch replaces it with the SHA-256 of the entire immutable payload. -/
def matcherBatch := 512
def sealMatcher : Stm :=
  let i := tmp 13328
  let stop := tmp 13336
  let term := tmp 13344
  let n := tmp 13352
  let norm := tmp 13360
  let k := rd term 0 .b2
  let a := rd term 2 .b1
  let table := num rowTableOffset + i*4
  let row := proof 1 + rd table 0 .b4
  let validate := Stm.all [
    .ite (test .ne k 65535) (check .lt k (num SPLIFF_M+i) 203) .nop,
    .ite (test .eq a 1) (save 13360 (norm+1))
      (.ite (test .eq a 255) (save 13360 (norm+1))
        (.ite (test .eq a 254) (save 13360 (norm+2))
          (.all [check .eq a 252 203,save 13360 (norm+4)]))),
    save 13344 (term+3),save 13352 (n-1)]
  .all [
    count 2, size 2, check .eq (byte 1) 1, ownedPage, filled 1,
    check .eq (get 1 PAGE_SEALED) 0 ERR_ALREADY_INITIALIZED,
    check .eq (get 1 PAGE_KIND) 2, check .eq (get 1 40 .b4) (num coneBytes.size),
    check .eq (acctDataLen 1) (num (SCRATCH_HEADER_LEN+coneBytes.size)),
    check .eq (rd (proof 1)) (num (Spliff.getLE coneBytes 0 8)) 203,
    save 13328 (get 1 PAGE_HASH), check .le i (num (SPLIFF_M-matcherBatch)) 203,
    save 13336 (i+num matcherBatch),
    .whileLoop (.all [
      save 13352 (rd row 0 .b1),
      check .eq (rd table 0 .b4 + 1 + n*3) (rd table 4 .b4) 203,
      save 13344 (row+1),save 13360 0,
      .ite (test .gt n 0) (.whileLoop validate (test .gt n 0)) .nop,
      check .le norm (num SPLIFF_MAX_CONE_L1) 203,save 13328 (i+1)]) (test .lt i stop),
    .ite (test .eq i (num SPLIFF_M))
      (.all [sha256Single (proof 1) (num coneBytes.size) (acctDataAddr 1 PAGE_HASH),
        put 1 PAGE_SEALED 1])
      (put 1 PAGE_HASH i)]

def sealPage : Stm := .ite (test .eq ixLen 1) sealPinned sealMatcher

def abort : Stm := .all [
  size 1, requireCountGe 2, ownedPage, requireWritable 0,
  .ite (test .eq (get 1 PAGE_SEALED) 2)
    (.all [count 3, requireWritable 2, typed 2 RECEIPT_LEN MAGIC_RECEIPT,
      equal (acctDataAddr 2 RC_SCRATCH) (acctKeyAddr 1), closeAccountAndRefund 0 2])
    (count 2), closeAccountAndRefund 0 1]

end Smashies.SpliffPages
