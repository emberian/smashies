-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Lang.GuestDsl
import Smashies.Spliff.SpliffOpening

-- Shared by the scratch budget proof and client generators.
def Smashies.CompactScratch.solanaRentExemptLamports (bytes : Nat) := (bytes + 128) * (2 * 3480)

namespace Smashies.SpliffPages
open GuestDsl Sbpf Layout Stm Custody AccountWalk SpliffAbi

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
def smshData := Spliff.Cone.tableEnd SPLIFF_M
def smshMin := smshData + SPLIFF_M
def smshMax := smshData + SPLIFF_M*(1+3*SPLIFF_MAX_CONE_L1)

def smshLength (total : Expr) : Stm := .all [
  check .ge total (num smshMin) 203, check .le total (num smshMax) 203]

def rodata := emptyRoots ++ Smashies.sha256 Spliff.vkBytes ++ Smashies.sha256 coneBytes
def vkLen := SPLIFF_NSIS * (SPLIFF_BLK_RINGS + SPLIFF_LEAF_RINGS) * 4
def proofLen := Spliff.Wire.size
def proofOff := SCRATCH_HEADER_LEN
def workOff := proofOff + proofLen
def scratchLen := workOff + WORKSPACE_LEN
def proof (i := 1) := acctDataAddr i proofOff

theorem page_bounds : scratchLen = 42664 ∧ vkLen = 1949696 ∧
    scratchLen ≤ SPLIFF_MAX_ACCT_DATA_LEN ∧
    SCRATCH_HEADER_LEN + vkLen ≤ SPLIFF_MAX_ACCT_DATA_LEN ∧ proofLen ≤ SPLIFF_MAX_PROOF_BYTES ∧
    workOff % 8 = 0 ∧ workOff = 40616 ∧ WORKSPACE_LEN = 2048 := by decide

def pagePda (i payer sys : Nat) (kind : Expr) : FrameM Stm :=
  withWord fun kindSeed => .all [kindSeed.set kind,
    derivePda i (strToU64LE "spl-page") 8 (acctKeyAddr payer) (kindSeed.addr,1) (createPda i sys 10240)]

def receiptPda (i payer scratch sys : Nat) : FrameM Stm :=
  derivePda i (strToU64LE "spl-rcpt") 8 (acctKeyAddr payer) (acctKeyAddr scratch,32)
    (createPda i sys RECEIPT_LEN)

def pageRw := writable "proof page" 1

def page (i : Nat) : Stm := .all [
  requireOwnedByProgram i, requireDataLenGe i SCRATCH_HEADER_LEN,
  check .eq (get i 0) (.lit MAGIC_SCRATCH_U64) ERR_UNINITIALIZED]

def filled (i : Nat) : Stm := .all [
  check .eq (get i PAGE_TOTAL .b4) (get i PAGE_WRITTEN .b4) ERR_INCOMPLETE_SCRATCH,
  check .ge (acctDataLen i) (get i PAGE_TOTAL .b4 + num SCRATCH_HEADER_LEN) ERR_INCOMPLETE_SCRATCH]

def sealedPage (i kind len : Nat) : Stm := .all [
  page i, filled i, check .eq (get i PAGE_SEALED) 1 ERR_INCOMPLETE_SCRATCH,
  check .eq (get i PAGE_KIND) (num kind), check .eq (get i PAGE_TOTAL .b4) (num len),
  check .eq (acctDataLen i) (num (if kind == 3 then scratchLen else SCRATCH_HEADER_LEN+len))]

def sealedSmsh (i : Nat) : Stm :=
  let total := get i PAGE_TOTAL .b4
  .all [page i, filled i, check .eq (get i PAGE_SEALED) 1 ERR_INCOMPLETE_SCRATCH,
    check .eq (get i PAGE_KIND) 2, smshLength total,
    check .eq (acctDataLen i) (total + num SCRATCH_HEADER_LEN)]

/-- VK and program use prefunded PDAs. A scratch keypair signs the first
    write to a full-size program account created by the System Program. -/
def writePageFrame : FrameM Stm :=
  withWord fun lengthSlot => withWord fun index => withWord fun dst =>
  withWord fun src => withWord fun bytesLeft =>
  let kind := byte 1
  let off := ix 2 .b4
  let total := ix 6 .b4
  let n := ixLen - 10
  let stop := off + n
  let len := lengthSlot.get
  let pos := index.get
  .all [
    count 3, check .ge ixLen 10, check .le ixLen (num V1_PACKET_BYTES),
    requireSigner 0, pageRw.guard, check .ge kind 1, check .le kind 3,
    check .le stop total,
    check .gt n 0, lengthSlot.set (total + num SCRATCH_HEADER_LEN),
    .ite (test .eq kind 1) (check .eq total (num vkLen))
      (.ite (test .eq kind 2) (smshLength total)
        (.all [check .eq total (num proofLen), lengthSlot.set (num scratchLen)])),
    check .le len (num SPLIFF_MAX_ACCT_DATA_LEN),
    .ite (test .eq off 0)
      (.all [.ite (test .eq kind 3) (fresh 1 scratchLen)
          (pagePda 1 0 2 kind),
        pageRw.put 0 (.lit MAGIC_SCRATCH_U64), pageRw.copy PAGE_OWNER (acctKeyAddr 0),
        pageRw.put PAGE_TOTAL total, pageRw.put PAGE_KIND kind, pageRw.put PAGE_SEALED 0,
        pageRw.put PAGE_HASH 0])
      (.all [page 1, equal (pageRw.data PAGE_OWNER) (acctKeyAddr 0),
        check .eq (pageRw.get PAGE_SEALED) 0 ERR_ALREADY_INITIALIZED,
        check .eq (pageRw.get PAGE_KIND) kind, check .eq (pageRw.get PAGE_TOTAL .b4) total,
        check .eq (pageRw.get PAGE_WRITTEN .b4) off ERR_INCOMPLETE_SCRATCH,
        .ite (test .lt pageRw.len len)
          (.ite (test .gt len (acctDataLen 1 + 10240))
            (Stm.store .b8 (acctPtr 1) 80 (acctDataLen 1 + 10240))
            (Stm.store .b8 (acctPtr 1) 80 len)) Stm.nop]),
    check .le (stop + num SCRATCH_HEADER_LEN) pageRw.len,
    index.set 0, dst.set (proof 1 + off), src.set (ixPtr 10), bytesLeft.set n,
    .ite (test .gt bytesLeft.get 0) (.whileLoop (.all [
      Stm.store .b1 (dst.get + pos) 0 (rd (src.get + pos) 0 .b1),
      index.set (pos + 1)]) (test .lt pos bytesLeft.get)) Stm.nop,
    pageRw.put PAGE_WRITTEN stop .b4]

def writePage := runFrame writePageFrame

-- The guard recognizer tracks the third word of the write frame.
def pageDestination := (place (place H_SCRATCH_BASE 8).2 8).2.toUInt16

def ownedPage : Stm := .all [
  requireSigner 0, pageRw.guard, page 1, equal (pageRw.data PAGE_OWNER) (acctKeyAddr 0)]

def sealPinned : Stm := .all [
  count 2, size 1, ownedPage, filled 1, check .eq (pageRw.get PAGE_SEALED) 0 ERR_ALREADY_INITIALIZED,
  sha256Single (proof 1) (pageRw.get PAGE_TOTAL .b4) (pageRw.data PAGE_HASH),
  .ite (test .eq (pageRw.get PAGE_KIND) 3)
    (check .eq pageRw.len (num scratchLen))
    (.ite (test .eq (pageRw.get PAGE_KIND) 1)
      (equal (pageRw.data PAGE_HASH) (num vkOffset) 203)
      (equal (pageRw.data PAGE_HASH) (num coneOffset) 203)),
  pageRw.put PAGE_SEALED 1]

/-- Validate the program's own absolute offsets in batches of 512. A filled
page cannot accept more writes. The cursor occupies PAGE_HASH until the
last batch replaces it with the SHA-256 of the entire immutable payload. -/
def matcherBatch := 512
def sealSmshFrame : FrameM Stm :=
  withWord fun rowIndex => withWord fun limit => withWord fun termPtr =>
  withWord fun countSlot => withWord fun sumSlot =>
  let i := rowIndex.get
  let stop := limit.get
  let term := termPtr.get
  let n := countSlot.get
  let norm := sumSlot.get
  let k := rd term 0 .b2
  let a := rd term 2 .b1
  let total := pageRw.get PAGE_TOTAL .b4
  let table := proof 1 + 8 + i*4
  let row := proof 1 + rd table 0 .b4
  let validate := Stm.all [
    .ite (test .ne k 65535) (check .lt k (num SPLIFF_M+i) 203) .nop,
    .ite (test .eq a 1) (sumSlot.set (norm+1))
      (.ite (test .eq a 255) (sumSlot.set (norm+1))
        (.ite (test .eq a 254) (sumSlot.set (norm+2))
          (.all [check .eq a 252 203,sumSlot.set (norm+4)]))),
    termPtr.set (term+3),countSlot.set (n-1)]
  pure <| .all [
    count 2, size 2, check .eq (byte 1) 1, ownedPage, filled 1,
    check .eq (pageRw.get PAGE_SEALED) 0 ERR_ALREADY_INITIALIZED,
    check .eq (pageRw.get PAGE_KIND) 2, smshLength total,
    check .eq pageRw.len (total + num SCRATCH_HEADER_LEN),
    check .eq (rd (proof 1)) (num (Spliff.getLE (Spliff.Cone.header SPLIFF_M) 0 8)) 203,
    check .eq (rd (proof 1) 8 .b4) (num smshData) 203,
    check .eq (rd (proof 1 + num (smshData-4)) 0 .b4) total 203,
    rowIndex.set (pageRw.get PAGE_HASH), check .le i (num (SPLIFF_M-matcherBatch)) 203,
    limit.set (i+num matcherBatch),
    .whileLoop (.all [
      check .lt (rd table 0 .b4) total 203,
      check .le (rd table 4 .b4) total 203,
      countSlot.set (rd row 0 .b1), check .le n (num SPLIFF_MAX_CONE_L1) 203,
      check .eq (rd table 0 .b4 + 1 + n*3) (rd table 4 .b4) 203,
      termPtr.set (row+1),sumSlot.set 0,
      .ite (test .gt n 0) (.whileLoop validate (test .gt n 0)) .nop,
      check .le norm (num SPLIFF_MAX_CONE_L1) 203,rowIndex.set (i+1)]) (test .lt i stop),
    .ite (test .eq i (num SPLIFF_M))
      (.all [sha256Single (proof 1) total (pageRw.data PAGE_HASH),
        pageRw.put PAGE_SEALED 1])
      (pageRw.put PAGE_HASH i)]

def sealPageFrame : FrameM Stm := .ite (test .eq ixLen 1) sealPinned sealSmshFrame
def sealPage := runFrame sealPageFrame

def abort : Stm :=
  let owner := writable "payer" 0
  let rc := typedAcctRw "receipt" 2 RECEIPT_LEN MAGIC_RECEIPT
  .all [
    size 1, requireCountGe 2, ownedPage, owner.guard,
    .ite (test .eq (get 1 PAGE_SEALED) 2)
      (.all [count 3, rc.guard,
        equal (acctDataAddr 2 RC_SCRATCH) (acctKeyAddr 1), rc.closeTo owner])
      (count 2), pageRw.closeTo owner]

end Smashies.SpliffPages
