-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Guest.Roots
import Smashies.Protocol.TachyonNullifiers

namespace Smashies.TachyonGuest
open GuestDsl Sbpf Stm Layout AccountWalk Custody Roots SpliffAbi SpliffVerifierAsm

/-- Caller and subroutine share only this layout. Both start at the arena
base. Hash descriptors and the PDA seed are nested above the path. -/
private structure Path where
  cursor : HeapWord
  depth : HeapWord
  nf : HeapWord
  index : HeapWord
  carry : HeapWord
  cut : HeapBytes 33
  old : HeapBytes 32
  next : HeapBytes 32
  left : HeapBytes 32
  right : HeapBytes 32
  blank : HeapBytes 32
  lo : HeapBytes 40
  hi : HeapBytes 40
  domain : HeapWord

private def withPath (body : Path → FrameM Stm) : FrameM Stm :=
  withWord fun cursor => withWord fun depth => withWord fun nf =>
  withWord fun index => withWord fun carry => withBytes 33 fun cut =>
  withBytes 32 fun old => withBytes 32 fun next => withBytes 32 fun left =>
  withBytes 32 fun right => withBytes 32 fun blank =>
  withBytes 40 fun lo => withBytes 40 fun hi => withWord fun domain =>
    body ⟨cursor,depth,nf,index,carry,cut,old,next,left,right,blank,lo,hi,domain⟩

private def gap (a b dst : Expr) := taggedHash TAG_TACHYON [(a,33),(b,33)] dst

private def parent (p : Path) (a b dst : Expr) : FrameM Stm := .all [
  p.domain.set 1, taggedHash TAG_TACHYON [(p.domain.addr,1),(a,32),(b,32)] dst]

private def pad (p : Path) (both : Bool) : FrameM Stm :=
  let blank := p.blank.addr
  .all [
    taggedHash TAG_TACHYON [] blank, p.index.set p.depth.get,
    .whileLoop (.all [parent p p.old.addr blank p.old.addr,
      if both then parent p p.next.addr blank p.next.addr else Stm.nop,
      parent p blank blank blank, p.index.set (p.index.get-1)]) (test .gt p.index.get 0)]

private def sentinel (p : Path) (d : Expr) : FrameM Stm := .all [
  p.depth.set d, p.lo.clear, p.hi.clear, (p.hi.word 0).set 1, (p.hi.word 4).set 1,
  gap p.lo.addr p.hi.addr p.old.addr, pad p false]

private def deriveShard (idx : Nat) (shard : Expr) (after : Stm := .nop) :=
  derivePda idx (strToU64LE "smash-tc") 8 vaultRo.key (shard,1) after

private def validDepth (d : Expr) : Stm := .all [check .ge d 1, check .le d 24]

def initShardFrame := withPath fun p =>
  let shard := createdPda "shard" 2 3 TACHYON_LEN
  .all [
    size 3, count 4, vaultRo.guard, check .eq (vaultRo.get V_TACHYON .b1) 1,
    validDepth (byte 2), deriveShard 2 (ixPtr 1) shard.guard,
    shard.put 0 (.lit MAGIC_TACHYON), shard.copy 8 vaultRo.key,
    shard.put T_SHARD (ix 1 .b2), shard.put T_WINDOW 0,
    sentinel p (byte 2), shard.copy T_ACTIVE p.old.addr, shard.copy T_UNION p.old.addr]

def initShard := runFrame initShardFrame

private def shardRw (idx : Nat) := typedAcctRw "shard" idx TACHYON_LEN MAGIC_TACHYON

private def shardHeader (s : Acct "shard" .rw) : FrameM Stm := .all [
  s.guard, bindVault s.idx, check .lt (s.get T_SHARD) 65536, validDepth (s.get T_DEPTH .b1),
  deriveShard s.idx (s.data T_SHARD)]

/-- The second authenticated split on each insertion eagerly merges that
cut into the union. No root is supplied by the caller at rollover. -/
def rolloverFrame := withPath fun p =>
  let shard := shardRw 2
  .all [
    size 1, count 3, requireSigner 0, vaultRo.guard, check .eq (vaultRo.get V_TACHYON .b1) 1, shardHeader shard,
    check .lt (shard.get T_WINDOW) 0xffffffffffffffff ERR_FEE_OVERFLOW,
    sentinel p (shard.get T_DEPTH .b1), shard.copy T_ACTIVE p.old.addr,
    shard.put T_WINDOW (shard.get T_WINDOW + 1)]

def rollover := runFrame rolloverFrame

-- Subtract in radix 256. The final borrow is one exactly for strict <.
private def strict (p : Path) (a b : Expr) : Stm :=
  let i := p.index.get
  let borrow := p.carry.get
  .all [p.index.set 0, p.carry.set 0,
    .whileLoop (.all [
      .ite (test .lt (rd (a+i) 0 .b1) (rd (b+i) 0 .b1 + borrow))
        (p.carry.set 1) (p.carry.set 0),
      p.index.set (i+1)]) (test .lt i 33),
    check .eq borrow 1 ERR_NULLIFIER_SMASHED]

private def successor (p : Path) : Stm :=
  let i := p.index.get
  let cut := p.cut.addr
  let nf := p.nf.get
  let carry := p.carry.get
  .all [p.index.set 0, p.carry.set 1,
    .whileLoop (.all [p.carry.set (rd (nf+i) 0 .b1 + carry),
      .store .b1 (cut+i) 0 carry, p.carry.set (.bin .rsh carry 8), p.index.set (i+1)])
      (test .lt i 32),
    .store .b1 cut 32 carry]

private def ascend (p : Path) (node : Expr) : FrameM Stm :=
  let cursor := p.cursor.get
  .ite (test .eq (rd cursor 0 .b1) 0)
    (parent p node (cursor+1) node) (parent p (cursor+1) node node)

/-- One canonical opening. The strict cut is checked against both bounds
before hashing. Both walks use exactly the same frames and depth. -/
def splitPathFrame := withPath fun p =>
  let cursor := p.cursor.get
  let cut := p.cut.addr
  let i := p.index.get
  .all [
    check .le (cursor+67) progIdPtr, successor p, strict p cursor cut, strict p cut (cursor+33),
    -- Reject an upper endpoint above the largest sentinel.
    (p.hi.word 0).set 2, (p.hi.word 1).set 0, (p.hi.word 2).set 0, (p.hi.word 3).set 0, (p.hi.word 4).set 1,
    strict p (cursor+33) p.hi.addr,
    gap cursor (cursor+33) p.old.addr, gap cursor cut p.left.addr,
    gap cut (cursor+33) p.right.addr, parent p p.left.addr p.right.addr p.next.addr,
    p.index.set (rd cursor 66 .b1), p.cursor.set (cursor+67),
    check .le (cursor + i*33) progIdPtr,
    .ite (test .gt i 0) (.whileLoop (.all [
      check .le (rd cursor 0 .b1) 1, ascend p p.old.addr, ascend p p.next.addr,
      p.cursor.set (cursor+33), p.index.set (i-1)]) (test .gt i 0)) Stm.nop,
    pad p true]

def splitPath := runFrame splitPathFrame

def splitIndex := expandIndex + 1

private def updateRoot (p : Path) (shard : Acct "shard" .rw) (off : Nat) : Stm := .all [
  .callFn splitIndex 0 0 0 0,
  equal p.old.addr (shard.data off) ERR_NULLIFIER_SMASHED,
  shard.copy off p.next.addr]

private def insertAt (p : Path) (idx : Nat) : FrameM Stm :=
  let shard := shardRw idx
  .all [shardHeader shard, check .eq (shard.get T_SHARD .b1) (rd p.nf.get 0 .b1) ERR_INVALID_PDA_SEEDS,
    p.depth.set (shard.get T_DEPTH .b1),
    updateRoot p shard T_ACTIVE, updateRoot p shard T_UNION]

private def burn (p : Path) (idx : Nat) (key : Expr) (prior : List (Nat × Expr)) : FrameM Stm := .all [
  p.nf.set key, check .ne (orWords p.nf.get) 0 ERR_NULLIFIER_SMASHED,
  prior.foldr (fun (j,k) rest =>
    .ite (test .eq (rd k 0 .b1) (rd p.nf.get 0 .b1)) (insertAt p j) rest) (insertAt p idx)]

private def pair (p : Path) (idx : Nat) : FrameM Stm :=
  let a := statement 2 + num S_NF0
  let b := statement 2 + num S_NF1
  .all [requireCountGe (idx+2), burn p idx a [], burn p (idx+1) b [(idx,a)]]

private def secondPair (p : Path) : FrameM Stm :=
  let a := statement 10 + num S_NF0
  let b := statement 10 + num S_NF1
  let prior := [(4,statement 2 + num S_NF0),(5,statement 2 + num S_NF1)]
  .all [requireCountGe 15, (typedAcctRo "receipt" 10 RECEIPT_LEN MAGIC_RECEIPT).guard,
    burn p 12 a prior,
    burn p 13 b [(4,statement 2 + num S_NF0),(5,statement 2 + num S_NF1),(12,a)]]

/-- Dispatch runs the inner settlement immediately after this handler.
Failure of any subsequent receipt, oracle or CPI guard rolls back all
splits. The original program pointer remains the witness limit. -/
def burnAndSettleFrame := withPath fun p => .all [
  requireCountGe 3, vaultRo.guard, check .eq (vaultRo.get V_TACHYON .b1) 1,
  (typedAcctRo "receipt" 2 RECEIPT_LEN MAGIC_RECEIPT).guard, check .ge ixLen 4, check .le ixLen (num V1_PACKET_BYTES),
  check .gt (ix 1 .b2) 0, check .lt (ix 1 .b2 + 3) ixLen,
  save H_IX_LEN.toNat (ix 1 .b2), save H_IX_PTR.toNat (ixPtr 3), p.cursor.set (ixPtr 0 + ixLen),
  check .ge (byte 0) 7,
  .ite (test .gt (byte 0) 21)
    (.ite (test .ne (byte 0) (num IX_CROSS_MINI_PROP))
      (.ite (test .ne (byte 0) (num IX_FORCE_EXIT))
        (.all [check .ge (byte 0) (num IX_FILL_EXTERNAL_DEX),
          check .le (byte 0) (num IX_DELEGATED_CANCEL)]) Stm.nop) Stm.nop) Stm.nop,
  .ite (test .eq (byte 0) 7) (pair p 9)
    (.ite (test .eq (byte 0) 9) (pair p 9) (pair p 4)),
  .ite (test .eq (byte 0) 13) (secondPair p) Stm.nop,
  check .eq p.cursor.get progIdPtr]

def burnAndSettle := runFrame burnAndSettleFrame

theorem tachyon_split_subroutine_slot :
    splitIndex = 45 ∧ splitIndex = IX_TACHYON_BURN_AND_SETTLE + 10 ∧
    TACHYON_LEN = 120 ∧ T_SHARD = 40 ∧ T_DEPTH = 41 ∧ T_WINDOW = 48 ∧
    T_ACTIVE = 56 ∧ T_UNION = 88 ∧ V_TACHYON = 386 := by
  decide

/-- Exact 33-byte radix-256 LSB-to-MSB borrow recurrence executed by `strict`. -/
noncomputable def radixBorrow (a b : ByteArray) : Nat → Nat → Nat → Nat
  | 0, _, borrow => borrow
  | rem + 1, k, borrow =>
    let next := if (a.get! k).toNat < (b.get! k).toNat + borrow then 1 else 0
    radixBorrow a b rem (k + 1) next

private noncomputable def radixBorrowVal : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, borrow => borrow
  | w + 1, x, y, borrow =>
    radixBorrowVal w (x / 256) (y / 256) (if x % 256 < y % 256 + borrow then 1 else 0)

private theorem word_data_size (x : Nat) : (Tachyon.word x).data.size = 33 := by
  unfold Tachyon.word; exact Array.size_ofFn

private theorem word_data_get? (x k : Nat) (hk : k < 33) :
    (Tachyon.word x).data[k]? = some (UInt8.ofNat (x / 256 ^ k)) := by
  simp [Tachyon.word, hk]

private theorem byteArray_get!_of_get? {b : ByteArray} {k : Nat} {v : UInt8}
    (hq : b.data[k]? = some v) : b.get! k = v := by
  cases b with
  | mk arr =>
    obtain ⟨hk, hv⟩ := Array.getElem?_eq_some_iff.mp hq
    change arr[k]! = v
    rw [getElem!_pos arr k hk, hv]

private theorem word_byte_at (x k : Nat) (hk : k < 33) :
    ((Tachyon.word x).get! k).toNat = (x / 256 ^ k) % 256 := by
  rw [byteArray_get!_of_get? (word_data_get? x k hk)]
  simp [UInt8.toNat_ofNat']

private theorem radixBorrow_eq_val (x y : Nat) :
    ∀ (rem k borrow : Nat), k + rem = 33 →
      radixBorrow (Tachyon.word x) (Tachyon.word y) rem k borrow =
        radixBorrowVal rem (x / 256 ^ k) (y / 256 ^ k) borrow
  | 0, _, _, _ => rfl
  | rem + 1, k, borrow, hk => by
    have hkLt : k < 33 := by omega
    unfold radixBorrow radixBorrowVal
    rw [word_byte_at x k hkLt, word_byte_at y k hkLt,
        radixBorrow_eq_val x y rem (k + 1) _ (by omega),
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ]

private theorem radixBorrowVal_eq :
    ∀ (w x y borrow : Nat), borrow ≤ 1 → x < 256 ^ w → y < 256 ^ w →
      radixBorrowVal w x y borrow = (if x < y + borrow then 1 else 0)
  | 0, x, y, borrow, hb, hx, hy => by
    simp at hx hy; unfold radixBorrowVal; split <;> omega
  | w + 1, x, y, borrow, hb, hx, hy => by
    rw [Nat.pow_succ] at hx hy
    unfold radixBorrowVal
    by_cases hlow : x % 256 < y % 256 + borrow
    · rw [ite_eq_left hlow, radixBorrowVal_eq w (x / 256) (y / 256) 1 (by omega) (by omega) (by omega)]
      by_cases h1 : x / 256 < y / 256 + 1 <;> by_cases h2 : x < y + borrow <;>
        simp [h1, h2] <;> omega
    · rw [ite_eq_right hlow, radixBorrowVal_eq w (x / 256) (y / 256) 0 (by omega) (by omega) (by omega),
          Nat.add_zero]
      by_cases h1 : x / 256 < y / 256 <;> by_cases h2 : x < y + borrow <;>
        simp [h1, h2] <;> omega

private theorem pow2_256_eq : (2 : Nat) ^ 256 = 256 ^ 32 := by
  rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]

private theorem top_lt_pow33 : Tachyon.top < 256 ^ 33 := by
  unfold Tachyon.top
  have hp : 1 ≤ 256 ^ 32 := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  rw [pow2_256_eq, Nat.pow_succ]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hp (256 ^ 32))
    (by rw [← Nat.mul_two]; exact Nat.mul_lt_mul_of_pos_left (by decide : 2 < 256) (Nat.pow_pos (by decide)))

theorem tachyon_radix256_borrow_iff_lt {x y : Nat}
    (hx : x ≤ Tachyon.top) (hy : y ≤ Tachyon.top) :
    (radixBorrow (Tachyon.word x) (Tachyon.word y) 33 0 0 = 1 ↔ x < y) ∧
    (radixBorrow (Tachyon.word x) (Tachyon.word y) 33 0 0 = 0 ↔ y ≤ x) := by
  have heq : radixBorrow (Tachyon.word x) (Tachyon.word y) 33 0 0 =
      (if x < y then 1 else 0) := by
    rw [radixBorrow_eq_val x y 33 0 0 rfl]
    simp only [Nat.pow_zero, Nat.div_one]
    rw [radixBorrowVal_eq 33 x y 0 (Nat.zero_le 1)
      (Nat.lt_of_le_of_lt hx top_lt_pow33) (Nat.lt_of_le_of_lt hy top_lt_pow33), Nat.add_zero]
  clear hx hy
  rw [heq]
  by_cases hlt : x < y <;> simp [hlt] <;> omega

/-- Exact 32-byte radix-256 LSB-to-MSB `+ 1` carry recurrence executed by `successor`. -/
noncomputable def radixCarryLoop (nf : ByteArray) : Nat → Nat → Nat → List UInt8
  | 0, _, carry => [UInt8.ofNat carry]
  | rem + 1, k, carry =>
    UInt8.ofNat (((nf.get! k).toNat + carry) % 256) ::
      radixCarryLoop nf rem (k + 1) (((nf.get! k).toNat + carry) / 256)

private noncomputable def radixCarryVal : Nat → Nat → Nat → List UInt8
  | 0, _, carry => [UInt8.ofNat carry]
  | w + 1, x, carry =>
    UInt8.ofNat ((x % 256 + carry) % 256) ::
      radixCarryVal w (x / 256) ((x % 256 + carry) / 256)

private theorem uint8_ofNat_mod256 (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [UInt8.toNat_ofNat']

private theorem extract32_data_get {b : ByteArray} (hb : 32 ≤ b.data.size) (k : Nat) (hk : k < 32) :
    (b.extract 0 32).get! k = b.get! k := by
  cases b with
  | mk arr =>
    change ((ByteArray.mk arr).extract 0 32).data[k]! = arr[k]!
    have hbsz : 32 ≤ (ByteArray.mk arr).size := hb
    have hsz : k < ((ByteArray.mk arr).extract 0 32).data.size := by
      have : ((ByteArray.mk arr).extract 0 32).size = 32 := by
        rw [ByteArray.size_extract]; omega
      change k < ((ByteArray.mk arr).extract 0 32).size; omega
    rw [getElem!_pos _ k hsz, getElem!_pos arr k (Nat.lt_of_lt_of_le hk hb)]
    simp

private theorem extract32_word_byte (x k : Nat) (hk : k < 32) :
    (((Tachyon.word x).extract 0 32).get! k).toNat = (x / 256 ^ k) % 256 := by
  have hb : 32 ≤ (Tachyon.word x).data.size := by rw [word_data_size]; decide
  rw [extract32_data_get hb k hk]
  exact word_byte_at x k (by omega)

private theorem radixCarryLoop_eq_val (x : Nat) :
    ∀ (rem k carry : Nat), k + rem = 32 →
      radixCarryLoop ((Tachyon.word x).extract 0 32) rem k carry =
        radixCarryVal rem (x / 256 ^ k) carry
  | 0, _, _, _ => rfl
  | rem + 1, k, carry, hk => by
    have hkLt : k < 32 := by omega
    unfold radixCarryLoop radixCarryVal
    rw [extract32_word_byte x k hkLt,
        radixCarryLoop_eq_val x rem (k + 1) _ (by omega),
        Nat.div_div_eq_div_mul, ← Nat.pow_succ]

private theorem radixCarryVal_get :
    ∀ (w x carry : Nat), carry ≤ 1 → x < 256 ^ w →
      (radixCarryVal w x carry).length = w + 1 ∧
      ∀ j < w + 1, (radixCarryVal w x carry)[j]? = some (UInt8.ofNat ((x + carry) / 256 ^ j))
  | 0, x, carry, _, hx => by
    simp at hx; subst hx
    refine ⟨rfl, ?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [radixCarryVal]
  | w + 1, x, carry, hc, hx => by
    rw [Nat.pow_succ] at hx
    obtain ⟨hlen, hget⟩ := radixCarryVal_get w (x / 256) ((x % 256 + carry) / 256)
      (by omega) (by omega)
    refine ⟨by simp [radixCarryVal, hlen], ?_⟩
    intro j hj
    cases j with
    | zero =>
      simp only [radixCarryVal, List.getElem?_cons_zero, Nat.pow_zero, Nat.div_one, Option.some.injEq]
      rw [show (x % 256 + carry) % 256 = (x + carry) % 256 by omega]
      exact uint8_ofNat_mod256 (x + carry)
    | succ j' =>
      simp only [radixCarryVal, List.getElem?_cons_succ]
      rw [hget j' (by omega)]
      congr 1
      have hdiv : x / 256 + (x % 256 + carry) / 256 = (x + carry) / 256 := by omega
      rw [hdiv, Nat.div_div_eq_div_mul, Nat.mul_comm 256, ← Nat.pow_succ]

private theorem byteArray_eq_of_get? {a b : ByteArray}
    (hsz : a.data.size = b.data.size)
    (hget : ∀ j < b.data.size, a.data[j]? = b.data[j]?) :
    a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      congr 1
      apply Array.ext hsz
      intro j hja hjb
      have hq := hget j hjb
      rw [Array.getElem?_eq_getElem hja, Array.getElem?_eq_getElem hjb] at hq
      exact Option.some.inj hq

theorem tachyon_radix256_successor_eq_word_succ {x : Nat} (hx : x < 2 ^ 256) :
    ByteArray.mk (radixCarryLoop ((Tachyon.word x).extract 0 32) 32 0 1).toArray =
      Tachyon.word (x + 1) ∧
    0 < x + 1 ∧ x + 1 < Tachyon.top := by
  obtain ⟨hlen, hget⟩ := radixCarryVal_get 32 x 1 (Nat.le_refl 1) (pow2_256_eq ▸ hx)
  have heqLoop := radixCarryLoop_eq_val x 32 0 1 rfl
  simp only [Nat.pow_zero, Nat.div_one] at heqLoop
  refine ⟨?_, Nat.succ_pos x, Nat.succ_lt_succ hx⟩
  clear hx
  rw [heqLoop]
  apply byteArray_eq_of_get?
  · rw [List.size_toArray, hlen, word_data_size]
  · intro j hjb
    have hjLt : j < 33 := by rwa [word_data_size] at hjb
    rw [List.getElem?_toArray, hget j hjLt, word_data_get? (x + 1) j hjLt]

theorem tachyon_init_and_rollover_stm_exact :
    let expected := fun (p : Path) =>
    let padSingle := FrameM.all [
      taggedHash TAG_TACHYON [] p.blank.addr, p.index.set (p.depth.get),
      .whileLoop (.all [
        .all [p.domain.set 1, taggedHash TAG_TACHYON [(p.domain.addr, 1), (p.old.addr, 32), (p.blank.addr, 32)] p.old.addr],
        Stm.nop,
        .all [p.domain.set 1, taggedHash TAG_TACHYON [(p.domain.addr, 1), (p.blank.addr, 32), (p.blank.addr, 32)] p.blank.addr],
        p.index.set (p.index.get - 1)]) (test .gt (p.index.get) 0)]
    let mkSentinel (d : Expr) := FrameM.all [
      p.depth.set d, p.lo.clear, p.hi.clear, (p.hi.word 0).set 1, (p.hi.word 4).set 1,
      taggedHash TAG_TACHYON [(p.lo.addr, 33), (p.hi.addr, 33)] p.old.addr, padSingle]
    let mkDerive (idx : Nat) (sh : Expr) (after : Stm := .nop) := withWord fun seedTag =>
      .all [seedTag.set (.lit (strToU64LE "smash-tc")), seed 0 seedTag.addr 8,
        seed 1 (acctKeyAddr 1) 32, seed 2 sh 1, derive idx 3, after]
    let mkHeader (idx : Nat) := FrameM.all [
      Stm.all [requireWritable idx, typed idx TACHYON_LEN MAGIC_TACHYON], bindVault idx,
      check .lt (get idx T_SHARD) 65536,
      Stm.all [check .ge (get idx T_DEPTH .b1) 1, check .le (get idx T_DEPTH .b1) 24],
      mkDerive idx (acctDataAddr idx T_SHARD)]
    (FrameM.all [
      size 3, count 4, vault, check .eq (get 1 V_TACHYON .b1) 1,
      Stm.all [check .ge (byte 2) 1, check .le (byte 2) 24],
      mkDerive 2 (ixPtr 1) (createPda 2 3 TACHYON_LEN),
      put 2 0 (.lit MAGIC_TACHYON), copy32 (acctDataAddr 2 8) (acctKeyAddr 1),
      put 2 T_SHARD (ix 1 .b2), put 2 T_WINDOW 0,
      mkSentinel (byte 2),
      copy32 (acctDataAddr 2 T_ACTIVE) p.old.addr,
      copy32 (acctDataAddr 2 T_UNION) p.old.addr],
    FrameM.all [
      size 1, count 3, requireSigner 0, vault, check .eq (get 1 V_TACHYON .b1) 1,
      mkHeader 2,
      check .lt (get 2 T_WINDOW) 0xffffffffffffffff ERR_FEE_OVERFLOW,
      mkSentinel (get 2 T_DEPTH .b1),
      copy32 (acctDataAddr 2 T_ACTIVE) p.old.addr,
      put 2 T_WINDOW (get 2 T_WINDOW + 1)])
    initShard = runFrame (withPath fun p => (expected p).1) ∧
    rollover = runFrame (withPath fun p => (expected p).2) :=
  ⟨congrArg (fun m => runFrame m) (congrArg withPath (by rfl)),
   congrArg (fun m => runFrame m) (congrArg withPath (by rfl))⟩

theorem tachyon_split_and_burn_stm_exact :
    let expected := fun (p : Path) =>
    let cur := p.cursor.get
    let dep := p.depth.get
    let key := p.nf.get
    let idx := p.index.get
    let borrow := p.carry.get
    let mkParent (a b dst : Expr) := FrameM.all [
      p.domain.set 1, taggedHash TAG_TACHYON [(p.domain.addr, 1), (a, 32), (b, 32)] dst]
    let mkStrict (a b : Expr) := Stm.all [
      p.index.set 0, p.carry.set 0,
      .whileLoop (.all [
        .ite (test .lt (rd (a + idx) 0 .b1) (rd (b + idx) 0 .b1 + borrow))
          (p.carry.set 1) (p.carry.set 0),
        p.index.set (idx + 1)]) (test .lt idx 33),
      check .eq borrow 1 ERR_NULLIFIER_SMASHED]
    let mkAscend (node : Expr) :=
      FrameM.ite (test .eq (rd cur 0 .b1) 0)
        (mkParent node (cur + 1) node) (mkParent (cur + 1) node node)
    let mkDerive (idx : Nat) (sh : Expr) (after : Stm := .nop) := withWord fun seedTag =>
      .all [seedTag.set (.lit (strToU64LE "smash-tc")), seed 0 seedTag.addr 8,
        seed 1 (acctKeyAddr 1) 32, seed 2 sh 1, derive idx 3, after]
    let mkInsert (slotIdx : Nat) := FrameM.all [
      .all [
        Stm.all [requireWritable slotIdx, typed slotIdx TACHYON_LEN MAGIC_TACHYON], bindVault slotIdx,
        check .lt (get slotIdx T_SHARD) 65536,
        Stm.all [check .ge (get slotIdx T_DEPTH .b1) 1, check .le (get slotIdx T_DEPTH .b1) 24],
        mkDerive slotIdx (acctDataAddr slotIdx T_SHARD)],
      check .eq (get slotIdx T_SHARD .b1) (rd key 0 .b1) ERR_INVALID_PDA_SEEDS,
      p.depth.set (get slotIdx T_DEPTH .b1),
      Stm.all [Stm.callFn 45 0 0 0 0, equal p.old.addr (acctDataAddr slotIdx T_ACTIVE) ERR_NULLIFIER_SMASHED,
        copy32 (acctDataAddr slotIdx T_ACTIVE) p.next.addr],
      Stm.all [Stm.callFn 45 0 0 0 0, equal p.old.addr (acctDataAddr slotIdx T_UNION) ERR_NULLIFIER_SMASHED,
        copy32 (acctDataAddr slotIdx T_UNION) p.next.addr]]
    let mkBurn (slotIdx : Nat) (kExpr : Expr) (prior : List (Nat × Expr)) := FrameM.all [
      p.nf.set kExpr, check .ne (orWords key) 0 ERR_NULLIFIER_SMASHED,
      prior.foldr (fun (j, k) rest =>
        .ite (test .eq (rd k 0 .b1) (rd key 0 .b1)) (mkInsert j) rest) (mkInsert slotIdx)]
    let mkPair (slotIdx : Nat) :=
      let a := statement 2 + num S_NF0
      let b := statement 2 + num S_NF1
      FrameM.all [requireCountGe (slotIdx + 2), mkBurn slotIdx a [], mkBurn (slotIdx + 1) b [(slotIdx, a)]]
    (FrameM.all [
      check .le (cur + 67) progIdPtr,
      Stm.all [p.index.set 0, p.carry.set 1,
        .whileLoop (.all [p.carry.set (rd (key + idx) 0 .b1 + borrow),
          Stm.store .b1 (p.cut.addr + idx) 0 borrow, p.carry.set (.bin .rsh borrow 8),
          p.index.set (idx + 1)]) (test .lt idx 32),
        Stm.store .b1 p.cut.addr 32 borrow],
      mkStrict cur p.cut.addr, mkStrict p.cut.addr (cur + 33),
      (p.hi.word 0).set 2, (p.hi.word 1).set 0, (p.hi.word 2).set 0, (p.hi.word 3).set 0, (p.hi.word 4).set 1,
      mkStrict (cur + 33) p.hi.addr,
      taggedHash TAG_TACHYON [(cur, 33), (cur + 33, 33)] p.old.addr,
      taggedHash TAG_TACHYON [(cur, 33), (p.cut.addr, 33)] p.left.addr,
      taggedHash TAG_TACHYON [(p.cut.addr, 33), (cur + 33, 33)] p.right.addr,
      mkParent p.left.addr p.right.addr p.next.addr,
      p.index.set (rd cur 66 .b1), p.cursor.set (cur + 67),
      check .le (cur + idx * 33) progIdPtr,
      .ite (test .gt idx 0) (.whileLoop (.all [
        check .le (rd cur 0 .b1) 1, mkAscend p.old.addr, mkAscend p.next.addr,
        p.cursor.set (cur + 33), p.index.set (idx - 1)]) (test .gt idx 0)) Stm.nop,
      .all [taggedHash TAG_TACHYON [] p.blank.addr, p.index.set dep,
        .whileLoop (.all [mkParent p.old.addr p.blank.addr p.old.addr,
          mkParent p.next.addr p.blank.addr p.next.addr,
          mkParent p.blank.addr p.blank.addr p.blank.addr,
          p.index.set (idx - 1)]) (test .gt idx 0)]],
    FrameM.all [
      requireCountGe 3, vault, check .eq (get 1 V_TACHYON .b1) 1,
      typed 2 RECEIPT_LEN MAGIC_RECEIPT, check .ge ixLen 4, check .le ixLen (num V1_PACKET_BYTES),
      check .gt (ix 1 .b2) 0, check .lt (ix 1 .b2 + 3) ixLen,
      save H_IX_LEN.toNat (ix 1 .b2), save H_IX_PTR.toNat (ixPtr 3), p.cursor.set (ixPtr 0 + ixLen),
      check .ge (byte 0) 7,
      .ite (test .gt (byte 0) 21)
        (.ite (test .ne (byte 0) (num IX_CROSS_MINI_PROP))
          (.ite (test .ne (byte 0) (num IX_FORCE_EXIT))
            (.all [check .ge (byte 0) (num IX_FILL_EXTERNAL_DEX),
              check .le (byte 0) (num IX_DELEGATED_CANCEL)]) Stm.nop) Stm.nop) Stm.nop,
      .ite (test .eq (byte 0) 7) (mkPair 9)
        (.ite (test .eq (byte 0) 9) (mkPair 9) (mkPair 4)),
      .ite (test .eq (byte 0) 13)
        (.all [requireCountGe 15, typed 10 RECEIPT_LEN MAGIC_RECEIPT,
          mkBurn 12 (statement 10 + num S_NF0) [(4, statement 2 + num S_NF0), (5, statement 2 + num S_NF1)],
          mkBurn 13 (statement 10 + num S_NF1)
            [(4, statement 2 + num S_NF0), (5, statement 2 + num S_NF1), (12, statement 10 + num S_NF0)]])
        Stm.nop,
      check .eq cur progIdPtr])
    splitPath = runFrame (withPath fun p => (expected p).1) ∧
    burnAndSettle = runFrame (withPath fun p => (expected p).2) :=
  ⟨congrArg (fun m => runFrame m) (congrArg withPath (by rfl)),
   congrArg (fun m => runFrame m) (congrArg withPath (by rfl))⟩

end Smashies.TachyonGuest
