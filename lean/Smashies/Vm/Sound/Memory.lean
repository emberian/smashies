-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Vm.WalkEval
import Smashies.Vm.SbpfDecode

namespace Smashies.StmSound

open Smashies.Sbpf
open Smashies.Stm
open Smashies.Layout
open Smashies.World
open Smashies.AccountWalk

/-! ### 1. Fixed-Width Arithmetic, Array Update & 4-Region `GuestMem` Algebra -/

theorem toUInt64_toNat_of_lt {k : Nat} (hk : k < 2^64) : k.toUInt64.toNat = k :=
  UInt64.toNat_ofNat_of_lt hk

theorem u64_toNat_ofInt_nonneg (k : Nat) (hk : k < 2^64) :
    (UInt64.ofInt (k : Int)).toNat = k := by
  have hm : ((k : Int) % 18446744073709551616) = (k : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  simp [UInt64.ofInt, hm]
  omega

theorem u64_toNat_ofInt_neg (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 2^64) :
    (UInt64.ofInt (-(k : Int))).toNat = 2^64 - k := by
  have hm : (-(k : Int)) % 18446744073709551616 = (2^64 - k : Nat) := by omega
  simp [UInt64.ofInt, hm]
  omega

theorem sext32_u16 (off : UInt16) : sext32 off.toUInt32.toInt32 = off.toUInt64 := by
  have h := off.toNat_lt
  unfold sext32
  have h1 : off.toUInt32.toInt32.toInt = (off.toNat : Int) := by grind
  rw [h1]
  apply UInt64.toNat_inj.mp
  rw [u64_toNat_ofInt_nonneg off.toNat (by omega)]
  exact (UInt16.toNat_toUInt64 off).symm

theorem sext16_u16_of_lt (off : UInt16) (hlt : off.toNat < 32768) :
    sext16 off.toInt16 = off.toUInt64 := by
  unfold sext16
  have h1 : off.toInt16.toInt = (off.toNat : Int) := by grind
  rw [h1]
  apply UInt64.toNat_inj.mp
  rw [u64_toNat_ofInt_nonneg off.toNat (by omega)]
  exact (UInt16.toNat_toUInt64 off).symm

theorem sext16_ofUInt16_of_lt (off : UInt16) (hlt : off.toNat < 32768) :
    sext16 (Int16.ofUInt16 off) = off.toUInt64 :=
  sext16_u16_of_lt off hlt

theorem sext16_neg_slot (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 64)
    (fb : UInt64) (hfb : 8 * d ≤ fb.toNat) :
    (fb + sext16 (Int16.ofInt (-8 * (d : Int)))).toNat = fb.toNat - 8 * d := by
  unfold sext16
  rw [Int16.toInt_ofInt_of_le (by omega) (by omega)]
  have hu : (UInt64.ofInt (-8 * (d : Int))).toNat = 2^64 - 8 * d := by
    have heq : (-8 * (d : Int)) = -((8 * d : Nat) : Int) := by omega
    rw [heq]
    exact u64_toNat_ofInt_neg (8 * d) (by omega) (by omega)
  have hlt := fb.toNat_lt
  rw [UInt64.toNat_add, hu]
  omega

theorem sext32_isSigned32 (v : UInt64) (h : isSigned32 v = true) :
    sext32 v.toUInt32.toInt32 = v := by
  unfold isSigned32 at h
  exact beq_iff_eq.mp h

theorem array_getElem!_set! {α : Type} [Inhabited α] (xs : Array α) (i j : Nat) (v : α)
    (hi : i < xs.size) :
    (xs.set! i v)[j]! = if i = j then v else xs[j]! := by
  rw [Array.set!_eq_setIfInBounds]
  by_cases hj : j < xs.size
  · have hj' : j < (xs.setIfInBounds i v).size := by simpa using hj
    rw [getElem!_pos (c := xs.setIfInBounds i v) (i := j) hj',
        getElem!_pos (c := xs) (i := j) hj]
    rw [Array.getElem_setIfInBounds]
  · have hj' : ¬ j < (xs.setIfInBounds i v).size := by simpa using hj
    rw [getElem!_neg (c := xs.setIfInBounds i v) (i := j) hj',
        getElem!_neg (c := xs) (i := j) hj]
    have hne : i ≠ j := by omega
    simp [hne]

@[simp] theorem setIfInBounds_getElem!_any {α : Type} [Inhabited α]
    (xs : Array α) (i j : Nat) (v : α) :
    (xs.setIfInBounds i v)[j]! = if i < xs.size ∧ i = j then v else xs[j]! := by
  by_cases hj : j < xs.size
  · have hj' : j < (xs.setIfInBounds i v).size := by simpa using hj
    rw [getElem!_pos (c := xs.setIfInBounds i v) (i := j) hj',
        getElem!_pos (c := xs) (i := j) hj, Array.getElem_setIfInBounds (hj := hj)]
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [hij]
  · have hj' : ¬ j < (xs.setIfInBounds i v).size := by simpa using hj
    rw [getElem!_neg (c := xs.setIfInBounds i v) (i := j) hj',
        getElem!_neg (c := xs) (i := j) hj]
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [hij]

@[simp] theorem array_getElem!_set!_any {α : Type} [Inhabited α] (xs : Array α) (i j : Nat) (v : α) :
    (xs.set! i v)[j]! = if i < xs.size ∧ i = j then v else xs[j]! := by
  rw [Array.set!_eq_setIfInBounds, setIfInBounds_getElem!_any]

theorem byteArray_size_set! (b : ByteArray) (i : Nat) (v : UInt8) :
    (b.set! i v).size = b.size := by
  change (b.data.set! i v).size = b.data.size
  exact Array.size_set! b.data i v

theorem byteArray_get!_set! (b : ByteArray) (i j : Nat) (v : UInt8) (hi : i < b.size) :
    (b.set! i v).get! j = if i = j then v else b.get! j := by
  change (b.data.set! i v)[j]! = if i = j then v else b.data[j]!
  exact array_getElem!_set! b.data i j v hi

/-- Project away the compiler-owned `sBPFv3` stack region (`0x200000000..`). -/
def withoutStack (m : GuestMem) : GuestMem :=
  { m with stack := ByteArray.empty }

/-- Canonical non-overlapping virtual address regions for `sBPFv3`. -/
def RegionsDisjoint (m : GuestMem) : Prop :=
  m.rodata.size ≤ VADDR_STACK.toNat ∧
  VADDR_STACK.toNat + m.stack.size ≤ VADDR_HEAP.toNat ∧
  VADDR_HEAP.toNat + m.heap.size ≤ VADDR_INPUT.toNat

theorem entry_regionsDisjoint (ro input : ByteArray) (limit : Nat)
    (hro : ro.size ≤ VADDR_STACK.toNat) :
    RegionsDisjoint (mkEntryVm ro input limit).mem := by
  have h := entry_regions ro input limit
  unfold RegionsDisjoint
  rw [h.1, h.2.2.1, h.2.2.2.1]
  refine ⟨hro, ?_, ?_⟩ <;> decide

theorem readByte?_withoutStack_to_stack (m : GuestMem) (s : ByteArray) (addr : UInt64) (b : UInt8)
    (_hro : m.rodata.size ≤ VADDR_STACK.toNat)
    (hs : VADDR_STACK.toNat + s.size ≤ VADDR_HEAP.toNat)
    (hread : (withoutStack m).readByte? addr = some b) :
    ({ m with stack := s } : GuestMem).readByte? addr = some b := by
  unfold withoutStack at hread
  unfold GuestMem.readByte? at hread ⊢
  dsimp only at hread ⊢
  have hempty : ByteArray.empty.size = 0 := rfl
  rw [hempty, Nat.add_zero] at hread
  by_cases h1 : addr.toNat < m.rodata.size
  · simp [h1] at hread ⊢; exact hread
  · have hn2 : (VADDR_STACK.toNat ≤ addr.toNat && addr.toNat < VADDR_STACK.toNat) = false := by
      apply Bool.eq_false_iff.mpr
      intro hbad
      have hlo := of_decide_eq_true ((Bool.and_eq_true _ _).mp hbad).1
      have hhi := of_decide_eq_true ((Bool.and_eq_true _ _).mp hbad).2
      omega
    simp only [h1, ↓reduceIte, hn2, Bool.false_eq_true] at hread ⊢
    by_cases h3 : (VADDR_HEAP.toNat ≤ addr.toNat && addr.toNat < VADDR_HEAP.toNat + m.heap.size) = true
    · have ha : VADDR_HEAP.toNat ≤ addr.toNat := of_decide_eq_true ((Bool.and_eq_true _ _).mp h3).1
      have hns : (VADDR_STACK.toNat ≤ addr.toNat && addr.toNat < VADDR_STACK.toNat + s.size) = false := by
        apply Bool.eq_false_iff.mpr
        intro hbad
        have hhi := of_decide_eq_true ((Bool.and_eq_true _ _).mp hbad).2
        omega
      simp only [h3, hns, Bool.false_eq_true, ↓reduceIte] at hread ⊢
      exact hread
    · simp only [Bool.not_eq_true] at h3
      simp only [h3, Bool.false_eq_true, ↓reduceIte] at hread ⊢
      by_cases h4 : (VADDR_INPUT.toNat ≤ addr.toNat && addr.toNat < VADDR_INPUT.toNat + m.input.size) = true
      · have ha : VADDR_INPUT.toNat ≤ addr.toNat := of_decide_eq_true ((Bool.and_eq_true _ _).mp h4).1
        have hvh : VADDR_HEAP.toNat ≤ VADDR_INPUT.toNat := by decide
        have hns : (VADDR_STACK.toNat ≤ addr.toNat && addr.toNat < VADDR_STACK.toNat + s.size) = false := by
          apply Bool.eq_false_iff.mpr
          intro hbad
          have hhi := of_decide_eq_true ((Bool.and_eq_true _ _).mp hbad).2
          omega
        simp only [h4, hns, Bool.false_eq_true, ↓reduceIte] at hread ⊢
        exact hread
      · simp only [Bool.not_eq_true] at h4
        simp only [h4, Bool.false_eq_true, ↓reduceIte] at hread
        cases hread

theorem loadU32?_withoutStack_to_stack (m : GuestMem) (s : ByteArray) (addr : UInt64) (v : UInt64)
    (hro : m.rodata.size ≤ VADDR_STACK.toNat)
    (hs : VADDR_STACK.toNat + s.size ≤ VADDR_HEAP.toNat)
    (hl : (withoutStack m).loadU32? addr = some v) :
    ({ m with stack := s } : GuestMem).loadU32? addr = some v := by
  unfold GuestMem.loadU32? at hl ⊢
  simp only [bind, Option.bind, pure] at hl ⊢
  cases hb0 : (withoutStack m).readByte? addr <;> simp [hb0] at hl
  cases hb1 : (withoutStack m).readByte? (addr + 1) <;> simp [hb1] at hl
  cases hb2 : (withoutStack m).readByte? (addr + 2) <;> simp [hb2] at hl
  cases hb3 : (withoutStack m).readByte? (addr + 3) <;> simp [hb3] at hl
  rw [readByte?_withoutStack_to_stack m s addr _ hro hs hb0,
      readByte?_withoutStack_to_stack m s (addr + 1) _ hro hs hb1,
      readByte?_withoutStack_to_stack m s (addr + 2) _ hro hs hb2,
      readByte?_withoutStack_to_stack m s (addr + 3) _ hro hs hb3]
  simp [hl]

theorem loadWord?_withoutStack_to_stack (m : GuestMem) (s : ByteArray)
    (w : MemWidth) (addr : UInt64) (v : UInt64)
    (hro : m.rodata.size ≤ VADDR_STACK.toNat)
    (hs : VADDR_STACK.toNat + s.size ≤ VADDR_HEAP.toNat)
    (hl : (withoutStack m).loadWord? w addr = some v) :
    ({ m with stack := s } : GuestMem).loadWord? w addr = some v := by
  cases w with
  | b1 =>
    unfold GuestMem.loadWord? at hl ⊢
    cases hb : (withoutStack m).readByte? addr <;> simp [hb] at hl
    rw [readByte?_withoutStack_to_stack m s addr _ hro hs hb]
    simp [hl]
  | b2 =>
    unfold GuestMem.loadWord? at hl ⊢
    simp only [bind, Option.bind, pure] at hl ⊢
    cases hb0 : (withoutStack m).readByte? addr <;> simp [hb0] at hl
    cases hb1 : (withoutStack m).readByte? (addr + 1) <;> simp [hb1] at hl
    rw [readByte?_withoutStack_to_stack m s addr _ hro hs hb0,
        readByte?_withoutStack_to_stack m s (addr + 1) _ hro hs hb1]
    simp [hl]
  | b4 =>
    exact loadU32?_withoutStack_to_stack m s addr v hro hs hl
  | b8 =>
    unfold GuestMem.loadWord? at hl ⊢
    simp only [bind, Option.bind, pure] at hl ⊢
    cases hlo : (withoutStack m).loadU32? addr <;> simp [hlo] at hl
    cases hhi : (withoutStack m).loadU32? (addr + 4) <;> simp [hhi] at hl
    rw [loadU32?_withoutStack_to_stack m s addr _ hro hs hlo,
        loadU32?_withoutStack_to_stack m s (addr + 4) _ hro hs hhi]
    simp [hl]

theorem writeByte?_stack_of_bounds (m : GuestMem) (addr : UInt64) (val : UInt8)
    (h1 : VADDR_STACK.toNat ≤ addr.toNat)
    (h2 : addr.toNat < VADDR_STACK.toNat + m.stack.size) :
    m.writeByte? addr val = some { m with stack := m.stack.set! (addr.toNat - VADDR_STACK.toNat) val } := by
  unfold GuestMem.writeByte? GuestMem.locateWrite
  have hc : (VADDR_STACK.toNat ≤ addr.toNat && addr.toNat < VADDR_STACK.toNat + m.stack.size) = true := by
    simp [h1, h2]
  simp [hc]

theorem writeByte?_heap_of_bounds (m : GuestMem) (addr : UInt64) (val : UInt8)
    (hd : RegionsDisjoint m)
    (h1 : VADDR_HEAP.toNat ≤ addr.toNat)
    (h2 : addr.toNat < VADDR_HEAP.toNat + m.heap.size) :
    m.writeByte? addr val = some { m with heap := m.heap.set! (addr.toNat - VADDR_HEAP.toNat) val } := by
  unfold GuestMem.writeByte? GuestMem.locateWrite
  have hns : (VADDR_STACK.toNat ≤ addr.toNat && addr.toNat < VADDR_STACK.toNat + m.stack.size) = false := by
    apply Bool.eq_false_iff.mpr
    intro hbad
    have : addr.toNat < VADDR_STACK.toNat + m.stack.size := of_decide_eq_true ((Bool.and_eq_true _ _).mp hbad).2
    have := hd.2.1; omega
  have hc : (VADDR_HEAP.toNat ≤ addr.toNat && addr.toNat < VADDR_HEAP.toNat + m.heap.size) = true := by
    simp [h1, h2]
  simp [hns, hc]

theorem writeByte?_input_of_bounds (m : GuestMem) (addr : UInt64) (val : UInt8)
    (hd : RegionsDisjoint m)
    (h1 : VADDR_INPUT.toNat ≤ addr.toNat)
    (h2 : addr.toNat < VADDR_INPUT.toNat + m.input.size) :
    m.writeByte? addr val = some { m with input := m.input.set! (addr.toNat - VADDR_INPUT.toNat) val } := by
  unfold GuestMem.writeByte? GuestMem.locateWrite
  have hvh : VADDR_HEAP.toNat ≤ VADDR_INPUT.toNat := by decide
  have hns : (VADDR_STACK.toNat ≤ addr.toNat && addr.toNat < VADDR_STACK.toNat + m.stack.size) = false := by
    apply Bool.eq_false_iff.mpr
    intro hbad
    have : addr.toNat < VADDR_STACK.toNat + m.stack.size := of_decide_eq_true ((Bool.and_eq_true _ _).mp hbad).2
    have := hd.2.1; omega
  have hnh : (VADDR_HEAP.toNat ≤ addr.toNat && addr.toNat < VADDR_HEAP.toNat + m.heap.size) = false := by
    apply Bool.eq_false_iff.mpr
    intro hbad
    have : addr.toNat < VADDR_HEAP.toNat + m.heap.size := of_decide_eq_true ((Bool.and_eq_true _ _).mp hbad).2
    have := hd.2.2; omega
  have hc : (VADDR_INPUT.toNat ≤ addr.toNat && addr.toNat < VADDR_INPUT.toNat + m.input.size) = true := by
    simp [h1, h2]
  simp [hns, hnh, hc]

theorem writeByte?_preserves_sizes {m m' : GuestMem} {addr : UInt64} {val : UInt8}
    (hw : m.writeByte? addr val = some m') :
    m'.rodata = m.rodata ∧ m'.stack.size = m.stack.size ∧
    m'.heap.size = m.heap.size ∧ m'.input.size = m.input.size := by
  unfold GuestMem.writeByte? at hw
  cases hloc : GuestMem.locateWrite m addr.toNat <;> simp [hloc] at hw
  · obtain rfl := hw; exact ⟨rfl, byteArray_size_set! _ _ _, rfl, rfl⟩
  · obtain rfl := hw; exact ⟨rfl, rfl, byteArray_size_set! _ _ _, rfl⟩
  · obtain rfl := hw; exact ⟨rfl, rfl, rfl, byteArray_size_set! _ _ _⟩

theorem writeByte?_preserves_disjoint {m m' : GuestMem} {addr : UInt64} {val : UInt8}
    (hd : RegionsDisjoint m) (hw : m.writeByte? addr val = some m') :
    RegionsDisjoint m' := by
  obtain ⟨hro, hs, hh, _⟩ := writeByte?_preserves_sizes hw
  unfold RegionsDisjoint at hd ⊢
  rw [hro, hs, hh]
  exact hd

theorem readByte?_stack_of_bounds (m : GuestMem) (addr : UInt64)
    (hro : m.rodata.size ≤ VADDR_STACK.toNat)
    (h1 : VADDR_STACK.toNat ≤ addr.toNat)
    (h2 : addr.toNat < VADDR_STACK.toNat + m.stack.size) :
    m.readByte? addr = some (m.stack.get! (addr.toNat - VADDR_STACK.toNat)) := by
  unfold GuestMem.readByte?
  have hn1 : ¬ (addr.toNat < m.rodata.size) := by omega
  have hc : (VADDR_STACK.toNat ≤ addr.toNat && addr.toNat < VADDR_STACK.toNat + m.stack.size) = true := by
    simp [h1, h2]
  simp [hn1, hc]

theorem storeBytes?_stack_exists (m : GuestMem) (addr : UInt64) (bs : List UInt8)
    (h1 : VADDR_STACK.toNat ≤ addr.toNat)
    (h2 : addr.toNat + bs.length ≤ VADDR_STACK.toNat + m.stack.size)
    (hnoWrap : addr.toNat + bs.length < 2^64) :
    ∃ s' : ByteArray,
      s'.size = m.stack.size ∧
      m.storeBytes? addr bs = some { m with stack := s' } ∧
      (∀ k (hk : k < bs.length), s'.get! (addr.toNat - VADDR_STACK.toNat + k) = bs[k]) ∧
      (∀ idx, (idx < addr.toNat - VADDR_STACK.toNat ∨ addr.toNat - VADDR_STACK.toNat + bs.length ≤ idx) →
        s'.get! idx = m.stack.get! idx) := by
  induction bs generalizing m addr with
  | nil =>
    exact ⟨m.stack, rfl, rfl, fun k hk => by simp at hk, fun _ _ => rfl⟩
  | cons b rest ih =>
    simp only [List.length_cons] at h2 hnoWrap
    have hw := writeByte?_stack_of_bounds m addr b h1 (by omega)
    let m1 : GuestMem := { m with stack := m.stack.set! (addr.toNat - VADDR_STACK.toNat) b }
    have hm1s : m1.stack.size = m.stack.size := byteArray_size_set! _ _ _
    have haddr1 : (addr + 1).toNat = addr.toNat + 1 := by
      rw [UInt64.toNat_add]
      change (addr.toNat + 1) % 2^64 = addr.toNat + 1
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨s2, hs2sz, hs2eq, hs2in, hs2out⟩ := ih m1 (addr + 1)
      (by rw [haddr1]; omega)
      (by rw [haddr1, hm1s]; omega)
      (by rw [haddr1]; omega)
    refine ⟨s2, hs2sz.trans hm1s, ?_, ?_, ?_⟩
    · simp only [GuestMem.storeBytes?, bind, Option.bind, hw]
      exact hs2eq
    · intro k hk
      cases k with
      | zero =>
        rw [Nat.add_zero]
        have hout := hs2out (addr.toNat - VADDR_STACK.toNat) (Or.inl (by rw [haddr1]; omega))
        rw [hout]
        dsimp only [m1]
        rw [byteArray_get!_set! m.stack _ _ b (by omega)]
        simp
      | succ k' =>
        simp only [List.length_cons] at hk
        have hk' : k' < rest.length := by omega
        have heqIdx : addr.toNat - VADDR_STACK.toNat + (k' + 1) =
            (addr + 1).toNat - VADDR_STACK.toNat + k' := by rw [haddr1]; omega
        rw [heqIdx, hs2in k' hk']
        rfl
    · intro idx hidx
      have hidx' : idx < (addr + 1).toNat - VADDR_STACK.toNat ∨
          (addr + 1).toNat - VADDR_STACK.toNat + rest.length ≤ idx := by
        rw [haddr1]; simp only [List.length_cons] at hidx; omega
      rw [hs2out idx hidx']
      dsimp only [m1]
      rw [byteArray_get!_set! m.stack _ _ b (by omega)]
      have hne : addr.toNat - VADDR_STACK.toNat ≠ idx := by
        simp only [List.length_cons] at hidx; omega
      simp [hne]

private theorem mask8_eq (x : Nat) : x &&& 255 = x % 256 :=
  Nat.and_two_pow_sub_one_eq_mod x 8

theorem or_mul_two_pow {k : Nat} (a b : Nat) (ha : a < 2^k) :
    a ||| (b * 2^k) = a + b * 2^k := by
  rw [Nat.or_comm, Nat.mul_comm b, ← Nat.two_pow_add_eq_or_of_lt ha, Nat.add_comm]

theorem u64_or_shl_eq_add {a b : UInt64} {k : Nat}
    (hk : k < 64) (ha : a.toNat < 2^k) (hb : b.toNat * 2^k < 2^64) :
    (a ||| (b <<< k.toUInt64)).toNat = a.toNat + b.toNat * 2^k := by
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft]
  rw [toUInt64_toNat_of_lt (by omega), Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb]
  exact or_mul_two_pow a.toNat b.toNat ha

theorem u32_pack_bytes (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24)).toNat =
      b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  change ((((b0.toUInt64 ||| (b1.toUInt64 <<< (8 : Nat).toUInt64)) |||
            (b2.toUInt64 <<< (16 : Nat).toUInt64)) |||
           (b3.toUInt64 <<< (24 : Nat).toUInt64))).toNat = _
  have s1 : (b0.toUInt64 ||| (b1.toUInt64 <<< (8 : Nat).toUInt64)).toNat =
      b0.toNat + b1.toNat * 256 := by
    simpa [UInt8.toNat_toUInt64] using
      u64_or_shl_eq_add (a := b0.toUInt64) (b := b1.toUInt64) (k := 8) (by omega)
        (by simpa [UInt8.toNat_toUInt64] using h0) (by simp [UInt8.toNat_toUInt64]; omega)
  have s2 : ((b0.toUInt64 ||| (b1.toUInt64 <<< (8 : Nat).toUInt64)) |||
      (b2.toUInt64 <<< (16 : Nat).toUInt64)).toNat =
      b0.toNat + b1.toNat * 256 + b2.toNat * 65536 := by
    have := u64_or_shl_eq_add (a := b0.toUInt64 ||| (b1.toUInt64 <<< (8 : Nat).toUInt64))
      (b := b2.toUInt64) (k := 16) (by omega) (by rw [s1]; omega)
      (by simp [UInt8.toNat_toUInt64]; omega)
    rw [s1, UInt8.toNat_toUInt64] at this; exact this
  have s3 := u64_or_shl_eq_add
    (a := (b0.toUInt64 ||| (b1.toUInt64 <<< (8 : Nat).toUInt64)) ||| (b2.toUInt64 <<< (16 : Nat).toUInt64))
    (b := b3.toUInt64) (k := 24) (by omega) (by rw [s2]; omega)
    (by simp [UInt8.toNat_toUInt64]; omega)
  rw [s2, UInt8.toNat_toUInt64] at s3
  exact s3

theorem u64_from_le_bytes (v : UInt64) :
    let b := fun (k : Nat) => (((v >>> (8 * k).toUInt64) &&& 0xFF).toUInt8).toUInt64
    let lo := b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24)
    let hi := b 4 ||| (b 5 <<< 8) ||| (b 6 <<< 16) ||| (b 7 <<< 24)
    (lo ||| (hi <<< 32)) = v := by
  intro b lo hi
  let raw := fun (k : Nat) => ((v >>> (8 * k).toUInt64) &&& 0xFF).toUInt8
  have hraw : ∀ k < 8, (raw k).toNat = (v.toNat / 2^(8 * k)) % 256 := by
    intro k hk
    dsimp [raw]
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight]
    have hsh : ((8 * k).toUInt64.toNat % 64) = 8 * k := by
      rw [toUInt64_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    change ((v.toNat >>> ((8 * k).toUInt64.toNat % 64)) &&& 255) % 256 = _
    rw [hsh, Nat.shiftRight_eq_div_pow, mask8_eq, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
  have hlo : lo.toNat =
      (raw 0).toNat + (raw 1).toNat * 256 + (raw 2).toNat * 65536 + (raw 3).toNat * 16777216 :=
    u32_pack_bytes (raw 0) (raw 1) (raw 2) (raw 3)
  have hhi : hi.toNat =
      (raw 4).toNat + (raw 5).toNat * 256 + (raw 6).toNat * 65536 + (raw 7).toNat * 16777216 :=
    u32_pack_bytes (raw 4) (raw 5) (raw 6) (raw 7)
  have h0 := (raw 0).toNat_lt; have h1 := (raw 1).toNat_lt
  have h2 := (raw 2).toNat_lt; have h3 := (raw 3).toNat_lt
  have h4 := (raw 4).toNat_lt; have h5 := (raw 5).toNat_lt
  have h6 := (raw 6).toNat_lt; have h7 := (raw 7).toNat_lt
  apply UInt64.toNat_inj.mp
  have hcomb : (lo ||| (hi <<< (32 : Nat).toUInt64)).toNat = lo.toNat + hi.toNat * 4294967296 :=
    u64_or_shl_eq_add (k := 32) (by omega) (by rw [hlo]; omega) (by rw [hhi]; omega)
  change (lo ||| (hi <<< (32 : Nat).toUInt64)).toNat = v.toNat
  rw [hcomb, hlo, hhi,
      hraw 0 (by omega), hraw 1 (by omega), hraw 2 (by omega), hraw 3 (by omega),
      hraw 4 (by omega), hraw 5 (by omega), hraw 6 (by omega), hraw 7 (by omega)]
  have hv := v.toNat_lt
  have d0 : v.toNat / 2^(8 * 0) = v.toNat := Nat.div_one _
  have d1 : v.toNat / 2^(8 * 1) = v.toNat / 256 := rfl
  have d2 : v.toNat / 2^(8 * 2) = (v.toNat / 256) / 256 := (Nat.div_div_eq_div_mul v.toNat 256 256).symm
  have d3 : v.toNat / 2^(8 * 3) = ((v.toNat / 256) / 256) / 256 := by
    rw [show (2^(8 * 3) : Nat) = 2^(8 * 2) * 256 from rfl, ← Nat.div_div_eq_div_mul, d2]
  have d4 : v.toNat / 2^(8 * 4) = (((v.toNat / 256) / 256) / 256) / 256 := by
    rw [show (2^(8 * 4) : Nat) = 2^(8 * 3) * 256 from rfl, ← Nat.div_div_eq_div_mul, d3]
  have d5 : v.toNat / 2^(8 * 5) = ((((v.toNat / 256) / 256) / 256) / 256) / 256 := by
    rw [show (2^(8 * 5) : Nat) = 2^(8 * 4) * 256 from rfl, ← Nat.div_div_eq_div_mul, d4]
  have d6 : v.toNat / 2^(8 * 6) = (((((v.toNat / 256) / 256) / 256) / 256) / 256) / 256 := by
    rw [show (2^(8 * 6) : Nat) = 2^(8 * 5) * 256 from rfl, ← Nat.div_div_eq_div_mul, d5]
  have d7 : v.toNat / 2^(8 * 7) = ((((((v.toNat / 256) / 256) / 256) / 256) / 256) / 256) / 256 := by
    rw [show (2^(8 * 7) : Nat) = 2^(8 * 6) * 256 from rfl, ← Nat.div_div_eq_div_mul, d6]
  have hstep : ∀ q : Nat, q % 256 + (q / 256) * 256 = q := fun q => by
    have := Nat.div_add_mod q 256; omega
  have htop : ((((((v.toNat / 256) / 256) / 256) / 256) / 256) / 256) / 256 < 256 := by
    rw [← d7]; omega
  rw [d0, d1, d2, d3, d4, d5, d6, d7, Nat.mod_eq_of_lt htop]
  have lin : ∀ (r0 r1 r2 r3 r4 r5 r6 q0 q1 q2 q3 q4 q5 q6 q7 : Nat),
      r0 + q1 * 256 = q0 → r1 + q2 * 256 = q1 → r2 + q3 * 256 = q2 →
      r3 + q4 * 256 = q3 → r4 + q5 * 256 = q4 → r5 + q6 * 256 = q5 →
      r6 + q7 * 256 = q6 →
      (r0 + r1 * 256 + r2 * 65536 + r3 * 16777216) +
        (r4 + r5 * 256 + r6 * 65536 + q7 * 16777216) * 4294967296 = q0 := by
    intros; omega
  exact lin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (hstep _) (hstep _) (hstep _) (hstep _) (hstep _) (hstep _) (hstep _)

theorem storeWord?_b8_stack_spec (m : GuestMem) (addr : UInt64) (v : UInt64)
    (h1 : VADDR_STACK.toNat ≤ addr.toNat)
    (h2 : addr.toNat + 8 ≤ VADDR_STACK.toNat + m.stack.size)
    (hnoWrap : addr.toNat + 8 < 2^64) :
    ∃ s' : ByteArray,
      s'.size = m.stack.size ∧
      m.storeWord? .b8 addr v = some { m with stack := s' } ∧
      (∀ idx, (idx < addr.toNat - VADDR_STACK.toNat ∨ addr.toNat - VADDR_STACK.toNat + 8 ≤ idx) →
        s'.get! idx = m.stack.get! idx) ∧
      ∀ s2 : ByteArray,
        s2.size = m.stack.size →
        m.rodata.size ≤ VADDR_STACK.toNat →
        (∀ k < 8, s2.get! (addr.toNat - VADDR_STACK.toNat + k) =
          s'.get! (addr.toNat - VADDR_STACK.toNat + k)) →
        ({ m with stack := s2 } : GuestMem).loadWord? .b8 addr = some v := by
  let bs := (List.range 8).map fun k => ((v >>> (8 * k).toUInt64) &&& 0xFF).toUInt8
  have hbsLen : bs.length = 8 := by simp [bs]
  obtain ⟨s', hsz, hst, hin, hout⟩ := storeBytes?_stack_exists m addr bs h1
    (by rw [hbsLen]; exact h2) (by rw [hbsLen]; exact hnoWrap)
  refine ⟨s', hsz, hst, fun idx hidx => hout idx (by simpa [hbsLen] using hidx), ?_⟩
  intro s2 hs2sz hro hagree
  have hbyte : ∀ k (hk : k < 8),
      ({ m with stack := s2 } : GuestMem).readByte? (addr + k.toUInt64) =
        some (((v >>> (8 * k).toUInt64) &&& 0xFF).toUInt8) := by
    intro k hk
    have hadk : (addr + k.toUInt64).toNat = addr.toNat + k := by
      rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [readByte?_stack_of_bounds { m with stack := s2 } (addr + k.toUInt64) hro
          (by rw [hadk]; omega) (by rw [hadk, hs2sz]; omega)]
    have heqIdx : (addr + k.toUInt64).toNat - VADDR_STACK.toNat =
        addr.toNat - VADDR_STACK.toNat + k := by rw [hadk]; omega
    rw [heqIdx, hagree k hk, hin k (by rw [hbsLen]; exact hk)]
    simp [bs]
  have ha4 : ∀ j : Nat, j < 4 → (addr + 4) + j.toUInt64 = addr + (4 + j).toUInt64 := by
    intro j hj
    rw [UInt64.add_assoc]; congr 1
    apply UInt64.toNat_inj.mp
    have h4 : (4 : UInt64).toNat = 4 := rfl
    rw [UInt64.toNat_add, h4, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  dsimp only [GuestMem.loadWord?, GuestMem.loadU32?]
  have hb0 : ({ m with stack := s2 } : GuestMem).readByte? addr =
      some (((v >>> (8 * 0).toUInt64) &&& 0xFF).toUInt8) := by
    simpa [show addr + (0 : Nat).toUInt64 = addr from UInt64.add_zero addr] using hbyte 0 (by omega)
  have hb1 : ({ m with stack := s2 } : GuestMem).readByte? (addr + 1) = _ := hbyte 1 (by omega)
  have hb2 : ({ m with stack := s2 } : GuestMem).readByte? (addr + 2) = _ := hbyte 2 (by omega)
  have hb3 : ({ m with stack := s2 } : GuestMem).readByte? (addr + 3) = _ := hbyte 3 (by omega)
  have hb4 : ({ m with stack := s2 } : GuestMem).readByte? (addr + 4) = _ := hbyte 4 (by omega)
  have hb5 := hbyte 5 (by omega); rw [← ha4 1 (by omega)] at hb5
  have hb6 := hbyte 6 (by omega); rw [← ha4 2 (by omega)] at hb6
  have hb7 := hbyte 7 (by omega); rw [← ha4 3 (by omega)] at hb7
  simp only [bind, Option.bind, pure, hb0, hb1, hb2, hb3, hb4,
    show (addr + 4) + (1 : UInt64) = (addr + 4) + (1 : Nat).toUInt64 from rfl,
    show (addr + 4) + (2 : UInt64) = (addr + 4) + (2 : Nat).toUInt64 from rfl,
    show (addr + 4) + (3 : UInt64) = (addr + 4) + (3 : Nat).toUInt64 from rfl,
    hb5, hb6, hb7]
  exact congrArg some (u64_from_le_bytes v)

theorem storeBytes?_heap_preserves_input {m m' : GuestMem} {addr : UInt64} {bs : List UInt8}
    (hd : RegionsDisjoint m)
    (h1 : VADDR_HEAP.toNat ≤ addr.toNat)
    (h2 : addr.toNat + bs.length ≤ VADDR_HEAP.toNat + m.heap.size)
    (hnoWrap : addr.toNat + bs.length < 2^64)
    (hst : m.storeBytes? addr bs = some m') :
    m'.input = m.input ∧ m'.rodata = m.rodata ∧ RegionsDisjoint m' ∧
    m'.heap.size = m.heap.size ∧
    (∀ idx, (idx < addr.toNat - VADDR_HEAP.toNat ∨ addr.toNat - VADDR_HEAP.toNat + bs.length ≤ idx) →
      m'.heap.get! idx = m.heap.get! idx) := by
  induction bs generalizing m addr with
  | nil =>
    simp [GuestMem.storeBytes?] at hst; subst hst
    exact ⟨rfl, rfl, hd, rfl, fun _ _ => rfl⟩
  | cons b rest ih =>
    simp only [List.length_cons] at h2 hnoWrap
    have hw := writeByte?_heap_of_bounds m addr b hd h1 (by omega)
    simp only [GuestMem.storeBytes?, bind, Option.bind, hw] at hst
    let m1 : GuestMem := { m with heap := m.heap.set! (addr.toNat - VADDR_HEAP.toNat) b }
    have hd1 : RegionsDisjoint m1 := writeByte?_preserves_disjoint hd hw
    have hm1h : m1.heap.size = m.heap.size := byteArray_size_set! _ _ _
    have had1 : (addr + 1).toNat = addr.toNat + 1 := by
      have h1N : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_add, h1N]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨hi, hr, hd', hsz', hout'⟩ := ih hd1
      (by rw [had1]; omega) (by rw [had1, hm1h]; omega) (by rw [had1]; omega) hst
    refine ⟨hi, hr, hd', hsz'.trans hm1h, fun idx hidx => ?_⟩
    have hidx' : idx < (addr + 1).toNat - VADDR_HEAP.toNat ∨
        (addr + 1).toNat - VADDR_HEAP.toNat + rest.length ≤ idx := by
      rw [had1]; simp only [List.length_cons] at hidx; omega
    rw [hout' idx hidx']
    dsimp [m1]
    rw [byteArray_get!_set! m.heap _ _ b (by omega)]
    have hne : addr.toNat - VADDR_HEAP.toNat ≠ idx := by
      simp only [List.length_cons] at hidx; omega
    simp [hne]

theorem readByte?_heap_of_bounds (m : GuestMem) (off : Nat)
    (hd : RegionsDisjoint m) (hin : off < m.heap.size) :
    m.readByte? (VADDR_HEAP + off.toUInt64) = some (m.heap.get! off) := by
  have hnoWrap : VADDR_HEAP.toNat + m.heap.size < 2^64 :=
    Nat.lt_of_le_of_lt hd.2.2 (by decide : VADDR_INPUT.toNat < 2^64)
  have had : (VADDR_HEAP + off.toUInt64).toNat = VADDR_HEAP.toNat + off := by
    rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  unfold GuestMem.readByte?
  have hvs : VADDR_STACK.toNat ≤ VADDR_HEAP.toNat := by decide
  have hn1 : ¬ ((VADDR_HEAP + off.toUInt64).toNat < m.rodata.size) := by
    rw [had]; have := hd.1; omega
  have hn2 : (VADDR_STACK.toNat ≤ (VADDR_HEAP + off.toUInt64).toNat &&
      (VADDR_HEAP + off.toUInt64).toNat < VADDR_STACK.toNat + m.stack.size) = false := by
    apply Bool.eq_false_iff.mpr; intro hbad
    have : (VADDR_HEAP + off.toUInt64).toNat < VADDR_STACK.toNat + m.stack.size :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hbad).2
    rw [had] at this; have := hd.2.1; omega
  have hc3 : (VADDR_HEAP.toNat ≤ (VADDR_HEAP + off.toUInt64).toNat &&
      (VADDR_HEAP + off.toUInt64).toNat < VADDR_HEAP.toNat + m.heap.size) = true := by
    rw [had]; simp [hin]
  simp only [hn1, ↓reduceIte, hn2, Bool.false_eq_true, hc3]
  rw [had, Nat.add_sub_cancel_left]

theorem storeWord?_b8_heap_spec {m m' : GuestMem} {off : Nat} {v : UInt64}
    (hd : RegionsDisjoint m)
    (hin : off + 8 ≤ m.heap.size)
    (hst : m.storeWord? .b8 (VADDR_HEAP + off.toUInt64) v = some m') :
    m'.input = m.input ∧ m'.rodata = m.rodata ∧ RegionsDisjoint m' ∧
    m'.heap.size = m.heap.size ∧
    m'.loadWord? .b8 (VADDR_HEAP + off.toUInt64) = some v ∧
    (∀ off2, off2 + 8 ≤ m'.heap.size → (off2 + 8 ≤ off ∨ off + 8 ≤ off2) →
      m'.loadWord? .b8 (VADDR_HEAP + off2.toUInt64) =
        m.loadWord? .b8 (VADDR_HEAP + off2.toUInt64)) := by
  have hnoWrapH : VADDR_HEAP.toNat + m.heap.size < 2^64 :=
    Nat.lt_of_le_of_lt hd.2.2 (by decide : VADDR_INPUT.toNat < 2^64)
  have had : (VADDR_HEAP + off.toUInt64).toNat = VADDR_HEAP.toNat + off := by
    rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  unfold GuestMem.storeWord? at hst
  dsimp only [MemWidth.bytes] at hst
  let bs := (List.range 8).map fun k => ((v >>> (8 * k).toUInt64) &&& 0xFF).toUInt8
  have hbsLen : bs.length = 8 := by simp [bs]
  have hstBs : m.storeBytes? (VADDR_HEAP + off.toUInt64) bs = some m' := hst
  obtain ⟨hi, hr, hd', hsz', hout'⟩ := storeBytes?_heap_preserves_input hd
    (by rw [had]; omega) (by rw [had, hbsLen]; omega) (by rw [had, hbsLen]; omega) hstBs
  -- Exact readback of the written 8 bytes in heap
  have hwriteBytes : ∀ (cur : GuestMem) (base : Nat) (l : List UInt8) (res : GuestMem),
      RegionsDisjoint cur → base + l.length ≤ cur.heap.size →
      cur.storeBytes? (VADDR_HEAP + base.toUInt64) l = some res →
      ∀ k (hk : k < l.length), res.heap.get! (base + k) = l[k] := by
    intro cur base l
    induction l generalizing cur base with
    | nil => intros _ _ _ _ k hk; simp at hk
    | cons x xs ih =>
      intro res hdc hbl hsb
      simp only [List.length_cons] at hbl
      have hnoW : VADDR_HEAP.toNat + cur.heap.size < 2^64 :=
        Nat.lt_of_le_of_lt hdc.2.2 (by decide : VADDR_INPUT.toNat < 2^64)
      have hadB : (VADDR_HEAP + base.toUInt64).toNat = VADDR_HEAP.toNat + base := by
        rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      have hw := writeByte?_heap_of_bounds cur (VADDR_HEAP + base.toUInt64) x hdc
        (by rw [hadB]; omega) (by rw [hadB]; omega)
      simp only [GuestMem.storeBytes?, bind, Option.bind, hw] at hsb
      have heqNext : (VADDR_HEAP + base.toUInt64) + 1 = VADDR_HEAP + (base + 1).toUInt64 := by
        rw [UInt64.add_assoc]; congr 1
        apply UInt64.toNat_inj.mp
        have h1N : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_add, h1N, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [heqNext] at hsb
      let cur1 : GuestMem := { cur with heap := cur.heap.set! (VADDR_HEAP.toNat + base - VADDR_HEAP.toNat) x }
      have hsb' : cur1.storeBytes? (VADDR_HEAP + (base + 1).toUInt64) xs = some res := by
        simpa [cur1, hadB] using hsb
      have hdc1 : RegionsDisjoint cur1 := by
        have hw' : cur.writeByte? (VADDR_HEAP + base.toUInt64) x = some cur1 := by simpa [cur1, hadB] using hw
        exact writeByte?_preserves_disjoint hdc hw'
      have hsz1 : cur1.heap.size = cur.heap.size := byteArray_size_set! _ _ _
      intro k hk
      cases k with
      | zero =>
        have hadB1 : (VADDR_HEAP + (base + 1).toUInt64).toNat = VADDR_HEAP.toNat + (base + 1) := by
          rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        obtain ⟨_, _, _, _, hout1⟩ := storeBytes?_heap_preserves_input hdc1
          (by rw [hadB1]; omega) (by rw [hadB1, hsz1]; omega) (by rw [hadB1]; omega) hsb'
        rw [Nat.add_zero, hout1 base (Or.inl (by rw [hadB1]; omega))]
        dsimp [cur1]
        rw [Nat.add_sub_cancel_left, byteArray_get!_set! cur.heap base base x (by omega)]
        simp
      | succ k' =>
        simp only [List.length_cons] at hk
        have hih := ih cur1 (base + 1) res hdc1 (by rw [hsz1]; omega) hsb' k' (by omega)
        rw [show base + (k' + 1) = (base + 1) + k' by omega, hih]; rfl
  have hinBytes := hwriteBytes m off bs m' hd (by rw [hbsLen]; exact hin) hstBs
  have haddOff : ∀ (o k : Nat), o + k < m'.heap.size →
      (VADDR_HEAP + o.toUInt64) + k.toUInt64 = VADDR_HEAP + (o + k).toUInt64 := by
    intro o k hok
    rw [UInt64.add_assoc]; congr 1
    apply UInt64.toNat_inj.mp
    rw [hsz'] at hok
    rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega),
        toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have haddOff4 : ∀ (o j : Nat), o + 4 + j < m'.heap.size →
      ((VADDR_HEAP + o.toUInt64) + 4) + j.toUInt64 = VADDR_HEAP + (o + (4 + j)).toUInt64 := by
    intro o j hoj
    rw [UInt64.add_assoc _ 4 j.toUInt64]
    have h4j : (4 : UInt64) + j.toUInt64 = (4 + j).toUInt64 := by
      apply UInt64.toNat_inj.mp; rw [hsz'] at hoj
      have h4N : (4 : UInt64).toNat = 4 := rfl
      rw [UInt64.toNat_add, h4N, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h4j]; exact haddOff o (4 + j) (by omega)
  refine ⟨hi, hr, hd', hsz', ?_, ?_⟩
  · dsimp only [GuestMem.loadWord?, GuestMem.loadU32?]
    have rb : ∀ k (hk : k < 8),
        m'.readByte? (VADDR_HEAP + (off + k).toUInt64) =
          some (((v >>> (8 * k).toUInt64) &&& 0xFF).toUInt8) := by
      intro k hk
      rw [readByte?_heap_of_bounds m' (off + k) hd' (by rw [hsz']; omega)]
      rw [hinBytes k (by rw [hbsLen]; exact hk)]
      simp [bs]
    have e0 := rb 0 (by omega); rw [Nat.add_zero] at e0
    have e1 : m'.readByte? ((VADDR_HEAP + off.toUInt64) + 1) =
        some (((v >>> (8 * 1).toUInt64) &&& 0xFF).toUInt8) := by
      rw [show (1 : UInt64) = (1 : Nat).toUInt64 from rfl, haddOff off 1 (by rw [hsz']; omega)]; exact rb 1 (by omega)
    have e2 : m'.readByte? ((VADDR_HEAP + off.toUInt64) + 2) =
        some (((v >>> (8 * 2).toUInt64) &&& 0xFF).toUInt8) := by
      rw [show (2 : UInt64) = (2 : Nat).toUInt64 from rfl, haddOff off 2 (by rw [hsz']; omega)]; exact rb 2 (by omega)
    have e3 : m'.readByte? ((VADDR_HEAP + off.toUInt64) + 3) =
        some (((v >>> (8 * 3).toUInt64) &&& 0xFF).toUInt8) := by
      rw [show (3 : UInt64) = (3 : Nat).toUInt64 from rfl, haddOff off 3 (by rw [hsz']; omega)]; exact rb 3 (by omega)
    have e4 : m'.readByte? ((VADDR_HEAP + off.toUInt64) + 4) =
        some (((v >>> (8 * 4).toUInt64) &&& 0xFF).toUInt8) := by
      rw [show (4 : UInt64) = (4 : Nat).toUInt64 from rfl, haddOff off 4 (by rw [hsz']; omega)]; exact rb 4 (by omega)
    have e5 : m'.readByte? (((VADDR_HEAP + off.toUInt64) + 4) + 1) =
        some (((v >>> (8 * 5).toUInt64) &&& 0xFF).toUInt8) := by
      rw [show (1 : UInt64) = (1 : Nat).toUInt64 from rfl, haddOff4 off 1 (by rw [hsz']; omega)]; exact rb 5 (by omega)
    have e6 : m'.readByte? (((VADDR_HEAP + off.toUInt64) + 4) + 2) =
        some (((v >>> (8 * 6).toUInt64) &&& 0xFF).toUInt8) := by
      rw [show (2 : UInt64) = (2 : Nat).toUInt64 from rfl, haddOff4 off 2 (by rw [hsz']; omega)]; exact rb 6 (by omega)
    have e7 : m'.readByte? (((VADDR_HEAP + off.toUInt64) + 4) + 3) =
        some (((v >>> (8 * 7).toUInt64) &&& 0xFF).toUInt8) := by
      rw [show (3 : UInt64) = (3 : Nat).toUInt64 from rfl, haddOff4 off 3 (by rw [hsz']; omega)]; exact rb 7 (by omega)
    simp only [bind, Option.bind, pure, e0, e1, e2, e3, e4, e5, e6, e7]
    exact congrArg some (u64_from_le_bytes v)
  · intro off2 hin2 hdisjOff
    have hbyteEq : ∀ k < 8,
        m'.readByte? (VADDR_HEAP + (off2 + k).toUInt64) =
          m.readByte? (VADDR_HEAP + (off2 + k).toUInt64) := by
      intro k hk
      rw [readByte?_heap_of_bounds m' (off2 + k) hd' (by omega),
          readByte?_heap_of_bounds m (off2 + k) hd (by rw [← hsz']; omega)]
      congr 1
      apply hout' (off2 + k)
      rw [had, Nat.add_sub_cancel_left, hbsLen]
      omega
    dsimp only [GuestMem.loadWord?, GuestMem.loadU32?]
    have a1 : (VADDR_HEAP + off2.toUInt64) + (1 : UInt64) = VADDR_HEAP + (off2 + 1).toUInt64 := haddOff off2 1 (by omega)
    have a2 : (VADDR_HEAP + off2.toUInt64) + (2 : UInt64) = VADDR_HEAP + (off2 + 2).toUInt64 := haddOff off2 2 (by omega)
    have a3 : (VADDR_HEAP + off2.toUInt64) + (3 : UInt64) = VADDR_HEAP + (off2 + 3).toUInt64 := haddOff off2 3 (by omega)
    have a4 : (VADDR_HEAP + off2.toUInt64) + (4 : UInt64) = VADDR_HEAP + (off2 + 4).toUInt64 := haddOff off2 4 (by omega)
    have a5 : ((VADDR_HEAP + off2.toUInt64) + 4) + (1 : UInt64) = VADDR_HEAP + (off2 + 5).toUInt64 := haddOff4 off2 1 (by omega)
    have a6 : ((VADDR_HEAP + off2.toUInt64) + 4) + (2 : UInt64) = VADDR_HEAP + (off2 + 6).toUInt64 := haddOff4 off2 2 (by omega)
    have a7 : ((VADDR_HEAP + off2.toUInt64) + 4) + (3 : UInt64) = VADDR_HEAP + (off2 + 7).toUInt64 := haddOff4 off2 3 (by omega)
    have b0 := hbyteEq 0 (by omega); rw [Nat.add_zero] at b0
    rw [b0, a1, hbyteEq 1 (by omega), a2, hbyteEq 2 (by omega), a3, hbyteEq 3 (by omega),
        a5, hbyteEq 5 (by omega), a6, hbyteEq 6 (by omega), a7, hbyteEq 7 (by omega),
        a4, hbyteEq 4 (by omega)]

end Smashies.StmSound
