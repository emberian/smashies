-- SPDX-License-Identifier: AGPL-3.0-only
/-
  Smashies.StmSound
  GNU AGPL-3.0-only

  Mechanized soundness of the `Stm → sBPFv3` expression, test, and statement compiler,
  4-region `GuestMem` + `HostEnv` big-step operational semantics `Stm.Exec` covering all
  16 `Stm` constructors, structural decomposition of `Stm.compile` (`postorder_foldl_combine_eq`),
  and account-deserializer refinement (`walkEval_of_stmExec` → `ProgramProofs.Shapes`).
-/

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

private theorem or_mul_two_pow {k : Nat} (a b : Nat) (ha : a < 2^k) :
    a ||| (b * 2^k) = a + b * 2^k := by
  rw [Nat.or_comm, Nat.mul_comm b, ← Nat.two_pow_add_eq_or_of_lt ha, Nat.add_comm]

private theorem u64_or_shl_eq_add {a b : UInt64} {k : Nat}
    (hk : k < 64) (ha : a.toNat < 2^k) (hb : b.toNat * 2^k < 2^64) :
    (a ||| (b <<< k.toUInt64)).toNat = a.toNat + b.toNat * 2^k := by
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft]
  rw [toUInt64_toNat_of_lt (by omega), Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb]
  exact or_mul_two_pow a.toNat b.toNat ha

private theorem u32_pack_bytes (b0 b1 b2 b3 : UInt8) :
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

/-! ### 2. Structural Equations for `Expr.eval?`, `Expr.compile` & Register/Spill Bounds -/

private theorem evalJobs_lit_step (m : GuestMem) (v : UInt64) (ts : List EvalJob) (vs : List UInt64) :
    evalJobs m (.visit (.lit v) :: ts) vs = evalJobs m ts (v :: vs) := by
  rw [evalJobs.eq_def]

private theorem evalJobs_heapAddr_step (m : GuestMem) (off : UInt16) (ts : List EvalJob) (vs : List UInt64) :
    evalJobs m (.visit (.heapAddr off) :: ts) vs = evalJobs m ts ((VADDR_HEAP + off.toUInt64) :: vs) := by
  rw [evalJobs.eq_def]

private theorem evalJobs_inputAddr_step (m : GuestMem) (ts : List EvalJob) (vs : List UInt64) :
    evalJobs m (.visit .inputAddr :: ts) vs = evalJobs m ts (VADDR_INPUT :: vs) := by
  rw [evalJobs.eq_def]

private theorem evalJobs_loadHeap_step (m : GuestMem) (w : MemWidth) (off : UInt16)
    (ts : List EvalJob) (vs : List UInt64) :
    evalJobs m (.visit (.loadHeap w off) :: ts) vs =
      match m.loadWord? w (VADDR_HEAP + off.toUInt64) with
      | some v => evalJobs m ts (v :: vs)
      | none => none := by
  rw [evalJobs.eq_def]; rfl

private theorem evalJobs_load_visit_step (m : GuestMem) (w : MemWidth) (base : Expr) (off : UInt16)
    (ts : List EvalJob) (vs : List UInt64) :
    evalJobs m (.visit (.load w base off) :: ts) vs =
      evalJobs m (.visit base :: .load w off :: ts) vs := by
  rw [evalJobs.eq_def]

private theorem evalJobs_load_do_step (m : GuestMem) (w : MemWidth) (off : UInt16) (b : UInt64)
    (ts : List EvalJob) (vs : List UInt64) :
    evalJobs m (.load w off :: ts) (b :: vs) =
      match m.loadWord? w (b + off.toUInt64) with
      | some v => evalJobs m ts (v :: vs)
      | none => none := by
  rw [evalJobs.eq_def]; rfl

private theorem evalJobs_bin_visit_step (m : GuestMem) (op : AluOp) (a b : Expr)
    (ts : List EvalJob) (vs : List UInt64) :
    evalJobs m (.visit (.bin op a b) :: ts) vs =
      evalJobs m (.visit a :: .visit b :: .combine op :: ts) vs := by
  rw [evalJobs.eq_def]

private theorem evalJobs_combine_step (m : GuestMem) (op : AluOp) (b a : UInt64)
    (ts : List EvalJob) (vs : List UInt64) :
    evalJobs m (.combine op :: ts) (b :: a :: vs) =
      match evalAlu64 op a b with
      | some v => evalJobs m ts (v :: vs)
      | none => none := by
  rw [evalJobs.eq_def]; rfl

private theorem evalJobs_done_step (m : GuestMem) (v : UInt64) :
    evalJobs m [] [v] = some v := by
  rw [evalJobs.eq_def]

theorem evalJobs_visit_eq (m : GuestMem) (e : Expr) (ts : List EvalJob) (vs : List UInt64) :
    evalJobs m (.visit e :: ts) vs =
      match e.eval? m with
      | some v => evalJobs m ts (v :: vs)
      | none => none := by
  induction e generalizing ts vs with
  | lit v =>
    unfold Expr.eval?; rw [evalJobs_lit_step, evalJobs_lit_step, evalJobs_done_step]
  | heapAddr off =>
    unfold Expr.eval?; rw [evalJobs_heapAddr_step, evalJobs_heapAddr_step, evalJobs_done_step]
  | inputAddr =>
    unfold Expr.eval?; rw [evalJobs_inputAddr_step, evalJobs_inputAddr_step, evalJobs_done_step]
  | loadHeap w off =>
    unfold Expr.eval?; rw [evalJobs_loadHeap_step, evalJobs_loadHeap_step]
    cases m.loadWord? w (VADDR_HEAP + off.toUInt64) with
    | none => rfl
    | some v => dsimp only; rw [evalJobs_done_step]
  | load w base off ih =>
    unfold Expr.eval?
    rw [evalJobs_load_visit_step, evalJobs_load_visit_step, ih, ih]
    cases base.eval? m with
    | none => rfl
    | some b =>
      dsimp only
      rw [evalJobs_load_do_step, evalJobs_load_do_step]
      cases m.loadWord? w (b + off.toUInt64) with
      | none => rfl
      | some v => dsimp only; rw [evalJobs_done_step]
  | bin op a b iha ihb =>
    unfold Expr.eval?
    rw [evalJobs_bin_visit_step, evalJobs_bin_visit_step, iha, iha]
    cases a.eval? m with
    | none => rfl
    | some va =>
      dsimp only
      rw [ihb, ihb]
      cases b.eval? m with
      | none => rfl
      | some vb =>
        dsimp only
        rw [evalJobs_combine_step, evalJobs_combine_step]
        cases evalAlu64 op va vb with
        | none => rfl
        | some v => dsimp only; rw [evalJobs_done_step]

@[simp] theorem expr_eval?_lit (m : GuestMem) (v : UInt64) :
    (Expr.lit v).eval? m = some v := by
  unfold Expr.eval?; rw [evalJobs_lit_step, evalJobs_done_step]

@[simp] theorem expr_eval?_heapAddr (m : GuestMem) (off : UInt16) :
    (Expr.heapAddr off).eval? m = some (VADDR_HEAP + off.toUInt64) := by
  unfold Expr.eval?; rw [evalJobs_heapAddr_step, evalJobs_done_step]

@[simp] theorem expr_eval?_inputAddr (m : GuestMem) :
    Expr.inputAddr.eval? m = some VADDR_INPUT := by
  unfold Expr.eval?; rw [evalJobs_inputAddr_step, evalJobs_done_step]

@[simp] theorem expr_eval?_loadHeap (m : GuestMem) (w : MemWidth) (off : UInt16) :
    (Expr.loadHeap w off).eval? m = m.loadWord? w (VADDR_HEAP + off.toUInt64) := by
  unfold Expr.eval?; rw [evalJobs_loadHeap_step]
  cases m.loadWord? w (VADDR_HEAP + off.toUInt64) with
  | none => rfl
  | some v => dsimp only; rw [evalJobs_done_step]

@[simp] theorem expr_eval?_load (m : GuestMem) (w : MemWidth) (base : Expr) (off : UInt16) :
    (Expr.load w base off).eval? m =
      (base.eval? m).bind (fun b => m.loadWord? w (b + off.toUInt64)) := by
  conv => lhs; unfold Expr.eval?
  rw [evalJobs_load_visit_step, evalJobs_visit_eq]
  cases base.eval? m with
  | none => rfl
  | some b =>
    dsimp only [Option.bind]; rw [evalJobs_load_do_step]
    cases m.loadWord? w (b + off.toUInt64) with
    | none => rfl
    | some v => dsimp only; rw [evalJobs_done_step]

@[simp] theorem expr_eval?_bin (m : GuestMem) (op : AluOp) (a b : Expr) :
    (Expr.bin op a b).eval? m =
      (a.eval? m).bind (fun va => (b.eval? m).bind (fun vb => evalAlu64 op va vb)) := by
  conv => lhs; unfold Expr.eval?
  rw [evalJobs_bin_visit_step, evalJobs_visit_eq]
  cases a.eval? m with
  | none => rfl
  | some va =>
    dsimp only [Option.bind]; rw [evalJobs_visit_eq]
    cases b.eval? m with
    | none => rfl
    | some vb =>
      dsimp only [Option.bind]; rw [evalJobs_combine_step]
      cases evalAlu64 op va vb with
      | none => rfl
      | some v => dsimp only; rw [evalJobs_done_step]

theorem expr_eval?_withoutStack_to_stack (m : GuestMem) (s : ByteArray) (e : Expr) (v : UInt64)
    (hro : m.rodata.size ≤ VADDR_STACK.toNat)
    (hs : VADDR_STACK.toNat + s.size ≤ VADDR_HEAP.toNat)
    (hev : e.eval? (withoutStack m) = some v) :
    e.eval? { m with stack := s } = some v := by
  induction e generalizing v with
  | lit x => simp at hev ⊢; exact hev
  | heapAddr off => simp at hev ⊢; exact hev
  | inputAddr => simp at hev ⊢; exact hev
  | loadHeap w off =>
    simp at hev ⊢
    exact loadWord?_withoutStack_to_stack m s w _ v hro hs hev
  | load w base off ih =>
    simp only [expr_eval?_load, Option.bind] at hev ⊢
    cases hb : base.eval? (withoutStack m) <;> simp [hb] at hev
    rw [ih _ hb]
    exact loadWord?_withoutStack_to_stack m s w _ v hro hs hev
  | bin op a b iha ihb =>
    simp only [expr_eval?_bin, Option.bind] at hev ⊢
    cases ha : a.eval? (withoutStack m) <;> simp [ha] at hev
    cases hb : b.eval? (withoutStack m) <;> simp [hb] at hev
    rw [iha _ ha, ihb _ hb]
    exact hev

theorem expr_eval?_of_withoutStack (m : GuestMem) (e : Expr) (v : UInt64)
    (hd : RegionsDisjoint m) (hev : e.eval? (withoutStack m) = some v) :
    e.eval? m = some v :=
  expr_eval?_withoutStack_to_stack m m.stack e v hd.1 hd.2.1 hev

private theorem emitJobs_cost_ind (n : Nat) :
    ∀ (todo : List Job) (acc : Array Insn),
      (todo.map Job.cost).sum ≤ n →
      (emitJobs todo acc).toList = acc.toList ++ (emitJobs todo #[]).toList := by
  induction n with
  | zero =>
    intro todo acc hle
    cases todo with
    | nil => rw [emitJobs.eq_def, emitJobs.eq_def]; simp
    | cons j ts =>
      cases j with
      | insns _ => simp [Job.cost] at hle
      | expr _ e =>
        cases e <;>
          (simp only [Job.cost, List.map_cons, List.sum_cons,
            Expr.lit.sizeOf_spec, Expr.heapAddr.sizeOf_spec, Expr.inputAddr.sizeOf_spec,
            Expr.loadHeap.sizeOf_spec, Expr.load.sizeOf_spec, Expr.bin.sizeOf_spec] at hle; omega)
  | succ n ih =>
    intro todo acc hle
    cases todo with
    | nil => rw [emitJobs.eq_def, emitJobs.eq_def]; simp
    | cons j ts =>
      cases j with
      | insns xs =>
        rw [emitJobs.eq_def]; conv => rhs; arg 2; arg 1; rw [emitJobs.eq_def]
        dsimp only
        simp only [Job.cost, List.map_cons, List.sum_cons] at hle
        rw [ih ts (acc.appendList xs) (by omega), ih ts (#[].appendList xs) (by omega)]
        simp
      | expr d e =>
        cases e with
        | lit v =>
          rw [emitJobs.eq_def]; conv => rhs; arg 2; arg 1; rw [emitJobs.eq_def]
          dsimp only
          have hpos : 1 ≤ sizeOf (Expr.lit v) := by simp
          simp only [Job.cost, List.map_cons, List.sum_cons] at hle
          rw [ih ts (acc.appendList (loadConstInsns d v)) (by omega),
              ih ts (#[].appendList (loadConstInsns d v)) (by omega)]
          simp
        | heapAddr off =>
          rw [emitJobs.eq_def]; conv => rhs; arg 2; arg 1; rw [emitJobs.eq_def]
          dsimp only
          have hpos : 1 ≤ sizeOf (Expr.heapAddr off) := by simp
          simp only [Job.cost, List.map_cons, List.sum_cons] at hle
          by_cases hoff : off == 0
          · simp only [hoff, ↓reduceIte]
            rw [ih ts (acc.push _) (by omega), ih ts (#[].push _) (by omega)]; simp
          · simp only [hoff, Bool.false_eq_true, ↓reduceIte]
            rw [ih ts ((acc.push _).push _) (by omega), ih ts ((#[].push _).push _) (by omega)]
            simp only [Array.toList_push, List.append_assoc, List.cons_append, List.nil_append]
        | inputAddr =>
          rw [emitJobs.eq_def]; conv => rhs; arg 2; arg 1; rw [emitJobs.eq_def]
          dsimp only
          have hpos : 1 ≤ sizeOf Expr.inputAddr := by simp
          simp only [Job.cost, List.map_cons, List.sum_cons] at hle
          rw [ih ts (acc.push _) (by omega), ih ts (#[].push _) (by omega)]; simp
        | loadHeap w off =>
          rw [emitJobs.eq_def]; conv => rhs; arg 2; arg 1; rw [emitJobs.eq_def]
          dsimp only
          have hpos : 1 ≤ sizeOf (Expr.loadHeap w off) := by simp; omega
          simp only [Job.cost, List.map_cons, List.sum_cons] at hle
          rw [ih ts (acc.push _) (by omega), ih ts (#[].push _) (by omega)]; simp
        | load w b off =>
          rw [emitJobs.eq_def]; conv => rhs; arg 2; arg 1; rw [emitJobs.eq_def]
          dsimp only
          have hsz : sizeOf b + 1 ≤ sizeOf (Expr.load w b off) := by simp; omega
          simp only [Job.cost, List.map_cons, List.sum_cons] at hle
          exact ih (.expr d b :: .insns [.ldx w d d off.toInt16] :: ts) acc
            (by simp only [Job.cost, List.map_cons, List.sum_cons]; omega)
        | bin op a b =>
          rw [emitJobs.eq_def]; conv => rhs; arg 2; arg 1; rw [emitJobs.eq_def]
          have hsz : sizeOf a + sizeOf b + 1 ≤ sizeOf (Expr.bin op a b) := by simp; omega
          simp only [Job.cost, List.map_cons, List.sum_cons] at hle
          cases b with
          | lit v =>
            dsimp only
            have hvpos : 1 ≤ sizeOf (Expr.lit v) := by simp
            split
            · exact ih _ acc (by simp only [Job.cost, List.map_cons, List.sum_cons]; omega)
            · exact ih _ acc (by simp only [Job.cost, List.map_cons, List.sum_cons]; omega)
          | heapAddr _ | inputAddr | loadHeap _ _ | load _ _ _ | bin _ _ _ =>
            dsimp only
            exact ih _ acc (by simp only [Job.cost, List.map_cons, List.sum_cons]; omega)

theorem emitJobs_acc_eq (todo : List Job) (acc : Array Insn) :
    (emitJobs todo acc).toList = acc.toList ++ (emitJobs todo #[]).toList :=
  emitJobs_cost_ind ((todo.map Job.cost).sum) todo acc (Nat.le_refl _)

private theorem compileJobs_append_ind (n : Nat) :
    ∀ (xs ys : List Job),
      (xs.map Job.cost).sum ≤ n →
      compileJobs (xs ++ ys) = compileJobs xs ++ compileJobs ys := by
  induction n with
  | zero =>
    intro xs ys hle
    cases xs with
    | nil =>
      have h0 : compileJobs [] = [] := by unfold compileJobs; rw [emitJobs.eq_def]
      rw [List.nil_append, h0, List.nil_append]
    | cons j ts =>
      cases j with
      | insns _ => simp [Job.cost] at hle
      | expr _ e =>
        cases e <;>
          (simp only [Job.cost, List.map_cons, List.sum_cons,
            Expr.lit.sizeOf_spec, Expr.heapAddr.sizeOf_spec, Expr.inputAddr.sizeOf_spec,
            Expr.loadHeap.sizeOf_spec, Expr.load.sizeOf_spec, Expr.bin.sizeOf_spec] at hle; omega)
  | succ n ih =>
    intro xs ys hle
    cases xs with
    | nil =>
      have h0 : compileJobs [] = [] := by unfold compileJobs; rw [emitJobs.eq_def]
      rw [List.nil_append, h0, List.nil_append]
    | cons j ts =>
      cases j with
      | insns is =>
        simp only [Job.cost, List.map_cons, List.sum_cons] at hle
        have h1 : compileJobs (.insns is :: (ts ++ ys)) = is ++ compileJobs (ts ++ ys) := by
          unfold compileJobs; rw [emitJobs.eq_def]; dsimp only; rw [emitJobs_acc_eq]; simp
        have h2 : compileJobs (.insns is :: ts) = is ++ compileJobs ts := by
          unfold compileJobs; rw [emitJobs.eq_def]; dsimp only; rw [emitJobs_acc_eq]; simp
        simp only [List.cons_append, h1, h2, ih ts ys (by omega), List.append_assoc]
      | expr d e =>
        cases e with
        | lit v =>
          have hpos : 1 ≤ sizeOf (Expr.lit v) := by simp
          simp only [Job.cost, List.map_cons, List.sum_cons] at hle
          have h1 : compileJobs (.expr d (.lit v) :: (ts ++ ys)) = loadConstInsns d v ++ compileJobs (ts ++ ys) := by
            unfold compileJobs; rw [emitJobs.eq_def]; dsimp only; rw [emitJobs_acc_eq]; simp
          have h2 : compileJobs (.expr d (.lit v) :: ts) = loadConstInsns d v ++ compileJobs ts := by
            unfold compileJobs; rw [emitJobs.eq_def]; dsimp only; rw [emitJobs_acc_eq]; simp
          simp only [List.cons_append, h1, h2, ih ts ys (by omega), List.append_assoc]
        | heapAddr off =>
          have hpos : 1 ≤ sizeOf (Expr.heapAddr off) := by simp
          simp only [Job.cost, List.map_cons, List.sum_cons] at hle
          by_cases hoff : off == 0
          · have h1 : compileJobs (.expr d (.heapAddr off) :: (ts ++ ys)) =
                [.alu64Reg .mov d r9] ++ compileJobs (ts ++ ys) := by
              unfold compileJobs; rw [emitJobs.eq_def]; dsimp only; simp only [hoff, ↓reduceIte]; rw [emitJobs_acc_eq]
              simp only [Array.toList_push, List.nil_append]
            have h2 : compileJobs (.expr d (.heapAddr off) :: ts) =
                [.alu64Reg .mov d r9] ++ compileJobs ts := by
              unfold compileJobs; rw [emitJobs.eq_def]; dsimp only; simp only [hoff, ↓reduceIte]; rw [emitJobs_acc_eq]
              simp only [Array.toList_push, List.nil_append]
            simp only [List.cons_append, h1, h2, ih ts ys (by omega), List.append_assoc]
          · have h1 : compileJobs (.expr d (.heapAddr off) :: (ts ++ ys)) =
                [.alu64Reg .mov d r9, .alu64Imm .add d off.toUInt32.toInt32] ++ compileJobs (ts ++ ys) := by
              unfold compileJobs; rw [emitJobs.eq_def]; dsimp only
              simp only [hoff, Bool.false_eq_true, ↓reduceIte]; rw [emitJobs_acc_eq]
              simp only [Array.toList_push, List.nil_append, List.cons_append]
            have h2 : compileJobs (.expr d (.heapAddr off) :: ts) =
                [.alu64Reg .mov d r9, .alu64Imm .add d off.toUInt32.toInt32] ++ compileJobs ts := by
              unfold compileJobs; rw [emitJobs.eq_def]; dsimp only
              simp only [hoff, Bool.false_eq_true, ↓reduceIte]; rw [emitJobs_acc_eq]
              simp only [Array.toList_push, List.nil_append, List.cons_append]
            simp only [List.cons_append, h1, h2, ih ts ys (by omega), List.append_assoc]
        | inputAddr =>
          have hpos : 1 ≤ sizeOf Expr.inputAddr := by simp
          simp only [Job.cost, List.map_cons, List.sum_cons] at hle
          have h1 : compileJobs (.expr d .inputAddr :: (ts ++ ys)) = [.alu64Reg .mov d r8] ++ compileJobs (ts ++ ys) := by
            unfold compileJobs; rw [emitJobs.eq_def]; dsimp only; rw [emitJobs_acc_eq]
            simp only [Array.toList_push, List.nil_append]
          have h2 : compileJobs (.expr d .inputAddr :: ts) = [.alu64Reg .mov d r8] ++ compileJobs ts := by
            unfold compileJobs; rw [emitJobs.eq_def]; dsimp only; rw [emitJobs_acc_eq]
            simp only [Array.toList_push, List.nil_append]
          simp only [List.cons_append, h1, h2, ih ts ys (by omega), List.append_assoc]
        | loadHeap w off =>
          have hpos : 1 ≤ sizeOf (Expr.loadHeap w off) := by simp; omega
          simp only [Job.cost, List.map_cons, List.sum_cons] at hle
          have h1 : compileJobs (.expr d (.loadHeap w off) :: (ts ++ ys)) = [.ldx w d r9 off.toInt16] ++ compileJobs (ts ++ ys) := by
            unfold compileJobs; rw [emitJobs.eq_def]; dsimp only; rw [emitJobs_acc_eq]
            simp only [Array.toList_push, List.nil_append]
          have h2 : compileJobs (.expr d (.loadHeap w off) :: ts) = [.ldx w d r9 off.toInt16] ++ compileJobs ts := by
            unfold compileJobs; rw [emitJobs.eq_def]; dsimp only; rw [emitJobs_acc_eq]
            simp only [Array.toList_push, List.nil_append]
          simp only [List.cons_append, h1, h2, ih ts ys (by omega), List.append_assoc]
        | load w b off =>
          have hsz : sizeOf b + 1 ≤ sizeOf (Expr.load w b off) := by simp; omega
          simp only [Job.cost, List.map_cons, List.sum_cons] at hle
          unfold compileJobs; simp only [List.cons_append]
          rw [emitJobs.eq_def]; conv => rhs; arg 1; arg 1; rw [emitJobs.eq_def]
          dsimp only
          exact ih (.expr d b :: .insns [.ldx w d d off.toInt16] :: ts) ys
            (by simp only [Job.cost, List.map_cons, List.sum_cons]; omega)
        | bin op a b =>
          have hsz : sizeOf a + sizeOf b + 1 ≤ sizeOf (Expr.bin op a b) := by simp; omega
          simp only [Job.cost, List.map_cons, List.sum_cons] at hle
          by_cases hbl : ∃ v, b = .lit v
          · obtain ⟨v, rfl⟩ := hbl
            have hvpos : 1 ≤ sizeOf (Expr.lit v) := by simp
            unfold compileJobs; simp only [List.cons_append]
            rw [emitJobs.eq_def]; conv => rhs; arg 1; arg 1; rw [emitJobs.eq_def]
            dsimp only
            split
            · exact ih (.expr d a :: .insns [.alu64Imm op d v.toUInt32.toInt32] :: ts) ys
                (by simp only [Job.cost, List.map_cons, List.sum_cons]; omega)
            · exact ih (.expr d a :: .expr (d + 1) (.lit v) :: .insns [.alu64Reg op d (d + 1)] :: ts) ys
                (by simp only [Job.cost, List.map_cons, List.sum_cons]; omega)
          · have hstepL : compileJobs (.expr d (.bin op a b) :: (ts ++ ys)) =
                compileJobs (.expr d a :: .insns [.stx .b8 fp d (.ofInt (-8 * (d.toNat : Int)))] ::
                  .expr (d + 1) b :: .insns [.ldx .b8 d fp (.ofInt (-8 * (d.toNat : Int))), .alu64Reg op d (d + 1)] :: (ts ++ ys)) := by
              unfold compileJobs; cases b with | lit v => exact False.elim (hbl ⟨v, rfl⟩) | _ => rw [emitJobs.eq_def]
            have hstepR : compileJobs (.expr d (.bin op a b) :: ts) =
                compileJobs (.expr d a :: .insns [.stx .b8 fp d (.ofInt (-8 * (d.toNat : Int)))] ::
                  .expr (d + 1) b :: .insns [.ldx .b8 d fp (.ofInt (-8 * (d.toNat : Int))), .alu64Reg op d (d + 1)] :: ts) := by
              unfold compileJobs; cases b with | lit v => exact False.elim (hbl ⟨v, rfl⟩) | _ => rw [emitJobs.eq_def]
            simp only [List.cons_append] at hstepL ⊢
            rw [hstepL, hstepR]
            exact ih (.expr d a :: .insns [.stx .b8 fp d (.ofInt (-8 * (d.toNat : Int)))] ::
                .expr (d + 1) b :: .insns [.ldx .b8 d fp (.ofInt (-8 * (d.toNat : Int))), .alu64Reg op d (d + 1)] :: ts)
              ys (by simp only [Job.cost, List.map_cons, List.sum_cons]; omega)

theorem compileJobs_append (xs ys : List Job) :
    compileJobs (xs ++ ys) = compileJobs xs ++ compileJobs ys :=
  compileJobs_append_ind ((xs.map Job.cost).sum) xs ys (Nat.le_refl _)

@[simp] theorem compileJobs_nil : compileJobs [] = [] := by
  simp [compileJobs, emitJobs]

@[simp] theorem compileJobs_insns (is : List Insn) : compileJobs [.insns is] = is := by
  simp [compileJobs, emitJobs]

@[simp] theorem compileJobs_expr (d : Reg) (e : Expr) : compileJobs [.expr d e] = Expr.compile d e := rfl

theorem compileJobs_cons (j : Job) (ts : List Job) :
    compileJobs (j :: ts) = compileJobs [j] ++ compileJobs ts :=
  compileJobs_append [j] ts

theorem expr_compile_lit (d : Reg) (v : UInt64) :
    Expr.compile d (.lit v) = loadConstInsns d v := by
  simp [Expr.compile, compileJobs, emitJobs]

theorem expr_compile_heapAddr (d : Reg) (off : UInt16) :
    Expr.compile d (.heapAddr off) =
      if off == 0 then [.alu64Reg .mov d r9]
      else [.alu64Reg .mov d r9, .alu64Imm .add d off.toUInt32.toInt32] := by
  by_cases h : off == 0 <;> simp [Expr.compile, compileJobs, emitJobs, h]

theorem expr_compile_inputAddr (d : Reg) :
    Expr.compile d .inputAddr = [.alu64Reg .mov d r8] := by
  simp [Expr.compile, compileJobs, emitJobs]

theorem expr_compile_loadHeap (d : Reg) (w : MemWidth) (off : UInt16) :
    Expr.compile d (.loadHeap w off) = [.ldx w d r9 off.toInt16] := by
  simp [Expr.compile, compileJobs, emitJobs]

theorem expr_compile_load (d : Reg) (w : MemWidth) (b : Expr) (off : UInt16) :
    Expr.compile d (.load w b off) = Expr.compile d b ++ [.ldx w d d off.toInt16] := by
  have h : compileJobs [.expr d (.load w b off)] =
      compileJobs ([.expr d b] ++ [.insns [.ldx w d d off.toInt16]]) := by
    simp [compileJobs, emitJobs]
  unfold Expr.compile
  rw [h, compileJobs_append, compileJobs_expr, compileJobs_insns]

/-- Exact fast-immediate eligibility test used by `Expr.compile` on `.bin op a (.lit v)`. -/
def isFastBinImm (op : AluOp) (v : UInt64) : Bool :=
  op != .sub && isSigned32 v && (op != .div && op != .mod || v != 0)

theorem expr_compile_bin_lit (d : Reg) (op : AluOp) (a : Expr) (v : UInt64) :
    Expr.compile d (.bin op a (.lit v)) =
      if isFastBinImm op v then
        Expr.compile d a ++ [.alu64Imm op d v.toUInt32.toInt32]
      else
        Expr.compile d a ++ Expr.compile (d + 1) (.lit v) ++ [.alu64Reg op d (d + 1)] := by
  unfold Expr.compile isFastBinImm
  by_cases hc : (op != .sub && isSigned32 v && (op != .div && op != .mod || v != 0)) = true
  · have h : compileJobs [.expr d (.bin op a (.lit v))] =
        compileJobs ([.expr d a] ++ [.insns [.alu64Imm op d v.toUInt32.toInt32]]) := by
      unfold compileJobs; simp [emitJobs, hc]
    simp only [hc, ↓reduceIte]
    rw [h, compileJobs_append, compileJobs_expr, compileJobs_insns]
  · have h : compileJobs [.expr d (.bin op a (.lit v))] =
        compileJobs ([.expr d a] ++ [.expr (d + 1) (.lit v)] ++ [.insns [.alu64Reg op d (d + 1)]]) := by
      unfold compileJobs; simp [emitJobs, hc]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [h, compileJobs_append, compileJobs_append, compileJobs_expr, compileJobs_expr, compileJobs_insns]

theorem expr_compile_bin_nonlit (d : Reg) (op : AluOp) (a b : Expr)
    (hnl : ∀ v, b ≠ .lit v) :
    let pos : Int16 := .ofInt (-8 * (d.toNat : Int))
    Expr.compile d (.bin op a b) =
      Expr.compile d a ++ [.stx .b8 fp d pos] ++ Expr.compile (d + 1) b ++
        [.ldx .b8 d fp pos, .alu64Reg op d (d + 1)] := by
  intro pos
  have h : compileJobs [.expr d (.bin op a b)] =
      compileJobs ([.expr d a] ++ [.insns [.stx .b8 fp d pos]] ++ [.expr (d + 1) b] ++
        [.insns [.ldx .b8 d fp pos, .alu64Reg op d (d + 1)]]) := by
    unfold compileJobs
    cases b with
    | lit v => exact False.elim (hnl v rfl)
    | _ => rw [emitJobs.eq_def]; rfl
  unfold Expr.compile
  rw [h, compileJobs_append, compileJobs_append, compileJobs_append,
      compileJobs_expr, compileJobs_insns, compileJobs_expr, compileJobs_insns]

/-- Highest temporary register written by `Expr.compile dst e` (`dst.toNat ≤ maxTemp dst e`).
    When `maxTemp dst e ≤ 7`, compilation never writes `r8` (`VADDR_INPUT`), `r9` (`VADDR_HEAP`),
    or `fp` (`r10`), and every spill slot `-8 * d'` satisfies `1 ≤ d' ≤ 6` (and `≤ 5` when
    `maxTemp dst e ≤ 6` or `maxSpill dst e ≤ 5`, keeping spills strictly inside `[-40, -8]`,
    disjoint from `compileLeaf`'s `-48, -56, -64` slots). -/
noncomputable def _root_.Smashies.Stm.Expr.maxTemp (dst : Reg) : Expr → Nat
  | .lit _ | .heapAddr _ | .inputAddr | .loadHeap _ _ => dst.toNat
  | .load _ b _ => b.maxTemp dst
  | .bin op a (.lit v) =>
    if isFastBinImm op v then a.maxTemp dst
    else max (a.maxTemp dst) (dst.toNat + 1)
  | .bin _ a b => max (a.maxTemp dst) (b.maxTemp (dst + 1))

noncomputable abbrev _root_.Smashies.Stm.Expr.regBound (dst : Reg) (e : Expr) : Nat := e.maxTemp dst

/-- Highest stack spill index `d'` (`[fp - 8 * d' .. fp - 8 * d' + 8)`) written by `Expr.compile dst e`,
    or `0` if no stack spill occurs. Whenever `e.maxSpill dst ≤ 5` and `1 ≤ dst.toNat`, all spills
    lie inside `[fp - 40, fp)`, disjoint from `compileLeaf`'s `[fp - 64, fp - 40)` slots! -/
noncomputable def _root_.Smashies.Stm.Expr.maxSpill (dst : Reg) : Expr → Nat
  | .lit _ | .heapAddr _ | .inputAddr | .loadHeap _ _ => 0
  | .load _ b _ => b.maxSpill dst
  | .bin _ a (.lit _) => a.maxSpill dst
  | .bin _ a b => max dst.toNat (max (a.maxSpill dst) (b.maxSpill (dst + 1)))

/-- Signed 16-bit offset validity on `.loadHeap` and `.load` (`off < 32768`), ensuring
    `sext16 off.toInt16 == off.toUInt64` in `sBPFv3` `ldx`. -/
noncomputable def _root_.Smashies.Stm.Expr.offsetsValid : Expr → Bool
  | .lit _ | .heapAddr _ | .inputAddr => true
  | .loadHeap _ off => decide (off.toNat < 32768)
  | .load _ b off => decide (off.toNat < 32768) && b.offsetsValid
  | .bin _ a b => a.offsetsValid && b.offsetsValid

theorem dst_le_maxTemp (dst : Reg) (e : Expr) : dst.toNat ≤ e.maxTemp dst := by
  induction e generalizing dst with
  | lit _ | heapAddr _ | inputAddr | loadHeap _ _ => exact Nat.le_refl _
  | load _ b _ ih => exact ih dst
  | bin op a b iha _ =>
    cases b with
    | lit v =>
      simp only [Expr.maxTemp]
      split
      · exact iha dst
      · exact Nat.le_trans (iha dst) (Nat.le_max_left _ _)
    | heapAddr _ | inputAddr | loadHeap _ _ | load _ _ _ | bin _ _ _ =>
      simp only [Expr.maxTemp]
      exact Nat.le_trans (iha dst) (Nat.le_max_left _ _)

theorem maxSpill_lt_maxTemp (dst : Reg) (e : Expr) (hbound : e.maxTemp dst < 255) :
    e.maxSpill dst < e.maxTemp dst + 1 ∧
    (e.maxSpill dst ≠ 0 → dst.toNat ≤ e.maxSpill dst ∧ e.maxSpill dst < e.maxTemp dst) := by
  induction e generalizing dst with
  | lit _ | heapAddr _ | inputAddr | loadHeap _ _ =>
    simp [Expr.maxSpill, Expr.maxTemp]
  | load _ b _ ih => exact ih dst hbound
  | bin op a b iha ihb =>
    by_cases hlit : ∃ v, b = .lit v
    · obtain ⟨v, rfl⟩ := hlit
      simp only [Expr.maxSpill, Expr.maxTemp] at hbound ⊢
      by_cases hf : isFastBinImm op v = true
      · simp only [hf, ↓reduceIte] at hbound ⊢
        exact iha dst hbound
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hbound ⊢
        obtain ⟨h1, h2⟩ := iha dst (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hbound)
        refine ⟨by omega, fun hne => ⟨(h2 hne).1, Nat.lt_of_lt_of_le (h2 hne).2 (Nat.le_max_left _ _)⟩⟩
    · have hms : Expr.maxSpill dst (.bin op a b) =
          max dst.toNat (max (a.maxSpill dst) (b.maxSpill (dst + 1))) := by
        cases b with | lit v => exact False.elim (hlit ⟨v, rfl⟩) | _ => rfl
      have hmt : Expr.maxTemp dst (.bin op a b) =
          max (a.maxTemp dst) (b.maxTemp (dst + 1)) := by
        cases b with | lit v => exact False.elim (hlit ⟨v, rfl⟩) | _ => rfl
      rw [hmt] at hbound
      rw [hms, hmt]
      have hdlt : dst.toNat < 255 :=
        Nat.lt_of_le_of_lt (dst_le_maxTemp dst a) (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hbound)
      have hplus : (dst + 1).toNat = dst.toNat + 1 := by
        change (dst.toNat + 1) % 256 = dst.toNat + 1; omega
      have hbt : dst.toNat + 1 ≤ b.maxTemp (dst + 1) := by
        rw [← hplus]; exact dst_le_maxTemp (dst + 1) b
      obtain ⟨ha1, ha2⟩ := iha dst (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hbound)
      obtain ⟨hb1, hb2⟩ := ihb (dst + 1) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hbound)
      by_cases has : a.maxSpill dst = 0
      · by_cases hbs : b.maxSpill (dst + 1) = 0
        · simp [has, hbs]; omega
        · have ⟨_, hblt⟩ := hb2 hbs; simp [has]; omega
      · have ⟨hale, halt⟩ := ha2 has
        by_cases hbs : b.maxSpill (dst + 1) = 0
        · simp [hbs]; omega
        · have ⟨_, hblt⟩ := hb2 hbs; omega

/-- Whenever `1 ≤ dst.toNat` and `e.regBound dst ≤ 6` (which includes every expression in
    `Test.compileSetup` and `compileLeaf` of bounded depth), `e.maxSpill dst ≤ 5`, so every
    stack spill lies strictly in `[-40, -8]`, disjoint from `compileLeaf`'s `-48, -56, -64`! -/
theorem maxSpill_le_five_of_regBound_le_six (dst : Reg) (e : Expr)
    (hbound : e.regBound dst ≤ 6) :
    e.maxSpill dst ≤ 5 := by
  unfold Expr.regBound at hbound
  obtain ⟨_, h2⟩ := maxSpill_lt_maxTemp dst e (by omega)
  by_cases hs : e.maxSpill dst = 0
  · omega
  · have hlt := (h2 hs).2; omega

theorem maxTemp_boundary_checks :
    Expr.maxTemp r1 (.lit 7) = 1 ∧
    Expr.maxTemp r1 (.bin .sub (.lit 9) (.lit 3)) = 2 ∧
    Expr.maxTemp r1 (.bin .add (.lit 9) (.lit 3)) = 1 ∧
    Expr.maxTemp r1 (.bin .div (.lit 9) (.lit 0)) = 2 ∧
    Expr.maxTemp r1 (.bin .mod (.lit 9) (.lit 0)) = 2 ∧
    Expr.maxTemp r1 (.bin .div (.lit 9) (.lit 3)) = 1 ∧
    Expr.maxTemp r1 (.bin .mod (.lit 9) (.lit 3)) = 1 ∧
    Expr.maxTemp r1 (.bin .add (.lit 9) (.lit 0x100000000)) = 2 ∧
    Expr.maxTemp r2 (.bin .add .inputAddr (.bin .add .inputAddr .inputAddr)) = 4 ∧
    Expr.maxSpill r2 (.bin .add .inputAddr (.bin .add .inputAddr .inputAddr)) = 3 ∧
    Expr.offsetsValid (.loadHeap .b8 32767) = true ∧
    Expr.offsetsValid (.loadHeap .b8 32768) = false ∧
    Expr.offsetsValid (.load .b8 .inputAddr 32767) = true ∧
    Expr.offsetsValid (.load .b8 .inputAddr 32768) = false ∧
    Expr.offsetsValid (.bin .add (.loadHeap .b8 16) (.load .b8 .inputAddr 32768)) = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3. Multi-Step `sBPFv3` Execution (`runSteps` → `runVm`), `expr_compile_exec_sound` & `test_compileSetup_sound` -/

abbrev flatLen (is : List Insn) : Nat := (flatInsns is).length

theorem flatInsns_append (a b : List Insn) :
    flatInsns (a ++ b) = flatInsns a ++ flatInsns b := by
  simp [flatInsns, List.flatMap_append]

theorem flatLen_append (a b : List Insn) :
    flatLen (a ++ b) = flatLen a + flatLen b := by
  simp [flatLen, flatInsns_append]

/-- Contiguous instruction slots `s` placed in `slots` starting at `pc`. -/
def SlotsAt (slots : Array (Option Insn)) (pc : Nat) (s : List (Option Insn)) : Prop :=
  ∀ k (hk : k < s.length), slots[pc + k]? = some s[k]

theorem slotsAt_append (slots : Array (Option Insn)) (pc : Nat) (a b : List (Option Insn)) :
    SlotsAt slots pc (a ++ b) ↔ SlotsAt slots pc a ∧ SlotsAt slots (pc + a.length) b := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have hk' : k < (a ++ b).length := by simp; omega
      have h1 := h k hk'
      rw [List.getElem_append_left hk] at h1
      exact h1
    · have hk' : a.length + k < (a ++ b).length := by simp; omega
      have h1 := h (a.length + k) hk'
      rw [List.getElem_append_right (Nat.le_add_right _ _)] at h1
      simp only [Nat.add_sub_cancel_left] at h1
      rw [show pc + a.length + k = pc + (a.length + k) by omega]
      exact h1
  · rintro ⟨ha, hb⟩ k hk
    simp only [List.length_append] at hk
    by_cases hka : k < a.length
    · rw [List.getElem_append_left hka]
      exact ha k hka
    · have hge : a.length ≤ k := by omega
      have hkb : k - a.length < b.length := by omega
      rw [List.getElem_append_right hge]
      have h1 := hb (k - a.length) hkb
      rwa [show pc + a.length + (k - a.length) = pc + k by omega] at h1

theorem slotsAt_singleton (slots : Array (Option Insn)) (pc : Nat) (x : Option Insn) :
    SlotsAt slots pc [x] ↔ slots[pc]? = some x := by
  constructor
  · intro h; simpa using h 0 (by simp)
  · intro h k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simpa using h

/-- Execute exact `n` non-halting, non-faulting `stepInsn` transitions. -/
noncomputable def runSteps (slots : Array (Option Insn)) (env : HostEnv) : Nat → VmState → Option VmState
  | 0, st => some st
  | n + 1, st =>
    match stepInsn slots env st with
    | .next st' => runSteps slots env n st'
    | _ => none

@[simp] theorem runSteps_zero (slots : Array (Option Insn)) (env : HostEnv) (st : VmState) :
    runSteps slots env 0 st = some st := rfl

theorem runSteps_one (slots : Array (Option Insn)) (env : HostEnv) (st st' : VmState)
    (h : stepInsn slots env st = .next st') :
    runSteps slots env 1 st = some st' := by
  simp [runSteps, h]

theorem runSteps_add (slots : Array (Option Insn)) (env : HostEnv)
    {n1 n2 : Nat} {s0 s1 s2 : VmState}
    (h1 : runSteps slots env n1 s0 = some s1)
    (h2 : runSteps slots env n2 s1 = some s2) :
    runSteps slots env (n1 + n2) s0 = some s2 := by
  induction n1 generalizing s0 with
  | zero =>
    simp at h1; subst h1; simpa using h2
  | succ n ih =>
    simp only [runSteps] at h1
    cases hs : stepInsn slots env s0 <;> simp [hs] at h1
    rw [Nat.succ_add]
    simp only [runSteps, hs]
    exact ih h1

theorem runVm_of_runSteps (slots : Array (Option Insn)) (env : HostEnv)
    {n fuel : Nat} {s0 s1 : VmState} {out : StepOutcome}
    (hsteps : runSteps slots env n s0 = some s1)
    (hrest : runVm slots env fuel s1 = out) :
    runVm slots env (n + fuel) s0 = out := by
  induction n generalizing s0 with
  | zero =>
    simp at hsteps; subst hsteps; simpa using hrest
  | succ k ih =>
    simp only [runSteps] at hsteps
    cases hs : stepInsn slots env s0 <;> simp [hs] at hsteps
    rw [Nat.succ_add]
    simp only [runVm, hs]
    exact ih hsteps

/-- Stack frame and base-register invariant maintained throughout `Expr.compile`, `Test.compileSetup`,
    and `Stm.compile`. -/
def ExprFrameInv (frameBase : UInt64) (st : VmState) : Prop :=
  st.regs.size = 11 ∧
  st.regs[8]! = VADDR_INPUT ∧
  st.regs[9]! = VADDR_HEAP ∧
  st.regs[10]! = frameBase ∧
  RegionsDisjoint st.mem ∧
  VADDR_STACK.toNat + 64 ≤ frameBase.toNat ∧
  frameBase.toNat ≤ VADDR_STACK.toNat + st.mem.stack.size ∧
  frameBase.toNat + 8 < 2^64

private theorem stepInsn_lddw (slots : Array (Option Insn)) (env : HostEnv)
    (dst : Reg) (imm64 : UInt64) (st : VmState)
    (hcu : 1 ≤ st.cuLeft) (hrsz : st.regs.size = 11) (hdst : dst.toNat < 10)
    (hpc : slots[st.pc]? = some (some (.lddw dst imm64))) :
    stepInsn slots env st = .next
      { st with regs := st.regs.set! dst.toNat imm64, pc := st.pc + 2, cuLeft := st.cuLeft - 1 } := by
  have h1 : (st.cuLeft == 0 || st.regs.size != 11) = false := by
    apply Bool.eq_false_iff.mpr; intro h
    rcases (Bool.or_eq_true _ _).mp h with hc | hr
    · have := beq_iff_eq.mp hc; omega
    · simp [hrsz] at hr
  have h2 : ¬ (dst.toNat ≥ 10) := by omega
  unfold stepInsn
  simp only [h1, Bool.false_eq_true, ↓reduceIte, hpc, h2]

private theorem stepInsn_ldx (slots : Array (Option Insn)) (env : HostEnv)
    (w : MemWidth) (dst src : Reg) (off : Int16) (v : UInt64) (st : VmState)
    (hcu : 1 ≤ st.cuLeft) (hrsz : st.regs.size = 11)
    (hdst : dst.toNat < 10) (hsrc : src.toNat < 11)
    (hpc : slots[st.pc]? = some (some (.ldx w dst src off)))
    (hload : st.mem.loadWord? w (st.regs[src.toNat]! + sext16 off) = some v) :
    stepInsn slots env st = .next
      { st with regs := st.regs.set! dst.toNat v, pc := st.pc + 1, cuLeft := st.cuLeft - 1 } := by
  have h1 : (st.cuLeft == 0 || st.regs.size != 11) = false := by
    apply Bool.eq_false_iff.mpr; intro h
    rcases (Bool.or_eq_true _ _).mp h with hc | hr
    · have := beq_iff_eq.mp hc; omega
    · simp [hrsz] at hr
  have h2 : (decide (dst.toNat ≥ 10) || decide (src.toNat ≥ 11)) = false := by
    apply Bool.eq_false_iff.mpr; intro h
    rcases (Bool.or_eq_true _ _).mp h with hc | hr <;> (have := of_decide_eq_true ‹_›; omega)
  unfold stepInsn
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, hpc, hload]

private theorem stepInsn_stx (slots : Array (Option Insn)) (env : HostEnv)
    (w : MemWidth) (dst src : Reg) (off : Int16) (m' : GuestMem) (st : VmState)
    (hcu : 1 ≤ st.cuLeft) (hrsz : st.regs.size = 11)
    (hdst : dst.toNat < 11) (hsrc : src.toNat < 11)
    (hpc : slots[st.pc]? = some (some (.stx w dst src off)))
    (hstore : st.mem.storeWord? w (st.regs[dst.toNat]! + sext16 off) st.regs[src.toNat]! = some m') :
    stepInsn slots env st = .next
      { st with mem := m', pc := st.pc + 1, cuLeft := st.cuLeft - 1 } := by
  have h1 : (st.cuLeft == 0 || st.regs.size != 11) = false := by
    apply Bool.eq_false_iff.mpr; intro h
    rcases (Bool.or_eq_true _ _).mp h with hc | hr
    · have := beq_iff_eq.mp hc; omega
    · simp [hrsz] at hr
  have h2 : (decide (dst.toNat ≥ 11) || decide (src.toNat ≥ 11)) = false := by
    apply Bool.eq_false_iff.mpr; intro h
    rcases (Bool.or_eq_true _ _).mp h with hc | hr <;> (have := of_decide_eq_true ‹_›; omega)
  unfold stepInsn
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, hpc, hstore]

private theorem stepInsn_alu64Imm (slots : Array (Option Insn)) (env : HostEnv)
    (op : AluOp) (dst : Reg) (imm : Int32) (v : UInt64) (st : VmState)
    (hcu : 1 ≤ st.cuLeft) (hrsz : st.regs.size = 11) (hdst : dst.toNat < 10)
    (hpc : slots[st.pc]? = some (some (.alu64Imm op dst imm)))
    (halu : evalAlu64 op st.regs[dst.toNat]! (sext32 imm) = some v) :
    stepInsn slots env st = .next
      { st with regs := st.regs.set! dst.toNat v, pc := st.pc + 1, cuLeft := st.cuLeft - 1 } := by
  have h1 : (st.cuLeft == 0 || st.regs.size != 11) = false := by
    apply Bool.eq_false_iff.mpr; intro h
    rcases (Bool.or_eq_true _ _).mp h with hc | hr
    · have := beq_iff_eq.mp hc; omega
    · simp [hrsz] at hr
  have h2 : ¬ (dst.toNat ≥ 10) := by omega
  unfold stepInsn
  simp only [h1, Bool.false_eq_true, ↓reduceIte, hpc, h2, halu]

private theorem stepInsn_alu64Reg (slots : Array (Option Insn)) (env : HostEnv)
    (op : AluOp) (dst src : Reg) (v : UInt64) (st : VmState)
    (hcu : 1 ≤ st.cuLeft) (hrsz : st.regs.size = 11)
    (hdst : dst.toNat < 10) (hsrc : src.toNat < 11)
    (hpc : slots[st.pc]? = some (some (.alu64Reg op dst src)))
    (halu : evalAlu64 op st.regs[dst.toNat]! st.regs[src.toNat]! = some v) :
    stepInsn slots env st = .next
      { st with regs := st.regs.set! dst.toNat v, pc := st.pc + 1, cuLeft := st.cuLeft - 1 } := by
  have h1 : (st.cuLeft == 0 || st.regs.size != 11) = false := by
    apply Bool.eq_false_iff.mpr; intro h
    rcases (Bool.or_eq_true _ _).mp h with hc | hr
    · have := beq_iff_eq.mp hc; omega
    · simp [hrsz] at hr
  have h2 : (decide (dst.toNat ≥ 10) || decide (src.toNat ≥ 11)) = false := by
    apply Bool.eq_false_iff.mpr; intro h
    rcases (Bool.or_eq_true _ _).mp h with hc | hr <;> (have := of_decide_eq_true ‹_›; omega)
  unfold stepInsn
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, hpc, halu]

private theorem loadConstInsns_exec_sound (slots : Array (Option Insn)) (env : HostEnv)
    (dst : Reg) (v : UInt64) (frameBase : UInt64) (st : VmState)
    (hinv : ExprFrameInv frameBase st)
    (hd1 : 1 ≤ dst.toNat) (hd7 : dst.toNat ≤ 7)
    (hcode : SlotsAt slots st.pc (flatInsns (loadConstInsns dst v)))
    (hcu : (loadConstInsns dst v).length ≤ st.cuLeft) :
    ∃ st' : VmState,
      runSteps slots env (loadConstInsns dst v).length st = some st' ∧
      ExprFrameInv frameBase st' ∧
      st'.pc = st.pc + flatLen (loadConstInsns dst v) ∧
      st'.cuLeft = st.cuLeft - (loadConstInsns dst v).length ∧
      st'.frames = st.frames ∧
      st'.mem = st.mem ∧
      st'.regs[dst.toNat]! = v ∧
      (∀ r, r ≠ dst.toNat → st'.regs[r]! = st.regs[r]!) := by
  obtain ⟨hrsz, hr8, hr9, hr10, hdisj, hfb1, hfb2, hfb3⟩ := hinv
  unfold loadConstInsns at *
  by_cases hs : isSigned32 v = true
  · simp only [hs, ↓reduceIte, List.length_singleton] at hcode hcu ⊢
    have hpc : slots[st.pc]? = some (some (.alu64Imm .mov dst v.toUInt32.toInt32)) :=
      (slotsAt_singleton _ _ _).mp hcode
    have hcu0 : (st.cuLeft == 0) = false := by
      apply Bool.eq_false_iff.mpr; intro h; have := beq_iff_eq.mp h; omega
    have hrszB : (st.regs.size != 11) = false := by simp [hrsz]
    have hd10 : ¬ (dst.toNat ≥ 10) := by omega
    have hstep : stepInsn slots env st = .next
        { st with regs := st.regs.set! dst.toNat v, pc := st.pc + 1, cuLeft := st.cuLeft - 1 } := by
      simp [stepInsn, hcu0, hrszB, hpc, hd10, evalAlu64, sext32_isSigned32 v hs]
    refine ⟨_, runSteps_one _ _ _ _ hstep, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · refine ⟨by simp [hrsz], ?_, ?_, ?_, hdisj, hfb1, hfb2, hfb3⟩
      · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 8 by omega, hr8]
      · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 9 by omega, hr9]
      · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 10 by omega, hr10]
    · simp only [array_getElem!_set!_any, hrsz, show dst.toNat < 11 by omega]; simp
    · intro r hr; simp only [array_getElem!_set!_any]; simp [hr.symm]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.length_singleton] at hcode hcu ⊢
    have hpc : slots[st.pc]? = some (some (.lddw dst v)) := by
      simpa [flatInsns, insnSlots] using hcode 0 (by simp [flatInsns, insnSlots])
    have hcu0 : (st.cuLeft == 0) = false := by
      apply Bool.eq_false_iff.mpr; intro h; have := beq_iff_eq.mp h; omega
    have hrszB : (st.regs.size != 11) = false := by simp [hrsz]
    have hd10 : ¬ (dst.toNat ≥ 10) := by omega
    have hstep : stepInsn slots env st = .next
        { st with regs := st.regs.set! dst.toNat v, pc := st.pc + 2, cuLeft := st.cuLeft - 1 } := by
      simp [stepInsn, hcu0, hrszB, hpc, hd10]
    refine ⟨_, runSteps_one _ _ _ _ hstep, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · refine ⟨by simp [hrsz], ?_, ?_, ?_, hdisj, hfb1, hfb2, hfb3⟩
      · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 8 by omega, hr8]
      · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 9 by omega, hr9]
      · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 10 by omega, hr10]
    · simp only [array_getElem!_set!_any, hrsz, show dst.toNat < 11 by omega]; simp
    · intro r hr; simp only [array_getElem!_set!_any]; simp [hr.symm]

/-- Contract of `expr_compile_exec_sound` packaged so each constructor proof is modular. -/
def ExprCompilePost (slots : Array (Option Insn)) (env : HostEnv)
    (e : Expr) (dst : Reg) (frameBase v : UInt64) (st : VmState) : Prop :=
  ∃ st' : VmState,
    runSteps slots env (Expr.compile dst e).length st = some st' ∧
    ExprFrameInv frameBase st' ∧
    st'.pc = st.pc + flatLen (Expr.compile dst e) ∧
    st'.cuLeft = st.cuLeft - (Expr.compile dst e).length ∧
    st'.frames = st.frames ∧
    st'.regs[dst.toNat]! = v ∧
    st'.mem.input = st.mem.input ∧
    st'.mem.heap = st.mem.heap ∧
    st'.mem.rodata = st.mem.rodata ∧
    st'.mem.stack.size = st.mem.stack.size ∧
    st'.regs[8]! = VADDR_INPUT ∧
    st'.regs[9]! = VADDR_HEAP ∧
    st'.regs[10]! = frameBase ∧
    (∀ r, r < dst.toNat → st'.regs[r]! = st.regs[r]!) ∧
    (∀ r, e.regBound dst < r → st'.regs[r]! = st.regs[r]!) ∧
    (∀ idx,
      (e.maxSpill dst = 0 ∨
        idx < (frameBase.toNat - VADDR_STACK.toNat) - 8 * e.maxSpill dst ∨
        (frameBase.toNat - VADDR_STACK.toNat) - 8 * dst.toNat + 8 ≤ idx) →
      st'.mem.stack.get! idx = st.mem.stack.get! idx)

private theorem expr_compile_lit_post (slots : Array (Option Insn)) (env : HostEnv)
    (x : UInt64) (dst : Reg) (frameBase v : UInt64) (st : VmState)
    (hinv : ExprFrameInv frameBase st) (hd1 : 1 ≤ dst.toNat)
    (hreg : (Expr.lit x).regBound dst ≤ 7)
    (heval : (Expr.lit x).eval? (withoutStack st.mem) = some v)
    (hcode : SlotsAt slots st.pc (flatInsns (Expr.compile dst (.lit x))))
    (hcu : (Expr.compile dst (.lit x)).length ≤ st.cuLeft) :
    ExprCompilePost slots env (.lit x) dst frameBase v st := by
  simp only [expr_eval?_lit, Option.some.injEq] at heval; subst heval
  rw [expr_compile_lit] at hcode hcu; unfold ExprCompilePost; rw [expr_compile_lit]
  have hd7 : dst.toNat ≤ 7 := Nat.le_trans (dst_le_maxTemp dst (.lit x)) hreg
  obtain ⟨st', hrun, hinv', hpc', hcu', hfr', hmem', hrdst, hrother⟩ :=
    loadConstInsns_exec_sound slots env dst x frameBase st hinv hd1 hd7 hcode hcu
  exact ⟨st', hrun, hinv', hpc', hcu', hfr', hrdst,
    by rw [hmem'], by rw [hmem'], by rw [hmem'], by rw [hmem'],
    hinv'.2.1, hinv'.2.2.1, hinv'.2.2.2.1,
    fun r hr => hrother r (by omega),
    fun r hr => hrother r (by simp [Expr.regBound, Expr.maxTemp] at hr; omega),
    fun idx _ => by rw [hmem']⟩

private theorem expr_compile_heapAddr_post (slots : Array (Option Insn)) (env : HostEnv)
    (off : UInt16) (dst : Reg) (frameBase v : UInt64) (st : VmState)
    (hinv : ExprFrameInv frameBase st) (hd1 : 1 ≤ dst.toNat)
    (hreg : (Expr.heapAddr off).regBound dst ≤ 7)
    (heval : (Expr.heapAddr off).eval? (withoutStack st.mem) = some v)
    (hcode : SlotsAt slots st.pc (flatInsns (Expr.compile dst (.heapAddr off))))
    (hcu : (Expr.compile dst (.heapAddr off)).length ≤ st.cuLeft) :
    ExprCompilePost slots env (.heapAddr off) dst frameBase v st := by
  simp only [expr_eval?_heapAddr, Option.some.injEq] at heval; subst heval
  obtain ⟨hrsz, hr8, hr9, hr10, hdisj, hfb1, hfb2, hfb3⟩ := hinv
  have hd7 : dst.toNat ≤ 7 := Nat.le_trans (dst_le_maxTemp dst (.heapAddr off)) hreg
  unfold ExprCompilePost; rw [expr_compile_heapAddr] at hcode hcu ⊢
  by_cases hoff0 : off == 0
  · have ho0 : off.toUInt64 = 0 := by have : off = 0 := beq_iff_eq.mp hoff0; subst this; rfl
    simp only [hoff0, ↓reduceIte, List.length_singleton] at hcode hcu ⊢
    have hpc0 : slots[st.pc]? = some (some (.alu64Reg .mov dst r9)) := (slotsAt_singleton _ _ _).mp hcode
    have hstep : stepInsn slots env st = .next
        { st with regs := st.regs.set! dst.toNat VADDR_HEAP, pc := st.pc + 1, cuLeft := st.cuLeft - 1 } :=
      stepInsn_alu64Reg slots env .mov dst r9 VADDR_HEAP st hcu hrsz (by omega) (by decide) hpc0
        (by simp [evalAlu64, show r9.toNat = 9 from rfl, hr9])
    refine ⟨_, runSteps_one _ _ _ _ hstep, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
      ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
    · refine ⟨by simp [hrsz], ?_, ?_, ?_, hdisj, hfb1, hfb2, hfb3⟩
      · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 8 by omega, hr8]
      · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 9 by omega, hr9]
      · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 10 by omega, hr10]
    · rw [ho0, UInt64.add_zero]; simp only [array_getElem!_set!_any, hrsz, show dst.toNat < 11 by omega]; simp
    · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 8 by omega, hr8]
    · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 9 by omega, hr9]
    · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 10 by omega, hr10]
    · intro r hr; simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ r by omega]
    · intro r hr; simp [Expr.regBound, Expr.maxTemp] at hr
      simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ r by omega]
  · simp only [hoff0, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hcode hcu ⊢
    have hpc0 : slots[st.pc]? = some (some (.alu64Reg .mov dst r9)) := by
      simpa [flatInsns, insnSlots] using hcode 0 (by simp [flatInsns, insnSlots])
    have hpc1 : slots[st.pc + 1]? = some (some (.alu64Imm .add dst off.toUInt32.toInt32)) := by
      simpa [flatInsns, insnSlots] using hcode 1 (by simp [flatInsns, insnSlots])
    let st1 : VmState :=
      { st with regs := st.regs.set! dst.toNat VADDR_HEAP, pc := st.pc + 1, cuLeft := st.cuLeft - 1 }
    have hstep1 : stepInsn slots env st = .next st1 :=
      stepInsn_alu64Reg slots env .mov dst r9 VADDR_HEAP st (by omega) hrsz (by omega) (by decide) hpc0
        (by simp [evalAlu64, show r9.toNat = 9 from rfl, hr9])
    have hr1dst : st1.regs[dst.toNat]! = VADDR_HEAP := by
      dsimp only [st1]; simp only [array_getElem!_set!_any, hrsz, show dst.toNat < 11 by omega]; simp
    let st2 : VmState :=
      { st1 with regs := st1.regs.set! dst.toNat (VADDR_HEAP + off.toUInt64),
                 pc := st.pc + 2, cuLeft := st.cuLeft - 2 }
    have hstep2 : stepInsn slots env st1 = .next st2 :=
      stepInsn_alu64Imm slots env .add dst off.toUInt32.toInt32 (VADDR_HEAP + off.toUInt64) st1
        (by dsimp [st1]; omega) (by dsimp [st1]; simp [hrsz]) (by omega) hpc1
        (by simp [evalAlu64, hr1dst, sext32_u16])
    have hrun2 : runSteps slots env 2 st = some st2 := by
      simpa using runSteps_add slots env (runSteps_one _ _ _ _ hstep1) (runSteps_one _ _ _ _ hstep2)
    have hreg2 : ∀ r, st2.regs[r]! = if dst.toNat = r then VADDR_HEAP + off.toUInt64 else st.regs[r]! := by
      intro r; dsimp only [st2, st1]
      have hsz1 : (st.regs.set! dst.toNat VADDR_HEAP).size = 11 := by simp [hrsz]
      simp only [array_getElem!_set!_any, hsz1, hrsz, show dst.toNat < 11 by omega]
      by_cases he : dst.toNat = r <;> simp [he]
    refine ⟨st2, hrun2, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
      ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
    · refine ⟨by dsimp [st2, st1]; simp [hrsz], ?_, ?_, ?_, hdisj, hfb1, hfb2, hfb3⟩
      · rw [hreg2 8]; simp [show dst.toNat ≠ 8 by omega, hr8]
      · rw [hreg2 9]; simp [show dst.toNat ≠ 9 by omega, hr9]
      · rw [hreg2 10]; simp [show dst.toNat ≠ 10 by omega, hr10]
    · rw [hreg2 dst.toNat]; simp
    · rw [hreg2 8]; simp [show dst.toNat ≠ 8 by omega, hr8]
    · rw [hreg2 9]; simp [show dst.toNat ≠ 9 by omega, hr9]
    · rw [hreg2 10]; simp [show dst.toNat ≠ 10 by omega, hr10]
    · intro r hr; rw [hreg2 r]; simp [show dst.toNat ≠ r by omega]
    · intro r hr; simp [Expr.regBound, Expr.maxTemp] at hr; rw [hreg2 r]; simp [show dst.toNat ≠ r by omega]

private theorem expr_compile_inputAddr_post (slots : Array (Option Insn)) (env : HostEnv)
    (dst : Reg) (frameBase v : UInt64) (st : VmState)
    (hinv : ExprFrameInv frameBase st) (_hd1 : 1 ≤ dst.toNat)
    (hreg : Expr.inputAddr.regBound dst ≤ 7)
    (heval : Expr.inputAddr.eval? (withoutStack st.mem) = some v)
    (hcode : SlotsAt slots st.pc (flatInsns (Expr.compile dst .inputAddr)))
    (hcu : (Expr.compile dst .inputAddr).length ≤ st.cuLeft) :
    ExprCompilePost slots env .inputAddr dst frameBase v st := by
  simp only [expr_eval?_inputAddr, Option.some.injEq] at heval; subst heval
  obtain ⟨hrsz, hr8, hr9, hr10, hdisj, hfb1, hfb2, hfb3⟩ := hinv
  have hd7 : dst.toNat ≤ 7 := Nat.le_trans (dst_le_maxTemp dst .inputAddr) hreg
  unfold ExprCompilePost; rw [expr_compile_inputAddr] at hcode hcu ⊢
  simp only [List.length_singleton] at hcu
  have hpc0 : slots[st.pc]? = some (some (.alu64Reg .mov dst r8)) := (slotsAt_singleton _ _ _).mp hcode
  have hstep : stepInsn slots env st = .next
      { st with regs := st.regs.set! dst.toNat VADDR_INPUT, pc := st.pc + 1, cuLeft := st.cuLeft - 1 } :=
    stepInsn_alu64Reg slots env .mov dst r8 VADDR_INPUT st hcu hrsz (by omega) (by decide) hpc0
      (by simp [evalAlu64, show r8.toNat = 8 from rfl, hr8])
  refine ⟨_, runSteps_one _ _ _ _ hstep, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
  · refine ⟨by simp [hrsz], ?_, ?_, ?_, hdisj, hfb1, hfb2, hfb3⟩
    · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 8 by omega, hr8]
    · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 9 by omega, hr9]
    · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 10 by omega, hr10]
  · simp only [array_getElem!_set!_any, hrsz, show dst.toNat < 11 by omega]; simp
  · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 8 by omega, hr8]
  · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 9 by omega, hr9]
  · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 10 by omega, hr10]
  · intro r hr; simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ r by omega]
  · intro r hr; simp [Expr.regBound, Expr.maxTemp] at hr
    simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ r by omega]

private theorem expr_compile_loadHeap_post (slots : Array (Option Insn)) (env : HostEnv)
    (w : MemWidth) (off : UInt16) (dst : Reg) (frameBase v : UInt64) (st : VmState)
    (hinv : ExprFrameInv frameBase st) (_hd1 : 1 ≤ dst.toNat)
    (hreg : (Expr.loadHeap w off).regBound dst ≤ 7)
    (hoff : (Expr.loadHeap w off).offsetsValid = true)
    (heval : (Expr.loadHeap w off).eval? (withoutStack st.mem) = some v)
    (hcode : SlotsAt slots st.pc (flatInsns (Expr.compile dst (.loadHeap w off))))
    (hcu : (Expr.compile dst (.loadHeap w off)).length ≤ st.cuLeft) :
    ExprCompilePost slots env (.loadHeap w off) dst frameBase v st := by
  simp only [expr_eval?_loadHeap] at heval
  simp only [Expr.offsetsValid, decide_eq_true_eq] at hoff
  obtain ⟨hrsz, hr8, hr9, hr10, hdisj, hfb1, hfb2, hfb3⟩ := hinv
  have hd7 : dst.toNat ≤ 7 := Nat.le_trans (dst_le_maxTemp dst (.loadHeap w off)) hreg
  have hload : st.mem.loadWord? w (VADDR_HEAP + off.toUInt64) = some v :=
    loadWord?_withoutStack_to_stack st.mem st.mem.stack w _ v hdisj.1 hdisj.2.1 heval
  unfold ExprCompilePost; rw [expr_compile_loadHeap] at hcode hcu ⊢
  simp only [List.length_singleton] at hcu
  have hpc0 : slots[st.pc]? = some (some (.ldx w dst r9 off.toInt16)) := (slotsAt_singleton _ _ _).mp hcode
  have hstep : stepInsn slots env st = .next
      { st with regs := st.regs.set! dst.toNat v, pc := st.pc + 1, cuLeft := st.cuLeft - 1 } :=
    stepInsn_ldx slots env w dst r9 off.toInt16 v st hcu hrsz (by omega) (by decide) hpc0
      (by rw [show r9.toNat = 9 from rfl, hr9, sext16_u16_of_lt off hoff]; exact hload)
  refine ⟨_, runSteps_one _ _ _ _ hstep, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
  · refine ⟨by simp [hrsz], ?_, ?_, ?_, hdisj, hfb1, hfb2, hfb3⟩
    · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 8 by omega, hr8]
    · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 9 by omega, hr9]
    · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 10 by omega, hr10]
  · simp only [array_getElem!_set!_any, hrsz, show dst.toNat < 11 by omega]; simp
  · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 8 by omega, hr8]
  · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 9 by omega, hr9]
  · simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 10 by omega, hr10]
  · intro r hr; simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ r by omega]
  · intro r hr; simp [Expr.regBound, Expr.maxTemp] at hr
    simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ r by omega]

private theorem expr_compile_load_post (slots : Array (Option Insn)) (env : HostEnv)
    (w : MemWidth) (b : Expr) (off : UInt16) (dst : Reg) (frameBase v : UInt64) (st : VmState)
    (ih : ∀ dst v st, ExprFrameInv frameBase st → 1 ≤ dst.toNat → b.regBound dst ≤ 7 →
      b.maxSpill dst ≤ 5 → b.offsetsValid = true → b.eval? (withoutStack st.mem) = some v →
      SlotsAt slots st.pc (flatInsns (Expr.compile dst b)) →
      (Expr.compile dst b).length ≤ st.cuLeft → ExprCompilePost slots env b dst frameBase v st)
    (hinv : ExprFrameInv frameBase st) (hd1 : 1 ≤ dst.toNat)
    (hreg : (Expr.load w b off).regBound dst ≤ 7)
    (hspill : (Expr.load w b off).maxSpill dst ≤ 5)
    (hoff : (Expr.load w b off).offsetsValid = true)
    (heval : (Expr.load w b off).eval? (withoutStack st.mem) = some v)
    (hcode : SlotsAt slots st.pc (flatInsns (Expr.compile dst (.load w b off))))
    (hcu : (Expr.compile dst (.load w b off)).length ≤ st.cuLeft) :
    ExprCompilePost slots env (.load w b off) dst frameBase v st := by
  simp only [expr_eval?_load, Option.bind] at heval
  cases hb : b.eval? (withoutStack st.mem) <;> simp [hb] at heval
  rename_i vb
  simp only [Expr.offsetsValid, Bool.and_eq_true, decide_eq_true_eq] at hoff
  unfold ExprCompilePost; rw [expr_compile_load] at hcode hcu ⊢
  rw [flatInsns_append, slotsAt_append] at hcode
  simp only [List.length_append, List.length_singleton] at hcu ⊢
  have hd7 : dst.toNat ≤ 7 := Nat.le_trans (dst_le_maxTemp dst (.load w b off)) hreg
  obtain ⟨st1, hrun1, hinv1, hpc1, hcu1, hfr1, hrdst1, hinp1, hhp1, hro1, hssz1,
    hr8_1, hr9_1, hr10_1, hrlt1, hrgt1, hstk1⟩ :=
    ih dst vb st hinv hd1 hreg hspill hoff.2 hb hcode.1 (by omega)
  have hpcLdx : slots[st1.pc]? = some (some (.ldx w dst dst off.toInt16)) := by
    rw [hpc1]; exact (slotsAt_singleton _ _ _).mp hcode.2
  have hwsEq : withoutStack st1.mem = withoutStack st.mem := by simp only [withoutStack, hinp1, hhp1, hro1]
  have hload1 : st1.mem.loadWord? w (vb + off.toUInt64) = some v := by
    rw [← hwsEq] at heval
    exact loadWord?_withoutStack_to_stack st1.mem st1.mem.stack w _ v hinv1.2.2.2.2.1.1 hinv1.2.2.2.2.1.2.1 heval
  let st2 : VmState :=
    { st1 with regs := st1.regs.set! dst.toNat v, pc := st1.pc + 1, cuLeft := st1.cuLeft - 1 }
  have hstep2 : stepInsn slots env st1 = .next st2 :=
    stepInsn_ldx slots env w dst dst off.toInt16 v st1 (by omega) hinv1.1 (by omega) (by omega) hpcLdx
      (by rw [hrdst1, sext16_u16_of_lt off hoff.1]; exact hload1)
  refine ⟨st2, runSteps_add slots env hrun1 (runSteps_one _ _ _ _ hstep2),
    ?_, by dsimp [st2]; rw [hpc1, flatLen_append]; rfl,
    by dsimp [st2]; omega, hfr1, ?_, hinp1, hhp1, hro1, hssz1,
    ?_, ?_, ?_, ?_, ?_, hstk1⟩
  · refine ⟨by dsimp [st2]; simp [hinv1.1], ?_, ?_, ?_,
      hinv1.2.2.2.2.1, hinv1.2.2.2.2.2.1, hinv1.2.2.2.2.2.2.1, hinv1.2.2.2.2.2.2.2⟩
    · dsimp only [st2]; simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 8 by omega, hr8_1]
    · dsimp only [st2]; simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 9 by omega, hr9_1]
    · dsimp only [st2]; simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 10 by omega, hr10_1]
  · dsimp only [st2]; simp only [array_getElem!_set!_any, hinv1.1, show dst.toNat < 11 by omega]; simp
  · dsimp only [st2]; simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 8 by omega, hr8_1]
  · dsimp only [st2]; simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 9 by omega, hr9_1]
  · dsimp only [st2]; simp only [array_getElem!_set!_any]; simp [show dst.toNat ≠ 10 by omega, hr10_1]
  · intro r hr; dsimp only [st2]; simp only [array_getElem!_set!_any]
    simp [show dst.toNat ≠ r by omega, hrlt1 r hr]
  · intro r hr
    have hdlt : dst.toNat ≤ Expr.regBound dst (.load w b off) := dst_le_maxTemp dst (.load w b off)
    dsimp only [st2]; simp only [array_getElem!_set!_any]
    simp [show dst.toNat ≠ r by omega, hrgt1 r hr]

private theorem exprFrameInv_set_reg (frameBase : UInt64) (st : VmState) (d : Nat) (v : UInt64)
    (hinv : ExprFrameInv frameBase st) (hd : d ≤ 7) :
    let st' := { st with regs := st.regs.set! d v, pc := st.pc + 1, cuLeft := st.cuLeft - 1 }
    ExprFrameInv frameBase st' ∧
    st'.regs[d]! = v ∧
    st'.regs[8]! = VADDR_INPUT ∧
    st'.regs[9]! = VADDR_HEAP ∧
    st'.regs[10]! = frameBase ∧
    (∀ r, r ≠ d → st'.regs[r]! = st.regs[r]!) := by
  obtain ⟨hrsz, hr8, hr9, hr10, hdisj, hfb1, hfb2, hfb3⟩ := hinv
  have hget : ∀ r, (st.regs.set! d v)[r]! = if d = r then v else st.regs[r]! := by
    intro r; simp only [array_getElem!_set!_any, hrsz, show d < 11 by omega]
    by_cases he : d = r <;> simp [he]
  refine ⟨⟨by simp [hrsz], ?_, ?_, ?_, hdisj, hfb1, hfb2, hfb3⟩, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [hget 8]; simp [show d ≠ 8 by omega, hr8]
  · dsimp only; rw [hget 9]; simp [show d ≠ 9 by omega, hr9]
  · dsimp only; rw [hget 10]; simp [show d ≠ 10 by omega, hr10]
  · dsimp only; rw [hget d]; simp
  · dsimp only; rw [hget 8]; simp [show d ≠ 8 by omega, hr8]
  · dsimp only; rw [hget 9]; simp [show d ≠ 9 by omega, hr9]
  · dsimp only; rw [hget 10]; simp [show d ≠ 10 by omega, hr10]
  · intro r hr; dsimp only; rw [hget r]; simp [hr.symm]

private theorem expr_compile_bin_lit_fast_post (slots : Array (Option Insn)) (env : HostEnv)
    (op : AluOp) (a : Expr) (vl : UInt64) (dst : Reg) (frameBase va v : UInt64) (st : VmState)
    (hfast : isFastBinImm op vl = true)
    (iha : ∀ dst v st, ExprFrameInv frameBase st → 1 ≤ dst.toNat → a.regBound dst ≤ 7 →
      a.maxSpill dst ≤ 5 → a.offsetsValid = true → a.eval? (withoutStack st.mem) = some v →
      SlotsAt slots st.pc (flatInsns (Expr.compile dst a)) →
      (Expr.compile dst a).length ≤ st.cuLeft → ExprCompilePost slots env a dst frameBase v st)
    (hinv : ExprFrameInv frameBase st) (hd1 : 1 ≤ dst.toNat)
    (hreg : (Expr.bin op a (.lit vl)).regBound dst ≤ 7)
    (hspill : (Expr.bin op a (.lit vl)).maxSpill dst ≤ 5)
    (hoffA : a.offsetsValid = true)
    (ha : a.eval? (withoutStack st.mem) = some va)
    (halu : evalAlu64 op va vl = some v)
    (hcode : SlotsAt slots st.pc (flatInsns (Expr.compile dst (.bin op a (.lit vl)))))
    (hcu : (Expr.compile dst (.bin op a (.lit vl))).length ≤ st.cuLeft) :
    ExprCompilePost slots env (.bin op a (.lit vl)) dst frameBase v st := by
  have hd7 : dst.toNat ≤ 7 := Nat.le_trans (dst_le_maxTemp dst (.bin op a (.lit vl))) hreg
  unfold ExprCompilePost; rw [expr_compile_bin_lit] at hcode hcu ⊢
  simp only [hfast, ↓reduceIte] at hcode hcu ⊢
  rw [flatInsns_append, slotsAt_append] at hcode
  simp only [List.length_append, List.length_singleton] at hcu ⊢
  have hareg : a.regBound dst ≤ 7 := by simpa [Expr.regBound, Expr.maxTemp, hfast] using hreg
  have haspill : a.maxSpill dst ≤ 5 := by simpa [Expr.maxSpill] using hspill
  obtain ⟨st1, hrun1, hinv1, hpc1, hcu1, hfr1, hrdst1, hinp1, hhp1, hro1, hssz1,
    _, _, _, hrlt1, hrgt1, hstk1⟩ :=
    iha dst va st hinv hd1 hareg haspill hoffA ha hcode.1 (by omega)
  have hpcAlu : slots[st1.pc]? = some (some (.alu64Imm op dst vl.toUInt32.toInt32)) := by
    rw [hpc1]; exact (slotsAt_singleton _ _ _).mp hcode.2
  have hs32 : isSigned32 vl = true := by
    unfold isFastBinImm at hfast
    exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hfast).1).2
  let st2 : VmState :=
    { st1 with regs := st1.regs.set! dst.toNat v, pc := st1.pc + 1, cuLeft := st1.cuLeft - 1 }
  have hstep2 : stepInsn slots env st1 = .next st2 :=
    stepInsn_alu64Imm slots env op dst vl.toUInt32.toInt32 v st1 (by omega) hinv1.1 (by omega) hpcAlu
      (by rw [hrdst1, sext32_isSigned32 vl hs32]; exact halu)
  obtain ⟨hinv2, hrdst2, hr8_2, hr9_2, hr10_2, hrother2⟩ :=
    exprFrameInv_set_reg frameBase st1 dst.toNat v hinv1 hd7
  refine ⟨st2, runSteps_add slots env hrun1 (runSteps_one _ _ _ _ hstep2),
    hinv2, by dsimp [st2]; rw [hpc1, flatLen_append]; rfl,
    by dsimp [st2]; omega, hfr1, hrdst2, hinp1, hhp1, hro1, hssz1,
    hr8_2, hr9_2, hr10_2,
    fun r hr => (hrother2 r (by omega)).trans (hrlt1 r hr),
    fun r hr => ?_, fun idx hidx => hstk1 idx (by simpa [Expr.maxSpill] using hidx)⟩
  simp only [Expr.regBound, Expr.maxTemp, hfast, ↓reduceIte] at hr
  have hdle : dst.toNat ≤ a.maxTemp dst := dst_le_maxTemp dst a
  exact (hrother2 r (by omega)).trans (hrgt1 r hr)

private theorem bin_lit_slow_alu_step (slots : Array (Option Insn)) (env : HostEnv)
    (op : AluOp) (dst : Reg) (frameBase va vl v : UInt64) (st2 : VmState)
    (hinv2 : ExprFrameInv frameBase st2) (hd7 : dst.toNat ≤ 7)
    (hcu2 : 1 ≤ st2.cuLeft)
    (hrdst_2 : st2.regs[dst.toNat]! = va)
    (hrdst1_2 : st2.regs[(dst + 1).toNat]! = vl)
    (halu : evalAlu64 op va vl = some v)
    (hpcAlu : slots[st2.pc]? = some (some (.alu64Reg op dst (dst + 1)))) :
    ∃ st3 : VmState,
      runSteps slots env 1 st2 = some st3 ∧
      ExprFrameInv frameBase st3 ∧
      st3.pc = st2.pc + 1 ∧
      st3.cuLeft = st2.cuLeft - 1 ∧
      st3.frames = st2.frames ∧
      st3.mem = st2.mem ∧
      st3.regs[dst.toNat]! = v ∧
      (∀ r, r ≠ dst.toNat → st3.regs[r]! = st2.regs[r]!) := by
  have hd1_plus : (dst + 1).toNat = dst.toNat + 1 := by
    change (dst.toNat + 1) % 256 = dst.toNat + 1; omega
  let st3 : VmState :=
    { st2 with regs := st2.regs.set! dst.toNat v, pc := st2.pc + 1, cuLeft := st2.cuLeft - 1 }
  have hstep3 : stepInsn slots env st2 = .next st3 :=
    stepInsn_alu64Reg slots env op dst (dst + 1) v st2 hcu2 hinv2.1
      (by omega) (by rw [hd1_plus]; omega) hpcAlu (by rw [hrdst_2, hrdst1_2]; exact halu)
  obtain ⟨hinv3, hrdst3, _, _, _, hrother3⟩ := exprFrameInv_set_reg frameBase st2 dst.toNat v hinv2 hd7
  exact ⟨st3, runSteps_one _ _ _ _ hstep3, hinv3, rfl, rfl, rfl, rfl, hrdst3, hrother3⟩

private theorem bin_lit_slow_eval_operands (slots : Array (Option Insn)) (env : HostEnv)
    (a : Expr) (vl : UInt64) (dst : Reg) (frameBase va : UInt64) (st : VmState)
    (iha : ∀ dst v st, ExprFrameInv frameBase st → 1 ≤ dst.toNat → a.regBound dst ≤ 7 →
      a.maxSpill dst ≤ 5 → a.offsetsValid = true → a.eval? (withoutStack st.mem) = some v →
      SlotsAt slots st.pc (flatInsns (Expr.compile dst a)) →
      (Expr.compile dst a).length ≤ st.cuLeft → ExprCompilePost slots env a dst frameBase v st)
    (hinv : ExprFrameInv frameBase st) (hd1 : 1 ≤ dst.toNat)
    (hareg : a.regBound dst ≤ 7) (hd1_7 : dst.toNat + 1 ≤ 7)
    (haspill : a.maxSpill dst ≤ 5) (hoffA : a.offsetsValid = true)
    (ha : a.eval? (withoutStack st.mem) = some va)
    (hcodeA : SlotsAt slots st.pc (flatInsns (Expr.compile dst a)))
    (hcodeL : SlotsAt slots (st.pc + (flatInsns (Expr.compile dst a)).length)
      (flatInsns (Expr.compile (dst + 1) (.lit vl))))
    (hcu : (Expr.compile dst a).length + (Expr.compile (dst + 1) (.lit vl)).length + 1 ≤ st.cuLeft) :
    ∃ st2 : VmState,
      runSteps slots env ((Expr.compile dst a).length + (Expr.compile (dst + 1) (.lit vl)).length) st = some st2 ∧
      ExprFrameInv frameBase st2 ∧
      st2.pc = st.pc + ((flatInsns (Expr.compile dst a)).length + (flatInsns (Expr.compile (dst + 1) (.lit vl))).length) ∧
      st2.cuLeft = st.cuLeft - ((Expr.compile dst a).length + (Expr.compile (dst + 1) (.lit vl)).length) ∧
      1 ≤ st2.cuLeft ∧
      st2.frames = st.frames ∧
      st2.regs[dst.toNat]! = va ∧
      st2.regs[(dst + 1).toNat]! = vl ∧
      st2.mem.input = st.mem.input ∧ st2.mem.heap = st.mem.heap ∧
      st2.mem.rodata = st.mem.rodata ∧ st2.mem.stack.size = st.mem.stack.size ∧
      (∀ r, r < dst.toNat → st2.regs[r]! = st.regs[r]!) ∧
      (∀ r, max (a.maxTemp dst) (dst.toNat + 1) < r → st2.regs[r]! = st.regs[r]!) ∧
      (∀ idx, (a.maxSpill dst = 0 ∨
          idx < (frameBase.toNat - VADDR_STACK.toNat) - 8 * a.maxSpill dst ∨
          (frameBase.toNat - VADDR_STACK.toNat) - 8 * dst.toNat + 8 ≤ idx) →
        st2.mem.stack.get! idx = st.mem.stack.get! idx) := by
  obtain ⟨st1, hrun1, hinv1, hpc1, hcu1, hfr1, hrdst1, hinp1, hhp1, hro1, hssz1,
    _, _, _, hrlt1, hrgt1, hstk1⟩ :=
    iha dst va st hinv hd1 hareg haspill hoffA ha hcodeA (by omega)
  have hd1_plus : (dst + 1).toNat = dst.toNat + 1 := by
    change (dst.toNat + 1) % 256 = dst.toNat + 1; omega
  obtain ⟨st2, hrun2, hinv2, hpc2, hcu2, hfr2, hrdst2, hinp2, hhp2, hro2, hssz2,
    _, _, _, hrlt2, hrgt2, hstk2⟩ :=
    expr_compile_lit_post slots env vl (dst + 1) frameBase vl st1 hinv1 (by rw [hd1_plus]; omega)
      (by simp [Expr.regBound, Expr.maxTemp, hd1_plus]; omega) (expr_eval?_lit _ _)
      (by rw [hpc1]; exact hcodeL) (by omega)
  refine ⟨st2, runSteps_add slots env hrun1 hrun2, hinv2,
    by rw [hpc2, hpc1]; unfold flatLen; omega, by omega, by omega,
    hfr2.trans hfr1, (hrlt2 dst.toNat (by rw [hd1_plus]; omega)).trans hrdst1, hrdst2,
    hinp2.trans hinp1, hhp2.trans hhp1, hro2.trans hro1, hssz2.trans hssz1,
    fun r hr => (hrlt2 r (by rw [hd1_plus]; omega)).trans (hrlt1 r hr),
    fun r hr => (hrgt2 r (by simp [Expr.regBound, Expr.maxTemp, hd1_plus]; omega)).trans
      (hrgt1 r (by unfold Expr.regBound; omega)),
    fun idx hidx => (hstk2 idx (Or.inl (by simp [Expr.maxSpill]))).trans (hstk1 idx hidx)⟩

private theorem expr_compile_bin_lit_slow_post (slots : Array (Option Insn)) (env : HostEnv)
    (op : AluOp) (a : Expr) (vl : UInt64) (dst : Reg) (frameBase va v : UInt64) (st : VmState)
    (hfast : ¬ (isFastBinImm op vl = true))
    (iha : ∀ dst v st, ExprFrameInv frameBase st → 1 ≤ dst.toNat → a.regBound dst ≤ 7 →
      a.maxSpill dst ≤ 5 → a.offsetsValid = true → a.eval? (withoutStack st.mem) = some v →
      SlotsAt slots st.pc (flatInsns (Expr.compile dst a)) →
      (Expr.compile dst a).length ≤ st.cuLeft → ExprCompilePost slots env a dst frameBase v st)
    (hinv : ExprFrameInv frameBase st) (hd1 : 1 ≤ dst.toNat)
    (hreg : (Expr.bin op a (.lit vl)).regBound dst ≤ 7)
    (hspill : (Expr.bin op a (.lit vl)).maxSpill dst ≤ 5)
    (hoffA : a.offsetsValid = true)
    (ha : a.eval? (withoutStack st.mem) = some va)
    (halu : evalAlu64 op va vl = some v)
    (hcode : SlotsAt slots st.pc (flatInsns (Expr.compile dst (.bin op a (.lit vl)))))
    (hcu : (Expr.compile dst (.bin op a (.lit vl))).length ≤ st.cuLeft) :
    ExprCompilePost slots env (.bin op a (.lit vl)) dst frameBase v st := by
  have hd7 : dst.toNat ≤ 7 := Nat.le_trans (dst_le_maxTemp dst (.bin op a (.lit vl))) hreg
  unfold ExprCompilePost; rw [expr_compile_bin_lit] at hcode hcu ⊢
  simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hcode hcu ⊢
  rw [flatInsns_append, flatInsns_append, slotsAt_append, slotsAt_append] at hcode
  simp only [List.length_append, List.length_singleton] at hcu ⊢
  have hareg : a.regBound dst ≤ 7 ∧ dst.toNat + 1 ≤ 7 := by
    simp only [Expr.regBound, Expr.maxTemp, hfast, Bool.false_eq_true, ↓reduceIte] at hreg
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) hreg, Nat.le_trans (Nat.le_max_right _ _) hreg⟩
  have haspill : a.maxSpill dst ≤ 5 := by simpa [Expr.maxSpill] using hspill
  obtain ⟨st2, hrun12, hinv2, hpc2, hcu2, hcu2_pos, hfr2, hrdst2a, hrdst2b,
    hinp2, hhp2, hro2, hssz2, hrlt2, hrgt2, hstk2⟩ :=
    bin_lit_slow_eval_operands slots env a vl dst frameBase va st iha hinv hd1
      hareg.1 hareg.2 haspill hoffA ha hcode.1.1 hcode.1.2 hcu
  have hpcAlu : slots[st2.pc]? = some (some (.alu64Reg op dst (dst + 1))) := by
    have hc2 := hcode.2; rw [List.length_append] at hc2; rw [hpc2]
    exact (slotsAt_singleton _ _ _).mp hc2
  obtain ⟨st3, hrun3, hinv3, hpc3, hcu3, hfr3, hmem3, hrdst3, hrother3⟩ :=
    bin_lit_slow_alu_step slots env op dst frameBase va vl v st2 hinv2 hd7 hcu2_pos
      hrdst2a hrdst2b halu hpcAlu
  refine ⟨st3, runSteps_add slots env hrun12 hrun3, hinv3,
    by rw [hpc3, hpc2, flatLen_append, flatLen_append]; simp [flatLen, flatInsns, insnSlots]; omega,
    by omega, hfr3.trans hfr2, hrdst3,
    by rw [hmem3]; exact hinp2, by rw [hmem3]; exact hhp2,
    by rw [hmem3]; exact hro2, by rw [hmem3]; exact hssz2,
    hinv3.2.1, hinv3.2.2.1, hinv3.2.2.2.1,
    fun r hr => (hrother3 r (by omega)).trans (hrlt2 r hr),
    fun r hr => ?_, fun idx hidx => ?_⟩
  · simp only [Expr.regBound, Expr.maxTemp, hfast, Bool.false_eq_true, ↓reduceIte] at hr
    have hdle : dst.toNat ≤ a.maxTemp dst := dst_le_maxTemp dst a
    exact (hrother3 r (by omega)).trans (hrgt2 r hr)
  · rw [hmem3]; exact hstk2 idx (by simpa [Expr.maxSpill] using hidx)

private theorem expr_compile_bin_lit_post (slots : Array (Option Insn)) (env : HostEnv)
    (op : AluOp) (a : Expr) (vl : UInt64) (dst : Reg) (frameBase va v : UInt64) (st : VmState)
    (iha : ∀ dst v st, ExprFrameInv frameBase st → 1 ≤ dst.toNat → a.regBound dst ≤ 7 →
      a.maxSpill dst ≤ 5 → a.offsetsValid = true → a.eval? (withoutStack st.mem) = some v →
      SlotsAt slots st.pc (flatInsns (Expr.compile dst a)) →
      (Expr.compile dst a).length ≤ st.cuLeft → ExprCompilePost slots env a dst frameBase v st)
    (hinv : ExprFrameInv frameBase st) (hd1 : 1 ≤ dst.toNat)
    (hreg : (Expr.bin op a (.lit vl)).regBound dst ≤ 7)
    (hspill : (Expr.bin op a (.lit vl)).maxSpill dst ≤ 5)
    (hoffA : a.offsetsValid = true)
    (ha : a.eval? (withoutStack st.mem) = some va)
    (halu : evalAlu64 op va vl = some v)
    (hcode : SlotsAt slots st.pc (flatInsns (Expr.compile dst (.bin op a (.lit vl)))))
    (hcu : (Expr.compile dst (.bin op a (.lit vl))).length ≤ st.cuLeft) :
    ExprCompilePost slots env (.bin op a (.lit vl)) dst frameBase v st := by
  by_cases hfast : isFastBinImm op vl = true
  · exact expr_compile_bin_lit_fast_post slots env op a vl dst frameBase va v st hfast iha hinv hd1 hreg hspill hoffA ha halu hcode hcu
  · exact expr_compile_bin_lit_slow_post slots env op a vl dst frameBase va v st hfast iha hinv hd1 hreg hspill hoffA ha halu hcode hcu

private theorem expr_spill_step (slots : Array (Option Insn)) (env : HostEnv)
    (dst : Reg) (frameBase va : UInt64) (st1 : VmState)
    (hinv1 : ExprFrameInv frameBase st1) (hd1 : 1 ≤ dst.toNat) (hd5 : dst.toNat ≤ 5)
    (hcu1 : 1 ≤ st1.cuLeft) (hrdst1 : st1.regs[dst.toNat]! = va)
    (hpcStx : slots[st1.pc]? = some (some (.stx .b8 fp dst (.ofInt (-8 * (dst.toNat : Int)))))) :
    let pos : Int16 := .ofInt (-8 * (dst.toNat : Int))
    let spillAddr : UInt64 := frameBase + sext16 pos
    ∃ sSpill : ByteArray,
      let st2 : VmState := { st1 with mem := { st1.mem with stack := sSpill }, pc := st1.pc + 1, cuLeft := st1.cuLeft - 1 }
      runSteps slots env 1 st1 = some st2 ∧
      ExprFrameInv frameBase st2 ∧
      sSpill.size = st1.mem.stack.size ∧
      withoutStack st2.mem = withoutStack st1.mem ∧
      spillAddr.toNat = frameBase.toNat - 8 * dst.toNat ∧
      (∀ idx, (idx < spillAddr.toNat - VADDR_STACK.toNat ∨ spillAddr.toNat - VADDR_STACK.toNat + 8 ≤ idx) →
        sSpill.get! idx = st1.mem.stack.get! idx) ∧
      (∀ st3 : VmState,
        st3.mem.input = st2.mem.input → st3.mem.heap = st2.mem.heap → st3.mem.rodata = st2.mem.rodata →
        st3.mem.stack.size = sSpill.size →
        (∀ k < 8, st3.mem.stack.get! (spillAddr.toNat - VADDR_STACK.toNat + k) =
          sSpill.get! (spillAddr.toNat - VADDR_STACK.toNat + k)) →
        st3.mem.loadWord? .b8 spillAddr = some va) := by
  intro pos spillAddr
  have hfb64 : 64 ≤ frameBase.toNat := by have := hinv1.2.2.2.2.2.1; omega
  have hspillNat : spillAddr.toNat = frameBase.toNat - 8 * dst.toNat :=
    sext16_neg_slot dst.toNat hd1 (by omega) frameBase (by omega)
  obtain ⟨sSpill, hsSpillSz, hstoreSpill, hspillOut, hspillReadback⟩ :=
    storeWord?_b8_stack_spec st1.mem spillAddr va
      (by rw [hspillNat]; have := hinv1.2.2.2.2.2.1; omega)
      (by rw [hspillNat]; have := hinv1.2.2.2.2.2.2.1; omega)
      (by rw [hspillNat]; have := hinv1.2.2.2.2.2.2.2; omega)
  let st2 : VmState :=
    { st1 with mem := { st1.mem with stack := sSpill }, pc := st1.pc + 1, cuLeft := st1.cuLeft - 1 }
  have hstepStx : stepInsn slots env st1 = .next st2 :=
    stepInsn_stx slots env .b8 fp dst pos { st1.mem with stack := sSpill } st1
      hcu1 hinv1.1 (by decide) (by omega) hpcStx
      (by rw [show fp.toNat = 10 from rfl, hinv1.2.2.2.1, hrdst1]; exact hstoreSpill)
  have hinv2 : ExprFrameInv frameBase st2 := by
    obtain ⟨h1, h2, h3, h4, hd1m, hf1, hf2, hf3⟩ := hinv1
    refine ⟨h1, h2, h3, h4, ?_, hf1, ?_, hf3⟩
    · unfold RegionsDisjoint at hd1m ⊢; dsimp [st2]; rw [hsSpillSz]; exact hd1m
    · dsimp [st2]; rw [hsSpillSz]; exact hf2
  refine ⟨sSpill, runSteps_one _ _ _ _ hstepStx, hinv2, hsSpillSz, rfl, hspillNat, hspillOut, ?_⟩
  intro st3 hi3 hh3 hr3 hsz3 hkeep
  have hmemEq : st3.mem = { st1.mem with stack := st3.mem.stack } := by
    cases hm3 : st3.mem; cases hm1 : st1.mem
    dsimp [st2] at hi3 hh3 hr3
    rw [hm3] at hi3 hh3 hr3; rw [hm1] at hi3 hh3 hr3
    dsimp at hi3 hh3 hr3; simp [hi3, hh3, hr3]
  rw [hmemEq]
  exact hspillReadback st3.mem.stack (hsz3.trans hsSpillSz) hinv1.2.2.2.2.1.1 hkeep

private theorem expr_reload_combine_steps (slots : Array (Option Insn)) (env : HostEnv)
    (op : AluOp) (dst : Reg) (pos : Int16) (frameBase va vb v : UInt64) (st3 : VmState)
    (hinv3 : ExprFrameInv frameBase st3) (hd7 : dst.toNat ≤ 7)
    (hcu3 : 2 ≤ st3.cuLeft)
    (hrdst3 : st3.regs[(dst + 1).toNat]! = vb)
    (hreload : st3.mem.loadWord? .b8 (frameBase + sext16 pos) = some va)
    (halu : evalAlu64 op va vb = some v)
    (hpcLdx : slots[st3.pc]? = some (some (.ldx .b8 dst fp pos)))
    (hpcAlu : slots[st3.pc + 1]? = some (some (.alu64Reg op dst (dst + 1)))) :
    ∃ st5 : VmState,
      runSteps slots env 2 st3 = some st5 ∧
      ExprFrameInv frameBase st5 ∧
      st5.pc = st3.pc + 2 ∧
      st5.cuLeft = st3.cuLeft - 2 ∧
      st5.frames = st3.frames ∧
      st5.mem = st3.mem ∧
      st5.regs[dst.toNat]! = v ∧
      (∀ r, r ≠ dst.toNat → st5.regs[r]! = st3.regs[r]!) := by
  have hd1_plus : (dst + 1).toNat = dst.toNat + 1 := by
    change (dst.toNat + 1) % 256 = dst.toNat + 1; omega
  let st4 : VmState :=
    { st3 with regs := st3.regs.set! dst.toNat va, pc := st3.pc + 1, cuLeft := st3.cuLeft - 1 }
  have hstepLdx : stepInsn slots env st3 = .next st4 :=
    stepInsn_ldx slots env .b8 dst fp pos va st3 (by omega) hinv3.1 (by omega) (by decide) hpcLdx
      (by rw [show fp.toNat = 10 from rfl, hinv3.2.2.2.1]; exact hreload)
  obtain ⟨hinv4, hr4dst, _, _, _, hr4other⟩ := exprFrameInv_set_reg frameBase st3 dst.toNat va hinv3 hd7
  let st5 : VmState :=
    { st4 with regs := st4.regs.set! dst.toNat v, pc := st4.pc + 1, cuLeft := st4.cuLeft - 1 }
  have hstepAlu : stepInsn slots env st4 = .next st5 :=
    stepInsn_alu64Reg slots env op dst (dst + 1) v st4 (by dsimp [st4]; omega) hinv4.1
      (by omega) (by rw [hd1_plus]; omega) hpcAlu
      (by rw [hr4dst, hr4other (dst + 1).toNat (by omega), hrdst3]; exact halu)
  obtain ⟨hinv5, hr5dst, _, _, _, hr5other⟩ := exprFrameInv_set_reg frameBase st4 dst.toNat v hinv4 hd7
  exact ⟨st5, runSteps_add slots env (runSteps_one _ _ _ _ hstepLdx) (runSteps_one _ _ _ _ hstepAlu),
    hinv5, rfl, by dsimp [st5, st4]; omega, rfl, rfl, hr5dst,
    fun r hr => (hr5other r hr).trans (hr4other r hr)⟩

private theorem sub_mono_right {a b c : Nat} (h : b ≤ c) : a - c ≤ a - b := by omega
private theorem sub_comm_23 (a b c : Nat) : (a - b) - c = (a - c) - b := by omega
private theorem mul8_le_succ (d : Nat) : 8 * d ≤ 8 * (d + 1) := by omega

private theorem nonlit_stack_frame_preserve_aux
    {frameBase : UInt64} {d sa sb m : Nat} {s0 s1 sSpill s3 : ByteArray}
    (_hfb : VADDR_STACK.toNat + 64 ≤ frameBase.toNat)
    (_hd1 : 1 ≤ d) (_hd5 : d ≤ 5) (hm1 : 1 ≤ m)
    (hdM : 8 * d ≤ 8 * m) (hsaM : 8 * sa ≤ 8 * m) (hsbM : 8 * sb ≤ 8 * m)
    (hstk1 : ∀ idx, (sa = 0 ∨ idx < frameBase.toNat - VADDR_STACK.toNat - 8 * sa ∨
        frameBase.toNat - VADDR_STACK.toNat - 8 * d + 8 ≤ idx) → s1.get! idx = s0.get! idx)
    (hspillOut : ∀ idx, (idx < (frameBase.toNat - 8 * d) - VADDR_STACK.toNat ∨
        (frameBase.toNat - 8 * d) - VADDR_STACK.toNat + 8 ≤ idx) → sSpill.get! idx = s1.get! idx)
    (hstk3 : ∀ idx, (sb = 0 ∨ idx < frameBase.toNat - VADDR_STACK.toNat - 8 * sb ∨
        frameBase.toNat - VADDR_STACK.toNat - 8 * (d + 1) + 8 ≤ idx) → s3.get! idx = sSpill.get! idx) :
    ∀ idx,
      (m = 0 ∨
        idx < frameBase.toNat - VADDR_STACK.toNat - 8 * m ∨
        frameBase.toNat - VADDR_STACK.toNat - 8 * d + 8 ≤ idx) →
      s3.get! idx = s0.get! idx := by
  intro idx hidx
  have hcomm := sub_comm_23 frameBase.toNat (8 * d) VADDR_STACK.toNat
  rcases hidx with h0 | hlo | hhi
  · exact False.elim (Nat.ne_of_gt hm1 h0)
  · have hb3 : sb = 0 ∨ idx < frameBase.toNat - VADDR_STACK.toNat - 8 * sb ∨
        frameBase.toNat - VADDR_STACK.toNat - 8 * (d + 1) + 8 ≤ idx :=
      Or.inr (Or.inl (Nat.lt_of_lt_of_le hlo (sub_mono_right hsbM)))
    have ha1 : sa = 0 ∨ idx < frameBase.toNat - VADDR_STACK.toNat - 8 * sa ∨
        frameBase.toNat - VADDR_STACK.toNat - 8 * d + 8 ≤ idx :=
      Or.inr (Or.inl (Nat.lt_of_lt_of_le hlo (sub_mono_right hsaM)))
    have hspL : idx < (frameBase.toNat - 8 * d) - VADDR_STACK.toNat := by
      rw [hcomm]; exact Nat.lt_of_lt_of_le hlo (sub_mono_right hdM)
    rw [hstk3 idx hb3, hspillOut idx (Or.inl hspL), hstk1 idx ha1]
  · have hbHi : frameBase.toNat - VADDR_STACK.toNat - 8 * (d + 1) + 8 ≤ idx :=
      Nat.le_trans (Nat.add_le_add_right (sub_mono_right (mul8_le_succ d)) 8) hhi
    have hspHi : (frameBase.toNat - 8 * d) - VADDR_STACK.toNat + 8 ≤ idx := by
      rw [hcomm]; exact hhi
    rw [hstk3 idx (Or.inr (Or.inr hbHi)),
        hspillOut idx (Or.inr hspHi),
        hstk1 idx (Or.inr (Or.inr hhi))]

private theorem nonlit_stack_frame_preserve
    {frameBase : UInt64} {d sa sb : Nat} {s0 s1 sSpill s3 : ByteArray}
    (hfb : VADDR_STACK.toNat + 64 ≤ frameBase.toNat)
    (hd1 : 1 ≤ d) (hd5 : d ≤ 5)
    (hstk1 : ∀ idx, (sa = 0 ∨ idx < frameBase.toNat - VADDR_STACK.toNat - 8 * sa ∨
        frameBase.toNat - VADDR_STACK.toNat - 8 * d + 8 ≤ idx) → s1.get! idx = s0.get! idx)
    (hspillOut : ∀ idx, (idx < (frameBase.toNat - 8 * d) - VADDR_STACK.toNat ∨
        (frameBase.toNat - 8 * d) - VADDR_STACK.toNat + 8 ≤ idx) → sSpill.get! idx = s1.get! idx)
    (hstk3 : ∀ idx, (sb = 0 ∨ idx < frameBase.toNat - VADDR_STACK.toNat - 8 * sb ∨
        frameBase.toNat - VADDR_STACK.toNat - 8 * (d + 1) + 8 ≤ idx) → s3.get! idx = sSpill.get! idx) :
    ∀ idx,
      (max d (max sa sb) = 0 ∨
        idx < frameBase.toNat - VADDR_STACK.toNat - 8 * max d (max sa sb) ∨
        frameBase.toNat - VADDR_STACK.toNat - 8 * d + 8 ≤ idx) →
      s3.get! idx = s0.get! idx :=
  nonlit_stack_frame_preserve_aux hfb hd1 hd5
    (Nat.le_trans hd1 (Nat.le_max_left d (max sa sb)))
    (Nat.mul_le_mul_left 8 (Nat.le_max_left d (max sa sb)))
    (Nat.mul_le_mul_left 8 (Nat.le_trans (Nat.le_max_left sa sb) (Nat.le_max_right d (max sa sb))))
    (Nat.mul_le_mul_left 8 (Nat.le_trans (Nat.le_max_right sa sb) (Nat.le_max_right d (max sa sb))))
    hstk1 hspillOut hstk3

private def ExprIH (slots : Array (Option Insn)) (env : HostEnv) (frameBase : UInt64) (e : Expr) : Prop :=
  ∀ dst v st, ExprFrameInv frameBase st → 1 ≤ dst.toNat → e.regBound dst ≤ 7 →
    e.maxSpill dst ≤ 5 → e.offsetsValid = true → e.eval? (withoutStack st.mem) = some v →
    SlotsAt slots st.pc (flatInsns (Expr.compile dst e)) →
    (Expr.compile dst e).length ≤ st.cuLeft → ExprCompilePost slots env e dst frameBase v st

private theorem bin_nonlit_eval_a_spill (slots : Array (Option Insn)) (env : HostEnv)
    (a : Expr) (dst : Reg) (frameBase va : UInt64) (st : VmState)
    (iha : ExprIH slots env frameBase a)
    (hinv : ExprFrameInv frameBase st) (hd1 : 1 ≤ dst.toNat) (hd5 : dst.toNat ≤ 5)
    (hareg : a.regBound dst ≤ 7) (haspill : a.maxSpill dst ≤ 5)
    (hoffA : a.offsetsValid = true) (ha : a.eval? (withoutStack st.mem) = some va)
    (hcodeA : SlotsAt slots st.pc (flatInsns (Expr.compile dst a)))
    (hcodeSp : SlotsAt slots (st.pc + (flatInsns (Expr.compile dst a)).length)
      (flatInsns [.stx .b8 fp dst (.ofInt (-8 * (dst.toNat : Int)))]))
    (hcu : (Expr.compile dst a).length + 1 ≤ st.cuLeft) :
    let pos : Int16 := .ofInt (-8 * (dst.toNat : Int))
    let spillAddr : UInt64 := frameBase + sext16 pos
    ∃ st2 : VmState,
      runSteps slots env ((Expr.compile dst a).length + 1) st = some st2 ∧
      ExprFrameInv frameBase st2 ∧
      st2.pc = st.pc + ((flatInsns (Expr.compile dst a)).length +
        (flatInsns [.stx .b8 fp dst pos]).length) ∧
      st2.cuLeft = st.cuLeft - ((Expr.compile dst a).length + 1) ∧
      st2.frames = st.frames ∧
      withoutStack st2.mem = withoutStack st.mem ∧
      st2.mem.input = st.mem.input ∧ st2.mem.heap = st.mem.heap ∧
      st2.mem.rodata = st.mem.rodata ∧ st2.mem.stack.size = st.mem.stack.size ∧
      spillAddr.toNat = frameBase.toNat - 8 * dst.toNat ∧
      (∀ r, r < dst.toNat → st2.regs[r]! = st.regs[r]!) ∧
      (∀ r, a.regBound dst < r → st2.regs[r]! = st.regs[r]!) ∧
      (∃ s1 : ByteArray,
        (∀ idx, (a.maxSpill dst = 0 ∨
            idx < (frameBase.toNat - VADDR_STACK.toNat) - 8 * a.maxSpill dst ∨
            (frameBase.toNat - VADDR_STACK.toNat) - 8 * dst.toNat + 8 ≤ idx) →
          s1.get! idx = st.mem.stack.get! idx) ∧
        (∀ idx, (idx < (frameBase.toNat - 8 * dst.toNat) - VADDR_STACK.toNat ∨
            (frameBase.toNat - 8 * dst.toNat) - VADDR_STACK.toNat + 8 ≤ idx) →
          st2.mem.stack.get! idx = s1.get! idx)) ∧
      (∀ st3 : VmState,
        st3.mem.input = st2.mem.input → st3.mem.heap = st2.mem.heap → st3.mem.rodata = st2.mem.rodata →
        st3.mem.stack.size = st2.mem.stack.size →
        (∀ k < 8, st3.mem.stack.get! (spillAddr.toNat - VADDR_STACK.toNat + k) =
          st2.mem.stack.get! (spillAddr.toNat - VADDR_STACK.toNat + k)) →
        st3.mem.loadWord? .b8 spillAddr = some va) := by
  intro pos spillAddr
  obtain ⟨st1, hrun1, hinv1, hpc1, hcu1, hfr1, hrdst1, hinp1, hhp1, hro1, hssz1,
    _, _, _, hrlt1, hrgt1, hstk1⟩ :=
    iha dst va st hinv hd1 hareg haspill hoffA ha hcodeA (by omega)
  obtain ⟨sSpill, hrunSpill, hinv2, hsSpillSz, hws21, hspillNat, hspillOut, hspillRead⟩ :=
    expr_spill_step slots env dst frameBase va st1 hinv1 hd1 hd5 (by omega) hrdst1
      (by rw [hpc1]; exact (slotsAt_singleton _ _ _).mp hcodeSp)
  let st2 : VmState := { st1 with mem := { st1.mem with stack := sSpill }, pc := st1.pc + 1, cuLeft := st1.cuLeft - 1 }
  have hws10 : withoutStack st1.mem = withoutStack st.mem := by
    simp only [withoutStack, hinp1, hhp1, hro1]
  refine ⟨st2, runSteps_add slots env hrun1 hrunSpill, hinv2,
    by dsimp [st2]; rw [hpc1]; rfl, by dsimp [st2]; omega, hfr1,
    hws21.trans hws10, hinp1, hhp1, hro1, hsSpillSz.trans hssz1, hspillNat,
    hrlt1, hrgt1, ⟨st1.mem.stack, hstk1, fun idx hi => hspillOut idx (by rwa [hspillNat])⟩,
    hspillRead⟩

private def BinNonlitMidPost (slots : Array (Option Insn)) (env : HostEnv)
    (a b : Expr) (dst : Reg) (frameBase va vb : UInt64) (st st3 : VmState) : Prop :=
  let pos : Int16 := .ofInt (-8 * (dst.toNat : Int))
  let nSteps := (Expr.compile dst a).length + 1 + (Expr.compile (dst + 1) b).length
  runSteps slots env nSteps st = some st3 ∧
  ExprFrameInv frameBase st3 ∧
  st3.pc = st.pc + ((flatInsns (Expr.compile dst a)).length +
    (flatInsns [.stx .b8 fp dst pos]).length + (flatInsns (Expr.compile (dst + 1) b)).length) ∧
  st3.cuLeft = st.cuLeft - nSteps ∧
  2 ≤ st3.cuLeft ∧
  st3.frames = st.frames ∧
  st3.regs[(dst + 1).toNat]! = vb ∧
  st3.mem.loadWord? .b8 (frameBase + sext16 pos) = some va ∧
  st3.mem.input = st.mem.input ∧ st3.mem.heap = st.mem.heap ∧
  st3.mem.rodata = st.mem.rodata ∧ st3.mem.stack.size = st.mem.stack.size ∧
  (∀ r, r < dst.toNat → st3.regs[r]! = st.regs[r]!) ∧
  (∀ r, max (a.maxTemp dst) (b.maxTemp (dst + 1)) < r → st3.regs[r]! = st.regs[r]!) ∧
  (∀ idx,
    (max dst.toNat (max (a.maxSpill dst) (b.maxSpill (dst + 1))) = 0 ∨
      idx < frameBase.toNat - VADDR_STACK.toNat -
        8 * max dst.toNat (max (a.maxSpill dst) (b.maxSpill (dst + 1))) ∨
      frameBase.toNat - VADDR_STACK.toNat - 8 * dst.toNat + 8 ≤ idx) →
    st3.mem.stack.get! idx = st.mem.stack.get! idx)

private theorem bin_nonlit_eval_b_from_spill (slots : Array (Option Insn)) (env : HostEnv)
    (a b : Expr) (dst : Reg) (frameBase va vb : UInt64) (st st2 : VmState)
    (ihb : ExprIH slots env frameBase b)
    (hd1 : 1 ≤ dst.toNat) (hd5 : dst.toNat ≤ 5)
    (hbreg : b.regBound (dst + 1) ≤ 7) (hbspill : b.maxSpill (dst + 1) ≤ 5)
    (hoffB : b.offsetsValid = true) (hb : b.eval? (withoutStack st.mem) = some vb)
    (hcodeB : SlotsAt slots (st.pc + ((flatInsns (Expr.compile dst a)).length +
      (flatInsns [.stx .b8 fp dst (.ofInt (-8 * (dst.toNat : Int)))]).length))
      (flatInsns (Expr.compile (dst + 1) b)))
    (hcu : (Expr.compile dst a).length + 1 + (Expr.compile (dst + 1) b).length + 2 ≤ st.cuLeft)
    (hrun12 : runSteps slots env ((Expr.compile dst a).length + 1) st = some st2)
    (hinv2 : ExprFrameInv frameBase st2)
    (hpc2 : st2.pc = st.pc + ((flatInsns (Expr.compile dst a)).length +
      (flatInsns [.stx .b8 fp dst (.ofInt (-8 * (dst.toNat : Int)))]).length))
    (hcu2 : st2.cuLeft = st.cuLeft - ((Expr.compile dst a).length + 1))
    (hfr2 : st2.frames = st.frames)
    (hws20 : withoutStack st2.mem = withoutStack st.mem)
    (hinp2 : st2.mem.input = st.mem.input) (hhp2 : st2.mem.heap = st.mem.heap)
    (hro2 : st2.mem.rodata = st.mem.rodata) (hssz2 : st2.mem.stack.size = st.mem.stack.size)
    (hspillNat : (frameBase + sext16 (.ofInt (-8 * (dst.toNat : Int)))).toNat = frameBase.toNat - 8 * dst.toNat)
    (hrlt2 : ∀ r, r < dst.toNat → st2.regs[r]! = st.regs[r]!)
    (hrgt2 : ∀ r, a.regBound dst < r → st2.regs[r]! = st.regs[r]!)
    (hstks : ∃ s1 : ByteArray,
      (∀ idx, (a.maxSpill dst = 0 ∨
          idx < (frameBase.toNat - VADDR_STACK.toNat) - 8 * a.maxSpill dst ∨
          (frameBase.toNat - VADDR_STACK.toNat) - 8 * dst.toNat + 8 ≤ idx) →
        s1.get! idx = st.mem.stack.get! idx) ∧
      (∀ idx, (idx < (frameBase.toNat - 8 * dst.toNat) - VADDR_STACK.toNat ∨
          (frameBase.toNat - 8 * dst.toNat) - VADDR_STACK.toNat + 8 ≤ idx) →
        st2.mem.stack.get! idx = s1.get! idx))
    (hspillRead : ∀ st3 : VmState,
      st3.mem.input = st2.mem.input → st3.mem.heap = st2.mem.heap → st3.mem.rodata = st2.mem.rodata →
      st3.mem.stack.size = st2.mem.stack.size →
      (∀ k < 8, st3.mem.stack.get! ((frameBase + sext16 (.ofInt (-8 * (dst.toNat : Int)))).toNat - VADDR_STACK.toNat + k) =
        st2.mem.stack.get! ((frameBase + sext16 (.ofInt (-8 * (dst.toNat : Int)))).toNat - VADDR_STACK.toNat + k)) →
      st3.mem.loadWord? .b8 (frameBase + sext16 (.ofInt (-8 * (dst.toNat : Int)))) = some va) :
    ∃ st3 : VmState, BinNonlitMidPost slots env a b dst frameBase va vb st st3 := by
  obtain ⟨s1, hstk1, hspillOut⟩ := hstks
  have hd1_plus : (dst + 1).toNat = dst.toNat + 1 := by
    change (dst.toNat + 1) % 256 = dst.toNat + 1; omega
  obtain ⟨st3, hrun3, hinv3, hpc3, hcu3, hfr3, hrdst3, hinp3, hhp3, hro3, hssz3,
    _, _, _, hrlt3, hrgt3, hstk3⟩ :=
    ihb (dst + 1) vb st2 hinv2 (by rw [hd1_plus]; omega) hbreg hbspill hoffB
      (by rwa [hws20]) (by rwa [hpc2]) (by omega)
  have hreload : st3.mem.loadWord? .b8 (frameBase + sext16 (.ofInt (-8 * (dst.toNat : Int)))) = some va := by
    apply hspillRead st3 hinp3 hhp3 hro3 hssz3
    intro k _; apply hstk3 ((frameBase + sext16 (.ofInt (-8 * (dst.toNat : Int)))).toNat - VADDR_STACK.toNat + k)
    by_cases hbs0 : b.maxSpill (dst + 1) = 0
    · exact Or.inl hbs0
    · right; right; rw [hd1_plus, hspillNat]; have := hinv2.2.2.2.2.2.1; omega
  refine ⟨st3, runSteps_add slots env hrun12 hrun3, hinv3,
    by rw [hpc3, hpc2]; unfold flatLen; omega,
    by omega, by omega,
    hfr3.trans hfr2, hrdst3, hreload,
    hinp3.trans hinp2, hhp3.trans hhp2, hro3.trans hro2, hssz3.trans hssz2,
    fun r hr => (hrlt3 r (by rw [hd1_plus]; omega)).trans (hrlt2 r hr),
    fun r hr => (hrgt3 r (by unfold Expr.regBound; omega)).trans (hrgt2 r (by unfold Expr.regBound; omega)),
    fun idx hidx => nonlit_stack_frame_preserve hinv2.2.2.2.2.2.1 hd1 hd5 hstk1
      hspillOut (fun i hi => hstk3 i (by rwa [hd1_plus])) idx hidx⟩

private theorem bin_nonlit_eval_operands (slots : Array (Option Insn)) (env : HostEnv)
    (a b : Expr) (dst : Reg) (frameBase va vb : UInt64) (st : VmState)
    (iha : ExprIH slots env frameBase a) (ihb : ExprIH slots env frameBase b)
    (hinv : ExprFrameInv frameBase st) (hd1 : 1 ≤ dst.toNat) (hd5 : dst.toNat ≤ 5)
    (hareg : a.regBound dst ≤ 7) (hbreg : b.regBound (dst + 1) ≤ 7)
    (haspill : a.maxSpill dst ≤ 5) (hbspill : b.maxSpill (dst + 1) ≤ 5)
    (hoffA : a.offsetsValid = true) (hoffB : b.offsetsValid = true)
    (ha : a.eval? (withoutStack st.mem) = some va)
    (hb : b.eval? (withoutStack st.mem) = some vb)
    (hcodeA : SlotsAt slots st.pc (flatInsns (Expr.compile dst a)))
    (hcodeSp : SlotsAt slots (st.pc + (flatInsns (Expr.compile dst a)).length)
      (flatInsns [.stx .b8 fp dst (.ofInt (-8 * (dst.toNat : Int)))]))
    (hcodeB : SlotsAt slots (st.pc + ((flatInsns (Expr.compile dst a)).length +
      (flatInsns [.stx .b8 fp dst (.ofInt (-8 * (dst.toNat : Int)))]).length))
      (flatInsns (Expr.compile (dst + 1) b)))
    (hcu : (Expr.compile dst a).length + 1 + (Expr.compile (dst + 1) b).length + 2 ≤ st.cuLeft) :
    ∃ st3 : VmState, BinNonlitMidPost slots env a b dst frameBase va vb st st3 := by
  obtain ⟨st2, hrun12, hinv2, hpc2, hcu2, hfr2, hws20, hinp2, hhp2, hro2, hssz2,
    hspillNat, hrlt2, hrgt2, hstks, hspillRead⟩ :=
    bin_nonlit_eval_a_spill slots env a dst frameBase va st iha hinv hd1 hd5
      hareg haspill hoffA ha hcodeA hcodeSp (by omega)
  exact bin_nonlit_eval_b_from_spill slots env a b dst frameBase va vb st st2 ihb
    hd1 hd5 hbreg hbspill hoffB hb hcodeB hcu hrun12 hinv2 hpc2 hcu2 hfr2 hws20
    hinp2 hhp2 hro2 hssz2 hspillNat hrlt2 hrgt2 hstks hspillRead

private theorem bin_nonlit_unpack_code (slots : Array (Option Insn)) (pc : Nat)
    (op : AluOp) (a b : Expr) (dst : Reg) (hnl : ∀ vl, b ≠ .lit vl)
    (hcode : SlotsAt slots pc (flatInsns (Expr.compile dst (.bin op a b)))) :
    let pos : Int16 := .ofInt (-8 * (dst.toNat : Int))
    let p3 := pc + ((flatInsns (Expr.compile dst a)).length +
      (flatInsns [.stx .b8 fp dst pos]).length + (flatInsns (Expr.compile (dst + 1) b)).length)
    SlotsAt slots pc (flatInsns (Expr.compile dst a)) ∧
    SlotsAt slots (pc + (flatInsns (Expr.compile dst a)).length)
      (flatInsns [.stx .b8 fp dst pos]) ∧
    SlotsAt slots (pc + ((flatInsns (Expr.compile dst a)).length +
      (flatInsns [.stx .b8 fp dst pos]).length)) (flatInsns (Expr.compile (dst + 1) b)) ∧
    slots[p3]? = some (some (.ldx .b8 dst fp pos)) ∧
    slots[p3 + 1]? = some (some (.alu64Reg op dst (dst + 1))) ∧
    p3 + 2 = pc + flatLen (Expr.compile dst (.bin op a b)) ∧
    (Expr.compile dst (.bin op a b)).length =
      (Expr.compile dst a).length + 1 + (Expr.compile (dst + 1) b).length + 2 := by
  intro pos p3
  have hcomp := expr_compile_bin_nonlit dst op a b hnl; dsimp only at hcomp
  rw [hcomp] at hcode ⊢
  rw [flatInsns_append, flatInsns_append, flatInsns_append,
      slotsAt_append, slotsAt_append, slotsAt_append] at hcode
  have hcB := hcode.1.2; rw [List.length_append] at hcB
  have htail := hcode.2; rw [List.length_append, List.length_append] at htail
  have h0 := htail 0 (Nat.zero_lt_succ 1); rw [Nat.add_zero] at h0
  have h1 := htail 1 (Nat.lt_succ_self 1); rw [Nat.add_assoc] at h1
  refine ⟨hcode.1.1.1, hcode.1.1.2, hcB, h0, h1, ?_, ?_⟩
  · dsimp only [p3]
    rw [flatLen_append, flatLen_append, flatLen_append]
    unfold flatLen
    change _ + (_ + 1 + _) + 2 = _ + (_ + 1 + _ + 2); omega
  · simp only [List.length_append, List.length_cons, List.length_nil]

private theorem bin_nonlit_finish_post (slots : Array (Option Insn)) (env : HostEnv)
    (op : AluOp) (a b : Expr) (dst : Reg) (frameBase va vb v : UInt64) (st st3 : VmState)
    (hd7 : dst.toNat ≤ 7)
    (hmaxT : Expr.regBound dst (.bin op a b) = max (a.maxTemp dst) (b.maxTemp (dst + 1)))
    (hmaxS : Expr.maxSpill dst (.bin op a b) =
      max dst.toNat (max (a.maxSpill dst) (b.maxSpill (dst + 1))))
    (halu : evalAlu64 op va vb = some v)
    (hmid : BinNonlitMidPost slots env a b dst frameBase va vb st st3)
    (htail0 : slots[st3.pc]? = some (some (.ldx .b8 dst fp (.ofInt (-8 * (dst.toNat : Int))))))
    (htail1 : slots[st3.pc + 1]? = some (some (.alu64Reg op dst (dst + 1))))
    (hpcEnd : st3.pc + 2 = st.pc + flatLen (Expr.compile dst (.bin op a b)))
    (hlenEq : (Expr.compile dst (.bin op a b)).length =
      (Expr.compile dst a).length + 1 + (Expr.compile (dst + 1) b).length + 2) :
    ExprCompilePost slots env (.bin op a b) dst frameBase v st := by
  obtain ⟨hrun13, hinv3, _, hcu3, hcu3_2, hfr3, hrdst3, hreload,
    hinp3, hhp3, hro3, hssz3, hrlt3, hrgt3, hstk3⟩ := hmid
  obtain ⟨st5, hrun45, hinv5, hpc5, hcu5, hfr5, hmem5, hr5dst, hr5other⟩ :=
    expr_reload_combine_steps slots env op dst (.ofInt (-8 * (dst.toNat : Int)))
      frameBase va vb v st3 hinv3 hd7 hcu3_2 hrdst3 hreload halu htail0 htail1
  have hrunAll := runSteps_add slots env hrun13 hrun45
  rw [hlenEq.symm] at hrunAll
  unfold ExprCompilePost; rw [hmaxS]
  refine ⟨st5, hrunAll, hinv5,
    hpc5.trans hpcEnd, by omega, hfr5.trans hfr3, hr5dst,
    by rw [hmem5]; exact hinp3, by rw [hmem5]; exact hhp3,
    by rw [hmem5]; exact hro3, by rw [hmem5]; exact hssz3,
    hinv5.2.1, hinv5.2.2.1, hinv5.2.2.2.1,
    fun r hr => (hr5other r (by omega)).trans (hrlt3 r hr),
    fun r hr => ?_, fun idx hidx => ?_⟩
  · rw [hmaxT] at hr
    have _ : dst.toNat ≤ a.maxTemp dst := dst_le_maxTemp dst a
    exact (hr5other r (by omega)).trans (hrgt3 r hr)
  · rw [hmem5]; exact hstk3 idx hidx

private theorem expr_compile_bin_nonlit_post (slots : Array (Option Insn)) (env : HostEnv)
    (op : AluOp) (a b : Expr) (dst : Reg) (frameBase va vb v : UInt64) (st : VmState)
    (hnl : ∀ vl, b ≠ .lit vl)
    (iha : ExprIH slots env frameBase a) (ihb : ExprIH slots env frameBase b)
    (hinv : ExprFrameInv frameBase st) (hd1 : 1 ≤ dst.toNat)
    (hreg : (Expr.bin op a b).regBound dst ≤ 7)
    (hspill : (Expr.bin op a b).maxSpill dst ≤ 5)
    (hoffA : a.offsetsValid = true) (hoffB : b.offsetsValid = true)
    (ha : a.eval? (withoutStack st.mem) = some va)
    (hb : b.eval? (withoutStack st.mem) = some vb)
    (halu : evalAlu64 op va vb = some v)
    (hcode : SlotsAt slots st.pc (flatInsns (Expr.compile dst (.bin op a b))))
    (hcu : (Expr.compile dst (.bin op a b)).length ≤ st.cuLeft) :
    ExprCompilePost slots env (.bin op a b) dst frameBase v st := by
  have hd7 : dst.toNat ≤ 7 := Nat.le_trans (dst_le_maxTemp dst (.bin op a b)) hreg
  obtain ⟨hcA, hcSp, hcB, htail0, htail1, hpcEnd, hlenEq⟩ :=
    bin_nonlit_unpack_code slots st.pc op a b dst hnl hcode
  have hmaxT : Expr.regBound dst (.bin op a b) = max (a.maxTemp dst) (b.maxTemp (dst + 1)) := by
    cases b with | lit vl => exact False.elim (hnl vl rfl) | _ => rfl
  have hmaxS : Expr.maxSpill dst (.bin op a b) =
      max dst.toNat (max (a.maxSpill dst) (b.maxSpill (dst + 1))) := by
    cases b with | lit vl => exact False.elim (hnl vl rfl) | _ => rfl
  have hreg' := hreg; rw [hmaxT] at hreg'
  have hspill' := hspill; rw [hmaxS] at hspill'
  obtain ⟨st3, hmid⟩ :=
    bin_nonlit_eval_operands slots env a b dst frameBase va vb st iha ihb hinv hd1
      (Nat.le_trans (Nat.le_max_left _ _) hspill')
      (Nat.le_trans (Nat.le_max_left _ _) hreg') (Nat.le_trans (Nat.le_max_right _ _) hreg')
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hspill'))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hspill'))
      hoffA hoffB ha hb hcA hcSp hcB (by rw [← hlenEq]; exact hcu)
  have hpcBase3 := hmid.2.2.1
  exact bin_nonlit_finish_post slots env op a b dst frameBase va vb v st st3 hd7
    hmaxT hmaxS halu hmid (by rw [hpcBase3]; exact htail0) (by rw [hpcBase3]; exact htail1)
    (by rw [hpcBase3]; exact hpcEnd) hlenEq

/-- **[Mechanized] Soundness of `Expr.compile` against `Sbpf.stepInsn` (`runSteps`)**:
    Evaluating `e` on non-stack memory `withoutStack st.mem = some v` guarantees that stepping
    `Expr.compile dst e` computes `v` into `regs[dst]`, never mutates `input`, `heap`, or `rodata`,
    preserves `r8 = VADDR_INPUT`, `r9 = VADDR_HEAP`, `r10 = frameBase`, preserves all registers
    `< dst` and `> e.regBound dst`, and preserves every stack byte outside the expression's spill
    window (`[frameBase - 8 * maxSpill .. frameBase - 8 * dst + 8)` ⊆ `[frameBase - 40, frameBase)`
    when `maxSpill ≤ 5`, leaving `compileLeaf`'s `-48, -56, -64` slots untouched!). -/
theorem expr_compile_exec_sound (slots : Array (Option Insn)) (env : HostEnv)
    (e : Expr) (dst : Reg) (frameBase v : UInt64) (st : VmState)
    (hinv : ExprFrameInv frameBase st)
    (hd1 : 1 ≤ dst.toNat)
    (hreg : e.regBound dst ≤ 7)
    (hspill : e.maxSpill dst ≤ 5)
    (hoff : e.offsetsValid = true)
    (heval : e.eval? (withoutStack st.mem) = some v)
    (hcode : SlotsAt slots st.pc (flatInsns (Expr.compile dst e)))
    (hcu : (Expr.compile dst e).length ≤ st.cuLeft) :
    ∃ st' : VmState,
      runSteps slots env (Expr.compile dst e).length st = some st' ∧
      ExprFrameInv frameBase st' ∧
      st'.pc = st.pc + flatLen (Expr.compile dst e) ∧
      st'.cuLeft = st.cuLeft - (Expr.compile dst e).length ∧
      st'.frames = st.frames ∧
      st'.regs[dst.toNat]! = v ∧
      st'.mem.input = st.mem.input ∧
      st'.mem.heap = st.mem.heap ∧
      st'.mem.rodata = st.mem.rodata ∧
      st'.mem.stack.size = st.mem.stack.size ∧
      st'.regs[8]! = VADDR_INPUT ∧
      st'.regs[9]! = VADDR_HEAP ∧
      st'.regs[10]! = frameBase ∧
      (∀ r, r < dst.toNat → st'.regs[r]! = st.regs[r]!) ∧
      (∀ r, e.regBound dst < r → st'.regs[r]! = st.regs[r]!) ∧
      (∀ idx,
        (e.maxSpill dst = 0 ∨
          idx < (frameBase.toNat - VADDR_STACK.toNat) - 8 * e.maxSpill dst ∨
          (frameBase.toNat - VADDR_STACK.toNat) - 8 * dst.toNat + 8 ≤ idx) →
        st'.mem.stack.get! idx = st.mem.stack.get! idx) := by
  change ExprCompilePost slots env e dst frameBase v st
  induction e generalizing dst v st with
  | lit x => exact expr_compile_lit_post slots env x dst frameBase v st hinv hd1 hreg heval hcode hcu
  | heapAddr off => exact expr_compile_heapAddr_post slots env off dst frameBase v st hinv hd1 hreg heval hcode hcu
  | inputAddr => exact expr_compile_inputAddr_post slots env dst frameBase v st hinv hd1 hreg heval hcode hcu
  | loadHeap w off => exact expr_compile_loadHeap_post slots env w off dst frameBase v st hinv hd1 hreg hoff heval hcode hcu
  | load w b off ih => exact expr_compile_load_post slots env w b off dst frameBase v st ih hinv hd1 hreg hspill hoff heval hcode hcu
  | bin op a b iha ihb =>
    simp only [expr_eval?_bin, Option.bind] at heval
    cases ha : a.eval? (withoutStack st.mem) <;> simp [ha] at heval
    rename_i va
    cases hb : b.eval? (withoutStack st.mem) <;> simp [hb] at heval
    rename_i vb
    simp only [Expr.offsetsValid, Bool.and_eq_true] at hoff
    by_cases hblit : ∃ vl, b = .lit vl
    · obtain ⟨vl, rfl⟩ := hblit
      simp only [expr_eval?_lit, Option.some.injEq] at hb; subst hb
      exact expr_compile_bin_lit_post slots env op a vl dst frameBase va v st iha hinv hd1 hreg hspill hoff.1 ha heval hcode hcu
    · exact expr_compile_bin_nonlit_post slots env op a b dst frameBase va vb v st
        (fun vl h => hblit ⟨vl, h⟩) iha ihb hinv hd1 hreg hspill hoff.1 hoff.2 ha hb heval hcode hcu

/-- Evaluate a structured `Cond` against the VM register file. -/
noncomputable def evalCond (c : Cond) (regs : Array UInt64) : Bool :=
  match c.src with
  | .reg r => evalJmp64 c.op regs[c.dst.toNat]! regs[r.toNat]!
  | .imm i => evalJmp64 c.op regs[c.dst.toNat]! (sext32 i)

theorem evalJmp64_negateCond (op : JmpCond) (a b : UInt64) :
    evalJmp64 (negateCond op) a b = !evalJmp64 op a b := by
  cases op
  · simp only [negateCond, evalJmp64]; cases h : (a == b) <;> simp [bne, h]
  · simp only [negateCond, evalJmp64]
    by_cases h : b < a
    · have h1 : ¬ (a ≤ b) := by change ¬ (a.toNat ≤ b.toNat); change b.toNat < a.toNat at h; omega
      simp [h, h1]
    · have h1 : a ≤ b := by change a.toNat ≤ b.toNat; change ¬ (b.toNat < a.toNat) at h; omega
      simp [h, h1]
  · simp only [negateCond, evalJmp64]
    by_cases h : a < b
    · have h1 : ¬ (b ≤ a) := by change ¬ (b.toNat ≤ a.toNat); change a.toNat < b.toNat at h; omega
      simp [h, h1]
    · have h1 : b ≤ a := by change b.toNat ≤ a.toNat; change ¬ (a.toNat < b.toNat) at h; omega
      simp [h, h1]
  · simp only [negateCond, evalJmp64]; cases h : (a == b) <;> simp [bne, h]
  · simp only [negateCond, evalJmp64]
    by_cases h : a < b
    · have h1 : ¬ (b ≤ a) := by change ¬ (b.toNat ≤ a.toNat); change a.toNat < b.toNat at h; omega
      simp [h, h1]
    · have h1 : b ≤ a := by change b.toNat ≤ a.toNat; change ¬ (a.toNat < b.toNat) at h; omega
      simp [h, h1]
  · simp only [negateCond, evalJmp64]
    by_cases h : b < a
    · have h1 : ¬ (a ≤ b) := by change ¬ (a.toNat ≤ b.toNat); change b.toNat < a.toNat at h; omega
      simp [h, h1]
    · have h1 : a ≤ b := by change a.toNat ≤ b.toNat; change ¬ (b.toNat < a.toNat) at h; omega
      simp [h, h1]

theorem evalCond_negate (c : Cond) (regs : Array UInt64) :
    evalCond { c with op := negateCond c.op } regs = !evalCond c regs := by
  cases c with
  | mk op dst src =>
    cases src <;> simp [evalCond, evalJmp64_negateCond]

/-- Well-formedness of a `Test` for `Test.compileSetup` (`r1..r7` temporaries, spill slots `≤ 5`). -/
noncomputable def _root_.Smashies.Stm.Test.compileValid (t : Test) : Bool :=
  t.lhs.offsetsValid && t.rhs.offsetsValid &&
  decide (t.lhs.regBound r1 ≤ 7) && decide (t.lhs.maxSpill r1 ≤ 5) &&
  decide (t.rhs.regBound r2 ≤ 7) && decide (t.rhs.maxSpill r2 ≤ 5)

private theorem test_reload_r1_step (slots : Array (Option Insn)) (env : HostEnv)
    (cond : JmpCond) (frameBase va vb : UInt64) (st3 : VmState)
    (hinv3 : ExprFrameInv frameBase st3)
    (hcu3 : 1 ≤ st3.cuLeft)
    (hr2_3 : st3.regs[r2.toNat]! = vb)
    (hreload : st3.mem.loadWord? .b8 (frameBase + sext16 (-8)) = some va)
    (hpcLdx : slots[st3.pc]? = some (some (.ldx .b8 r1 fp (-8)))) :
    ∃ st4 : VmState,
      runSteps slots env 1 st3 = some st4 ∧
      ExprFrameInv frameBase st4 ∧
      st4.pc = st3.pc + 1 ∧
      st4.cuLeft = st3.cuLeft - 1 ∧
      st4.frames = st3.frames ∧
      st4.mem = st3.mem ∧
      evalCond ⟨cond, r1, .reg r2⟩ st4.regs = evalJmp64 cond va vb ∧
      evalCond { (⟨cond, r1, .reg r2⟩ : Cond) with op := negateCond cond } st4.regs =
        !evalJmp64 cond va vb := by
  let st4 : VmState := { st3 with regs := st3.regs.set! 1 va, pc := st3.pc + 1, cuLeft := st3.cuLeft - 1 }
  have hstepLdx : stepInsn slots env st3 = .next st4 :=
    stepInsn_ldx slots env .b8 r1 fp (-8) va st3 hcu3 hinv3.1
      (by decide) (by decide) hpcLdx (by rw [show fp.toNat = 10 from rfl, hinv3.2.2.2.1]; exact hreload)
  obtain ⟨hinv4, hr4_1, _, _, _, hr4other⟩ := exprFrameInv_set_reg frameBase st3 1 va hinv3 (by decide)
  have hr2_3' : st3.regs[2]! = vb := hr2_3
  have hevc : evalCond ⟨cond, r1, .reg r2⟩ st4.regs = evalJmp64 cond va vb := by
    unfold evalCond; dsimp only
    rw [show r1.toNat = 1 from rfl, show r2.toNat = 2 from rfl, hr4_1, hr4other 2 (by decide), hr2_3']
  have hnegC := evalCond_negate ⟨cond, r1, .reg r2⟩ st4.regs
  dsimp only at hnegC
  exact ⟨st4, runSteps_one _ _ _ _ hstepLdx, hinv4, rfl, rfl, rfl, rfl, hevc, hnegC.trans (congrArg Bool.not hevc)⟩

private theorem test_reg_eval_operands (slots : Array (Option Insn)) (env : HostEnv)
    (lhs rhs : Expr) (frameBase va vb : UInt64) (st : VmState)
    (hinv : ExprFrameInv frameBase st)
    (hoffL : lhs.offsetsValid = true) (hoffR : rhs.offsetsValid = true)
    (hregL : lhs.regBound r1 ≤ 7) (hspL : lhs.maxSpill r1 ≤ 5)
    (hregR : rhs.regBound r2 ≤ 7) (hspR : rhs.maxSpill r2 ≤ 5)
    (hla : lhs.eval? (withoutStack st.mem) = some va)
    (hrb : rhs.eval? (withoutStack st.mem) = some vb)
    (hcodeL : SlotsAt slots st.pc (flatInsns (lhs.compile r1)))
    (hcodeSp : SlotsAt slots (st.pc + (flatInsns (lhs.compile r1)).length)
      (flatInsns [.stx .b8 fp r1 (-8)]))
    (hcodeR : SlotsAt slots (st.pc + ((flatInsns (lhs.compile r1)).length +
      (flatInsns [.stx .b8 fp r1 (-8)]).length)) (flatInsns (rhs.compile r2)))
    (hcu : (lhs.compile r1).length + 1 + (rhs.compile r2).length + 1 ≤ st.cuLeft) :
    let nSteps := (lhs.compile r1).length + 1 + (rhs.compile r2).length
    ∃ st3 : VmState,
      runSteps slots env nSteps st = some st3 ∧
      ExprFrameInv frameBase st3 ∧
      st3.pc = st.pc + ((flatInsns (lhs.compile r1)).length +
        (flatInsns [.stx .b8 fp r1 (-8)]).length + (flatInsns (rhs.compile r2)).length) ∧
      st3.cuLeft = st.cuLeft - nSteps ∧
      1 ≤ st3.cuLeft ∧
      st3.frames = st.frames ∧
      st3.regs[r2.toNat]! = vb ∧
      st3.mem.loadWord? .b8 (frameBase + sext16 (-8)) = some va ∧
      st3.mem.input = st.mem.input ∧
      st3.mem.heap = st.mem.heap ∧
      st3.mem.rodata = st.mem.rodata := by
  intro nSteps
  obtain ⟨st1, hrun1, hinv1, hpc1, hcu1, hfr1, hr1_1, hinp1, hhp1, hro1, _,
    _, _, _, _, _, _⟩ :=
    expr_compile_exec_sound slots env lhs r1 frameBase va st hinv
      (by decide) hregL hspL hoffL hla hcodeL (by omega)
  have hposEq : (-8 : Int16) = .ofInt (-8 * (r1.toNat : Int)) := by decide
  obtain ⟨sSpill, hrunSpill, hinv2, _, hws21, hspillNat, _, hspillRead⟩ :=
    expr_spill_step slots env r1 frameBase va st1 hinv1 (by decide) (by decide) (by omega) hr1_1
      (by rw [← hposEq, hpc1]; exact (slotsAt_singleton _ _ _).mp hcodeSp)
  let st2 : VmState := { st1 with mem := { st1.mem with stack := sSpill }, pc := st1.pc + 1, cuLeft := st1.cuLeft - 1 }
  have hrb2 : rhs.eval? (withoutStack st2.mem) = some vb := by
    have hws10 : withoutStack st1.mem = withoutStack st.mem := by simp only [withoutStack, hinp1, hhp1, hro1]
    rw [hws21, hws10]; exact hrb
  obtain ⟨st3, hrun3, hinv3, hpc3, hcu3, hfr3, hr2_3, hinp3, hhp3, hro3, hssz3,
    _, _, _, _, _, hstk3⟩ :=
    expr_compile_exec_sound slots env rhs r2 frameBase vb st2 hinv2
      (by decide) hregR hspR hoffR hrb2
      (by have heqPc2 : st2.pc = st.pc + ((flatInsns (Expr.compile r1 lhs)).length +
              (flatInsns [.stx .b8 fp r1 (-8)]).length) := by dsimp [st2]; rw [hpc1]; rfl
          rwa [heqPc2])
      (by dsimp [st2]; omega)
  have hreload : st3.mem.loadWord? .b8 (frameBase + sext16 (-8)) = some va := by
    rw [hposEq]; apply hspillRead st3 hinp3 hhp3 hro3 hssz3
    intro k hk; apply hstk3 ((frameBase + sext16 (.ofInt (-8 * (r1.toNat : Int)))).toNat - VADDR_STACK.toNat + k)
    right; right; rw [show r2.toNat = 2 from rfl, hspillNat, show r1.toNat = 1 from rfl]
    have := hinv1.2.2.2.2.2.1; omega
  exact ⟨st3, runSteps_add slots env (runSteps_add slots env hrun1 hrunSpill) hrun3, hinv3,
    by rw [hpc3]; dsimp [st2]; rw [hpc1]; unfold flatLen; change _ + 1 + _ = _ + (_ + 1 + _); omega,
    by dsimp [st2, nSteps] at hcu3 ⊢; omega,
    by dsimp [st2] at hcu3; omega,
    hfr3.trans hfr1, hr2_3, hreload,
    hinp3.trans hinp1, hhp3.trans hhp1, hro3.trans hro1⟩

private theorem test_compileSetup_reg_branch (slots : Array (Option Insn)) (env : HostEnv)
    (t : Test) (frameBase va vb : UInt64) (st : VmState)
    (hinv : ExprFrameInv frameBase st)
    (hoffL : t.lhs.offsetsValid = true) (hoffR : t.rhs.offsetsValid = true)
    (hregL : t.lhs.regBound r1 ≤ 7) (hspL : t.lhs.maxSpill r1 ≤ 5)
    (hregR : t.rhs.regBound r2 ≤ 7) (hspR : t.rhs.maxSpill r2 ≤ 5)
    (hla : t.lhs.eval? (withoutStack st.mem) = some va)
    (hrb : t.rhs.eval? (withoutStack st.mem) = some vb)
    (hcs : t.compileSetup =
      (t.lhs.compile r1 ++ [.stx .b8 fp r1 (-8)] ++ t.rhs.compile r2 ++ [.ldx .b8 r1 fp (-8)],
       ⟨t.cond, r1, .reg r2⟩))
    (hcode : SlotsAt slots st.pc (flatInsns (t.compileSetup).1))
    (hcu : (t.compileSetup).1.length ≤ st.cuLeft) :
    ∃ st' : VmState,
      runSteps slots env (t.compileSetup).1.length st = some st' ∧
      ExprFrameInv frameBase st' ∧
      st'.pc = st.pc + flatLen (t.compileSetup).1 ∧
      st'.cuLeft = st.cuLeft - (t.compileSetup).1.length ∧
      st'.frames = st.frames ∧
      st'.mem.input = st.mem.input ∧
      st'.mem.heap = st.mem.heap ∧
      st'.mem.rodata = st.mem.rodata ∧
      evalCond (t.compileSetup).2 st'.regs = evalJmp64 t.cond va vb ∧
      evalCond { (t.compileSetup).2 with op := negateCond (t.compileSetup).2.op } st'.regs =
        !evalJmp64 t.cond va vb := by
  rw [hcs] at hcode hcu ⊢; dsimp only at hcode hcu ⊢
  rw [flatInsns_append, flatInsns_append, flatInsns_append,
      slotsAt_append, slotsAt_append, slotsAt_append] at hcode
  simp only [List.length_append, List.length_singleton] at hcu ⊢
  have hcR := hcode.1.2; rw [List.length_append] at hcR
  obtain ⟨st3, hrun13, hinv3, hpcBase3, hcu3, hcu3_1, hfr3, hr2_3, hreload, hinp3, hhp3, hro3⟩ :=
    test_reg_eval_operands slots env t.lhs t.rhs frameBase va vb st hinv
      hoffL hoffR hregL hspL hregR hspR hla hrb hcode.1.1.1 hcode.1.1.2 hcR hcu
  obtain ⟨st4, hrun4, hinv4, hpc4, hcu4, hfr4, hmem4, hevc, hnegc⟩ :=
    test_reload_r1_step slots env t.cond frameBase va vb st3 hinv3 hcu3_1
      hr2_3 hreload (by have hcL := hcode.2; rw [List.length_append, List.length_append] at hcL; rw [hpcBase3]; exact (slotsAt_singleton _ _ _).mp hcL)
  exact ⟨st4, runSteps_add slots env hrun13 hrun4, hinv4,
    by rw [hpc4, hpcBase3, flatLen_append, flatLen_append, flatLen_append]; simp only [flatLen, flatInsns, List.flatMap_singleton, insnSlots, List.length_singleton]; omega,
    by omega, hfr4.trans hfr3,
    by rw [hmem4]; exact hinp3, by rw [hmem4]; exact hhp3, by rw [hmem4]; exact hro3,
    hevc, hnegc⟩

/-- **[Mechanized] Soundness of `Test.compileSetup`**:
    When `t.eval? (withoutStack st.mem) = some b`, executing `(t.compileSetup).1` reaches `st'`
    with `evalCond (t.compileSetup).2 st'.regs = b`, preserving `input`, `heap`, `rodata`,
    base registers `r8, r9, r10`, and all stack bytes outside `[frameBase - 40, frameBase)`,
    and `{ cond with op := negateCond cond.op }` evaluates to `!b` (branching to guard exit iff `b = false`). -/
theorem test_compileSetup_sound (slots : Array (Option Insn)) (env : HostEnv)
    (t : Test) (frameBase : UInt64) (b : Bool) (st : VmState)
    (hinv : ExprFrameInv frameBase st)
    (hvalid : t.compileValid = true)
    (heval : t.eval? (withoutStack st.mem) = some b)
    (hcode : SlotsAt slots st.pc (flatInsns (t.compileSetup).1))
    (hcu : (t.compileSetup).1.length ≤ st.cuLeft) :
    ∃ st' : VmState,
      runSteps slots env (t.compileSetup).1.length st = some st' ∧
      ExprFrameInv frameBase st' ∧
      st'.pc = st.pc + flatLen (t.compileSetup).1 ∧
      st'.cuLeft = st.cuLeft - (t.compileSetup).1.length ∧
      st'.frames = st.frames ∧
      st'.mem.input = st.mem.input ∧
      st'.mem.heap = st.mem.heap ∧
      st'.mem.rodata = st.mem.rodata ∧
      evalCond (t.compileSetup).2 st'.regs = b ∧
      evalCond { (t.compileSetup).2 with op := negateCond (t.compileSetup).2.op } st'.regs = !b := by
  unfold Test.eval? at heval
  simp only [bind, Option.bind, pure] at heval
  cases hla : t.lhs.eval? (withoutStack st.mem) <;> simp [hla] at heval
  rename_i va
  cases hrb : t.rhs.eval? (withoutStack st.mem) <;> simp [hrb] at heval
  rename_i vb
  subst heval
  simp only [Test.compileValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨⟨⟨⟨⟨hoffL, hoffR⟩, hregL⟩, hspL⟩, hregR⟩, hspR⟩ := hvalid
  by_cases hfast : ∃ v, t.rhs = .lit v ∧ isSigned32 v = true
  · obtain ⟨v, hrhs, hs32⟩ := hfast
    rw [hrhs] at hrb; simp only [expr_eval?_lit, Option.some.injEq] at hrb; subst hrb
    have hcs : t.compileSetup = (t.lhs.compile r1, ⟨t.cond, r1, .imm v.toUInt32.toInt32⟩) := by
      unfold Test.compileSetup; simp [Id.run, hrhs, hs32]; rfl
    rw [hcs] at hcode hcu ⊢; dsimp only at hcode hcu ⊢
    obtain ⟨st', hrun, hinv', hpc', hcu', hfr', hr1', hinp', hhp', hro', _⟩ :=
      expr_compile_exec_sound slots env t.lhs r1 frameBase va st hinv
        (by decide) hregL hspL hoffL hla hcode hcu
    have hevc : evalCond ⟨t.cond, r1, .imm v.toUInt32.toInt32⟩ st'.regs = evalJmp64 t.cond va v := by
      unfold evalCond; dsimp only; rw [hr1', sext32_isSigned32 v hs32]
    refine ⟨st', hrun, hinv', hpc', hcu', hfr', hinp', hhp', hro', hevc, ?_⟩
    have hnegC := evalCond_negate ⟨t.cond, r1, .imm v.toUInt32.toInt32⟩ st'.regs
    dsimp only at hnegC; rw [hnegC, hevc]
  · have hjobs : compileJobs [.expr r1 t.lhs, .insns [.stx .b8 fp r1 (-8)], .expr r2 t.rhs,
        .insns [.ldx .b8 r1 fp (-8)]] =
        t.lhs.compile r1 ++ [.stx .b8 fp r1 (-8)] ++ t.rhs.compile r2 ++ [.ldx .b8 r1 fp (-8)] := by
      change compileJobs ([.expr r1 t.lhs] ++ [.insns [.stx .b8 fp r1 (-8)]] ++
        [.expr r2 t.rhs] ++ [.insns [.ldx .b8 r1 fp (-8)]]) = _
      rw [compileJobs_append, compileJobs_append, compileJobs_append,
          compileJobs_expr, compileJobs_insns, compileJobs_expr, compileJobs_insns]
    have hcs : t.compileSetup =
        (t.lhs.compile r1 ++ [.stx .b8 fp r1 (-8)] ++ t.rhs.compile r2 ++ [.ldx .b8 r1 fp (-8)],
         ⟨t.cond, r1, .reg r2⟩) := by
      rw [← hjobs]; unfold Test.compileSetup
      cases hr : t.rhs with
      | lit v =>
        have hns : isSigned32 v = false := Bool.eq_false_iff.mpr (fun hs => hfast ⟨v, hr, hs⟩)
        simp [Id.run, hns]; rfl
      | _ => rfl
    exact test_compileSetup_reg_branch slots env t frameBase va vb st hinv
      hoffL hoffR hregL hspL hregR hspR hla hrb hcs hcode hcu

/-- Exact branching behavior of `Cond.jump` in `Sbpf.stepInsn` (used by `.guard`, `.ite`, `.unless`, `.loop`). -/
theorem cond_jump_step_iff (slots : Array (Option Insn)) (env : HostEnv)
    (c : Cond) (off : Int16) (st : VmState)
    (hcu : 1 ≤ st.cuLeft)
    (hrsz : st.regs.size = 11)
    (hdst : c.dst.toNat < 11)
    (hsrc : match c.src with | .reg r => r.toNat < 11 | .imm _ => True)
    (hpc : slots[st.pc]? = some (some (c.jump off)))
    (htgt : 0 ≤ (st.pc : Int) + 1 + off.toInt) :
    stepInsn slots env st = .next
      { st with
        pc := if evalCond c st.regs then ((st.pc : Int) + 1 + off.toInt).toNat else st.pc + 1
        cuLeft := st.cuLeft - 1 } := by
  have hcu0 : (st.cuLeft == 0) = false := by
    apply Bool.eq_false_iff.mpr; intro h; have := beq_iff_eq.mp h; omega
  have hrszB : (st.regs.size != 11) = false := by simp [hrsz]
  cases c with
  | mk op dst src =>
    cases src with
    | reg r =>
      dsimp only [Cond.jump, evalCond] at hpc hdst hsrc ⊢
      have hd11 : (decide (dst.toNat ≥ 11) || decide (r.toNat ≥ 11)) = false := by
        apply Bool.eq_false_iff.mpr; intro h
        rcases (Bool.or_eq_true _ _).mp h with h1 | h2 <;> (have := of_decide_eq_true ‹_›; omega)
      unfold stepInsn
      simp only [hcu0, hrszB, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hpc, hd11]
      by_cases hb : evalJmp64 op st.regs[dst.toNat]! st.regs[r.toNat]! = true
      · have hnn : ¬ ((st.pc : Int) + 1 + off.toInt < 0) := by omega
        simp [hb, hnn]
      · have hbf : evalJmp64 op st.regs[dst.toNat]! st.regs[r.toNat]! = false :=
          Bool.eq_false_iff.mpr hb
        have hnn : ¬ ((st.pc : Int) + 1 < 0) := by omega
        simp [hbf, hnn]
    | imm i =>
      dsimp only [Cond.jump, evalCond] at hpc hdst ⊢
      have hd11 : ¬ (dst.toNat ≥ 11) := by omega
      unfold stepInsn
      simp only [hcu0, hrszB, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hpc, hd11]
      by_cases hb : evalJmp64 op st.regs[dst.toNat]! (sext32 i) = true
      · have hnn : ¬ ((st.pc : Int) + 1 + off.toInt < 0) := by omega
        simp [hb, hnn]
      · have hbf : evalJmp64 op st.regs[dst.toNat]! (sext32 i) = false :=
          Bool.eq_false_iff.mpr hb
        have hnn : ¬ ((st.pc : Int) + 1 < 0) := by omega
        simp [hbf, hnn]

/-! ### 4. Structural `Stm.compile` Decomposition (`postorder_foldl_combine_eq`) -/

/-- Direct structural tree compiler equivalent to the tail-recursive `postorder` + `combine` pass. -/
noncomputable def _root_.Smashies.Stm.Stm.compileTree : Stm → Code
  | .seq a b => .seq a.compileTree b.compileTree
  | .ite t a b =>
    let (setup, c) := t.compileSetup
    .seq (.ops setup) (.ite c a.compileTree b.compileTree)
  | .whileLoop b t =>
    let (setup, c) := t.compileSetup
    .loop (.seq b.compileTree (.ops setup)) c
  | s => compileLeaf s

/-- Explicit postorder flattening matching `postorder [s] []`. -/
noncomputable def _root_.Smashies.Stm.Stm.postList : Stm → List Stm
  | .seq a b => b.postList ++ a.postList ++ [.seq a b]
  | .ite t a b => b.postList ++ a.postList ++ [.ite t a b]
  | .whileLoop b t => b.postList ++ [.whileLoop b t]
  | s => [s]

private theorem postorder_eq_ind (n : Nat) :
    ∀ (work acc : List Stm),
      (work.map sizeOf).sum ≤ n →
      postorder work acc = (work.reverse.flatMap Stm.postList) ++ acc := by
  induction n with
  | zero =>
    intro work acc hle
    cases work with
    | nil => simp [postorder]
    | cons s rest => cases s <;> simp at hle
  | succ n ih =>
    intro work acc hle
    cases work with
    | nil => simp [postorder]
    | cons s rest =>
      cases s with
      | seq a b =>
        simp only [List.map_cons, List.sum_cons] at hle
        simp only [postorder]
        rw [ih (a :: b :: rest) (.seq a b :: acc) (by simp at *; omega)]
        simp [Stm.postList, List.flatMap_append, List.append_assoc]
      | ite t a b =>
        simp only [List.map_cons, List.sum_cons] at hle
        simp only [postorder]
        rw [ih (a :: b :: rest) (.ite t a b :: acc) (by simp at *; omega)]
        simp [Stm.postList, List.flatMap_append, List.append_assoc]
      | whileLoop b t =>
        simp only [List.map_cons, List.sum_cons] at hle
        simp only [postorder]
        rw [ih (b :: rest) (.whileLoop b t :: acc) (by simp at *; omega)]
        simp [Stm.postList, List.flatMap_append, List.append_assoc]
      | nop | storeHeap _ _ _ | store _ _ _ _ | must _ _ | sha256 _ _ _ | getClock _
      | returnDigest _ | getRent _ | invokeSigned _ _ _ _ _ | findPda _ _ _ _ _
      | memcpyWords _ _ _ | memeq32 _ _ _ | callFn _ _ _ _ _ =>
        simp only [List.map_cons, List.sum_cons] at hle
        simp only [postorder]
        rw [ih rest (_ :: acc) (by simp at *; omega)]
        simp [Stm.postList, List.flatMap_append, List.append_assoc]

theorem postorder_eq_postList (work acc : List Stm) :
    postorder work acc = (work.reverse.flatMap Stm.postList) ++ acc :=
  postorder_eq_ind ((work.map sizeOf).sum) work acc (Nat.le_refl _)

theorem postList_foldl_combine (s : Stm) :
    ∀ (stack : List Code), s.postList.foldl combine stack = s.compileTree :: stack := by
  induction s with
  | seq a b iha ihb =>
    intro stack
    simp only [Stm.postList, List.foldl_append, ihb, iha, List.foldl_cons, List.foldl_nil]
    rfl
  | ite t a b iha ihb =>
    intro stack
    simp only [Stm.postList, List.foldl_append, ihb, iha, List.foldl_cons, List.foldl_nil]
    rfl
  | whileLoop b t ihb =>
    intro stack
    simp only [Stm.postList, List.foldl_append, ihb, List.foldl_cons, List.foldl_nil]
    rfl
  | nop | storeHeap _ _ _ | store _ _ _ _ | must _ _ | sha256 _ _ _ | getClock _
  | returnDigest _ | getRent _ | invokeSigned _ _ _ _ _ | findPda _ _ _ _ _
  | memcpyWords _ _ _ | memeq32 _ _ _ | callFn _ _ _ _ _ =>
    intro stack; rfl

/-- **[Mechanized] Structural `Stm.compile` Decomposition (`postorder_foldl_combine_eq`)**. -/
theorem postorder_foldl_combine_eq (s : Stm) :
    (postorder [s] []).foldl combine [] = [s.compileTree] := by
  rw [postorder_eq_postList]
  simpa using postList_foldl_combine s []

theorem stm_compile_eq_compileTree (s : Stm) : s.compile = s.compileTree := by
  unfold Stm.compile
  rw [postorder_foldl_combine_eq]

@[simp] theorem stm_compile_seq (a b : Stm) :
    Stm.compile (.seq a b) = .seq a.compile b.compile := by
  simp only [stm_compile_eq_compileTree]; rfl

@[simp] theorem stm_compile_ite (t : Test) (a b : Stm) :
    Stm.compile (.ite t a b) =
      .seq (.ops (t.compileSetup).1) (.ite (t.compileSetup).2 a.compile b.compile) := by
  simp only [stm_compile_eq_compileTree]; rfl

@[simp] theorem stm_compile_whileLoop (body : Stm) (t : Test) :
    Stm.compile (.whileLoop body t) =
      .loop (.seq body.compile (.ops (t.compileSetup).1)) (t.compileSetup).2 := by
  simp only [stm_compile_eq_compileTree]; rfl

def _root_.Smashies.Stm.Stm.isLeaf : Stm → Bool
  | .seq .. | .ite .. | .whileLoop .. => false
  | _ => true

theorem stm_isLeaf_checks :
    Stm.isLeaf .nop = true ∧
    Stm.isLeaf (.seq .nop .nop) = false ∧
    Stm.isLeaf (.ite ⟨.eq, 0, 0⟩ .nop .nop) = false ∧
    Stm.isLeaf (.whileLoop .nop ⟨.eq, 0, 0⟩) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem stm_compile_leaf (s : Stm) (h : s.isLeaf = true) :
    s.compile = compileLeaf s := by
  rw [stm_compile_eq_compileTree]
  cases s <;> simp [Stm.isLeaf] at h <;> rfl

/-! ### 5. Big-Step Operational Semantics `Stm.Exec` over `(HostEnv, Subroutines, GuestMem)` -/

/-- Structurally recursive `SYS_SOL_SHA256` slice reader matching `Sbpf.execSyscall`. -/
noncomputable def readSha256Slices? (m : GuestMem) (valsPtr : UInt64) :
    Nat → Nat → ByteArray → Option ByteArray
  | 0, _, acc => some acc
  | rem + 1, idx, acc =>
    let dAddr := valsPtr + (idx * 16).toUInt64
    match m.loadWord? .b8 dAddr, m.loadWord? .b8 (dAddr + 8) with
    | some sPtr, some sLenW =>
      let sLen := sLenW.toNat
      if sLen > 2097152 then none
      else match m.readSlice? sPtr sLen with
        | some bytes => readSha256Slices? m valsPtr rem (idx + 1) (acc ++ bytes)
        | none => none
    | _, _ => none

/-- Structurally recursive 40-byte Solana `Clock` sysvar writer matching `Sbpf.execSyscall`. -/
noncomputable def writeClockSysvar? (env : HostEnv) (m : GuestMem) (dstPtr : UInt64) : Option GuestMem :=
  let m0 := m.storeWord? .b8 dstPtr env.clockSlot
  let m1 := m0.bind (·.storeWord? .b8 (dstPtr + 8) 0)
  let m2 := m1.bind (·.storeWord? .b8 (dstPtr + 16) 0)
  let m3 := m2.bind (·.storeWord? .b8 (dstPtr + 24) 0)
  m3.bind (·.storeWord? .b8 (dstPtr + 32) env.clockTs)

/-- Structurally recursive 24-byte Solana `Rent` sysvar writer matching `Sbpf.execSyscall`. -/
noncomputable def writeRentSysvar? (env : HostEnv) (m : GuestMem) (dstPtr : UInt64) : Option GuestMem :=
  let m0 := m.storeWord? .b8 dstPtr env.rentRate
  let m1 := m0.bind (·.storeWord? .b8 (dstPtr + 8) env.rentYears)
  m1.bind (·.storeWord? .b8 (dstPtr + 16) 0)

/-- Structurally recursive `SYS_SOL_TRY_FIND_PROGRAM_ADDRESS` seed array reader matching `Sbpf.execSyscall`. -/
noncomputable def readPdaSeeds? (m : GuestMem) (seedsPtr : UInt64) :
    Nat → Nat → List ByteArray → Option (List ByteArray)
  | 0, _, acc => some acc.reverse
  | rem + 1, idx, acc =>
    let d := seedsPtr + (idx * 16).toUInt64
    match m.loadWord? .b8 d, m.loadWord? .b8 (d + 8) with
    | some sp, some sl =>
      if sl.toNat > 32 then none
      else match m.readSlice? sp sl.toNat with
        | some sb => readPdaSeeds? m seedsPtr rem (idx + 1) (sb :: acc)
        | none => none
    | _, _ => none

/-- Structurally recursive word-copy loop matching `compileLeaf (.memcpyWords ...)`. -/
noncomputable def copyWordsLoop? : Nat → UInt64 → UInt64 → GuestMem → Option GuestMem
  | 0, _, _, m => some m
  | k + 1, dst, src, m =>
    match m.loadWord? .b8 src with
    | some w =>
      match m.storeWord? .b8 dst w with
      | some m' => copyWordsLoop? k (dst + 8) (src + 8) m'
      | none => none
    | none => none

/-- Subroutine semantics oracle `(fnIdx, arg1, arg2, arg3, arg4, memIn) ↦ memOut?`. -/
abbrev Subroutines := Nat → UInt64 → UInt64 → UInt64 → UInt64 → GuestMem → Option GuestMem

end Smashies.StmSound

namespace Smashies.Stm

/-- Big-step operational semantics of all 16 `Stm` constructors over `(HostEnv, Subroutines, GuestMem)`. -/
inductive Stm.Exec (env : Smashies.Sbpf.HostEnv) (subs : Smashies.StmSound.Subroutines) :
    Stm → Smashies.Sbpf.GuestMem → Smashies.Sbpf.GuestMem → Prop where
  | nop {m} :
      Stm.Exec env subs .nop m m
  | seq {a b m0 m1 m2} :
      Stm.Exec env subs a m0 m1 →
      Stm.Exec env subs b m1 m2 →
      Stm.Exec env subs (.seq a b) m0 m2
  | storeHeap {w off val m m' v} :
      val.eval? m = some v →
      m.storeWord? w (Smashies.Sbpf.VADDR_HEAP + off.toUInt64) v = some m' →
      Stm.Exec env subs (.storeHeap w off val) m m'
  | store {w base off val m m' addr v} :
      base.eval? m = some addr →
      val.eval? m = some v →
      m.storeWord? w (addr + off.toUInt64) v = some m' →
      Stm.Exec env subs (.store w base off val) m m'
  | must {err t m} :
      t.eval? m = some true →
      Stm.Exec env subs (.must err t) m m
  | ite_true {t thenBr elseBr m0 m1} :
      t.eval? m0 = some true →
      Stm.Exec env subs thenBr m0 m1 →
      Stm.Exec env subs (.ite t thenBr elseBr) m0 m1
  | ite_false {t thenBr elseBr m0 m1} :
      t.eval? m0 = some false →
      Stm.Exec env subs elseBr m0 m1 →
      Stm.Exec env subs (.ite t thenBr elseBr) m0 m1
  | while_done {body continueIf m0 m1} :
      Stm.Exec env subs body m0 m1 →
      continueIf.eval? m1 = some false →
      Stm.Exec env subs (.whileLoop body continueIf) m0 m1
  | while_more {body continueIf m0 m1 m2} :
      Stm.Exec env subs body m0 m1 →
      continueIf.eval? m1 = some true →
      Stm.Exec env subs (.whileLoop body continueIf) m1 m2 →
      Stm.Exec env subs (.whileLoop body continueIf) m0 m2
  | sha256 {descOff numSlices outAddr m m' nW resPtr msg} :
      numSlices.eval? m = some nW →
      outAddr.eval? m = some resPtr →
      nW.toNat ≤ 64 →
      Smashies.StmSound.readSha256Slices? m (Smashies.Sbpf.VADDR_HEAP + descOff.toUInt64) nW.toNat 0 ByteArray.empty = some msg →
      (env.sha256 msg).size = 32 →
      m.storeSlice? resPtr (env.sha256 msg) = some m' →
      Stm.Exec env subs (.sha256 descOff numSlices outAddr) m m'
  | getClock {outOff m m'} :
      Smashies.StmSound.writeClockSysvar? env m (Smashies.Sbpf.VADDR_HEAP + outOff.toUInt64) = some m' →
      Stm.Exec env subs (.getClock outOff) m m'
  | returnDigest {off m dig} :
      m.readSlice? (Smashies.Sbpf.VADDR_HEAP + off.toUInt64) 32 = some dig →
      Stm.Exec env subs (.returnDigest off) m m
  | getRent {outOff m m'} :
      Smashies.StmSound.writeRentSysvar? env m (Smashies.Sbpf.VADDR_HEAP + outOff.toUInt64) = some m' →
      Stm.Exec env subs (.getRent outOff) m m'
  | invokeSigned {ix infos count signers groups m m' cost} :
      946 ≤ cost →
      env.invokeSigned m (Smashies.Sbpf.VADDR_HEAP + ix.toUInt64) (Smashies.Sbpf.VADDR_HEAP + infos.toUInt64)
        count.toUInt64 (Smashies.Sbpf.VADDR_HEAP + signers.toUInt64) groups.toUInt64 = some (m', cost) →
      Stm.Exec env subs (.invokeSigned ix infos count signers groups) m m'
  | findPda {seedsOff numSeeds progAddr outPda outBump m m' pPtr oPda oBump seeds progId} :
      progAddr.eval? m = some pPtr →
      outPda.eval? m = some oPda →
      outBump.eval? m = some oBump →
      numSeeds.toNat ≤ 16 →
      Smashies.StmSound.readPdaSeeds? m (Smashies.Sbpf.VADDR_HEAP + seedsOff.toUInt64) numSeeds.toNat 0 [] = some seeds →
      m.readSlice? pPtr 32 = some progId →
      (env.findPda seeds progId).1.size = 32 →
      (m.storeSlice? oPda (env.findPda seeds progId).1).bind
        (·.writeByte? oBump (env.findPda seeds progId).2) = some m' →
      Stm.Exec env subs (.findPda seedsOff numSeeds progAddr outPda outBump) m m'
  | memcpyWords {dst src cnt m m' dPtr sPtr nW} :
      dst.eval? m = some dPtr →
      src.eval? m = some sPtr →
      cnt.eval? m = some nW →
      Smashies.StmSound.copyWordsLoop? nW.toNat dPtr sPtr m = some m' →
      Stm.Exec env subs (.memcpyWords dst src cnt) m m'
  | memeq32 {err addrA addrB m a b w0 w1 w2 w3} :
      addrA.eval? m = some a →
      addrB.eval? m = some b →
      m.loadWord? .b8 a = some w0 → m.loadWord? .b8 b = some w0 →
      m.loadWord? .b8 (a + 8) = some w1 → m.loadWord? .b8 (b + 8) = some w1 →
      m.loadWord? .b8 (a + 16) = some w2 → m.loadWord? .b8 (b + 16) = some w2 →
      m.loadWord? .b8 (a + 24) = some w3 → m.loadWord? .b8 (b + 24) = some w3 →
      Stm.Exec env subs (.memeq32 err addrA addrB) m m
  | callFn {fnIdx a1 a2 a3 a4 m m' v1 v2 v3 v4} :
      a1.eval? m = some v1 →
      a2.eval? m = some v2 →
      a3.eval? m = some v3 →
      a4.eval? m = some v4 →
      subs fnIdx v1 v2 v3 v4 m = some m' →
      Stm.Exec env subs (.callFn fnIdx a1 a2 a3 a4) m m'

end Smashies.Stm

namespace Smashies.StmSound
open Smashies.Sbpf Smashies.Stm Smashies.Layout Smashies.World Smashies.AccountWalk

theorem must_inversion {env : HostEnv} {subs : Subroutines} {err : Int32} {t : Test}
    {m m' : GuestMem} (h : Stm.Exec env subs (.must err t) m m') :
    t.eval? m = some true ∧ m' = m := by
  cases h with
  | must ht => exact ⟨ht, rfl⟩

theorem memeq32_inversion {env : HostEnv} {subs : Subroutines} {err : Int32} {addrA addrB : Expr}
    {m m' : GuestMem} (h : Stm.Exec env subs (.memeq32 err addrA addrB) m m') :
    m' = m ∧ ∃ a b w0 w1 w2 w3,
      addrA.eval? m = some a ∧ addrB.eval? m = some b ∧
      m.loadWord? .b8 a = some w0 ∧ m.loadWord? .b8 b = some w0 ∧
      m.loadWord? .b8 (a + 8) = some w1 ∧ m.loadWord? .b8 (b + 8) = some w1 ∧
      m.loadWord? .b8 (a + 16) = some w2 ∧ m.loadWord? .b8 (b + 16) = some w2 ∧
      m.loadWord? .b8 (a + 24) = some w3 ∧ m.loadWord? .b8 (b + 24) = some w3 := by
  cases h with
  | memeq32 ha hb h0a h0b h1a h1b h2a h2b h3a h3b =>
    exact ⟨rfl, _, _, _, _, _, _, ha, hb, h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b⟩

theorem seq_inversion {env : HostEnv} {subs : Subroutines} {a b : Stm} {m0 m2 : GuestMem}
    (h : Stm.Exec env subs (.seq a b) m0 m2) :
    ∃ m1, Stm.Exec env subs a m0 m1 ∧ Stm.Exec env subs b m1 m2 := by
  cases h with
  | seq h1 h2 => exact ⟨_, h1, h2⟩

/-- Sequential execution of a list of `Stm` commands under `Stm.Exec`. -/
def execStmList (env : HostEnv) (subs : Subroutines) : List Stm → GuestMem → GuestMem → Prop
  | [], m0, m1 => m0 = m1
  | s :: ss, m0, m2 => ∃ m1, Stm.Exec env subs s m0 m1 ∧ execStmList env subs ss m1 m2

theorem execStmList_append (xs ys : List Stm) (env : HostEnv) (subs : Subroutines) (m0 m2 : GuestMem) :
    execStmList env subs (xs ++ ys) m0 m2 ↔
    ∃ m1, execStmList env subs xs m0 m1 ∧ execStmList env subs ys m1 m2 := by
  induction xs generalizing m0 with
  | nil =>
    simp only [List.nil_append, execStmList]
    exact ⟨fun h => ⟨m0, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  | cons x rest ih =>
    simp only [List.cons_append, execStmList]
    constructor
    · rintro ⟨m, hx, hrest⟩
      obtain ⟨m1, hr, hy⟩ := (ih m).mp hrest
      exact ⟨m1, ⟨m, hx, hr⟩, hy⟩
    · rintro ⟨m1, ⟨m, hx, hr⟩, hy⟩
      exact ⟨m, hx, (ih m).mpr ⟨m1, hr, hy⟩⟩

private theorem foldl_seq_iff (l : List Stm) (acc : Stm) (env : HostEnv) (subs : Subroutines)
    (m0 m2 : GuestMem) :
    Stm.Exec env subs (l.foldl (fun b a => .seq a b) acc) m0 m2 ↔
    ∃ m1, execStmList env subs l.reverse m0 m1 ∧ Stm.Exec env subs acc m1 m2 := by
  induction l generalizing acc m0 m2 with
  | nil =>
    simp only [List.foldl_nil, List.reverse_nil, execStmList]
    exact ⟨fun h => ⟨m0, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  | cons x rest ih =>
    simp only [List.foldl_cons, List.reverse_cons]
    rw [ih (.seq x acc) m0 m2]
    constructor
    · rintro ⟨m1, hrest, hseq⟩
      obtain ⟨mMid, hx, hacc⟩ := seq_inversion hseq
      refine ⟨mMid, ?_, hacc⟩
      rw [execStmList_append]
      exact ⟨m1, hrest, mMid, hx, rfl⟩
    · rintro ⟨mMid, hlist, hacc⟩
      rw [execStmList_append] at hlist
      obtain ⟨m1, hrest, _, hx, rfl⟩ := hlist
      exact ⟨m1, hrest, .seq hx hacc⟩

theorem stm_all_iff_execStmList (xs : List Stm) (env : HostEnv) (subs : Subroutines) (m0 m2 : GuestMem) :
    Stm.Exec env subs (Stm.all xs) m0 m2 ↔ execStmList env subs xs m0 m2 := by
  unfold Stm.all
  cases hrev : xs.reverse with
  | nil =>
    have hxs : xs = [] := by have := congrArg List.reverse hrev; simpa using this
    subst hxs
    simp only [execStmList]
    exact ⟨fun h => by cases h; rfl, fun h => by subst h; exact .nop⟩
  | cons last init =>
    dsimp only
    rw [foldl_seq_iff init last env subs m0 m2]
    have hxs : xs = init.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa using this
    conv => rhs; rw [hxs]
    rw [execStmList_append]
    simp only [execStmList]
    constructor
    · rintro ⟨m1, hinit, hlast⟩; exact ⟨m1, hinit, m2, hlast, rfl⟩
    · rintro ⟨m1, hinit, _, hlast, rfl⟩; exact ⟨m1, hinit, hlast⟩

theorem stm_all_append (xs ys : List Stm) (env : HostEnv) (subs : Subroutines) (m0 m2 : GuestMem) :
    Stm.Exec env subs (Stm.all (xs ++ ys)) m0 m2 ↔
    ∃ m1, Stm.Exec env subs (Stm.all xs) m0 m1 ∧ Stm.Exec env subs (Stm.all ys) m1 m2 := by
  simp only [stm_all_iff_execStmList, execStmList_append]

theorem stm_all_cons (s : Stm) (ss : List Stm) (env : HostEnv) (subs : Subroutines) (m0 m2 : GuestMem) :
    Stm.Exec env subs (Stm.all (s :: ss)) m0 m2 ↔
    ∃ m1, Stm.Exec env subs s m0 m1 ∧ Stm.Exec env subs (Stm.all ss) m1 m2 := by
  simp only [stm_all_iff_execStmList, execStmList]

/-! #### 32-Byte Word Equality → Byte Equality (`memeq32_readSlice32_eq`) -/

private theorem u32_byte_extract (b0 b1 b2 b3 c0 c1 c2 c3 : UInt8)
    (heq : (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24)) =
           (c0.toUInt64 ||| (c1.toUInt64 <<< 8) ||| (c2.toUInt64 <<< 16) ||| (c3.toUInt64 <<< 24))) :
    b0 = c0 ∧ b1 = c1 ∧ b2 = c2 ∧ b3 = c3 := by
  have hnat := congrArg UInt64.toNat heq
  rw [u32_pack_bytes, u32_pack_bytes] at hnat
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  have := c0.toNat_lt; have := c1.toNat_lt; have := c2.toNat_lt; have := c3.toNat_lt
  exact ⟨UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega),
         UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega)⟩

private theorem loadU32?_unpack (m : GuestMem) (p : UInt64) (u : UInt64)
    (h : m.loadU32? p = some u) :
    ∃ b0 b1 b2 b3 : UInt8,
      m.readByte? p = some b0 ∧
      m.readByte? (p + 1) = some b1 ∧
      m.readByte? (p + 2) = some b2 ∧
      m.readByte? (p + 3) = some b3 ∧
      u = (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24)) ∧
      u.toNat < 4294967296 := by
  unfold GuestMem.loadU32? at h
  simp only [bind, Option.bind, pure] at h
  cases h0 : m.readByte? p <;> simp [h0] at h
  cases h1 : m.readByte? (p + 1) <;> simp [h1] at h
  cases h2 : m.readByte? (p + 2) <;> simp [h2] at h
  cases h3 : m.readByte? (p + 3) <;> simp [h3] at h
  rename_i b0 b1 b2 b3
  subst h
  refine ⟨b0, b1, b2, b3, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [u32_pack_bytes]
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  omega

private theorem loadU32?_eq_bytes (m : GuestMem) (a b : UInt64) (u : UInt64)
    (ha : m.loadU32? a = some u) (hb : m.loadU32? b = some u) :
    ∀ k < 4, m.readByte? (a + k.toUInt64) = m.readByte? (b + k.toUInt64) ∧
      (m.readByte? (a + k.toUInt64)).isSome := by
  obtain ⟨x0, x1, x2, x3, ha0, ha1, ha2, ha3, hxu, _⟩ := loadU32?_unpack m a u ha
  obtain ⟨y0, y1, y2, y3, hb0, hb1, hb2, hb3, hyu, _⟩ := loadU32?_unpack m b u hb
  obtain ⟨rfl, rfl, rfl, rfl⟩ := u32_byte_extract _ _ _ _ _ _ _ _ (hxu.symm.trans hyu)
  intro k hk
  match k, hk with
  | 0, _ =>
    change m.readByte? (a + 0) = m.readByte? (b + 0) ∧ (m.readByte? (a + 0)).isSome = true
    rw [UInt64.add_zero, UInt64.add_zero, ha0, hb0]; simp
  | 1, _ =>
    change m.readByte? (a + 1) = m.readByte? (b + 1) ∧ (m.readByte? (a + 1)).isSome = true
    rw [ha1, hb1]; simp
  | 2, _ =>
    change m.readByte? (a + 2) = m.readByte? (b + 2) ∧ (m.readByte? (a + 2)).isSome = true
    rw [ha2, hb2]; simp
  | 3, _ =>
    change m.readByte? (a + 3) = m.readByte? (b + 3) ∧ (m.readByte? (a + 3)).isSome = true
    rw [ha3, hb3]; simp

theorem loadWord_b8_eq_bytes (m : GuestMem) (a b : UInt64) (w : UInt64)
    (ha : m.loadWord? .b8 a = some w) (hb : m.loadWord? .b8 b = some w) :
    ∀ k < 8, m.readByte? (a + k.toUInt64) = m.readByte? (b + k.toUInt64) ∧
      (m.readByte? (a + k.toUInt64)).isSome := by
  unfold GuestMem.loadWord? at ha hb
  simp only [bind, Option.bind, pure] at ha hb
  cases hloA : m.loadU32? a <;> simp [hloA] at ha
  cases hhiA : m.loadU32? (a + 4) <;> simp [hhiA] at ha
  cases hloB : m.loadU32? b <;> simp [hloB] at hb
  cases hhiB : m.loadU32? (b + 4) <;> simp [hhiB] at hb
  rename_i xlo xhi ylo yhi
  obtain ⟨_, _, _, _, _, _, _, _, _, hxlo⟩ := loadU32?_unpack m a xlo hloA
  obtain ⟨_, _, _, _, _, _, _, _, _, hxhi⟩ := loadU32?_unpack m (a + 4) xhi hhiA
  obtain ⟨_, _, _, _, _, _, _, _, _, hylo⟩ := loadU32?_unpack m b ylo hloB
  obtain ⟨_, _, _, _, _, _, _, _, _, hyhi⟩ := loadU32?_unpack m (b + 4) yhi hhiB
  have hnat : (xlo ||| (xhi <<< (32 : Nat).toUInt64)).toNat =
      (ylo ||| (yhi <<< (32 : Nat).toUInt64)).toNat := congrArg UInt64.toNat (ha.trans hb.symm)
  rw [u64_or_shl_eq_add (k := 32) (by omega) hxlo (by omega),
      u64_or_shl_eq_add (k := 32) (by omega) hylo (by omega)] at hnat
  have elo : xlo = ylo := UInt64.toNat_inj.mp (by omega)
  have ehi : xhi = yhi := UInt64.toNat_inj.mp (by omega)
  subst elo; subst ehi
  intro k hk
  by_cases hk4 : k < 4
  · exact loadU32?_eq_bytes m a b xlo hloA hloB k hk4
  · have hhi := loadU32?_eq_bytes m (a + 4) (b + 4) xhi hhiA hhiB (k - 4) (by omega)
    have ha4 : (a + 4) + (k - 4).toUInt64 = a + k.toUInt64 := by
      rw [UInt64.add_assoc]; congr 1
      apply UInt64.toNat_inj.mp
      have h4N : (4 : UInt64).toNat = 4 := rfl
      rw [UInt64.toNat_add, h4N, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
      omega
    have hb4 : (b + 4) + (k - 4).toUInt64 = b + k.toUInt64 := by
      rw [UInt64.add_assoc]; congr 1
      apply UInt64.toNat_inj.mp
      have h4N : (4 : UInt64).toNat = 4 := rfl
      rw [UInt64.toNat_add, h4N, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
      omega
    rwa [ha4, hb4] at hhi

/-- Equality of four consecutive 64-bit little-endian words `[0, 8, 16, 24]` guarantees
    byte-for-byte equality across all 32 bytes (`[0..32)`), connecting `Stm.memeq32` and
    `Roots.anchor` directly to 32-byte `Pubkey` and `SHA-256` digest equality! -/
theorem four_words_eq_bytes32 (m : GuestMem) (a b : UInt64) (w0 w1 w2 w3 : UInt64)
    (h0a : m.loadWord? .b8 a = some w0) (h0b : m.loadWord? .b8 b = some w0)
    (h1a : m.loadWord? .b8 (a + 8) = some w1) (h1b : m.loadWord? .b8 (b + 8) = some w1)
    (h2a : m.loadWord? .b8 (a + 16) = some w2) (h2b : m.loadWord? .b8 (b + 16) = some w2)
    (h3a : m.loadWord? .b8 (a + 24) = some w3) (h3b : m.loadWord? .b8 (b + 24) = some w3) :
    ∀ k < 32, m.readByte? (a + k.toUInt64) = m.readByte? (b + k.toUInt64) ∧
      (m.readByte? (a + k.toUInt64)).isSome := by
  intro k hk
  by_cases hk8 : k < 8
  · exact loadWord_b8_eq_bytes m a b w0 h0a h0b k hk8
  · by_cases hk16 : k < 16
    · have h := loadWord_b8_eq_bytes m (a + 8) (b + 8) w1 h1a h1b (k - 8) (by omega)
      have haEq : (a + 8) + (k - 8).toUInt64 = a + k.toUInt64 := by
        rw [UInt64.add_assoc]; congr 1
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
        change (8 + (k - 8)) % 2^64 = k
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hbEq : (b + 8) + (k - 8).toUInt64 = b + k.toUInt64 := by
        rw [UInt64.add_assoc]; congr 1
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
        change (8 + (k - 8)) % 2^64 = k
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rwa [haEq, hbEq] at h
    · by_cases hk24 : k < 24
      · have h := loadWord_b8_eq_bytes m (a + 16) (b + 16) w2 h2a h2b (k - 16) (by omega)
        have haEq : (a + 16) + (k - 16).toUInt64 = a + k.toUInt64 := by
          rw [UInt64.add_assoc]; congr 1
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
          change (16 + (k - 16)) % 2^64 = k
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hbEq : (b + 16) + (k - 16).toUInt64 = b + k.toUInt64 := by
          rw [UInt64.add_assoc]; congr 1
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
          change (16 + (k - 16)) % 2^64 = k
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rwa [haEq, hbEq] at h
      · have h := loadWord_b8_eq_bytes m (a + 24) (b + 24) w3 h3a h3b (k - 24) (by omega)
        have haEq : (a + 24) + (k - 24).toUInt64 = a + k.toUInt64 := by
          rw [UInt64.add_assoc]; congr 1
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
          change (24 + (k - 24)) % 2^64 = k
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hbEq : (b + 24) + (k - 24).toUInt64 = b + k.toUInt64 := by
          rw [UInt64.add_assoc]; congr 1
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
          change (24 + (k - 24)) % 2^64 = k
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rwa [haEq, hbEq] at h

/-! #### Leaf & Entry/Guard `Code` Execution Soundness (`Stm.compile` → `Sbpf.runVm` / `Accepts`) -/

/-- Guard-check leaf `.must err t`: when `t.eval? (withoutStack st.mem) = some b`,
    - if `b = true`, `(Stm.compile (.must err t))` steps past the guard with `st'.mem = st.mem`
      (except scratch expression spills in `[-40, -8]`);
    - if `b = false`, the negated jump branches directly to the error exit tail `exitTarget`,
      where `leavingSlots (some err)` sets `r0 = sext32 err` and halts (`Accepts` rejects whenever `sext32 err ≠ 0`!). -/
theorem must_compile_exec_sound (slots : Array (Option Insn)) (env : HostEnv)
    (_err : Int32) (t : Test) (frameBase : UInt64) (b : Bool) (guardOff : Int16) (st : VmState)
    (hinv : ExprFrameInv frameBase st)
    (hvalid : t.compileValid = true)
    (heval : t.eval? (withoutStack st.mem) = some b)
    (hsetup : SlotsAt slots st.pc (flatInsns (t.compileSetup).1))
    (hguard : slots[st.pc + flatLen (t.compileSetup).1]? =
      some (some ({ (t.compileSetup).2 with op := negateCond (t.compileSetup).2.op }.jump guardOff)))
    (htgt : 0 ≤ ((st.pc + flatLen (t.compileSetup).1 : Nat) : Int) + 1 + guardOff.toInt)
    (hcu : (t.compileSetup).1.length + 1 ≤ st.cuLeft) :
    ∃ st' : VmState,
      runSteps slots env ((t.compileSetup).1.length + 1) st = some st' ∧
      ExprFrameInv frameBase st' ∧
      st'.mem.input = st.mem.input ∧
      st'.mem.heap = st.mem.heap ∧
      st'.mem.rodata = st.mem.rodata ∧
      st'.pc = (if b then st.pc + flatLen (t.compileSetup).1 + 1
                else (((st.pc + flatLen (t.compileSetup).1 : Nat) : Int) + 1 + guardOff.toInt).toNat) := by
  obtain ⟨st1, hrun1, hinv1, hpc1, hcu1, hfr1, hinp1, hhp1, hro1, _, hneg⟩ :=
    test_compileSetup_sound slots env t frameBase b st hinv hvalid heval hsetup (by omega)
  have hdst11 : (t.compileSetup).2.dst.toNat < 11 := by
    have hr1lt : r1.toNat < 11 := by decide
    unfold Test.compileSetup
    cases t.rhs with
    | lit v => by_cases hs : isSigned32 v = true <;> simp only [Id.run, hs, ↓reduceIte, Bool.false_eq_true, pure] <;> exact hr1lt
    | _ => exact hr1lt
  have hsrc11 : match (t.compileSetup).2.src with | .reg r => r.toNat < 11 | .imm _ => True := by
    have hr2lt : r2.toNat < 11 := by decide
    unfold Test.compileSetup
    cases t.rhs with
    | lit v =>
      by_cases hs : isSigned32 v = true
      · simp only [Id.run, hs, ↓reduceIte, pure]
      · simp only [Id.run, hs, Bool.false_eq_true, ↓reduceIte, pure]; exact hr2lt
    | _ => exact hr2lt
  have hpcG : slots[st1.pc]? =
      some (some ({ (t.compileSetup).2 with op := negateCond (t.compileSetup).2.op }.jump guardOff)) := by
    rwa [hpc1]
  have hstepG := cond_jump_step_iff slots env
    { (t.compileSetup).2 with op := negateCond (t.compileSetup).2.op } guardOff st1
    (by omega) hinv1.1 hdst11 hsrc11 hpcG (by rwa [hpc1])
  rw [hneg] at hstepG
  refine ⟨_, runSteps_add slots env hrun1 (runSteps_one _ _ _ _ hstepG), ?_,
    hinp1, hhp1, hro1, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hinv1
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rw [hpc1]; cases b <;> rfl

/-- Entry prologue (`r8 := r1`, `r9 := VADDR_HEAP`) + body + epilogue (`r0 := 0; exit`) soundness
    into `Sbpf.Accepts`! -/
theorem compileEntryFunction_accepts_of_body_steps
    (slots : Array (Option Insn)) (env : HostEnv) (rodata input : ByteArray)
    (bodySteps : Nat) (stBodyEnd : VmState)
    (hro : rodata.size ≤ VADDR_STACK.toNat)
    (hp0 : slots[0]? = some (some (.alu64Reg .mov r8 r1)))
    (hp1 : slots[1]? = some (some (.lddw r9 VADDR_HEAP)))
    (hbody : runSteps slots env bodySteps
      { (mkEntryVm rodata input) with
        regs := ((mkEntryVm rodata input).regs.set! 8 VADDR_INPUT).set! 9 VADDR_HEAP
        pc := 3
        cuLeft := 1400000 - 2 } = some stBodyEnd)
    (hframes : stBodyEnd.frames = [])
    (hrsz : stBodyEnd.regs.size = 11)
    (hcuEnd : 2 ≤ stBodyEnd.cuLeft)
    (hepi0 : slots[stBodyEnd.pc]? = some (some (.alu64Imm .mov r0 0)))
    (hepi1 : slots[stBodyEnd.pc + 1]? = some (some .exit)) :
    Accepts slots env (2 + bodySteps + 2) rodata input stBodyEnd.mem (stBodyEnd.cuLeft - 2) ∧
    ExprFrameInv (VADDR_STACK + STACK_FRAME_SIZE.toUInt64)
      { (mkEntryVm rodata input) with
        regs := ((mkEntryVm rodata input).regs.set! 8 VADDR_INPUT).set! 9 VADDR_HEAP
        pc := 3
        cuLeft := 1400000 - 2 } := by
  let st0 := mkEntryVm rodata input
  let st1 : VmState := { st0 with regs := st0.regs.set! 8 VADDR_INPUT, pc := 1, cuLeft := 1400000 - 1 }
  have hs1 : stepInsn slots env st0 = .next st1 :=
    stepInsn_alu64Reg slots env .mov r8 r1 VADDR_INPUT st0 (by dsimp [st0, mkEntryVm]; omega)
      (by rfl) (by decide) (by decide) hp0 (by rfl)
  let st2 : VmState := { st0 with regs := (st0.regs.set! 8 VADDR_INPUT).set! 9 VADDR_HEAP, pc := 3, cuLeft := 1400000 - 2 }
  have hs2 : stepInsn slots env st1 = .next st2 :=
    stepInsn_lddw slots env r9 VADDR_HEAP st1 (by dsimp [st1]; omega)
      (by dsimp [st1, st0, mkEntryVm]; simp) (by decide) hp1
  have hpro : runSteps slots env 2 st0 = some st2 :=
    runSteps_add slots env (runSteps_one _ _ _ _ hs1) (runSteps_one _ _ _ _ hs2)
  have hallSteps : runSteps slots env (2 + bodySteps) st0 = some stBodyEnd :=
    runSteps_add slots env hpro hbody
  let stRet : VmState :=
    { stBodyEnd with regs := stBodyEnd.regs.set! 0 0, pc := stBodyEnd.pc + 1, cuLeft := stBodyEnd.cuLeft - 1 }
  have hsEpi0 : stepInsn slots env stBodyEnd = .next stRet :=
    stepInsn_alu64Imm slots env .mov r0 0 0 stBodyEnd (by omega) hrsz (by decide) hepi0 (by rfl)
  have hcuR0 : stRet.cuLeft ≠ 0 := by dsimp [stRet]; omega
  have hr0Zero : stRet.regs[0]! = 0 := by
    dsimp [stRet]; simp only [setIfInBounds_getElem!_any, hrsz]; simp
  have hsEpi1 : stepInsn slots env stRet = .returned 0 stBodyEnd.mem (stBodyEnd.cuLeft - 2) := by
    have h := exit_no_frames slots env stRet hframes hepi1 hcuR0 (by dsimp [stRet]; simp [hrsz])
    rw [hr0Zero, show stRet.mem = stBodyEnd.mem from rfl,
        show stRet.cuLeft - 1 = stBodyEnd.cuLeft - 2 by dsimp [stRet]; omega] at h
    exact h
  have hvmEnd : runVm slots env 2 stBodyEnd = .returned 0 stBodyEnd.mem (stBodyEnd.cuLeft - 2) := by
    simp [runVm, hsEpi0, hsEpi1]
  refine ⟨runVm_of_runSteps slots env hallSteps hvmEnd, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, entry_regionsDisjoint rodata input 1400000 hro, ?_, ?_, ?_⟩
  · decide
  · have h := (entry_regions rodata input 1400000).2.2.2.1
    change (VADDR_STACK + STACK_FRAME_SIZE.toUInt64).toNat ≤ VADDR_STACK.toNat + st0.mem.stack.size
    rw [h]; decide
  · decide

/-! ### 6. Connecting `Stm.Exec` of `walkAccountsStm` to `WalkEval.Eval` & `ProgramProofs.Shapes` -/

theorem readByte?_input_of_bounds (m : GuestMem) (off : Nat)
    (hd : RegionsDisjoint m)
    (hin : off < m.input.size)
    (hnoWrap : VADDR_INPUT.toNat + m.input.size < 2^64) :
    m.readByte? (VADDR_INPUT + off.toUInt64) = some (m.input.get! off) := by
  have had : (VADDR_INPUT + off.toUInt64).toNat = VADDR_INPUT.toNat + off := by
    rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  unfold GuestMem.readByte?
  have hvs : VADDR_STACK.toNat ≤ VADDR_HEAP.toNat := by decide
  have hvh : VADDR_HEAP.toNat ≤ VADDR_INPUT.toNat := by decide
  have hn1 : ¬ ((VADDR_INPUT + off.toUInt64).toNat < m.rodata.size) := by
    rw [had]; have := hd.1; omega
  have hn2 : (VADDR_STACK.toNat ≤ (VADDR_INPUT + off.toUInt64).toNat &&
      (VADDR_INPUT + off.toUInt64).toNat < VADDR_STACK.toNat + m.stack.size) = false := by
    apply Bool.eq_false_iff.mpr; intro hbad
    have : (VADDR_INPUT + off.toUInt64).toNat < VADDR_STACK.toNat + m.stack.size :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hbad).2
    rw [had] at this; have := hd.2.1; omega
  have hn3 : (VADDR_HEAP.toNat ≤ (VADDR_INPUT + off.toUInt64).toNat &&
      (VADDR_INPUT + off.toUInt64).toNat < VADDR_HEAP.toNat + m.heap.size) = false := by
    apply Bool.eq_false_iff.mpr; intro hbad
    have : (VADDR_INPUT + off.toUInt64).toNat < VADDR_HEAP.toNat + m.heap.size :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hbad).2
    rw [had] at this; have := hd.2.2; omega
  have hc4 : (VADDR_INPUT.toNat ≤ (VADDR_INPUT + off.toUInt64).toNat &&
      (VADDR_INPUT + off.toUInt64).toNat < VADDR_INPUT.toNat + m.input.size) = true := by
    rw [had]; simp [hin]
  simp only [hn1, ↓reduceIte, hn2, hn3, Bool.false_eq_true, hc4]
  rw [had, Nat.add_sub_cancel_left]

theorem loadWord?_b1_input (m : GuestMem) (off : Nat)
    (hd : RegionsDisjoint m) (hin : off < m.input.size)
    (hnoWrap : VADDR_INPUT.toNat + m.input.size < 2^64) :
    m.loadWord? .b1 (VADDR_INPUT + off.toUInt64) = some (m.input.get! off).toUInt64 := by
  unfold GuestMem.loadWord?
  rw [readByte?_input_of_bounds m off hd hin hnoWrap]
  rfl

theorem loadWord?_b8_input (m : GuestMem) (off : Nat)
    (hd : RegionsDisjoint m) (hin : off + 8 ≤ m.input.size)
    (hnoWrap : VADDR_INPUT.toNat + m.input.size < 2^64) :
    m.loadWord? .b8 (VADDR_INPUT + off.toUInt64) = some (readU64LE m.input off) := by
  have hadd : ∀ k < 8, (VADDR_INPUT + off.toUInt64) + k.toUInt64 = VADDR_INPUT + (off + k).toUInt64 := by
    intro k hk
    rw [UInt64.add_assoc]; congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega),
        toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hadd4 : ∀ j < 4, ((VADDR_INPUT + off.toUInt64) + 4) + j.toUInt64 =
      VADDR_INPUT + (off + (4 + j)).toUInt64 := by
    intro j hj
    rw [UInt64.add_assoc ((VADDR_INPUT + off.toUInt64)) 4 j.toUInt64]
    have h4j : (4 : UInt64) + j.toUInt64 = (4 + j).toUInt64 := by
      apply UInt64.toNat_inj.mp
      have h4N : (4 : UInt64).toNat = 4 := rfl
      rw [UInt64.toNat_add, h4N, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h4j]; exact hadd (4 + j) (by omega)
  dsimp only [GuestMem.loadWord?, GuestMem.loadU32?]
  have hb0 := readByte?_input_of_bounds m off hd (by omega) hnoWrap
  have hb1 := readByte?_input_of_bounds m (off + 1) hd (by omega) hnoWrap
  have hb2 := readByte?_input_of_bounds m (off + 2) hd (by omega) hnoWrap
  have hb3 := readByte?_input_of_bounds m (off + 3) hd (by omega) hnoWrap
  have hb4 := readByte?_input_of_bounds m (off + 4) hd (by omega) hnoWrap
  have hb5 := readByte?_input_of_bounds m (off + 5) hd (by omega) hnoWrap
  have hb6 := readByte?_input_of_bounds m (off + 6) hd (by omega) hnoWrap
  have hb7 := readByte?_input_of_bounds m (off + 7) hd (by omega) hnoWrap
  have e1 : (VADDR_INPUT + off.toUInt64) + (1 : UInt64) = VADDR_INPUT + (off + 1).toUInt64 := hadd 1 (by omega)
  have e2 : (VADDR_INPUT + off.toUInt64) + (2 : UInt64) = VADDR_INPUT + (off + 2).toUInt64 := hadd 2 (by omega)
  have e3 : (VADDR_INPUT + off.toUInt64) + (3 : UInt64) = VADDR_INPUT + (off + 3).toUInt64 := hadd 3 (by omega)
  have e4 : (VADDR_INPUT + off.toUInt64) + (4 : UInt64) = VADDR_INPUT + (off + 4).toUInt64 := hadd 4 (by omega)
  have hb5' : m.readByte? (((VADDR_INPUT + off.toUInt64) + 4) + 1) = some (m.input.get! (off + 5)) := by
    rw [show (1 : UInt64) = (1 : Nat).toUInt64 from rfl, hadd4 1 (by omega)]; exact hb5
  have hb6' : m.readByte? (((VADDR_INPUT + off.toUInt64) + 4) + 2) = some (m.input.get! (off + 6)) := by
    rw [show (2 : UInt64) = (2 : Nat).toUInt64 from rfl, hadd4 2 (by omega)]; exact hb6
  have hb7' : m.readByte? (((VADDR_INPUT + off.toUInt64) + 4) + 3) = some (m.input.get! (off + 7)) := by
    rw [show (3 : UInt64) = (3 : Nat).toUInt64 from rfl, hadd4 3 (by omega)]; exact hb7
  have hb4' : m.readByte? ((VADDR_INPUT + off.toUInt64) + 4) = some (m.input.get! (off + 4)) := by
    rw [e4]; exact hb4
  simp only [bind, Option.bind, pure, hb0, e1, hb1, e2, hb2, e3, hb3, hb4', hb5', hb6', hb7']
  congr 1
  unfold readU64LE readU32LE
  have u32_or_shl_eq_add : ∀ {a c : UInt32} {k : Nat},
      k < 32 → a.toNat < 2^k → c.toNat * 2^k < 2^32 →
      (a ||| (c <<< k.toUInt32)).toNat = a.toNat + c.toNat * 2^k := by
    intro a c k hk ha hc
    simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft]
    have hk32 : k.toUInt32.toNat % 32 = k := by
      change (k % 2^32) % 32 = k; omega
    rw [hk32, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hc]
    exact or_mul_two_pow a.toNat c.toNat ha
  have u32_eq_u64 : ∀ u0 u1 u2 u3 : UInt8,
      (u0.toUInt32 ||| (u1.toUInt32 <<< 8) ||| (u2.toUInt32 <<< 16) ||| (u3.toUInt32 <<< 24)).toUInt64 =
      (u0.toUInt64 ||| (u1.toUInt64 <<< 8) ||| (u2.toUInt64 <<< 16) ||| (u3.toUInt64 <<< 24)) := by
    intro u0 u1 u2 u3
    apply UInt64.toNat_inj.mp
    rw [u32_pack_bytes, UInt32.toNat_toUInt64]
    have h0 := u0.toNat_lt; have h1 := u1.toNat_lt; have h2 := u2.toNat_lt; have h3 := u3.toNat_lt
    change (((u0.toUInt32 ||| (u1.toUInt32 <<< (8 : Nat).toUInt32)) |||
             (u2.toUInt32 <<< (16 : Nat).toUInt32)) |||
            (u3.toUInt32 <<< (24 : Nat).toUInt32)).toNat = _
    have p1 : (u0.toUInt32 ||| (u1.toUInt32 <<< (8 : Nat).toUInt32)).toNat =
        u0.toNat + u1.toNat * 256 := by
      simpa [UInt8.toNat_toUInt32] using
        u32_or_shl_eq_add (a := u0.toUInt32) (c := u1.toUInt32) (k := 8) (by omega)
          (by simpa [UInt8.toNat_toUInt32] using h0) (by simp [UInt8.toNat_toUInt32]; omega)
    have p2 : ((u0.toUInt32 ||| (u1.toUInt32 <<< (8 : Nat).toUInt32)) |||
        (u2.toUInt32 <<< (16 : Nat).toUInt32)).toNat =
        u0.toNat + u1.toNat * 256 + u2.toNat * 65536 := by
      have := u32_or_shl_eq_add (a := u0.toUInt32 ||| (u1.toUInt32 <<< (8 : Nat).toUInt32))
        (c := u2.toUInt32) (k := 16) (by omega) (by rw [p1]; omega)
        (by simp [UInt8.toNat_toUInt32]; omega)
      rw [p1, UInt8.toNat_toUInt32] at this; exact this
    have p3 := u32_or_shl_eq_add
      (a := (u0.toUInt32 ||| (u1.toUInt32 <<< (8 : Nat).toUInt32)) ||| (u2.toUInt32 <<< (16 : Nat).toUInt32))
      (c := u3.toUInt32) (k := 24) (by omega) (by rw [p2]; omega)
      (by simp [UInt8.toNat_toUInt32]; omega)
    rw [p2, UInt8.toNat_toUInt32] at p3
    exact p3
  rw [u32_eq_u64, u32_eq_u64]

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

private theorem mask_f8_bit : ∀ j : Fin 64, (18446744073709551608#64)[j.val] = !(7#64)[j.val] := by
  decide

private theorem vaddr_input_align8 (off dlen : Nat)
    (hnoWrap : VADDR_INPUT.toNat + off + 10343 + dlen < 2^64) :
    ((VADDR_INPUT + off.toUInt64 + 10343 + dlen.toUInt64) &&& 0xFFFFFFFFFFFFFFF8) =
      VADDR_INPUT + (nextAccountOffset off dlen).toUInt64 := by
  have hsum : (VADDR_INPUT + off.toUInt64 + 10343 + dlen.toUInt64).toNat =
      VADDR_INPUT.toNat + (off + 10343 + dlen) := by
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add,
        toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
    change (((VADDR_INPUT.toNat + off) % 2^64 + 10343) % 2^64 + dlen) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hand8 : ∀ x : UInt64, (x &&& 0xFFFFFFFFFFFFFFF8).toNat = (x.toNat / 8) * 8 := by
    intro x
    have hx := x.toNat_lt
    have hlow : (x &&& 7).toNat = x.toNat % 8 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod x.toNat 3
    have hnot7 := mask_f8_bit
    have hpart : (x &&& 0xFFFFFFFFFFFFFFF8).toNat + (x &&& 7).toNat = x.toNat := by
      have hor : (x &&& 0xFFFFFFFFFFFFFFF8) ||| (x &&& 7) = x := by
        apply UInt64.eq_of_toBitVec_eq
        ext i hi
        simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getElem_or, BitVec.getElem_and]
        have hb : ((0xFFFFFFFFFFFFFFF8 : UInt64).toBitVec)[i] = !((7 : UInt64).toBitVec)[i] :=
          hnot7 ⟨i, hi⟩
        rw [hb]
        cases (x.toBitVec[i]) <;> cases (((7 : UInt64).toBitVec)[i]) <;> rfl
      have hltLow : (x &&& 7).toNat < 8 := by rw [hlow]; omega
      have hdiv8 : (x &&& 0xFFFFFFFFFFFFFFF8).toNat % 8 = 0 := by
        have : ((x &&& 0xFFFFFFFFFFFFFFF8) &&& 7) = 0 := by
          apply UInt64.eq_of_toBitVec_eq
          ext i hi
          simp only [UInt64.toBitVec_and, BitVec.getElem_and]
          have hb : ((0xFFFFFFFFFFFFFFF8 : UInt64).toBitVec)[i] = !((7 : UInt64).toBitVec)[i] :=
            hnot7 ⟨i, hi⟩
          rw [hb]
          have hz : ((0 : UInt64).toBitVec)[i] = false := BitVec.getElem_zero hi
          rw [hz]
          cases (x.toBitVec[i]) <;> cases (((7 : UInt64).toBitVec)[i]) <;> rfl
        have hm := Nat.and_two_pow_sub_one_eq_mod (x &&& 0xFFFFFFFFFFFFFFF8).toNat 3
        change ((x &&& 0xFFFFFFFFFFFFFFF8) &&& 7).toNat = _ at hm
        rw [this] at hm; exact hm.symm
      have heqM : (x &&& 0xFFFFFFFFFFFFFFF8).toNat = ((x &&& 0xFFFFFFFFFFFFFFF8).toNat / 8) * 8 := by omega
      have := congrArg UInt64.toNat hor
      simp only [UInt64.toNat_or] at this
      rw [heqM, Nat.or_comm, or_mul_two_pow (k := 3) _ _ hltLow, ← heqM] at this
      omega
    omega
  apply UInt64.toNat_inj.mp
  rw [hand8, hsum]
  have hvin : VADDR_INPUT.toNat = 2147483648 * 8 := by decide
  have hnext : nextAccountOffset off dlen = ((off + 10343 + dlen) / 8) * 8 := by
    unfold nextAccountOffset ACCT_DATA_OFF ACCT_RESIZE_PAD; dsimp only; omega
  rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by rw [hnext]; omega),
      Nat.mod_eq_of_lt (by rw [hnext]; omega), hnext, hvin]
  omega

theorem agave_offset_le_ixOff {b : ByteArray} {W : World} {ms : List AccountMetaSpec}
    {os : List Nat} {d : Nat} {ix : ByteArray} {id : Pubkey}
    (buf : AgaveInputBuffer b W ms os d ix id) :
    d + 40 ≤ b.size ∧ ∀ k (hk : k < os.length), os[k] + 8 ≤ d := by
  have hdBound : d + 40 ≤ b.size := by have := buf.ix_layout.1; omega
  have hnextGe : ∀ off len : Nat, off + 8 ≤ nextAccountOffset off len := by
    intro off len; unfold nextAccountOffset ACCT_DATA_OFF ACCT_RESIZE_PAD; dsimp only; omega
  refine ⟨hdBound, ?_⟩
  have hlen := buf.offsets_len
  have hback : ∀ rem k (hk : k < os.length), k + rem + 1 = os.length → os[k] + 8 ≤ d := by
    intro rem
    induction rem with
    | zero =>
      intro k hk hlast
      have hk_m : k < ms.length := by omega
      by_cases hff : b.get! os[k] = 0xFF
      · have hend := buf.end_layout.2 k hk_m hk (by omega) hff
        have := hnextGe os[k] (W ms[k].pubkey).data.size
        omega
      · obtain ⟨_, _, h8⟩ := buf.dup_layout k hk_m hk hff
        rw [List.getElem?_eq_none (by omega)] at h8
        dsimp at h8; omega
    | succ r ih =>
      intro k hk hrem
      have hk_m : k < ms.length := by omega
      have hk1 : k + 1 < os.length := by omega
      have hnextLe : os[k + 1] + 8 ≤ d := ih (k + 1) hk1 (by omega)
      by_cases hff : b.get! os[k] = 0xFF
      · obtain ⟨_, hnxt⟩ := buf.slot_layout k hk_m hk ((buf.dup_marker_iff k hk_m hk).mp hff)
        have hsome := hnxt hk1
        rw [List.getElem?_eq_getElem hk1] at hsome
        have heq : os[k + 1] = nextAccountOffset os[k] (W ms[k].pubkey).data.size :=
          Option.some.inj hsome
        have := hnextGe os[k] (W ms[k].pubkey).data.size
        omega
      · obtain ⟨_, _, h8⟩ := buf.dup_layout k hk_m hk hff
        rw [List.getElem?_eq_getElem hk1] at h8
        dsimp at h8; omega
  intro k hk
  exact hback (os.length - 1 - k) k hk (by omega)

private theorem walk_heap_consts :
    H_NUM_ACCTS.toNat = 64 ∧ H_IX_PTR.toNat = 72 ∧ H_IX_LEN.toNat = 80 ∧
    H_PROG_ID_PTR.toNat = 88 ∧ H_WALK_IDX.toNat = 8208 ∧ H_WALK_PTR.toNat = 8216 ∧
    H_ACCT_PTRS.toNat = 12288 ∧ MAX_ACCOUNTS = 16 ∧
    ACCT_DATALEN_OFF = 80 ∧ ACCT_DATA_OFF = 88 ∧ ACCT_RESIZE_PAD = 10240 := by
  decide

@[simp] private theorem u16_toNat_toUInt64 (u : UInt16) : u.toNat.toUInt64 = u.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have hu := u.toNat_lt
  rw [toUInt64_toNat_of_lt (by omega)]
  exact UInt16.toNat_toUInt64 u |>.symm

private theorem storeWord?_b8_heap_u16 {m m' : GuestMem} {off : UInt16} {v : UInt64}
    (hd : RegionsDisjoint m)
    (hin : off.toNat + 8 ≤ m.heap.size)
    (hst : m.storeWord? .b8 (VADDR_HEAP + off.toUInt64) v = some m') :
    m'.input = m.input ∧ m'.rodata = m.rodata ∧ RegionsDisjoint m' ∧
    m'.heap.size = m.heap.size ∧
    m'.loadWord? .b8 (VADDR_HEAP + off.toUInt64) = some v ∧
    (∀ off2, off2 + 8 ≤ m'.heap.size → (off2 + 8 ≤ off.toNat ∨ off.toNat + 8 ≤ off2) →
      m'.loadWord? .b8 (VADDR_HEAP + off2.toUInt64) =
        m.loadWord? .b8 (VADDR_HEAP + off2.toUInt64)) := by
  have hst' : m.storeWord? .b8 (VADDR_HEAP + off.toNat.toUInt64) v = some m' := by
    rwa [u16_toNat_toUInt64]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := storeWord?_b8_heap_spec hd hin hst'
  rw [u16_toNat_toUInt64] at h5
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem walkBody_guards_sound
    {b : ByteArray} {W : World} {ms : List AccountMetaSpec} {os : List Nat}
    {d : Nat} {ix : ByteArray} {id : Pubkey}
    (buf : AgaveInputBuffer b W ms os d ix id)
    {m0 : GuestMem} {idx : Nat}
    (hinp : m0.input = b) (hd : RegionsDisjoint m0)
    (hnoWrap : VADDR_INPUT.toNat + b.size < 2^64)
    (hi_m : idx < ms.length) (hi_o : idx < os.length)
    (hptr : m0.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + os[idx].toUInt64))
    (hg1 : (Test.mk .eq (.load .b1 (.loadHeap .b8 H_WALK_PTR) 0) (.lit 0xFF)).eval? m0 = some true)
    (hg2 : (Test.mk .le (.load .b8 (.loadHeap .b8 H_WALK_PTR) ACCT_DATALEN_OFF.toUInt16)
      (.lit Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN.toUInt64)).eval? m0 = some true) :
    b.get! os[idx] = 0xFF ∧
    NonDupAccountSerializedAt b os[idx] W ms[idx] ∧
    (readU64LE b (os[idx] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
    (VADDR_INPUT + os[idx].toUInt64) + (ACCT_DATALEN_OFF.toUInt16).toUInt64 =
      VADDR_INPUT + (os[idx] + ACCT_DATALEN_OFF).toUInt64 := by
  have ⟨_, _, _, _, _, _, _, _, hcDlen, hcData, hcPad⟩ := walk_heap_consts
  obtain ⟨hd40, hosLe⟩ := agave_offset_le_ixOff buf
  have hosLt : os[idx] < b.size := by have := hosLe idx hi_o; omega
  have hff : b.get! os[idx] = 0xFF := by
    unfold Test.eval? at hg1
    have hl1 := loadWord?_b1_input m0 os[idx] hd (by rwa [hinp]) (by rwa [hinp])
    rw [hinp] at hl1
    simp only [bind, Option.bind, pure, expr_eval?_load, expr_eval?_loadHeap, expr_eval?_lit,
      hptr, show (0 : UInt16).toUInt64 = 0 from rfl, UInt64.add_zero, hl1,
      evalJmp64, beq_iff_eq, Option.some.injEq] at hg1
    exact UInt8.toNat_inj.mp (congrArg UInt64.toNat hg1)
  obtain ⟨rec, _⟩ := buf.slot_layout idx hi_m hi_o ((buf.dup_marker_iff idx hi_m hi_o).mp hff)
  have hinBounds := rec.in_bounds
  have hdlenAddr : (VADDR_INPUT + os[idx].toUInt64) + (ACCT_DATALEN_OFF.toUInt16).toUInt64 =
      VADDR_INPUT + (os[idx] + ACCT_DATALEN_OFF).toUInt64 := by
    rw [UInt64.add_assoc]; congr 1
    apply UInt64.toNat_inj.mp
    have h80 : (ACCT_DATALEN_OFF.toUInt16).toUInt64.toNat = ACCT_DATALEN_OFF := rfl
    rw [UInt64.toNat_add, h80, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hlDlen : m0.loadWord? .b8 ((VADDR_INPUT + os[idx].toUInt64) + (ACCT_DATALEN_OFF.toUInt16).toUInt64) =
      some (readU64LE b (os[idx] + ACCT_DATALEN_OFF)) := by
    rw [hdlenAddr]
    have h := loadWord?_b8_input m0 (os[idx] + ACCT_DATALEN_OFF) hd
      (by rw [hinp]; omega) (by rwa [hinp])
    rwa [hinp] at h
  have hdlenLe : (readU64LE b (os[idx] + ACCT_DATALEN_OFF)).toNat ≤
      Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN := by
    unfold Test.eval? at hg2
    simp only [bind, Option.bind, pure, expr_eval?_load, expr_eval?_loadHeap, expr_eval?_lit,
      hptr, hlDlen, evalJmp64, Option.some.injEq, decide_eq_true_eq] at hg2
    change (readU64LE b (os[idx] + ACCT_DATALEN_OFF)).toNat ≤
      (Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN.toUInt64).toNat at hg2
    have hmaxVal : (Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN.toUInt64).toNat =
        Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN := by decide
    rwa [hmaxVal] at hg2
  exact ⟨hff, rec, hdlenLe, hdlenAddr⟩

private theorem walkBody_table_write_sound
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {m0 m3 : GuestMem} {idx numAccts offIdx : Nat}
    (hinp : m0.input = b) (hd : RegionsDisjoint m0) (hhp : 12416 ≤ m0.heap.size)
    (hidxLt : idx < MAX_ACCOUNTS)
    (hnum : m0.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some numAccts.toUInt64)
    (hidx : m0.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some idx.toUInt64)
    (hptr : m0.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + offIdx.toUInt64))
    (hstTbl : Stm.Exec env subs (.store .b8 (.heapAddr H_ACCT_PTRS + .bin .lsh (.loadHeap .b8 H_WALK_IDX) (.lit 3)) 0 (.loadHeap .b8 H_WALK_PTR)) m0 m3) :
    m3.input = b ∧ m3.rodata = m0.rodata ∧ RegionsDisjoint m3 ∧ m3.heap.size = m0.heap.size ∧
    m3.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some numAccts.toUInt64 ∧
    m3.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some idx.toUInt64 ∧
    m3.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + offIdx.toUInt64) ∧
    m3.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * idx).toUInt64) =
      some (VADDR_INPUT + offIdx.toUInt64) ∧
    (∀ j < idx,
      m3.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
        m0.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64)) := by
  have ⟨hcNum, _, _, _, hcIdx, hcPtr, hcTbl, hcMax, _, _, _⟩ := walk_heap_consts
  have htblAddr : VADDR_HEAP + H_ACCT_PTRS.toUInt64 + (idx.toUInt64 <<< (3 &&& 63)) + 0 =
      VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * idx).toUInt64 := by
    rw [UInt64.add_zero, UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
    have hp : H_ACCT_PTRS.toUInt64.toNat = H_ACCT_PTRS.toNat := rfl
    have hs : (idx.toUInt64 <<< (3 &&& 63)).toNat = 8 * idx := by
      simp only [UInt64.toNat_shiftLeft]
      have hsh3 : ((3 : UInt64) &&& 63).toNat % 64 = 3 := by decide
      rw [hsh3, toUInt64_toNat_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    rw [UInt64.toNat_add, hp, hs, toUInt64_toNat_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  cases hstTbl with
  | store hbase hval hswTbl =>
    change (Expr.bin .add (.heapAddr H_ACCT_PTRS) (.bin .lsh (.loadHeap .b8 H_WALK_IDX) (.lit 3))).eval? m0 = _ at hbase
    simp only [expr_eval?_bin, expr_eval?_heapAddr, expr_eval?_loadHeap, expr_eval?_lit,
      hidx, evalAlu64, Option.bind, Option.some.injEq] at hbase; subst hbase
    simp only [expr_eval?_loadHeap, hptr, Option.some.injEq] at hval; subst hval
    change m0.storeWord? .b8 (_ + 0) _ = some m3 at hswTbl; rw [htblAddr] at hswTbl
    obtain ⟨hi3, hr3, hd3, hsz3, hloadTbl3, hother3⟩ := storeWord?_b8_heap_spec hd (by omega) hswTbl
    refine ⟨hi3.trans hinp, hr3, hd3, hsz3, ?_, ?_, ?_, hloadTbl3, ?_⟩
    · rw [← hnum, ← u16_toNat_toUInt64 H_NUM_ACCTS]; exact hother3 H_NUM_ACCTS.toNat (by omega) (Or.inl (by omega))
    · rw [← hidx, ← u16_toNat_toUInt64 H_WALK_IDX]; exact hother3 H_WALK_IDX.toNat (by omega) (Or.inl (by omega))
    · rw [← hptr, ← u16_toNat_toUInt64 H_WALK_PTR]; exact hother3 H_WALK_PTR.toNat (by omega) (Or.inl (by omega))
    · intro j hjlt; exact hother3 (H_ACCT_PTRS.toNat + 8 * j) (by omega) (Or.inl (by omega))

private theorem walkBody_writes_sound
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {m0 mMid : GuestMem} {idx numAccts offIdx dlen : Nat}
    (hinp : m0.input = b) (hd : RegionsDisjoint m0) (hhp : 12416 ≤ m0.heap.size)
    (hnoWrap : VADDR_INPUT.toNat + b.size < 2^64)
    (hinBounds : offIdx + ACCT_DATA_OFF + dlen + ACCT_RESIZE_PAD + 16 ≤ b.size)
    (hidxLt : idx < MAX_ACCOUNTS) (_hmsMax : numAccts ≤ MAX_ACCOUNTS)
    (hdlenAddr : (VADDR_INPUT + offIdx.toUInt64) + (ACCT_DATALEN_OFF.toUInt16).toUInt64 =
      VADDR_INPUT + (offIdx + ACCT_DATALEN_OFF).toUInt64)
    (hdlenEq : readU64LE b (offIdx + ACCT_DATALEN_OFF) = dlen.toUInt64)
    (hnum : m0.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some numAccts.toUInt64)
    (hidx : m0.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some idx.toUInt64)
    (hptr : m0.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + offIdx.toUInt64))
    (hwrites : ∃ m3 m4,
      Stm.Exec env subs (.store .b8 (.heapAddr H_ACCT_PTRS + .bin .lsh (.loadHeap .b8 H_WALK_IDX) (.lit 3)) 0 (.loadHeap .b8 H_WALK_PTR)) m0 m3 ∧
      Stm.Exec env subs (.storeHeap .b8 H_WALK_PTR (.bin .and (.loadHeap .b8 H_WALK_PTR + .lit 10343 + .load .b8 (.loadHeap .b8 H_WALK_PTR) ACCT_DATALEN_OFF.toUInt16) (.lit 0xFFFFFFFFFFFFFFF8))) m3 m4 ∧
      Stm.Exec env subs (.storeHeap .b8 H_WALK_IDX (.loadHeap .b8 H_WALK_IDX + 1)) m4 mMid) :
    mMid.input = b ∧ mMid.rodata = m0.rodata ∧ RegionsDisjoint mMid ∧ mMid.heap.size = m0.heap.size ∧
    mMid.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some numAccts.toUInt64 ∧
    mMid.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some (idx + 1).toUInt64 ∧
    mMid.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) =
      some (VADDR_INPUT + (nextAccountOffset offIdx dlen).toUInt64) ∧
    mMid.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * idx).toUInt64) =
      some (VADDR_INPUT + offIdx.toUInt64) ∧
    (∀ j < idx,
      mMid.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
        m0.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64)) := by
  have ⟨hcNum, _, _, _, hcIdx, hcPtr, hcTbl, hcMax, hcDlen, hcData, hcPad⟩ := walk_heap_consts
  obtain ⟨m3, m4, hstTbl, hstPtr, hstIdx⟩ := hwrites
  obtain ⟨hi3, hr3, hd3, hsz3, hnum3, hidx3, hptr3, hloadTbl3, hprev3⟩ :=
    walkBody_table_write_sound hinp hd hhp hidxLt hnum hidx hptr hstTbl
  have hlDlen3 : m3.loadWord? .b8 ((VADDR_INPUT + offIdx.toUInt64) + (ACCT_DATALEN_OFF.toUInt16).toUInt64) =
      some dlen.toUInt64 := by
    rw [hdlenAddr, ← hdlenEq]
    have h := loadWord?_b8_input m3 (offIdx + ACCT_DATALEN_OFF) hd3 (by rw [hi3]; omega) (by rwa [hi3])
    rwa [hi3] at h
  cases hstPtr with
  | storeHeap hvalP hswPtr =>
    change (Expr.bin .and (.bin .add (.bin .add (.loadHeap .b8 H_WALK_PTR) (.lit 10343))
      (.load .b8 (.loadHeap .b8 H_WALK_PTR) ACCT_DATALEN_OFF.toUInt16)) (.lit 0xFFFFFFFFFFFFFFF8)).eval? m3 = _ at hvalP
    simp only [expr_eval?_bin, expr_eval?_load, expr_eval?_loadHeap, expr_eval?_lit,
      hptr3, hlDlen3, evalAlu64, Option.bind, Option.some.injEq] at hvalP
    rw [vaddr_input_align8 offIdx dlen (by omega)] at hvalP; subst hvalP
    obtain ⟨hi4, hr4, hd4, hsz4, hloadPtr4, hother4⟩ := storeWord?_b8_heap_u16 (off := H_WALK_PTR) hd3 (by omega) hswPtr
    have hidx4 : m4.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some idx.toUInt64 := by
      rw [← hidx3, ← u16_toNat_toUInt64 H_WALK_IDX]; exact hother4 H_WALK_IDX.toNat (by omega) (Or.inl (by omega))
    cases hstIdx with
    | storeHeap hvalI hswIdx =>
      change (Expr.bin .add (.loadHeap .b8 H_WALK_IDX) (.lit 1)).eval? m4 = _ at hvalI
      simp only [expr_eval?_bin, expr_eval?_loadHeap, expr_eval?_lit,
        hidx4, evalAlu64, Option.bind, Option.some.injEq] at hvalI
      have hidx1 : idx.toUInt64 + 1 = (idx + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp; have h1N : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_add, h1N, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hidx1] at hvalI; subst hvalI
      obtain ⟨hi5, hr5, hd5, hsz5, hloadIdx5, hother5⟩ := storeWord?_b8_heap_u16 (off := H_WALK_IDX) hd4 (by omega) hswIdx
      have htbl53 : ∀ j < MAX_ACCOUNTS,
          mMid.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
            m3.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) := by
        intro j hj
        rw [hother5 (H_ACCT_PTRS.toNat + 8 * j) (by omega) (Or.inr (by omega)),
            hother4 (H_ACCT_PTRS.toNat + 8 * j) (by omega) (Or.inr (by omega))]
      refine ⟨(hi5.trans hi4).trans hi3, (hr5.trans hr4).trans hr3, hd5,
        (hsz5.trans hsz4).trans hsz3, ?_, hloadIdx5, ?_, (htbl53 idx hidxLt).trans hloadTbl3, ?_⟩
      · rw [← u16_toNat_toUInt64 H_NUM_ACCTS,
            hother5 H_NUM_ACCTS.toNat (by omega) (Or.inl (by omega)),
            hother4 H_NUM_ACCTS.toNat (by omega) (Or.inl (by omega)),
            u16_toNat_toUInt64 H_NUM_ACCTS, hnum3]
      · rw [← u16_toNat_toUInt64 H_WALK_PTR,
            hother5 H_WALK_PTR.toNat (by omega) (Or.inr (by omega)),
            u16_toNat_toUInt64 H_WALK_PTR]; exact hloadPtr4
      · intro j hjlt
        rw [htbl53 j (by omega), hprev3 j hjlt]

private theorem walkBody_exec_step
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {W : World} {ms : List AccountMetaSpec} {os : List Nat} {d : Nat} {ix : ByteArray} {id : Pubkey}
    (buf : AgaveInputBuffer b W ms os d ix id)
    {m0 mMid : GuestMem} {idx : Nat}
    (hwb : Stm.Exec env subs walkBody m0 mMid)
    (hinp : m0.input = b)
    (hd : RegionsDisjoint m0)
    (hhp : 12416 ≤ m0.heap.size)
    (hnoWrap : VADDR_INPUT.toNat + b.size < 2^64)
    (hi_m : idx < ms.length)
    (hmsMax : ms.length ≤ MAX_ACCOUNTS)
    (hnum : m0.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some ms.length.toUInt64)
    (hidx : m0.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some idx.toUInt64)
    (hi_o : idx < os.length)
    (hptr : m0.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + os[idx].toUInt64))
    (hprev : ∀ j < idx, ∀ hj : j < os.length,
      b.get! os[j] = 0xFF ∧
      (readU64LE b (os[j] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
      m0.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
        some (VADDR_INPUT + os[j].toUInt64)) :
    b.get! os[idx] = 0xFF ∧
    (readU64LE b (os[idx] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
    mMid.input = b ∧ mMid.rodata = m0.rodata ∧ RegionsDisjoint mMid ∧ mMid.heap.size = m0.heap.size ∧
    mMid.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some ms.length.toUInt64 ∧
    mMid.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some (idx + 1).toUInt64 ∧
    mMid.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) =
      some (VADDR_INPUT + (nextAccountOffset os[idx] (W ms[idx].pubkey).data.size).toUInt64) ∧
    (∀ j ≤ idx, ∀ hj : j < os.length,
      b.get! os[j] = 0xFF ∧
      (readU64LE b (os[j] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
      mMid.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
        some (VADDR_INPUT + os[j].toUInt64)) := by
  unfold walkBody at hwb
  dsimp only [Stm.all, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldl_cons, List.foldl_nil] at hwb
  obtain ⟨m1, g1, hwb⟩ := seq_inversion hwb
  obtain ⟨hg1, hm1⟩ := must_inversion g1; subst m1
  obtain ⟨m2, g2, hwb⟩ := seq_inversion hwb
  obtain ⟨hg2, hm2⟩ := must_inversion g2; subst m2
  obtain ⟨m3, hstTbl, hwb⟩ := seq_inversion hwb
  obtain ⟨m4, hstPtr, hstIdx⟩ := seq_inversion hwb
  obtain ⟨hff, rec, hdlenLe, hdlenAddr⟩ :=
    walkBody_guards_sound buf hinp hd hnoWrap hi_m hi_o hptr hg1 hg2
  have hdlenEq : readU64LE b (os[idx] + ACCT_DATALEN_OFF) = (W ms[idx].pubkey).data.size.toUInt64 := by
    apply UInt64.toNat_inj.mp
    have := rec.in_bounds; unfold ACCT_DATA_OFF ACCT_RESIZE_PAD at this
    rw [rec.datalen_eq, toUInt64_toNat_of_lt (by omega)]
  obtain ⟨hiM, hrM, hdM, hszM, hnumM, hidxM, hptrM, htblCur, htblPrev⟩ :=
    walkBody_writes_sound hinp hd hhp hnoWrap rec.in_bounds (Nat.lt_of_lt_of_le hi_m hmsMax) hmsMax
      hdlenAddr hdlenEq hnum hidx hptr ⟨m3, m4, hstTbl, hstPtr, hstIdx⟩
  refine ⟨hff, hdlenLe, hiM, hrM, hdM, hszM, hnumM, hidxM, hptrM, ?_⟩
  intro j hjle hj_o
  by_cases hje : j = idx
  · subst hje; exact ⟨hff, hdlenLe, htblCur⟩
  · have hjlt : j < idx := by omega
    obtain ⟨hffj, hdlenj, htbl0⟩ := hprev j hjlt hj_o
    exact ⟨hffj, hdlenj, (htblPrev j hjlt).trans htbl0⟩

private theorem walkMore_eval_iff {m : GuestMem} {nextIdx len : Nat}
    (hlen : len ≤ MAX_ACCOUNTS) (hnxt : nextIdx ≤ len)
    (hidx : m.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some nextIdx.toUInt64)
    (hnum : m.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some len.toUInt64) :
    walkMore.eval? m = some (decide (nextIdx < len)) := by
  have hmax16 : MAX_ACCOUNTS = 16 := rfl
  unfold walkMore Test.eval?
  simp only [bind, Option.bind, pure, expr_eval?_loadHeap, hidx, hnum, evalJmp64]
  congr 1
  change decide (nextIdx.toUInt64.toNat < len.toUInt64.toNat) = decide (nextIdx < len)
  rw [toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]

private def WalkLoopInv (b : ByteArray) (os : List Nat) (len idx : Nat) (m : GuestMem) : Prop :=
  m.input = b ∧ RegionsDisjoint m ∧ 12416 ≤ m.heap.size ∧
  m.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some len.toUInt64 ∧
  m.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some idx.toUInt64 ∧
  ∀ j < idx, ∀ hj : j < os.length,
    b.get! os[j] = 0xFF ∧
    (readU64LE b (os[j] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
    m.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
      some (VADDR_INPUT + os[j].toUInt64)

private theorem walkLoop_zero_step
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {W : World} {ms : List AccountMetaSpec} {os : List Nat} {d : Nat} {ix : ByteArray} {id : Pubkey}
    (buf : AgaveInputBuffer b W ms os d ix id)
    {m0 mOut : GuestMem} (idx : Nat)
    (hrem : idx + 1 = ms.length)
    (hmsMax : ms.length ≤ MAX_ACCOUNTS)
    (hnoW : VADDR_INPUT.toNat + b.size < 2^64)
    (hloop : Stm.Exec env subs (.whileLoop walkBody walkMore) m0 mOut)
    (hinv : WalkLoopInv b os ms.length idx m0)
    (hi_o : idx < os.length)
    (hptr : m0.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + os[idx].toUInt64)) :
    mOut.input = b ∧ mOut.rodata = m0.rodata ∧ RegionsDisjoint mOut ∧ mOut.heap.size = m0.heap.size ∧
    mOut.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some ms.length.toUInt64 ∧
    mOut.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + d.toUInt64) ∧
    (∀ j (hj : j < os.length),
      b.get! os[j] = 0xFF ∧
      (readU64LE b (os[j] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
      mOut.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
        some (VADDR_INPUT + os[j].toUInt64)) := by
  obtain ⟨hinp, hd, hhp, hnum, hidx, hprev⟩ := hinv
  have hi_m : idx < ms.length := by omega
  cases hloop with
  | while_done hbody _ =>
    obtain ⟨hff, _, hi', hr', hd', hsz', hnum', _, hptr', hall⟩ :=
      walkBody_exec_step buf hbody hinp hd hhp hnoW hi_m hmsMax hnum hidx hi_o hptr hprev
    rw [buf.end_layout.2 idx hi_m hi_o (by omega) hff] at hptr'
    have := buf.offsets_len
    exact ⟨hi', hr', hd', hsz', hnum', hptr', fun j hj => hall j (by omega) hj⟩
  | while_more hbody hcond _ =>
    obtain ⟨_, _, _, _, _, _, hnum', hidx', _, _⟩ :=
      walkBody_exec_step buf hbody hinp hd hhp hnoW hi_m hmsMax hnum hidx hi_o hptr hprev
    rw [walkMore_eval_iff hmsMax (by omega) hidx' hnum'] at hcond
    have hlt : idx + 1 < ms.length := of_decide_eq_true (Option.some.inj hcond)
    omega

private theorem walkLoop_exec_all
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {W : World} {ms : List AccountMetaSpec} {os : List Nat} {d : Nat} {ix : ByteArray} {id : Pubkey}
    (buf : AgaveInputBuffer b W ms os d ix id)
    (n : Nat) :
    ∀ {m0 mOut : GuestMem} (idx : Nat),
      idx + (n + 1) = ms.length →
      ms.length ≤ MAX_ACCOUNTS →
      VADDR_INPUT.toNat + b.size < 2^64 →
      Stm.Exec env subs (.whileLoop walkBody walkMore) m0 mOut →
      WalkLoopInv b os ms.length idx m0 →
      ∀ hi_o : idx < os.length,
      m0.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + os[idx].toUInt64) →
      mOut.input = b ∧ mOut.rodata = m0.rodata ∧ RegionsDisjoint mOut ∧ mOut.heap.size = m0.heap.size ∧
      mOut.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some ms.length.toUInt64 ∧
      mOut.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + d.toUInt64) ∧
      (∀ j (hj : j < os.length),
        b.get! os[j] = 0xFF ∧
        (readU64LE b (os[j] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
        mOut.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
          some (VADDR_INPUT + os[j].toUInt64)) := by
  induction n with
  | zero =>
    intro m0 mOut idx hrem hmsMax hnoW hloop hinv hi_o hptr
    exact walkLoop_zero_step buf idx hrem hmsMax hnoW hloop hinv hi_o hptr
  | succ k ih =>
    intro m0 mOut idx hrem hmsMax hnoW hloop ⟨hinp, hd, hhp, hnum, hidx, hprev⟩ hi_o hptr
    have hi_m : idx < ms.length := by omega
    have ho_len := buf.offsets_len
    cases hloop with
    | while_done hbody hcond =>
      obtain ⟨_, _, _, _, _, _, hnum', hidx', _, _⟩ :=
        walkBody_exec_step buf hbody hinp hd hhp hnoW hi_m hmsMax hnum hidx hi_o hptr hprev
      rw [walkMore_eval_iff hmsMax (by omega) hidx' hnum'] at hcond
      have hnlt : ¬ (idx + 1 < ms.length) := of_decide_eq_false (Option.some.inj hcond)
      omega
    | while_more hbody _ hrest =>
      obtain ⟨hff, _, hi1, hr1, hd1, hsz1, hnum1, hidx1, hptr1, hall1⟩ :=
        walkBody_exec_step buf hbody hinp hd hhp hnoW hi_m hmsMax hnum hidx hi_o hptr hprev
      have hi1_o : idx + 1 < os.length := by omega
      have hsome := (buf.slot_layout idx hi_m hi_o ((buf.dup_marker_iff idx hi_m hi_o).mp hff)).2 hi1_o
      rw [List.getElem?_eq_getElem hi1_o] at hsome
      rw [(Option.some.inj hsome).symm] at hptr1
      obtain ⟨hiO, hrO, hdO, hszO, hnumO, hptrO, hallO⟩ :=
        ih (idx + 1) (by omega) hmsMax hnoW hrest
          ⟨hi1, hd1, by rw [hsz1]; exact hhp, hnum1, hidx1, fun j hjlt hj_o => hall1 j (by omega) hj_o⟩
          hi1_o hptr1
      exact ⟨hiO, hrO.trans hr1, hdO, hszO.trans hsz1, hnumO, hptrO, hallO⟩

abbrev DistinctAccountKeys (ms : List AccountMetaSpec) : Prop :=
  ∀ i j (hi : i < ms.length) (hj : j < ms.length), i ≠ j → ms[i].pubkey ≠ ms[j].pubkey

/-- Exact postcondition of `AccountWalk.walkAccountsStm` under `Stm.Exec`. -/
def WalkedState (W : World) (ms : List AccountMetaSpec) (os : List Nat)
    (d : Nat) (ix : ByteArray) (id : Pubkey) (m : GuestMem) : Prop :=
  AgaveInputBuffer m.input W ms os d ix id ∧
  RegionsDisjoint m ∧
  12416 ≤ m.heap.size ∧
  VADDR_INPUT.toNat + m.input.size < 2^64 ∧
  DistinctAccountKeys ms ∧
  ms.length ≤ MAX_ACCOUNTS ∧
  1 ≤ ix.size ∧ ix.size ≤ 32768 ∧
  m.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some ms.length.toUInt64 ∧
  m.loadWord? .b8 (VADDR_HEAP + H_IX_LEN.toUInt64) = some ix.size.toUInt64 ∧
  m.loadWord? .b8 (VADDR_HEAP + H_IX_PTR.toUInt64) = some (VADDR_INPUT + (d + 8).toUInt64) ∧
  m.loadWord? .b8 (VADDR_HEAP + H_PROG_ID_PTR.toUInt64) = some (VADDR_INPUT + (d + 8 + ix.size).toUInt64) ∧
  ∀ i (hi : i < ms.length) (ho : i < os.length),
    m.input.get! os[i] = 0xFF ∧
    (readU64LE m.input (os[i] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
    NonDupAccountSerializedAt m.input os[i] W ms[i] ∧
    m.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * i).toUInt64) =
      some (VADDR_INPUT + os[i].toUInt64)

private theorem walkInit_exec_sound
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {W : World} {ms : List AccountMetaSpec} {os : List Nat} {d : Nat} {ix : ByteArray} {id : Pubkey}
    (buf : AgaveInputBuffer b W ms os d ix id)
    {m0 m4 : GuestMem}
    (hinp : m0.input = b) (hd : RegionsDisjoint m0) (hhp : 12416 ≤ m0.heap.size)
    (hnoWrap : VADDR_INPUT.toNat + b.size < 2^64)
    (hinit : ∃ m1,
      Stm.Exec env subs (.storeHeap .b8 H_NUM_ACCTS (.load .b8 .inputAddr 0)) m0 m1 ∧
      (Test.mk .le (.loadHeap .b8 H_NUM_ACCTS) (.lit MAX_ACCOUNTS.toUInt64)).eval? m1 = some true ∧
      ∃ m3,
        Stm.Exec env subs (.storeHeap .b8 H_WALK_IDX 0) m1 m3 ∧
        Stm.Exec env subs (.storeHeap .b8 H_WALK_PTR (.inputAddr + .lit 8)) m3 m4) :
    ms.length ≤ MAX_ACCOUNTS ∧
    m4.input = b ∧ m4.rodata = m0.rodata ∧ RegionsDisjoint m4 ∧ m4.heap.size = m0.heap.size ∧
    m4.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some ms.length.toUInt64 ∧
    m4.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some (0 : Nat).toUInt64 ∧
    m4.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + 8) := by
  have ⟨hcNum, _, _, _, hcIdx, hcPtr, _, hcMax, _, _, _⟩ := walk_heap_consts
  obtain ⟨m1, hsNum, hmaxTest, m3, hsIdx, hsPtr⟩ := hinit
  have hl0 : m0.loadWord? .b8 (VADDR_INPUT + 0) = some ms.length.toUInt64 := by
    have h := loadWord?_b8_input m0 0 hd (by rw [hinp]; exact buf.count_word.1) (by rwa [hinp])
    rw [hinp] at h
    have hcw : readU64LE b 0 = ms.length.toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [buf.count_word.2, toUInt64_toNat_of_lt (by have := (readU64LE b 0).toNat_lt; rw [buf.count_word.2] at this; exact this)]
    rwa [hcw] at h
  cases hsNum with
  | storeHeap hvalN hswN =>
    simp only [expr_eval?_load, expr_eval?_inputAddr, show (0 : UInt16).toUInt64 = 0 from rfl,
      hl0, Option.bind, Option.some.injEq] at hvalN; subst hvalN
    obtain ⟨hi1, hr1, hd1, hsz1, hnum1, _⟩ := storeWord?_b8_heap_u16 (off := H_NUM_ACCTS) hd (by omega) hswN
    have hmsMax : ms.length ≤ MAX_ACCOUNTS := by
      unfold Test.eval? at hmaxTest
      simp only [bind, Option.bind, pure, expr_eval?_loadHeap, expr_eval?_lit, hnum1,
        evalJmp64, Option.some.injEq, decide_eq_true_eq] at hmaxTest
      change (ms.length.toUInt64).toNat ≤ (MAX_ACCOUNTS.toUInt64).toNat at hmaxTest
      have h16 : (MAX_ACCOUNTS.toUInt64).toNat = MAX_ACCOUNTS := by decide
      have := (readU64LE b 0).toNat_lt; rw [buf.count_word.2] at this
      rw [toUInt64_toNat_of_lt this, h16] at hmaxTest; exact hmaxTest
    cases hsIdx with
    | storeHeap hvalI hswI =>
      change (Expr.lit 0).eval? m1 = _ at hvalI
      simp only [expr_eval?_lit, Option.some.injEq] at hvalI; subst hvalI
      obtain ⟨hi3, hr3, hd3, hsz3, hidx3, hother3⟩ := storeWord?_b8_heap_u16 (off := H_WALK_IDX) hd1 (by omega) hswI
      have hnum3 : m3.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some ms.length.toUInt64 := by
        rw [← hnum1, ← u16_toNat_toUInt64 H_NUM_ACCTS]
        exact hother3 H_NUM_ACCTS.toNat (by omega) (Or.inl (by omega))
      cases hsPtr with
      | storeHeap hvalP hswP =>
        change (Expr.bin .add .inputAddr (.lit 8)).eval? m3 = _ at hvalP
        simp only [expr_eval?_bin, expr_eval?_inputAddr, expr_eval?_lit, evalAlu64,
          Option.bind, Option.some.injEq] at hvalP; subst hvalP
        obtain ⟨hi4, hr4, hd4, hsz4, hptr4, hother4⟩ := storeWord?_b8_heap_u16 (off := H_WALK_PTR) hd3 (by omega) hswP
        refine ⟨hmsMax, (hi4.trans hi3).trans (hi1.trans hinp), (hr4.trans hr3).trans hr1,
          hd4, (hsz4.trans hsz3).trans hsz1, ?_, ?_, hptr4⟩
        · rw [← hnum3, ← u16_toNat_toUInt64 H_NUM_ACCTS]
          exact hother4 H_NUM_ACCTS.toNat (by omega) (Or.inl (by omega))
        · rw [show (0 : Nat).toUInt64 = 0 from rfl, ← hidx3, ← u16_toNat_toUInt64 H_WALK_IDX]
          exact hother4 H_WALK_IDX.toNat (by omega) (Or.inl (by omega))

private theorem readIxStm_ptrs_sound
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {d ixSz : Nat} {m6 mOut : GuestMem}
    (hi6 : m6.input = b) (hd6 : RegionsDisjoint m6) (hhp6 : 12416 ≤ m6.heap.size)
    (hnoWrap : VADDR_INPUT.toNat + b.size < 2^64)
    (hdBound : d + 8 + ixSz + 32 ≤ b.size)
    (hlen6 : m6.loadWord? .b8 (VADDR_HEAP + H_IX_LEN.toUInt64) = some ixSz.toUInt64)
    (hptr6 : m6.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + d.toUInt64))
    (hptrs : ∃ m9,
      Stm.Exec env subs (.storeHeap .b8 H_IX_PTR (.loadHeap .b8 H_WALK_PTR + .lit 8)) m6 m9 ∧
      Stm.Exec env subs (.storeHeap .b8 H_PROG_ID_PTR (.loadHeap .b8 H_WALK_PTR + .lit 8 + ixLen)) m9 mOut) :
    mOut.input = b ∧ mOut.rodata = m6.rodata ∧ RegionsDisjoint mOut ∧ mOut.heap.size = m6.heap.size ∧
    mOut.loadWord? .b8 (VADDR_HEAP + H_IX_LEN.toUInt64) = some ixSz.toUInt64 ∧
    mOut.loadWord? .b8 (VADDR_HEAP + H_IX_PTR.toUInt64) = some (VADDR_INPUT + (d + 8).toUInt64) ∧
    mOut.loadWord? .b8 (VADDR_HEAP + H_PROG_ID_PTR.toUInt64) = some (VADDR_INPUT + (d + 8 + ixSz).toUInt64) ∧
    mOut.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = m6.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) ∧
    ∀ i < MAX_ACCOUNTS,
      mOut.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * i).toUInt64) =
        m6.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * i).toUInt64) := by
  have ⟨hcNum, hcIxP, hcIxL, hcProgP, _, hcPtr, hcTbl, hcMax, _, _, _⟩ := walk_heap_consts
  obtain ⟨m9, hsIxPtr, hsProgPtr⟩ := hptrs
  cases hsIxPtr with
  | storeHeap hvalIP hswIP =>
    change (Expr.bin .add (.loadHeap .b8 H_WALK_PTR) (.lit 8)).eval? m6 = _ at hvalIP
    simp only [expr_eval?_bin, expr_eval?_loadHeap, expr_eval?_lit, hptr6,
      evalAlu64, Option.bind, Option.some.injEq] at hvalIP
    have hdPlus8 : (VADDR_INPUT + d.toUInt64) + 8 = VADDR_INPUT + (d + 8).toUInt64 := by
      rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
      have h8N : (8 : UInt64).toNat = 8 := rfl
      rw [UInt64.toNat_add, h8N, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hdPlus8] at hvalIP; subst hvalIP
    obtain ⟨hi9, hr9, hd9, hsz9, hixPtr9, hother9⟩ := storeWord?_b8_heap_u16 (off := H_IX_PTR) hd6 (by omega) hswIP
    have hptr9 : m9.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + d.toUInt64) := by
      rw [← hptr6, ← u16_toNat_toUInt64 H_WALK_PTR]; exact hother9 H_WALK_PTR.toNat (by omega) (Or.inr (by omega))
    have hlen9 : m9.loadWord? .b8 (VADDR_HEAP + H_IX_LEN.toUInt64) = some ixSz.toUInt64 := by
      rw [← hlen6, ← u16_toNat_toUInt64 H_IX_LEN]; exact hother9 H_IX_LEN.toNat (by omega) (Or.inr (by omega))
    cases hsProgPtr with
    | storeHeap hvalPP hswPP =>
      change (Expr.bin .add (.bin .add (.loadHeap .b8 H_WALK_PTR) (.lit 8)) ixLen).eval? m9 = _ at hvalPP
      unfold ixLen at hvalPP
      simp only [expr_eval?_bin, expr_eval?_loadHeap, expr_eval?_lit, hptr9, hlen9,
        evalAlu64, Option.bind, Option.some.injEq] at hvalPP
      have hdProg : ((VADDR_INPUT + d.toUInt64) + 8) + ixSz.toUInt64 =
          VADDR_INPUT + (d + 8 + ixSz).toUInt64 := by
        rw [hdPlus8, UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega),
            toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hdProg] at hvalPP; subst hvalPP
      obtain ⟨hi10, hr10, hd10, hsz10, hprogPtr10, hother10⟩ :=
        storeWord?_b8_heap_u16 (off := H_PROG_ID_PTR) hd9 (by omega) hswPP
      refine ⟨(hi10.trans hi9).trans hi6, hr10.trans hr9, hd10, hsz10.trans hsz9,
        ?_, ?_, hprogPtr10, ?_, ?_⟩
      · rw [← u16_toNat_toUInt64 H_IX_LEN, hother10 H_IX_LEN.toNat (by omega) (Or.inl (by omega)),
            u16_toNat_toUInt64 H_IX_LEN]; exact hlen9
      · rw [← u16_toNat_toUInt64 H_IX_PTR, hother10 H_IX_PTR.toNat (by omega) (Or.inl (by omega)),
            u16_toNat_toUInt64 H_IX_PTR]; exact hixPtr9
      · rw [← u16_toNat_toUInt64 H_NUM_ACCTS, hother10 H_NUM_ACCTS.toNat (by omega) (Or.inl (by omega)),
            hother9 H_NUM_ACCTS.toNat (by omega) (Or.inl (by omega)), u16_toNat_toUInt64 H_NUM_ACCTS]
      · intro i hi
        rw [hother10 (H_ACCT_PTRS.toNat + 8 * i) (by omega) (Or.inr (by omega)),
            hother9 (H_ACCT_PTRS.toNat + 8 * i) (by omega) (Or.inr (by omega))]

private theorem readIxStm_exec_sound
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {W : World} {ms : List AccountMetaSpec} {os : List Nat} {d : Nat} {ix : ByteArray} {id : Pubkey}
    (buf : AgaveInputBuffer b W ms os d ix id)
    {m5 mOut : GuestMem}
    (hrix : Stm.Exec env subs readIxStm m5 mOut)
    (hi5 : m5.input = b) (hd5 : RegionsDisjoint m5) (hhp5 : 12416 ≤ m5.heap.size)
    (hnoWrap : VADDR_INPUT.toNat + b.size < 2^64)
    (hmsMax : ms.length ≤ MAX_ACCOUNTS)
    (hnum5 : m5.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some ms.length.toUInt64)
    (hptr5 : m5.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + d.toUInt64))
    (hall5 : ∀ j (hj : j < os.length),
      b.get! os[j] = 0xFF ∧
      (readU64LE b (os[j] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
      m5.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
        some (VADDR_INPUT + os[j].toUInt64)) :
    mOut.input = b ∧ mOut.rodata = m5.rodata ∧ WalkedState W ms os d ix id mOut := by
  have ⟨hcNum, _, hcIxL, _, _, hcPtr, hcTbl, hcMax, _, _, _⟩ := walk_heap_consts
  unfold readIxStm at hrix
  dsimp only [Stm.all, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldl_cons, List.foldl_nil] at hrix
  obtain ⟨m6, hsLen, hrix⟩ := seq_inversion hrix
  obtain ⟨m7, hgGe1, hrix⟩ := seq_inversion hrix
  obtain ⟨hge1, hm7⟩ := must_inversion hgGe1; subst m7
  obtain ⟨m8, hgLe32k, hrix⟩ := seq_inversion hrix
  obtain ⟨hle32k, hm8⟩ := must_inversion hgLe32k; subst m8
  obtain ⟨m9, hsIxPtr, hsProgPtr⟩ := seq_inversion hrix
  have hlIxLen : m5.loadWord? .b8 ((VADDR_INPUT + d.toUInt64) + 0) = some ix.size.toUInt64 := by
    rw [UInt64.add_zero]
    have h := loadWord?_b8_input m5 d hd5 (by rw [hi5]; have := buf.ix_layout.1; omega) (by rwa [hi5])
    rw [hi5] at h
    have heq : readU64LE b d = ix.size.toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [buf.ix_layout.2.1, toUInt64_toNat_of_lt
        (by have := (readU64LE b d).toNat_lt; rw [buf.ix_layout.2.1] at this; exact this)]
    rwa [heq] at h
  cases hsLen with
  | storeHeap hvalL hswL =>
    simp only [expr_eval?_load, expr_eval?_loadHeap, hptr5,
      show (0 : UInt16).toUInt64 = 0 from rfl, hlIxLen, Option.bind, Option.some.injEq] at hvalL; subst hvalL
    obtain ⟨hi6, hr6, hd6, hsz6, hlen6, hother6⟩ := storeWord?_b8_heap_u16 (off := H_IX_LEN) hd5 (by omega) hswL
    have hixBounds : 1 ≤ ix.size ∧ ix.size ≤ 32768 := by
      unfold Test.eval? ixLen at hge1 hle32k
      simp only [bind, Option.bind, pure, show (1 : Expr) = .lit 1 from rfl,
        expr_eval?_loadHeap, expr_eval?_lit, hlen6,
        evalJmp64, Option.some.injEq, decide_eq_true_eq] at hge1 hle32k
      change 1 ≤ (ix.size.toUInt64).toNat at hge1; change (ix.size.toUInt64).toNat ≤ 32768 at hle32k
      have hlt64 : ix.size < 2^64 := by have := (readU64LE b d).toNat_lt; rwa [buf.ix_layout.2.1] at this
      rw [toUInt64_toNat_of_lt hlt64] at hge1 hle32k; exact ⟨hge1, hle32k⟩
    have hptr6 : m6.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + d.toUInt64) := by
      rw [← hptr5, ← u16_toNat_toUInt64 H_WALK_PTR]; exact hother6 H_WALK_PTR.toNat (by omega) (Or.inr (by omega))
    obtain ⟨hiOut, hrOut6, hd10, hszOut6, hlenOut, hixPtrOut, hprogPtrOut, hnumOut6, htblOut6⟩ :=
      readIxStm_ptrs_sound (hi6.trans hi5) hd6 (by rw [hsz6]; exact hhp5) hnoWrap buf.ix_layout.1
        hlen6 hptr6 ⟨m9, hsIxPtr, hsProgPtr⟩
    have hshapes : DistinctAccountKeys ms :=
      distinct_pubkeys_of_non_dup_markers buf (Nat.le_refl ms.length)
        (fun i hi => (hall5 i (by rw [buf.offsets_len]; exact hi)).1)
    refine ⟨hiOut, hrOut6.trans hr6, by rwa [hiOut], hd10, by rw [hszOut6, hsz6]; exact hhp5, by rwa [hiOut],
      hshapes, hmsMax, hixBounds.1, hixBounds.2, ?_, hlenOut, hixPtrOut, hprogPtrOut, ?_⟩
    · rw [hnumOut6, ← u16_toNat_toUInt64 H_NUM_ACCTS, hother6 H_NUM_ACCTS.toNat (by omega) (Or.inl (by omega)),
          u16_toNat_toUInt64 H_NUM_ACCTS, hnum5]
    · intro i hi ho
      obtain ⟨hffi, hdleni, htbl5⟩ := hall5 i ho
      obtain ⟨rec, _⟩ := buf.slot_layout i hi ho ((buf.dup_marker_iff i hi ho).mp hffi)
      rw [hiOut]
      refine ⟨hffi, hdleni, rec, ?_⟩
      rw [htblOut6 i (Nat.lt_of_lt_of_le hi hmsMax),
          hother6 (H_ACCT_PTRS.toNat + 8 * i) (by omega) (Or.inr (by omega)), htbl5]

/-- **[Mechanized] Soundness of `AccountWalk.walkAccountsStm` under `Stm.Exec` (`walkEval_of_stmExec`)**:
    Any successful `Stm.Exec` of `walkAccountsStm` on an `AgaveInputBuffer` preserves `m.input`,
    enforces pairwise distinct non-duplicate account keys (`ProgramProofs.Shapes ms`), and initializes
    `H_NUM_ACCTS`, `H_ACCT_PTRS[0..ms.length)`, `H_IX_LEN`, `H_IX_PTR`, and `H_PROG_ID_PTR` to their
    exact canonical pointers in `VADDR_INPUT`. -/
theorem walkEval_of_stmExec
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {W : World} {ms : List AccountMetaSpec} {os : List Nat} {d : Nat} {ix : ByteArray} {id : Pubkey}
    {m0 mOut : GuestMem}
    (buf : AgaveInputBuffer b W ms os d ix id)
    (hinp : m0.input = b)
    (hd : RegionsDisjoint m0)
    (hhp : 12416 ≤ m0.heap.size)
    (hnoWrap : VADDR_INPUT.toNat + b.size < 2^64)
    (hexec : Stm.Exec env subs walkAccountsStm m0 mOut) :
    mOut.input = b ∧ mOut.rodata = m0.rodata ∧ WalkedState W ms os d ix id mOut := by
  have ⟨_, _, _, _, _, _, _, hcMax, _, _, _⟩ := walk_heap_consts
  unfold walkAccountsStm at hexec
  dsimp only [Stm.all, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldl_cons, List.foldl_nil] at hexec
  obtain ⟨m1, hsNum, hexec⟩ := seq_inversion hexec
  obtain ⟨m2, hgMax, hexec⟩ := seq_inversion hexec
  obtain ⟨hmaxTest, hm2⟩ := must_inversion hgMax; subst m2
  obtain ⟨m3, hsIdx, hexec⟩ := seq_inversion hexec
  obtain ⟨m4, hsPtr, hexec⟩ := seq_inversion hexec
  obtain ⟨m5, hbranch, hrix⟩ := seq_inversion hexec
  obtain ⟨hmsMax, hi4, hr4, hd4, hsz4, hnum4, hidx4, hptr4⟩ :=
    walkInit_exec_sound buf hinp hd hhp hnoWrap ⟨m1, hsNum, hmaxTest, m3, hsIdx, hsPtr⟩
  have hm5Post :
      m5.input = b ∧ m5.rodata = m0.rodata ∧ RegionsDisjoint m5 ∧ m5.heap.size = m0.heap.size ∧
      m5.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some ms.length.toUInt64 ∧
      m5.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + d.toUInt64) ∧
      (∀ j (hj : j < os.length),
        b.get! os[j] = 0xFF ∧
        (readU64LE b (os[j] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
        m5.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
          some (VADDR_INPUT + os[j].toUInt64)) := by
    cases hbranch with
    | ite_true hpos hloop =>
      unfold Test.eval? at hpos
      simp only [bind, Option.bind, pure, show (0 : Expr) = .lit 0 from rfl,
        expr_eval?_loadHeap, expr_eval?_lit, hnum4,
        evalJmp64, Option.some.injEq, decide_eq_true_eq] at hpos
      change 0 < (ms.length.toUInt64).toNat at hpos
      rw [toUInt64_toNat_of_lt (by omega)] at hpos
      have hneNil : ms ≠ [] := by intro h; rw [h] at hpos; simp at hpos
      have h0_o : 0 < os.length := by rw [buf.offsets_len]; exact hpos
      have hf := buf.first_off hneNil
      rw [List.getElem?_eq_getElem h0_o] at hf
      have hptr4' : m4.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) =
          some (VADDR_INPUT + os[0].toUInt64) := by rw [Option.some.inj hf]; exact hptr4
      obtain ⟨hi5, hr5, hd5, hsz5, hnum5, hptr5, hall5⟩ :=
        walkLoop_exec_all buf (ms.length - 1) 0 (by omega) hmsMax hnoWrap hloop
          ⟨hi4, hd4, by rw [hsz4]; exact hhp, hnum4, hidx4, fun _ hj => by omega⟩ h0_o hptr4'
      exact ⟨hi5, hr5.trans hr4, hd5, hsz5.trans hsz4, hnum5, hptr5, hall5⟩
    | ite_false hzero hskip =>
      cases hskip
      unfold Test.eval? at hzero
      simp only [bind, Option.bind, pure, show (0 : Expr) = .lit 0 from rfl,
        expr_eval?_loadHeap, expr_eval?_lit, hnum4,
        evalJmp64, Option.some.injEq, decide_eq_false_iff_not] at hzero
      change ¬ (0 < (ms.length.toUInt64).toNat) at hzero
      rw [toUInt64_toNat_of_lt (by omega)] at hzero
      have hos0 : os = [] := List.eq_nil_of_length_eq_zero (buf.offsets_len.trans (by omega))
      refine ⟨hi4, hr4, hd4, hsz4, hnum4, ?_, fun j hj => by rw [hos0] at hj; simp at hj⟩
      rw [buf.end_layout.1 hos0]; exact hptr4
  obtain ⟨hi5, hr5, hd5, hsz5, hnum5, hptr5, hall5⟩ := hm5Post
  obtain ⟨hiOut, hrOut, hwOut⟩ :=
    readIxStm_exec_sound buf hrix hi5 hd5 (by rw [hsz5]; exact hhp) hnoWrap hmsMax hnum5 hptr5 hall5
  exact ⟨hiOut, hrOut.trans hr5, hwOut⟩

/-- Leaf `.storeHeap w off val` compilation soundness: executing the instruction sequence emitted by
    `Stm.compile (.storeHeap w off val)` in `Sbpf.stepInsn` (`runSteps`) updates `VADDR_HEAP + off`
    to match `Stm.Exec.storeHeap`. -/
theorem storeHeap_compile_exec_sound (slots : Array (Option Insn)) (env : HostEnv)
    (w : MemWidth) (off : UInt16) (val : Expr) (frameBase v : UInt64)
    (st : VmState) (m' : GuestMem)
    (hinv : ExprFrameInv frameBase st)
    (hoffOff : off.toNat < 32768)
    (hreg : val.regBound r1 ≤ 7)
    (hspill : val.maxSpill r1 ≤ 5)
    (hoffVal : val.offsetsValid = true)
    (heval : val.eval? (withoutStack st.mem) = some v)
    (hstore : ∀ s : ByteArray, s.size = st.mem.stack.size →
      ({ st.mem with stack := s } : GuestMem).storeWord? w (VADDR_HEAP + off.toUInt64) v =
        some { m' with stack := s })
    (hdisj' : RegionsDisjoint m')
    (hcode : SlotsAt slots st.pc (flatInsns (val.compile r1 ++ [.stx w r9 r1 off.toInt16])))
    (hcu : (val.compile r1).length + 1 ≤ st.cuLeft) :
    ∃ st' : VmState,
      runSteps slots env ((val.compile r1).length + 1) st = some st' ∧
      st'.pc = st.pc + (flatLen (val.compile r1) + 1) ∧
      st'.mem.input = m'.input ∧ st'.mem.heap = m'.heap ∧ st'.mem.rodata = m'.rodata ∧
      RegionsDisjoint st'.mem := by
  rw [flatInsns_append, slotsAt_append] at hcode
  obtain ⟨st1, hrun1, hinv1, hpc1, _, _, hr1_1, hinp1, hhp1, hro1, hssz1,
    _, hr9_1, _, _, _, _⟩ :=
    expr_compile_exec_sound slots env val r1 frameBase v st hinv
      (by decide) hreg hspill hoffVal heval hcode.1 (by omega)
  have hmem1 : st1.mem = { st.mem with stack := st1.mem.stack } := by
    cases hm1 : st1.mem; cases hm0 : st.mem
    rw [hm1] at hinp1 hhp1 hro1; rw [hm0] at hinp1 hhp1 hro1
    dsimp at hinp1 hhp1 hro1; simp [hinp1, hhp1, hro1]
  have hpcStx : slots[st1.pc]? = some (some (.stx w r9 r1 off.toInt16)) := by
    rw [hpc1]; exact (slotsAt_singleton _ _ _).mp hcode.2
  have hst1 := hstore st1.mem.stack hssz1
  rw [← hmem1] at hst1
  let st2 : VmState :=
    { st1 with mem := { m' with stack := st1.mem.stack }, pc := st1.pc + 1, cuLeft := st1.cuLeft - 1 }
  have hr1_1' : st1.regs[1]! = v := hr1_1
  have hstep2 : stepInsn slots env st1 = .next st2 :=
    stepInsn_stx slots env w r9 r1 off.toInt16 { m' with stack := st1.mem.stack } st1
      (by omega) hinv1.1 (by decide) (by decide) hpcStx
      (by rw [show r9.toNat = 9 from rfl, hr9_1, show r1.toNat = 1 from rfl, hr1_1',
              sext16_u16_of_lt off hoffOff]; exact hst1)
  refine ⟨st2, runSteps_add slots env hrun1 (runSteps_one _ _ _ _ hstep2),
    by dsimp [st2]; rw [hpc1]; omega, rfl, rfl, rfl, ?_⟩
  unfold RegionsDisjoint at hdisj' ⊢
  dsimp [st2]
  rw [hssz1]
  exact ⟨hdisj'.1, hinv.2.2.2.2.1.2.1, hdisj'.2.2⟩

/-! ### 7. Direct Bridge from 64-Bit `Stm.Exec` to `WalkEval.Eval` -/

private theorem walkEval_body_of_slot
    {b : ByteArray} {W : World} {ms : List AccountMetaSpec} {os : List Nat}
    {d : Nat} {ix : ByteArray} {id : Pubkey}
    (buf : AgaveInputBuffer b W ms os d ix id)
    (idx : Nat) (hi_m : idx < ms.length) (hi_o : idx < os.length)
    (hmsMax : ms.length ≤ MAX_ACCOUNTS)
    (hff : b.get! os[idx] = 0xFF)
    (hdlenLe : (readU64LE b (os[idx] + ACCT_DATALEN_OFF)).toNat ≤
      Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN)
    (h : WalkEval.Heap)
    (hnum : h H_NUM_ACCTS = ms.length)
    (hidx : h H_WALK_IDX = idx)
    (hptr : h H_WALK_PTR = os[idx]) :
    ∃ k : WalkEval.Heap,
      WalkEval.Eval b walkBody h k ∧
      k H_NUM_ACCTS = ms.length ∧
      k H_WALK_IDX = idx + 1 ∧
      k H_WALK_PTR = nextAccountOffset os[idx] (W ms[idx].pubkey).data.size := by
  have ⟨hcNum, _, _, _, hcIdx, hcPtr, hcTbl, hcMax, hcDlen, hcData, hcPad⟩ := walk_heap_consts
  obtain ⟨rec, _⟩ := buf.slot_layout idx hi_m hi_o ((buf.dup_marker_iff idx hi_m hi_o).mp hff)
  unfold walkBody
  dsimp only [Stm.all, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldl_cons, List.foldl_nil]
  have hg1 : WalkEval.holds b h
      { cond := .eq, lhs := .load .b1 (.loadHeap .b8 H_WALK_PTR) 0, rhs := .lit 0xFF } := by
    simp only [WalkEval.holds, WalkEval.val, hptr, show (0 : UInt16).toNat = 0 from rfl,
      Nat.add_zero, hff]
    rfl
  have hg2 : WalkEval.holds b h
      { cond := .le, lhs := .load .b8 (.loadHeap .b8 H_WALK_PTR) ACCT_DATALEN_OFF.toUInt16,
        rhs := .lit Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN.toUInt64 } := by
    simp only [WalkEval.holds, WalkEval.val, hptr]
    have h80 : ACCT_DATALEN_OFF.toUInt16.toNat = ACCT_DATALEN_OFF := rfl
    have hmaxVal : Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN.toUInt64.toNat =
        Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN := by decide
    rw [h80, hmaxVal]
    exact hdlenLe
  have htbl1 : H_ACCT_PTRS.toNat ≤
      WalkEval.val b h (.heapAddr H_ACCT_PTRS + .bin .lsh (.loadHeap .b8 H_WALK_IDX) (.lit 3)) := by
    change H_ACCT_PTRS.toNat ≤ H_ACCT_PTRS.toNat + (h H_WALK_IDX <<< 3)
    omega
  have htbl2 :
      WalkEval.val b h (.heapAddr H_ACCT_PTRS + .bin .lsh (.loadHeap .b8 H_WALK_IDX) (.lit 3)) + 8 ≤ 12416 := by
    change (H_ACCT_PTRS.toNat + (h H_WALK_IDX <<< 3)) + 8 ≤ 12416
    rw [hidx, Nat.shiftLeft_eq]
    change (H_ACCT_PTRS.toNat + idx * 8) + 8 ≤ 12416
    omega
  let h1 := WalkEval.set h H_WALK_PTR
    (WalkEval.val b h (.bin .and (.loadHeap .b8 H_WALK_PTR + .lit 10343 +
      .load .b8 (.loadHeap .b8 H_WALK_PTR) ACCT_DATALEN_OFF.toUInt16) (.lit 0xFFFFFFFFFFFFFFF8)))
  let h2 := WalkEval.set h1 H_WALK_IDX (WalkEval.val b h1 (.loadHeap .b8 H_WALK_IDX + 1))
  refine ⟨h2,
    .seq (.check hg1) (.seq (.check hg2) (.seq (.table htbl1 htbl2) (.seq .write .write))),
    ?_, ?_, ?_⟩
  · dsimp [h2, h1, WalkEval.set]
    rw [ite_eq_right (by decide : H_NUM_ACCTS ≠ H_WALK_IDX),
        ite_eq_right (by decide : H_NUM_ACCTS ≠ H_WALK_PTR), hnum]
  · dsimp [h2, WalkEval.set]
    change h1 H_WALK_IDX + 1 = idx + 1
    dsimp [h1, WalkEval.set]
    rw [ite_eq_right (by decide : H_WALK_IDX ≠ H_WALK_PTR), hidx]
  · dsimp [h2, h1, WalkEval.set]
    rw [ite_eq_right (by decide : H_WALK_PTR ≠ H_WALK_IDX)]
    change ((h H_WALK_PTR + 10343 + (readU64LE b (h H_WALK_PTR + ACCT_DATALEN_OFF)).toNat) / 8) * 8 = _
    rw [hptr, rec.datalen_eq]
    unfold nextAccountOffset ACCT_DATA_OFF ACCT_RESIZE_PAD; dsimp only; omega

private theorem walkEval_loop_of_slots
    {b : ByteArray} {W : World} {ms : List AccountMetaSpec} {os : List Nat}
    {d : Nat} {ix : ByteArray} {id : Pubkey}
    (buf : AgaveInputBuffer b W ms os d ix id)
    (hmsMax : ms.length ≤ MAX_ACCOUNTS)
    (hall : ∀ i (_hi : i < ms.length) (ho : i < os.length),
      b.get! os[i] = 0xFF ∧
      (readU64LE b (os[i] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN)
    (n : Nat) :
    ∀ (idx : Nat) (hi_o : idx < os.length) (h : WalkEval.Heap),
      idx + (n + 1) = ms.length →
      h H_NUM_ACCTS = ms.length →
      h H_WALK_IDX = idx →
      h H_WALK_PTR = os[idx] →
      ∃ k : WalkEval.Heap,
        WalkEval.Eval b (.whileLoop walkBody walkMore) h k ∧
        k H_WALK_PTR = d := by
  induction n with
  | zero =>
    intro idx hi_o h hrem hnum hidx hptr
    have hi_m : idx < ms.length := by omega
    obtain ⟨hff, hdlenLe⟩ := hall idx hi_m hi_o
    obtain ⟨k, hbody, knum, kidx, kptr⟩ :=
      walkEval_body_of_slot buf idx hi_m hi_o hmsMax hff hdlenLe h hnum hidx hptr
    have hend := buf.end_layout.2 idx hi_m hi_o (by omega) hff
    have hnot : ¬ WalkEval.holds b k walkMore := by
      unfold WalkEval.holds walkMore WalkEval.val
      dsimp only
      rw [kidx, knum]; omega
    exact ⟨k, .done hbody hnot, kptr.trans hend⟩
  | succ r ih =>
    intro idx hi_o h hrem hnum hidx hptr
    have hi_m : idx < ms.length := by omega
    have ho_len := buf.offsets_len
    obtain ⟨hff, hdlenLe⟩ := hall idx hi_m hi_o
    obtain ⟨m, hbody, mnum, midx, mptr⟩ :=
      walkEval_body_of_slot buf idx hi_m hi_o hmsMax hff hdlenLe h hnum hidx hptr
    have hi1_o : idx + 1 < os.length := by omega
    obtain ⟨_, hnxt⟩ := buf.slot_layout idx hi_m hi_o ((buf.dup_marker_iff idx hi_m hi_o).mp hff)
    have hsome := hnxt hi1_o
    rw [List.getElem?_eq_getElem hi1_o] at hsome
    have heqNext : nextAccountOffset os[idx] (W ms[idx].pubkey).data.size = os[idx + 1] :=
      (Option.some.inj hsome).symm
    have hyes : WalkEval.holds b m walkMore := by
      unfold WalkEval.holds walkMore WalkEval.val
      dsimp only
      rw [midx, mnum]; omega
    obtain ⟨k, hrest, kptr⟩ := ih (idx + 1) hi1_o m (by omega) mnum midx (mptr.trans heqNext)
    exact ⟨k, .more hbody hyes hrest, kptr⟩

/-- **[Mechanized] Bridge from `Stm.Exec` to `WalkEval.Eval` (`walkEval_eval_of_stmExec`)**:
    Any successful 64-bit `Stm.Exec` of `walkAccountsStm` on an `AgaveInputBuffer` yields a concrete
    `WalkEval.Eval` derivation, together with `DistinctAccountKeys ms` (`ProgramProofs.Shapes ms`)
    and exact heap pointer initialization `H_IX_PTR = d + 8`, `H_IX_LEN = ix.size`, `H_PROG_ID_PTR = d + 8 + ix.size`. -/
theorem walkEval_eval_of_stmExec
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {W : World} {ms : List AccountMetaSpec} {os : List Nat} {d : Nat} {ix : ByteArray} {id : Pubkey}
    {m0 mOut : GuestMem}
    (buf : AgaveInputBuffer b W ms os d ix id)
    (hinp : m0.input = b)
    (hd : RegionsDisjoint m0)
    (hhp : 12416 ≤ m0.heap.size)
    (hnoWrap : VADDR_INPUT.toNat + b.size < 2^64)
    (hexec : Stm.Exec env subs walkAccountsStm m0 mOut)
    (h0 : WalkEval.Heap) :
    ∃ k : WalkEval.Heap,
      WalkEval.Eval b walkAccountsStm h0 k ∧
      DistinctAccountKeys ms ∧
      k H_IX_PTR = d + 8 ∧
      k H_IX_LEN = ix.size ∧
      k H_PROG_ID_PTR = d + 8 + ix.size := by
  obtain ⟨hiOut, _, hwalk⟩ := walkEval_of_stmExec buf hinp hd hhp hnoWrap hexec
  obtain ⟨_, _, _, _, hshapes, hmsMax, hixGe1, hixLe32k, _, _, _, _, hslots⟩ := hwalk
  unfold walkAccountsStm
  dsimp only [Stm.all, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldl_cons, List.foldl_nil]
  let h1 := WalkEval.set h0 H_NUM_ACCTS (WalkEval.val b h0 (.load .b8 .inputAddr 0))
  have h1Num : h1 H_NUM_ACCTS = ms.length := by
    dsimp [h1, WalkEval.set]
    change (readU64LE b (0 + 0)).toNat = ms.length
    exact buf.count_word.2
  have hgMax : WalkEval.holds b h1
      { cond := .le, lhs := .loadHeap .b8 H_NUM_ACCTS, rhs := .lit MAX_ACCOUNTS.toUInt64 } := by
    simp only [WalkEval.holds, WalkEval.val, h1Num]
    have h16 : MAX_ACCOUNTS.toUInt64.toNat = MAX_ACCOUNTS := by decide
    rw [h16]; exact hmsMax
  let h2 := WalkEval.set h1 H_WALK_IDX (WalkEval.val b h1 0)
  let h3 := WalkEval.set h2 H_WALK_PTR (WalkEval.val b h2 (.inputAddr + .lit 8))
  have h3Num : h3 H_NUM_ACCTS = ms.length := by
    dsimp [h3, h2, WalkEval.set]
    rw [ite_eq_right (by decide : H_NUM_ACCTS ≠ H_WALK_PTR),
        ite_eq_right (by decide : H_NUM_ACCTS ≠ H_WALK_IDX), h1Num]
  have h3Idx : h3 H_WALK_IDX = 0 := by
    dsimp [h3, h2, WalkEval.set]
    rw [ite_eq_right (by decide : H_WALK_IDX ≠ H_WALK_PTR)]; rfl
  have h3Ptr : h3 H_WALK_PTR = 8 := by
    dsimp [h3, WalkEval.set]; rfl
  have hmid : ∃ hm : WalkEval.Heap,
      WalkEval.Eval b
        (.ite { cond := .gt, lhs := .loadHeap .b8 H_NUM_ACCTS, rhs := 0 }
          (.whileLoop walkBody walkMore) .nop) h3 hm ∧
      hm H_WALK_PTR = d := by
    by_cases hpos : 0 < ms.length
    · have hyes : WalkEval.holds b h3
          { cond := .gt, lhs := .loadHeap .b8 H_NUM_ACCTS, rhs := 0 } := by
        unfold WalkEval.holds; change 0 < h3 H_NUM_ACCTS; rw [h3Num]; exact hpos
      have hneNil : ms ≠ [] := by intro h; rw [h] at hpos; simp at hpos
      have h0_o : 0 < os.length := by rw [buf.offsets_len]; exact hpos
      have hf := buf.first_off hneNil
      rw [List.getElem?_eq_getElem h0_o] at hf
      have ho0 : os[0] = 8 := Option.some.inj hf
      have hall : ∀ i (hi : i < ms.length) (ho : i < os.length),
          b.get! os[i] = 0xFF ∧
          (readU64LE b (os[i] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN := by
        intro i hi ho
        obtain ⟨hff, hdlen, _, _⟩ := hslots i hi ho
        rw [hiOut] at hff hdlen
        exact ⟨hff, hdlen⟩
      obtain ⟨hm, hloop, hmPtr⟩ :=
        walkEval_loop_of_slots buf hmsMax hall (ms.length - 1) 0 h0_o h3
          (by omega) h3Num h3Idx (h3Ptr.trans ho0.symm)
      exact ⟨hm, .yes hyes hloop, hmPtr⟩
    · have hno : ¬ WalkEval.holds b h3
          { cond := .gt, lhs := .loadHeap .b8 H_NUM_ACCTS, rhs := 0 } := by
        unfold WalkEval.holds; change ¬ (0 < h3 H_NUM_ACCTS); rw [h3Num]; exact hpos
      have hms0 : ms.length = 0 := by omega
      have hos0 : os = [] := List.eq_nil_of_length_eq_zero (buf.offsets_len.trans hms0)
      exact ⟨h3, .no hno .skip, h3Ptr.trans (buf.end_layout.1 hos0).symm⟩
  obtain ⟨hm, hbranchEval, hmPtr⟩ := hmid
  -- Finish with `readIxStm`
  unfold readIxStm
  dsimp only [Stm.all, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldl_cons, List.foldl_nil]
  let r1 := WalkEval.set hm H_IX_LEN (WalkEval.val b hm (.load .b8 (.loadHeap .b8 H_WALK_PTR) 0))
  have hr1Len : r1 H_IX_LEN = ix.size := by
    dsimp [r1, WalkEval.set]
    change (readU64LE b (hm H_WALK_PTR + 0)).toNat = ix.size
    rw [Nat.add_zero, hmPtr, buf.ix_layout.2.1]
  have hr1Ptr : r1 H_WALK_PTR = d := by
    dsimp [r1, WalkEval.set]
    rw [ite_eq_right (by decide : H_WALK_PTR ≠ H_IX_LEN), hmPtr]
  have hgGe1 : WalkEval.holds b r1 { cond := .ge, lhs := ixLen, rhs := 1 } := by
    unfold WalkEval.holds ixLen; change 1 ≤ r1 H_IX_LEN; rw [hr1Len]; exact hixGe1
  have hgLe32k : WalkEval.holds b r1 { cond := .le, lhs := ixLen, rhs := .lit 32768 } := by
    unfold WalkEval.holds ixLen; change r1 H_IX_LEN ≤ 32768; rw [hr1Len]; exact hixLe32k
  let r2 := WalkEval.set r1 H_IX_PTR (WalkEval.val b r1 (.loadHeap .b8 H_WALK_PTR + .lit 8))
  let r3 := WalkEval.set r2 H_PROG_ID_PTR (WalkEval.val b r2 (.loadHeap .b8 H_WALK_PTR + .lit 8 + ixLen))
  have hr2Ptr : r2 H_WALK_PTR = d := by
    dsimp [r2, WalkEval.set]; rw [ite_eq_right (by decide : H_WALK_PTR ≠ H_IX_PTR), hr1Ptr]
  have hr2Len : r2 H_IX_LEN = ix.size := by
    dsimp [r2, WalkEval.set]; rw [ite_eq_right (by decide : H_IX_LEN ≠ H_IX_PTR), hr1Len]
  refine ⟨r3,
    .seq .write (.seq (.check hgMax) (.seq .write (.seq .write
      (.seq hbranchEval
        (.seq .write (.seq (.check hgGe1) (.seq (.check hgLe32k) (.seq .write .write)))))))),
    hshapes, ?_, ?_, ?_⟩
  · dsimp [r3, r2, WalkEval.set]
    rw [ite_eq_right (by decide : H_IX_PTR ≠ H_PROG_ID_PTR)]
    change r1 H_WALK_PTR + 8 = d + 8
    rw [hr1Ptr]
  · dsimp [r3, WalkEval.set]
    rw [ite_eq_right (by decide : H_IX_LEN ≠ H_PROG_ID_PTR), hr2Len]
  · dsimp [r3, WalkEval.set]
    change r2 H_WALK_PTR + 8 + r2 H_IX_LEN = d + 8 + ix.size
    rw [hr2Ptr, hr2Len]

end Smashies.StmSound
