-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffAbi
import Smashies.Vm.Stm

/-! Packed binary records. Any alignment is explicit in the field list.
Intervals are half-open, including for zero-length arrays and padding. -/
namespace Smashies.Lang

inductive FieldTy where
  | u8 | u16 | u32 | u64
  | bytes (n : Nat)
  | pad (n : Nat)
  | arr (count : Nat) (elem : FieldTy)
  deriving DecidableEq, Repr, Inhabited

def FieldTy.byteSize : FieldTy → Nat
  | .u8 => 1
  | .u16 => 2
  | .u32 => 4
  | .u64 => 8
  | .bytes n | .pad n => n
  | .arr count elem => count * elem.byteSize

structure FieldDecl where
  name : String
  ty : FieldTy
  deriving DecidableEq, Repr, Inhabited

structure RecordSchema where
  name : String
  magic : Option String := none
  fields : List FieldDecl
  deriving DecidableEq, Repr, Inhabited

namespace RecordSchema

def headerBytes (S : RecordSchema) : Nat := if S.magic.isSome then 8 else 0

/-- Names identify fields uniquely, and a discriminator is exactly eight ASCII bytes. -/
def wellFormed (S : RecordSchema) : Bool :=
  (S.magic.all fun m => m.length == 8 && m.utf8ByteSize == 8) &&
    decide (S.fields.map (·.name)).Nodup

def offsetAt (S : RecordSchema) (i : Nat) : Nat :=
  S.headerBytes + ((S.fields.take i).map (·.ty.byteSize)).sum

def byteSize (S : RecordSchema) : Nat := S.offsetAt S.fields.length

def indexOf (S : RecordSchema) (name : String) : Nat :=
  S.fields.findIdx (·.name == name)

def offsetOf? (S : RecordSchema) (name : String) : Option Nat :=
  let i := S.indexOf name
  if i < S.fields.length then some (S.offsetAt i) else none

/-- Look up the first declaration. Missing names denote an empty slice at the end. -/
def offsetOf (S : RecordSchema) (name : String) : Nat :=
  S.offsetAt (S.indexOf name)

def fieldTy? (S : RecordSchema) (name : String) : Option FieldTy :=
  S.fields[S.indexOf name]?.map (·.ty)

def sizeOf (S : RecordSchema) (name : String) : Nat :=
  ((S.fieldTy? name).map FieldTy.byteSize).getD 0

theorem offsetAt_succ (S : RecordSchema) {i : Nat} (hi : i < S.fields.length) :
    S.offsetAt (i+1) = S.offsetAt i + S.fields[i].ty.byteSize := by
  unfold offsetAt
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append]
  simp [Nat.add_assoc]

theorem offsetAt_mono (S : RecordSchema) {i j : Nat} (h : i ≤ j) (hj : j ≤ S.fields.length) :
    S.offsetAt i ≤ S.offsetAt j := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero h]
  | succ j ih =>
    by_cases he : i = j+1
    · exact he ▸ Nat.le_refl _
    rw [S.offsetAt_succ hj]
    exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_add_right _ _)

theorem field_interval_in_bounds (S : RecordSchema) {i : Nat} (hi : i < S.fields.length) :
    S.offsetAt i + S.fields[i].ty.byteSize ≤ S.byteSize := by
  rw [← S.offsetAt_succ hi]
  exact S.offsetAt_mono hi (Nat.le_refl _)

theorem distinct_fields_disjoint (S : RecordSchema) {i j : Nat}
    (hij : i < j) (hj : j < S.fields.length) :
    S.offsetAt i + (S.fields[i]'(Nat.lt_trans hij hj)).ty.byteSize ≤ S.offsetAt j := by
  rw [← S.offsetAt_succ (Nat.lt_trans hij hj)]
  exact S.offsetAt_mono hij (Nat.le_of_lt hj)

theorem magic_header_disjoint (S : RecordSchema) {m : String} (hm : S.magic = some m)
    (i : Nat) : 8 ≤ S.offsetAt i := by
  simp [offsetAt, headerBytes, hm]

/-- The name-based lenses use exactly the same interval as the positional proof. -/
theorem named_field_in_bounds (S : RecordSchema) (name : String) :
    S.offsetOf name + S.sizeOf name ≤ S.byteSize := by
  unfold offsetOf sizeOf fieldTy?
  have h : S.indexOf name ≤ S.fields.length := List.findIdx_le_length
  rcases Nat.eq_or_lt_of_le h with he | hl
  · simp [he, byteSize]
  · rw [List.getElem?_eq_getElem hl]
    exact S.field_interval_in_bounds hl

/-- Byte lenses check the requested field, allowing a prefix of a longer record. -/
def extractField (S : RecordSchema) (b : ByteArray) (name : String) : Option ByteArray := do
  let off ← S.offsetOf? name
  let stop := off + S.sizeOf name
  guard (stop ≤ b.size)
  return b.extract off stop

private def checkedOffset (S : RecordSchema) (b : ByteArray) (name : String)
    (ty : FieldTy) : Option Nat := do
  guard (S.fieldTy? name = some ty)
  let off := S.offsetOf name
  guard (off + ty.byteSize ≤ b.size)
  return off

def readU8 (S : RecordSchema) (b : ByteArray) (name : String) : Option UInt8 := do
  return b[← S.checkedOffset b name .u8]!

def readU64LE (S : RecordSchema) (b : ByteArray) (name : String) : Option UInt64 := do
  return Sbpf.readU64LE b (← S.checkedOffset b name .u64)

def writeU64LE (S : RecordSchema) (b : ByteArray) (name : String) (v : UInt64) :
    Option ByteArray := do
  let off ← S.checkedOffset b name .u64
  let mut out := b
  for i in [:8] do
    out := out.set! (off+i) (v >>> (8*i).toUInt64).toUInt8
  return out

/-- The caller supplies a mapped record at base. Use a full address expression
so the displacement is independent of the signed instruction offset width. -/
def fieldAddr (S : RecordSchema) (base : Stm.Expr) (name : String) : Stm.Expr :=
  base + .lit (S.offsetOf name).toUInt64

def slice (S : RecordSchema) (base : Stm.Expr) (name : String) : Stm.Expr × Nat :=
  (S.fieldAddr base name, S.sizeOf name)

private def scalarWidth? (S : RecordSchema) (name : String) : Option Sbpf.MemWidth :=
  match S.fieldTy? name with
  | some .u8 => some .b1
  | some .u16 => some .b2
  | some .u32 => some .b4
  | some .u64 => some .b8
  | _ => none

def load? (S : RecordSchema) (base : Stm.Expr) (name : String) : Option Stm.Expr := do
  return .load (← S.scalarWidth? name) (S.fieldAddr base name) 0

def store? (S : RecordSchema) (base : Stm.Expr) (name : String) (value : Stm.Expr) :
    Option Stm.Stm := do
  return .store (← S.scalarWidth? name) (S.fieldAddr base name) 0 value

end RecordSchema
end Smashies.Lang
