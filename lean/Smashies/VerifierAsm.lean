/-
  Smashies.VerifierAsm
  GNU AGPL-3.0-only

  Solana sBPFv3 arithmetic subroutines for BabyBear and the quintic quotient
  F_p[X] / (X^5 - 3), stored as five u32 words. The routines use mul64 and
  reduction modulo 2013265921. BabyBear.lazy4_no_u64_overflow bounds four
  products of canonical residues plus a reduced accumulator.
-/

import Smashies.BabyBear
import Smashies.Sbpf

namespace Smashies.VerifierAsm

open Smashies.Field
open Smashies.BabyBear
open Smashies.Sbpf

def PB_IMM : Int32 := 2013265921

def i16 (n : Nat) : Int16 := Int16.ofNat n
def ld32 (d s : Reg) (o : Int16) : Insn := .ldx .b4 d s o
def st32 (d s : Reg) (o : Int16) : Insn := .stx .b4 d s o
def ld64 (d s : Reg) (o : Int16) : Insn := .ldx .b8 d s o
def st64 (d s : Reg) (o : Int16) : Insn := .stx .b8 d s o
def mov (d s : Reg) : Insn := .alu64Reg .mov d s
def movi (d : Reg) (v : Int32) : Insn := .alu64Imm .mov d v
def add (d s : Reg) : Insn := .alu64Reg .add d s
def addi (d : Reg) (v : Int32) : Insn := .alu64Imm .add d v
def sub (d s : Reg) : Insn := .alu64Reg .sub d s
def mul (d s : Reg) : Insn := .alu64Reg .mul d s
def muli (d : Reg) (v : Int32) : Insn := .alu64Imm .mul d v
def modp (d : Reg) : Insn := .alu64Imm .mod d PB_IMM

/-- Scratch registers holding the 5 `u32` limbs of the left `F_{p^5}` operand (`r0, r4, r5, r6, r7`).
    Note `r6, r7` are callee-saved by `sBPFv3` `callImm`/`exit`! -/
def limbReg : Nat → Reg
  | 0 => r0
  | 1 => r4
  | 2 => r5
  | 3 => r6
  | _ => r7

/-- Accumulate `ps : List (Nat × Nat)` products `a[i] * b[j]` into `r8`, reducing `mod PB` every 4 products
    (guaranteed overflow-free in `u64` by `Smashies.BabyBear.lazy4_no_u64_overflow`!). -/
def accumPairProductsAux (acc : Array Insn) : Bool → Nat → List (Nat × Nat) → Array Insn
  | _, _, [] => acc
  | isFirst, held, (i, j) :: rest =>
    let flush := if held == 4 then [modp r8] else []
    let held' := if held == 4 then 0 else held
    let step :=
      if isFirst then
        [ld32 r8 r3 (i16 (4 * j)), mul r8 (limbReg i)]
      else
        [ld32 r2 r3 (i16 (4 * j)), mul r2 (limbReg i), add r8 r2]
    accumPairProductsAux ((acc.appendList flush).appendList step) false (held' + 1) rest

def accumPairProducts (fresh : Bool) (ps : List (Nat × Nat)) : List Insn :=
  (accumPairProductsAux #[] fresh 0 ps).toList

private def returningZero (body : List Insn) : Code :=
  .seq (.ops body) (.ops [movi r0 0])

/-- `ext5MulF plus`:
    - `plus = false`: `[r1 + 0..20] := [r2 + 0..20] * [r3 + 0..20]` in `F_p[X]/(X^5 - 3)` (`98` straight-line insns!).
    - `plus = true` : `[r1 + 0..20] := [r1 + 0..20] + [r2 + 0..20] * [r3 + 0..20]` (`108` straight-line insns!).
    Safe when `r1 == r2` (loads all 5 limbs of `r2` into `r0, r4..r7` first); requires `r1` disjoint from `r3`. -/
def ext5MulF (plus : Bool) : Code := returningZero <|
  (List.range 5).map (fun i => ld32 (limbReg i) r2 (i16 (4 * i))) ++
  ((List.range 5).flatMap fun k =>
    let high := (List.range 5).filterMap fun i =>
      if k + 5 ≥ i && k + 5 - i < 5 then some (i, k + 5 - i) else none
    let low := (List.range (k + 1)).map fun i => (i, k - i)
    (if high.isEmpty then [] else accumPairProducts true high ++ [modp r8, muli r8 3]) ++
    accumPairProducts high.isEmpty low ++
    (if plus then [ld32 r2 r1 (i16 (4 * k)), add r8 r2] else []) ++
    [modp r8, st32 r1 r8 (i16 (4 * k))])

/-- `ext5AddF`: `[r1 + 0..20] := [r2 + 0..20] + [r3 + 0..20] mod PB` (`26` straight-line insns). -/
def ext5AddF : Code := returningZero <|
  ((List.range 5).flatMap fun i =>
    let o := i16 (4 * i)
    [ld32 r0 r2 o, ld32 r4 r3 o, add r0 r4, modp r0, st32 r1 r0 o])

/-- `ext5SubF`: `[r1 + 0..20] := [r2 + 0..20] - [r3 + 0..20] mod PB` (`31` straight-line insns). -/
def ext5SubF : Code := returningZero <|
  ((List.range 5).flatMap fun i =>
    let o := i16 (4 * i)
    [ld32 r0 r2 o, ld32 r4 r3 o, addi r0 PB_IMM, sub r0 r4, modp r0, st32 r1 r0 o])

/-- `ext5ScaleFpF`: `[r1 + 0..20] := [r2 + 0..20] * (r3 : F_p)` (`21` straight-line insns). -/
def ext5ScaleFpF : Code := returningZero <|
  ((List.range 5).flatMap fun i =>
    let o := i16 (4 * i)
    [ld32 r0 r2 o, mul r0 r3, modp r0, st32 r1 r0 o])

/-- `canonExt5SliceF`: Verify all `r3` `F_{p^5}` elements starting at byte pointer `r2` (`20 * r3` bytes)
    have every `u32` limb strictly `< PB`, returning error `201` on any non-canonical word! -/
def canonExt5SliceF : Code :=
  .seq
    (.unless { op := .eq, dst := r3, src := .imm 0 }
      (.loop
        (.seq
          (Code.all <| (List.range 5).map fun i =>
            .seq (.ops [ld32 r0 r2 (i16 (4 * i))])
                 (.guard { op := .ge, dst := r0, src := .imm PB_IMM } (some 201)))
          (.ops [addi r2 20, addi r3 (-1)]))
        { op := .ne, dst := r3, src := .imm 0 }))
    (.ops [movi r0 0])

/-- `hornerExt5BaseF`:
    Evaluates `[r1 + 0..20] := sum_{v = 0}^{r4 - 1} coef[v] * y^v` in `F_{p^5}` where `r2` points to
    `r4` `F_{p^5}` elements (`20` bytes each, `r4 >= 2`) and `r3 = y ∈ F_p`!
    Initializes accumulator directly from the leading coefficient `coef[r4 - 1]` (`27` insns/step!). -/
def hornerExt5BaseF : Code :=
  .seq
    (.ops <|
      [mov r5 r4, addi r5 (-1), muli r5 20, add r2 r5, addi r4 (-1)] ++
      (List.range 5).flatMap fun l =>
        let o := i16 (4 * l)
        [ld32 r0 r2 o, st32 r1 r0 o])
    (.seq
      (.loop
        (.seq (.ops <|
          [addi r2 (-20)] ++
          ((List.range 5).flatMap fun l =>
            let o := i16 (4 * l)
            [ld32 r0 r1 o, mul r0 r3, ld32 r5 r2 o, add r0 r5, modp r0, st32 r1 r0 o]))
          (.ops [addi r4 (-1)]))
        { op := .ne, dst := r4, src := .imm 0 })
      (.ops [movi r0 0]))

/-- Precomputed BabyBear `16`-pt INTT constants verified in Lean's kernel! -/
def BB_INV_16       : Nat := modPow 16 (PB - 2) PB
def BB_INV_ROOT_2_2 : Nat := modPow (modPow BB_ROOT_2_27 (1 <<< 25) PB) (PB - 2) PB
def BB_INV_ROOT_2_3 : Nat := modPow (modPow BB_ROOT_2_27 (1 <<< 24) PB) (PB - 2) PB
def BB_INV_ROOT_2_4 : Nat := modPow BB_ROOT_2_4 (PB - 2) PB

/-- `intt16CosetF`:
    Given `r1` (destination `16 * 4 = 64` bytes), `r2` (source `16 * 4 = 64` bytes of `u32` coset values),
    and `r3 = zeta_inv ∈ F_p`:
      1. Validates all `16` `u32` inputs are canonical `< PB` (else returns error `201`),
      2. Loads bit-reversed into `[r1 + 0..64]`,
      3. Runs 4 unrolled Radix-2 inverse butterfly stages over `F_p`,
      4. Multiplies slot `u` by `INV_16 * zeta_inv^u mod PB`! -/
def intt16CosetF : Code :=
  let bitRev : List Nat := [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]
  let checkAndLoad : List Code := (List.range 16).map fun dstIdx =>
    let srcIdx := bitRev[dstIdx]!
    .seq (.ops [ld32 r0 r2 (i16 (4 * srcIdx))])
         (.seq (.guard { op := .ge, dst := r0, src := .imm PB_IMM } (some 201))
               (.ops [st32 r1 r0 (i16 (4 * dstIdx))]))
  let bfly (idxA idxB : Nat) (twiddle? : Option Nat) : List Insn :=
    let oA := i16 (4 * idxA)
    let oB := i16 (4 * idxB)
    [ld32 r4 r1 oA, ld32 r5 r1 oB] ++
    (match twiddle? with
     | none => []
     | some tw => [muli r5 (Int32.ofNat tw), modp r5]) ++
    [mov r0 r4, add r0 r5, modp r0, st32 r1 r0 oA,
     addi r4 PB_IMM, sub r4 r5, modp r4, st32 r1 r4 oB]
  let stage0 := [0, 2, 4, 6, 8, 10, 12, 14].flatMap fun s => bfly s (s + 1) none
  let w2_1 := BB_INV_ROOT_2_2
  let stage1 := [0, 4, 8, 12].flatMap fun s =>
    bfly s (s + 2) none ++ bfly (s + 1) (s + 3) (some w2_1)
  let w3_1 := BB_INV_ROOT_2_3
  let w3_2 := (w3_1 * w3_1) % PB
  let w3_3 := (w3_2 * w3_1) % PB
  let stage2 := [0, 8].flatMap fun s =>
    bfly s (s + 4) none ++ bfly (s + 1) (s + 5) (some w3_1) ++
    bfly (s + 2) (s + 6) (some w3_2) ++ bfly (s + 3) (s + 7) (some w3_3)
  let w4_1 := BB_INV_ROOT_2_4
  let stage3 := bfly 0 8 none ++ ((List.range 7).flatMap fun j =>
    let u := j + 1
    let tw := modPow w4_1 u PB
    bfly u (u + 8) (some tw))
  let scaleOut :=
    [movi r4 (Int32.ofNat BB_INV_16)] ++
    ((List.range 16).flatMap fun u =>
      let o := i16 (4 * u)
      [ld32 r0 r1 o, mul r0 r4, modp r0, st32 r1 r0 o] ++
      (if u < 15 then [mul r4 r3, modp r4] else []))
  .all [Code.all checkAndLoad, .ops stage0, .ops stage1, .ops stage2, .ops stage3, returningZero scaleOut]

end Smashies.VerifierAsm
