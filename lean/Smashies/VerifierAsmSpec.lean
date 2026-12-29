/-
  Smashies.VerifierAsmSpec
  GNU AGPL-3.0-only

  [Mechanized] pushRawWord_size_eq and ext5MulF_slot_len_le bound byte and slot counts.
  [Tested] Boolean checks compare fixed VM results and inspect one ELF header.
  [Open] General symbolic equivalence of the emitted routines and their specifications.
  Proof dependencies — standard Lean axioms subset of [propext, Classical.choice, Quot.sound] (0 sorry, 0 custom axioms, 0 native_decide).
-/

import Smashies.VerifierAsm

namespace Smashies.VerifierAsmSpec

open Smashies.Field
open Smashies.BabyBear
open Smashies.Sbpf
open Smashies.VerifierAsm

/-- Pure mathematical representation of `F_{PB^5} = F_{PB}[X] / (X^5 - 3)` as 5 limbs `< PB`. -/
abbrev Ext5 := Array Nat

def ext5AddSpec (a b : Ext5) : Ext5 :=
  Array.ofFn fun (i : Fin 5) => (a[i.val]! + b[i.val]!) % PB

def ext5SubSpec (a b : Ext5) : Ext5 :=
  Array.ofFn fun (i : Fin 5) => (a[i.val]! + PB - b[i.val]!) % PB

def ext5ScaleSpec (a : Ext5) (s : Nat) : Ext5 :=
  Array.ofFn fun (i : Fin 5) => (a[i.val]! * s) % PB

def ext5MulSpec (a b : Ext5) : Ext5 :=
  Array.ofFn fun (k : Fin 5) =>
    let kv := k.val
    let low := (List.range (kv + 1)).foldl (fun acc i => acc + a[i]! * b[kv - i]!) 0
    let high := (List.range 5).foldl (fun acc i =>
      if kv + 5 ≥ i && kv + 5 - i < 5 then acc + a[i]! * b[kv + 5 - i]! else acc) 0
    (low + 3 * high) % PB

/-- Forward 16-pt NTT over BabyBear `F_{PB}` on `zeta * <ω_{16}>` (`ω_{16} = BB_ROOT_2_4`). -/
def forwardCoset16Spec (subs : Array Nat) (zeta : Nat) : Array Nat :=
  Array.ofFn fun (k : Fin 16) =>
    let wk := modPow BB_ROOT_2_4 k.val PB
    let pt := (zeta * wk) % PB
    (List.range 16).foldl (fun acc u => (acc + subs[u]! * modPow pt u PB) % PB) 0

def writeU32At (h : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  let h0 := h.set! off (v &&& 0xFF).toUInt8
  let h1 := h0.set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8
  let h2 := h1.set! (off + 2) ((v >>> 16) &&& 0xFF).toUInt8
  h2.set! (off + 3) ((v >>> 24) &&& 0xFF).toUInt8

def writeExt5ToHeap (h : ByteArray) (off : Nat) (x : Ext5) : ByteArray :=
  let h := writeU32At h (off + 0)  (x[0]!).toUInt32
  let h := writeU32At h (off + 4)  (x[1]!).toUInt32
  let h := writeU32At h (off + 8)  (x[2]!).toUInt32
  let h := writeU32At h (off + 12) (x[3]!).toUInt32
  writeU32At h (off + 16) (x[4]!).toUInt32

def readExt5FromHeap (h : ByteArray) (off : Nat) : Ext5 :=
  Array.ofFn fun (i : Fin 5) => (readU32LE h (off + 4 * i.val)).toNat

/-- Run a standalone `Code` subroutine on pre-populated heap `h` with `r1..r4` arguments! -/
def runSubroutineOnHeap (fnCode : Code) (h : ByteArray) (a1 a2 a3 a4 : UInt64) (fuel : Nat := 2048) :
    Option (UInt64 × ByteArray × Nat) :=
  let slots := assembleSlots [fnCode]
  let regs : Array UInt64 := #[0, a1, a2, a3, a4, 0, 0, 0, 0, VADDR_HEAP, VADDR_STACK + STACK_FRAME_SIZE.toUInt64]
  let stack := ByteArray.mk (Array.replicate (2 * STACK_FRAME_SIZE) 0)
  let dummyEnv : HostEnv := {
    sha256 := fun _ => ByteArray.mk (Array.replicate 32 0)
    clockSlot := 0
    clockTs := 0
    findPda := fun _ _ => (ByteArray.mk (Array.replicate 32 0), 255)
  }
  let cu0 := 100000
  let st0 : VmState := { regs, pc := 0, frames := [], mem := { rodata := ByteArray.empty, stack, heap := h, input := ByteArray.empty }, cuLeft := cu0 }
  match runVm slots dummyEnv fuel st0 with
  | .returned r0Val memOut cuRem => some (r0Val, memOut.heap, cu0 - cuRem)
  | _ => none

def testA : Ext5 := #[1999999999, 1234567890, 2013265920, 777777777, 1555555555]
def testB : Ext5 := #[2013265919, 987654321,  1777777777, 1333333333, 2013265920]

/-- [Tested] Compare a single quintic product and its modeled CU cost. -/
def checkExt5MulOnVm : Bool :=
  let h0 := ByteArray.mk (Array.replicate 256 0)
  let h1 := writeExt5ToHeap h0 64 testA
  let h2 := writeExt5ToHeap h1 96 testB
  match runSubroutineOnHeap (ext5MulF false) h2 (VADDR_HEAP + 0) (VADDR_HEAP + 64) (VADDR_HEAP + 96) 0 256 with
  | some (0, hOut, cus) =>
    readExt5FromHeap hOut 0 == ext5MulSpec testA testB && cus ≤ 115
  | _ => false

def intt16CuLimit : Nat := 560

/-- Modeled CU cost if the fixed coset fixture returns success and recovers every input. -/
def intt16FixtureCost : Option Nat :=
  let subs : Array Nat := #[
    11, 2013265920, 333333, 4444444, 55555555, 666666666, 77777777, 8888888,
    999999, 10101010, 121212121, 1313131313, 14141414, 1515151, 0, 2013265919
  ]
  let zeta : Nat := (31 * modPow BB_ROOT_2_17 1337 PB) % PB
  let zetaInv : Nat := modPow zeta (PB - 2) PB
  let coset := forwardCoset16Spec subs zeta
  let h0 := (List.range 16).foldl (fun h k => writeU32At h (128 + 4 * k) (coset[k]!).toUInt32)
    (ByteArray.mk (Array.replicate 256 0))
  match runSubroutineOnHeap intt16CosetF h0 (VADDR_HEAP + 0) (VADDR_HEAP + 128) zetaInv.toUInt64 0 1024 with
  | some (0, hOut, cus) =>
    let recSubs := Array.ofFn fun (u : Fin 16) => (readU32LE hOut (4 * u.val)).toNat
    if recSubs == subs then some cus else none
  | _ => none

/-- [Tested] The fixed 16-point inverse transform recovers its inputs within budget. -/
def checkIntt16OnVm : Bool :=
  intt16FixtureCost.any (· ≤ intt16CuLimit)

/-- [Tested] Compare a three-coefficient Horner evaluation and its modeled CU cost. -/
def checkHornerOnVm : Bool :=
  let c0 : Ext5 := testA
  let c1 : Ext5 := testB
  let c2 : Ext5 := ext5AddSpec testA testB
  let y : Nat := 123456789
  let expected := ext5AddSpec c0 (ext5ScaleSpec (ext5AddSpec c1 (ext5ScaleSpec c2 y)) y)
  let h0 := ByteArray.mk (Array.replicate 256 0)
  let h1 := writeExt5ToHeap h0 64 c0
  let h2 := writeExt5ToHeap h1 84 c1
  let h3 := writeExt5ToHeap h2 104 c2
  match runSubroutineOnHeap hornerExt5BaseF h3 (VADDR_HEAP + 0) (VADDR_HEAP + 64) y.toUInt64 3 256 with
  | some (0, hOut, cus) =>
    readExt5FromHeap hOut 0 == expected && cus ≤ 120
  | _ => false

/-- [Tested] Inspect magic bytes, selected header fields and lengths in a sample ELF. -/
def checkElfV3Header : Bool :=
  let slots := assembleSlots [ext5MulF false, intt16CosetF]
  let text := encodeSlots slots
  let elf := writeSbpfV3Elf text (ByteArray.mk #[1, 2, 3]) 0
  elf.get! 0 == 0x7f && elf.get! 1 == 0x45 && elf.get! 2 == 0x4c && elf.get! 3 == 0x46 &&
  readU16LE elf 16 == 3 &&
  readU16LE elf 18 == 247 &&
  readU32LE elf 48 == 3 &&
  text.size % 8 == 0 &&
  elf.size % 8 == 0

/-- `[Mechanized]` Every `pushRawWord` call appends exactly 8 bytes (`1` sBPF instruction slot). -/
theorem pushRawWord_size_eq (buf : ByteArray) (w : RawWord) :
    (pushRawWord buf w).size = buf.size + 8 := by
  simp [pushRawWord, pushU16LE, pushU32LE, ByteArray.size_push]

/-- [Mechanized] The static length of `ext5MulF false` is at most 110 slots. -/
theorem ext5MulF_slot_len_le : (ext5MulF false).len ≤ 110 := by decide +kernel

end Smashies.VerifierAsmSpec
