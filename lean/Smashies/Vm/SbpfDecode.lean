-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Vm.Sbpf

namespace Smashies.Sbpf

/-- Invert the restricted assembler instruction set. The optional word is the
    continuation of this instruction. The byte reader checks reserved fields. -/
def decodeInsnV3 (pc : Nat) (words : RawWord × Option RawWord) : Option Insn :=
  let w := words.1
  match w.opc.toNat with
  | 0x18 => match words.2 with
    | some ⟨0, 0, 0, 0, hi⟩ => some (.lddw w.dst (w.imm.toUInt64 + (hi.toUInt64 <<< 32)))
    | _ => none
  | 0x05 => some (.ja w.off)
  | 0xbc => some (.mov32Reg w.dst w.src)
  | 0x85 =>
    if w.src = 0 then some (.callSyscall w.imm)
    else if w.src = 1 then
      let target := (pc : Int) + 1 + w.imm.toInt32.toInt
      if target < 0 then none else some (.callImm target.toNat)
    else none
  | 0x95 => some .exit
  | 0x61 => some (.ldx .b4 w.dst w.src w.off)
  | 0x69 => some (.ldx .b2 w.dst w.src w.off)
  | 0x71 => some (.ldx .b1 w.dst w.src w.off)
  | 0x79 => some (.ldx .b8 w.dst w.src w.off)
  | 0x63 => some (.stx .b4 w.dst w.src w.off)
  | 0x6b => some (.stx .b2 w.dst w.src w.off)
  | 0x73 => some (.stx .b1 w.dst w.src w.off)
  | 0x7b => some (.stx .b8 w.dst w.src w.off)
  | 0x62 => some (.stImm .b4 w.dst w.off w.imm.toInt32)
  | 0x6a => some (.stImm .b2 w.dst w.off w.imm.toInt32)
  | 0x72 => some (.stImm .b1 w.dst w.off w.imm.toInt32)
  | 0x7a => some (.stImm .b8 w.dst w.off w.imm.toInt32)
  | 0x07 => some (.alu64Imm .add w.dst w.imm.toInt32)
  | 0x0f => some (.alu64Reg .add w.dst w.src)
  | 0x17 => some (.alu64Imm .sub w.dst w.imm.toInt32)
  | 0x1f => some (.alu64Reg .sub w.dst w.src)
  | 0x27 => some (.alu64Imm .mul w.dst w.imm.toInt32)
  | 0x2f => some (.alu64Reg .mul w.dst w.src)
  | 0x37 => some (.alu64Imm .div w.dst w.imm.toInt32)
  | 0x3f => some (.alu64Reg .div w.dst w.src)
  | 0x47 => some (.alu64Imm .or w.dst w.imm.toInt32)
  | 0x4f => some (.alu64Reg .or w.dst w.src)
  | 0x57 => some (.alu64Imm .and w.dst w.imm.toInt32)
  | 0x5f => some (.alu64Reg .and w.dst w.src)
  | 0x67 => some (.alu64Imm .lsh w.dst w.imm.toInt32)
  | 0x6f => some (.alu64Reg .lsh w.dst w.src)
  | 0x77 => some (.alu64Imm .rsh w.dst w.imm.toInt32)
  | 0x7f => some (.alu64Reg .rsh w.dst w.src)
  | 0x97 => some (.alu64Imm .mod w.dst w.imm.toInt32)
  | 0x9f => some (.alu64Reg .mod w.dst w.src)
  | 0xa7 => some (.alu64Imm .xor w.dst w.imm.toInt32)
  | 0xaf => some (.alu64Reg .xor w.dst w.src)
  | 0xb7 => some (.alu64Imm .mov w.dst w.imm.toInt32)
  | 0xbf => some (.alu64Reg .mov w.dst w.src)
  | 0xc7 => some (.alu64Imm .arsh w.dst w.imm.toInt32)
  | 0xcf => some (.alu64Reg .arsh w.dst w.src)
  | 0x15 => some (.jcc64Imm .eq w.dst w.off w.imm.toInt32)
  | 0x1d => some (.jcc64Reg .eq w.dst w.src w.off)
  | 0x25 => some (.jcc64Imm .gt w.dst w.off w.imm.toInt32)
  | 0x2d => some (.jcc64Reg .gt w.dst w.src w.off)
  | 0x35 => some (.jcc64Imm .ge w.dst w.off w.imm.toInt32)
  | 0x3d => some (.jcc64Reg .ge w.dst w.src w.off)
  | 0x55 => some (.jcc64Imm .ne w.dst w.off w.imm.toInt32)
  | 0x5d => some (.jcc64Reg .ne w.dst w.src w.off)
  | 0xa5 => some (.jcc64Imm .lt w.dst w.off w.imm.toInt32)
  | 0xad => some (.jcc64Reg .lt w.dst w.src w.off)
  | 0xb5 => some (.jcc64Imm .le w.dst w.off w.imm.toInt32)
  | 0xbd => some (.jcc64Reg .le w.dst w.src w.off)
  | _ => none

def Representable (pc : Nat) : Insn → Prop
  | .callImm target =>
    -2 ^ 31 ≤ (target : Int) - pc - 1 ∧ (target : Int) - pc - 1 < 2 ^ 31
  | _ => True

private theorem join_halves (x : UInt64) :
    x.toUInt32.toUInt64 + ((x >>> 32).toUInt32.toUInt64 <<< 32) = x := by
  apply UInt64.toNat_inj.mp
  have hx := x.toNat_lt
  simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

/-- The register nibbles are range checked before byte serialization.
    At the RawWord level the only narrowing is the signed relative call. -/
theorem decode_encode_roundtrip (pc : Nat) (i : Insn) (h : Representable pc i) :
    decodeInsnV3 pc (encodeInsnV3 pc i) = some i := by
  cases i with
  | lddw dst x =>
    change some (Insn.lddw dst (x.toUInt32.toUInt64 + ((x >>> 32).toUInt32.toUInt64 <<< 32))) = _
    rw [join_halves]
  | callImm t =>
    let delta := (t : Int) - pc - 1
    change (if (pc : Int) + 1 + (Int32.ofInt delta).toInt < 0 then none
      else some (Insn.callImm ((pc : Int) + 1 + (Int32.ofInt delta).toInt).toNat)) = _
    change -2 ^ 31 ≤ delta ∧ delta < 2 ^ 31 at h
    rw [Int32.toInt_ofInt_of_le h.1 h.2, show (pc : Int) + 1 + delta = t by unfold delta; omega]
    simp
  | ldx w | stx w | stImm w => cases w <;> rfl
  | alu64Imm op | alu64Reg op => cases op <;> rfl
  | jcc64Reg c | jcc64Imm c => cases c <;> rfl
  | _ => rfl

private theorem mask8 (x : Nat) : x &&& 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8
private theorem mask4 (x : Nat) : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4

private theorem combineBytes {k : Nat} (a b : Nat) (h : a < 2^k) :
    a ||| b * 2^k = a + b * 2^k := by
  rw [Nat.or_comm, Nat.mul_comm b, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]

private theorem bytes16 (x : UInt16) : (x &&& 0xFF).toUInt8.toUInt16 |||
  (((x >>> 8) &&& 0xFF).toUInt8.toUInt16 <<< 8) = x := by
  apply UInt16.toNat_inj.mp
  have hx := x.toNat_lt
  simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, mask8]
  rw [Nat.mod_eq_of_lt (a := _ * 256) (by omega), combineBytes (k := 8) _ _ (by omega)]
  omega

private theorem bytes32 (x : UInt32) : (x &&& 0xFF).toUInt8.toUInt32 |||
  (((x >>> 8) &&& 0xFF).toUInt8.toUInt32 <<< 8) |||
  (((x >>> 16) &&& 0xFF).toUInt8.toUInt32 <<< 16) |||
  (((x >>> 24) &&& 0xFF).toUInt8.toUInt32 <<< 24) = x := by
  apply UInt32.toNat_inj.mp
  have hx := x.toNat_lt
  simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, mask8]
  rw [Nat.mod_eq_of_lt (a := _ * 256) (by omega), combineBytes (k := 8) _ _ (by omega),
      Nat.mod_eq_of_lt (a := _ * 65536) (by omega), combineBytes (k := 16) _ _ (by omega),
      Nat.mod_eq_of_lt (a := _ * 16777216) (by omega), combineBytes (k := 24) _ _ (by omega)]
  omega

private theorem unpackRegs (d s : UInt8) (hd : d < 16) (hs : s < 16) :
  let r : UInt8 := (d &&& (15 : UInt8)) ||| ((s &&& (15 : UInt8)) <<< 4)
  r &&& 15 = d ∧ (r >>> 4) &&& 15 = s := by
  simp [← UInt8.toNat_inj, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, mask4]
  change d.toNat < 16 at hd
  change s.toNat < 16 at hs
  rw [Nat.mod_eq_of_lt (a := _ * 16) (by omega), combineBytes (k := 4) _ _ (by omega)]
  omega

private theorem rawGet (b : ByteArray) (i : Nat) : b.get! i = b[i]! := by
  change b.data[i]! = b[i]!
  by_cases h : i < b.size
  · rw [getElem!_pos b i h, getElem!_pos b.data i h]
    rfl
  · rw [getElem!_neg b i h, getElem!_neg b.data i h]

/-- Register nibbles, signed offsets and immediates survive serialization
    at every aligned program counter, regardless of the previous slots. -/
theorem raw_slot_roundtrip (buf : ByteArray) (pc : Nat) (w : RawWord)
    (hlen : buf.size = pc*8) (hd : w.dst < 16) (hs : w.src < 16) :
    readRawWord (pushRawWord buf w) pc = some w := by
  have ⟨lo,hi⟩ := unpackRegs _ _ hd hs
  simp +arith only [ByteArray.size_push, ite_true, ite_false, pushRawWord, readRawWord,
    readU16LE, readU32LE, rawGet, pushU16LE, pushU32LE, ByteArray.getElem!_push, hlen, lo, hi, bytes16, bytes32]

structure LoadedElf where
  rodata : ByteArray
  text : ByteArray
  entryPc : Nat

private def segment (b : ByteArray) (h off : Nat) (flags : UInt32) (addr : UInt64) :
    Except String ByteArray := do
  let n := (readU64LE b (h+32)).toNat
  unless readU32LE b h == 1 && readU32LE b (h+4) == flags &&
         (readU64LE b (h+8)).toNat == off && off < b.size && off % 8 == 0 &&
         readU64LE b (h+16) == addr && readU64LE b (h+24) == addr &&
         n == (readU64LE b (h+40)).toNat && n < 2^32 && n % 8 == 0 && off + n ≤ b.size do
    throw "invalid PT_LOAD segment"
  return b.extract off (off+n)

/-- V3 strict loader without optional debug symbol processing. Like Agave,
    extra program headers count towards the data offset but are not mapped.
    Byte identity is enforced separately by the deployment checker. -/
def parseSbpfV3Elf (b : ByteArray) : Except String LoadedElf := do
  if b.size < 64 then throw "truncated ELF header"
  let count := (readU16LE b 56).toNat
  let start := 64 + 56*count
  unless readU64LE b 0 == 0x00010102464c457f && readU64LE b 8 == 0 &&
      readU16LE b 18 == 247 && readU32LE b 20 == 1 && readU64LE b 32 == 64 &&
      readU32LE b 48 == 3 && readU16LE b 52 == 64 && readU16LE b 54 == 56 &&
      count > 0 && start ≤ b.size do throw "invalid sBPFv3 ELF header"
  let ro := readU32LE b 68 == 4
  if ro && count < 2 then throw "missing executable segment"
  let rodata ← if ro then segment b 64 start 4 VADDR_RODATA else pure ByteArray.empty
  let text ← segment b (if ro then 120 else 64) (start + rodata.size) 1 VADDR_TEXT
  let entry := (readU64LE b 24).toNat
  unless VADDR_TEXT.toNat ≤ entry && entry % 8 == 0 &&
    entry + 8 ≤ VADDR_TEXT.toNat + text.size do throw "invalid entry PC"
  return { rodata, text, entryPc := (entry - VADDR_TEXT.toNat) / 8 }

def decodeSlots (text : ByteArray) : Except String (Array (Option Insn)) := do
  if text.size % 8 != 0 then throw "partial instruction"
  let mut slots := #[]
  for pc in [:text.size / 8] do
    if pc < slots.size then continue
    let some w := readRawWord text pc | throw "truncated slot"
    let pair := (w, if w.opc == 0x18 then readRawWord text (pc+1) else none)
    let some i := decodeInsnV3 pc pair | throw s!"invalid instruction at {pc}"
    if encodeInsnV3 pc i != pair then throw s!"noncanonical slot at {pc}"
    slots := slots.push (some i)
    if w.opc == 0x18 then slots := slots.push none
  return slots

private def allowedSyscall (h : UInt32) : Bool :=
  h == SYS_SOL_SHA256 || h == SYS_SOL_GET_CLOCK_SYSVAR || h == SYS_SOL_TRY_FIND_PROGRAM_ADDRESS ||
    h == SYS_SOL_INVOKE_SIGNED_C || h == SYS_SOL_GET_RENT_SYSVAR || h == SYS_SOL_SET_RETURN_DATA

private def validImmediate (op : AluOp) (i : Int32) : Bool :=
  match op with
  | .div | .mod => i != 0
  | .lsh | .rsh | .arsh => i.toUInt32 < 64
  | _ => true

def verifyCheckedCode (slots : Array (Option Insn)) (entryPc : Nat := 0) : Bool := Id.run do
  let start := fun (n : Nat) => (slots[n]?.join).isSome
  if !start entryPc then return false
  let mut continuation := false
  for pc in [:slots.size] do
    if continuation then
      if slots[pc]!.isSome then return false
      continuation := false
      continue
    let some i := slots[pc]! | return false
    let branch := fun (o : Int16) =>
      let t := (pc : Int) + 1 + o.toInt
      t ≥ 0 && start t.toNat
    let valid : Bool := match i with
      | .lddw d _ => d < fp
      | .ldx _ d s _ | .alu64Reg _ d s | .mov32Reg d s => d < fp && s ≤ fp
      | .stx _ d s _ => d ≤ fp && s ≤ fp
      | .stImm _ d _ _ => d ≤ fp
      | .alu64Imm op d v => d < fp && validImmediate op v
      | .ja o => branch o
      | .jcc64Imm _ d o _ => d < fp && branch o
      | .jcc64Reg _ d s o => d < fp && s ≤ fp && branch o
      | .callSyscall h => allowedSyscall h
      | .callImm t => start t && pc < 2^29 && t < 2^29
      | .exit => true
    if !valid then return false
    if let .lddw .. := i then continuation := true
  return !continuation

def assembleChecked (fns : List Code) (rodata : ByteArray := ByteArray.empty) :
    Except String ByteArray := do
  unless fns.all (fun f => f.fits fns.length f.out) do throw "structured branch or call out of range"
  let slots := assembleSlots fns
  unless verifyCheckedCode slots do throw "invalid sBPF slots"
  let elf := writeSbpfV3Elf (encodeSlots slots) rodata
  let image ← parseSbpfV3Elf elf
  let decoded ← decodeSlots image.text
  unless decoded == slots && image.entryPc == 0 &&
    image.rodata == padZeroBytes ((8 - rodata.size % 8) % 8) rodata do
    throw "sBPF assembly round trip failed"
  return elf


/-- Successful checked assembly identifies the exact bytes, decoded slot
    sequence, entry slot and padded read-only segment. -/
theorem assemble_checked_sound {fs : List Code} {ro elf : ByteArray}
    (h : assembleChecked fs ro = .ok elf) :
    elf = writeSbpfV3Elf (encodeSlots (assembleSlots fs)) ro ∧
    verifyCheckedCode (assembleSlots fs) = true ∧
    ∃ image, parseSbpfV3Elf elf = .ok image ∧ image.entryPc = 0 ∧
      image.rodata = padZeroBytes ((8 - ro.size % 8) % 8) ro ∧
      decodeSlots image.text = .ok (assembleSlots fs) := by
  unfold assembleChecked at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq] at *
  obtain rfl := Except.ok.inj h
  grind

end Smashies.Sbpf
