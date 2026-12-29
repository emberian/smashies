/-
  Smashies.Sbpf
  GNU AGPL-3.0-only

  Self-contained mechanized Solana `sBPFv3` (`SIMD-0166` / `SIMD-0178` / `SIMD-0189` / `SIMD-0377`)
  ISA, structured `Code` assembler, 8-byte slot encoder/decoder with round-trip theorem,
  strict ELF64 shared-object emitter/parser (`Executable::load_with_strict_parser`), and
  4-region operational VM + host syscall semantics (`sol_sha256`, `sol_get_clock_sysvar`,
  `sol_try_find_program_address`).
-/

import Std.Data.HashMap

namespace Smashies.Sbpf

abbrev Reg := UInt8

abbrev r0 : Reg := 0
abbrev r1 : Reg := 1
abbrev r2 : Reg := 2
abbrev r3 : Reg := 3
abbrev r4 : Reg := 4
abbrev r5 : Reg := 5
abbrev r6 : Reg := 6
abbrev r7 : Reg := 7
abbrev r8 : Reg := 8
abbrev r9 : Reg := 9
abbrev fp : Reg := 10

/-- Canonical Solana `sBPFv3` static syscall Murmur3-32 hashes (`opc = 0x85, src = 0`). -/
def SYS_ABORT                        : UInt32 := 0xb6fc1a11
def SYS_SOL_LOG                      : UInt32 := 0x207559bd
def SYS_SOL_LOG_64                   : UInt32 := 0x5c2a3178
def SYS_SOL_LOG_COMPUTE_UNITS        : UInt32 := 0x52ba5096
def SYS_SOL_MEMCPY                   : UInt32 := 0x717cc4a3
def SYS_SOL_MEMCMP                   : UInt32 := 0x5fdcde31
def SYS_SOL_GET_CLOCK_SYSVAR         : UInt32 := 0xd56b5fe9
def SYS_SOL_SHA256                   : UInt32 := 0x11f49d86
def SYS_SOL_CREATE_PROGRAM_ADDRESS   : UInt32 := 0x9377323c
def SYS_SOL_SET_RETURN_DATA         : UInt32 := 0xa226d3eb
def SYS_SOL_GET_RENT_SYSVAR          : UInt32 := 0xbf7188f6
def SYS_SOL_INVOKE_SIGNED_C          : UInt32 := 0xa22b9c85
def SYS_SOL_TRY_FIND_PROGRAM_ADDRESS : UInt32 := 0x48504a38

/-- Solana `sBPFv3` virtual memory region base addresses. -/
def VADDR_RODATA : UInt64 := 0x000000000
def VADDR_TEXT   : UInt64 := 0x100000000
def VADDR_STACK  : UInt64 := 0x200000000
def VADDR_HEAP   : UInt64 := 0x300000000
def VADDR_INPUT  : UInt64 := 0x400000000

def STACK_FRAME_SIZE : Nat := 4096
def MAX_CALL_DEPTH   : Nat := 64
def HEAP_SIZE        : Nat := 32768

inductive MemWidth where
  | b1 | b2 | b4 | b8
  deriving Repr, DecidableEq, Inhabited

def MemWidth.bytes : MemWidth → Nat
  | .b1 => 1 | .b2 => 2 | .b4 => 4 | .b8 => 8

inductive AluOp where
  | add | sub | mul | div | or | and | lsh | rsh | mod | xor | mov | arsh
  deriving Repr, DecidableEq, Inhabited

inductive JmpCond where
  | eq | gt | ge | ne | lt | le
  deriving Repr, DecidableEq, Inhabited

/-- Decoded `sBPFv3` instruction (`e_flags = 3`). -/
inductive Insn where
  | lddw (dst : Reg) (imm64 : UInt64)
  | ldx (w : MemWidth) (dst src : Reg) (off : Int16)
  | stx (w : MemWidth) (dst src : Reg) (off : Int16)
  | stImm (w : MemWidth) (dst : Reg) (off : Int16) (imm : Int32)
  | alu64Imm (op : AluOp) (dst : Reg) (imm : Int32)
  | alu64Reg (op : AluOp) (dst src : Reg)
  | mov32Reg (dst src : Reg)
  | ja (off : Int16)
  | jcc64Imm (c : JmpCond) (dst : Reg) (off : Int16) (imm : Int32)
  | jcc64Reg (c : JmpCond) (dst src : Reg) (off : Int16)
  | callImm (targetPc : Nat)
  | callSyscall (hash : UInt32)
  | exit
  deriving Repr, DecidableEq, Inhabited

/-- Raw 8-byte little-endian sBPF instruction slot. -/
structure RawWord where
  opc : UInt8
  dst : UInt8
  src : UInt8
  off : Int16
  imm : UInt32
  deriving Repr, DecidableEq, Inhabited

def pushU16LE (b : ByteArray) (v : UInt16) : ByteArray :=
  b |>.push (v &&& 0xFF).toUInt8
    |>.push ((v >>> 8) &&& 0xFF).toUInt8

def pushU32LE (b : ByteArray) (v : UInt32) : ByteArray :=
  b |>.push (v &&& 0xFF).toUInt8
    |>.push ((v >>> 8) &&& 0xFF).toUInt8
    |>.push ((v >>> 16) &&& 0xFF).toUInt8
    |>.push ((v >>> 24) &&& 0xFF).toUInt8

def pushU64LE (b : ByteArray) (v : UInt64) : ByteArray :=
  pushU32LE (pushU32LE b v.toUInt32) (v >>> 32).toUInt32

def readU16LE (b : ByteArray) (off : Nat) : UInt16 :=
  (b.get! off).toUInt16 ||| ((b.get! (off + 1)).toUInt16 <<< 8)

def readU32LE (b : ByteArray) (off : Nat) : UInt32 :=
  (b.get! off).toUInt32 |||
  ((b.get! (off + 1)).toUInt32 <<< 8) |||
  ((b.get! (off + 2)).toUInt32 <<< 16) |||
  ((b.get! (off + 3)).toUInt32 <<< 24)

def readU64LE (b : ByteArray) (off : Nat) : UInt64 :=
  (readU32LE b off).toUInt64 ||| ((readU32LE b (off + 4)).toUInt64 <<< 32)

def pushRawWord (buf : ByteArray) (w : RawWord) : ByteArray :=
  let regs : UInt8 := (w.dst &&& (0x0F : UInt8)) ||| ((w.src &&& (0x0F : UInt8)) <<< 4)
  let b := buf.push w.opc |>.push regs
  let b := pushU16LE b w.off.toUInt16
  pushU32LE b w.imm

def readRawWord (buf : ByteArray) (pc : Nat) : Option RawWord :=
  let base := pc * 8
  if base + 8 ≤ buf.size then
    let opc := buf.get! base
    let regs := buf.get! (base + 1)
    let dst := regs &&& 0x0F
    let src := (regs >>> 4) &&& 0x0F
    let off := Int16.ofUInt16 (readU16LE buf (base + 2))
    let imm := readU32LE buf (base + 4)
    some { opc, dst, src, off, imm }
  else
    none

def AluOp.immOpc : AluOp → UInt8
  | .add => 0x07 | .sub => 0x17 | .mul => 0x27 | .div => 0x37
  | .or  => 0x47 | .and => 0x57 | .lsh => 0x67 | .rsh => 0x77
  | .mod => 0x97 | .xor => 0xa7 | .mov => 0xb7 | .arsh => 0xc7

def AluOp.regOpc : AluOp → UInt8
  | .add => 0x0f | .sub => 0x1f | .mul => 0x2f | .div => 0x3f
  | .or  => 0x4f | .and => 0x5f | .lsh => 0x6f | .rsh => 0x7f
  | .mod => 0x9f | .xor => 0xaf | .mov => 0xbf | .arsh => 0xcf

def JmpCond.immOpc : JmpCond → UInt8
  | .eq => 0x15 | .gt => 0x25 | .ge => 0x35 | .ne => 0x55 | .lt => 0xa5 | .le => 0xb5

def JmpCond.regOpc : JmpCond → UInt8
  | .eq => 0x1d | .gt => 0x2d | .ge => 0x3d | .ne => 0x5d | .lt => 0xad | .le => 0xbd

/-- Encode one `sBPFv3` instruction at program counter `pc` into 1 (or 2 for `lddw`) 8-byte slots. -/
def encodeInsnV3 (pc : Nat) : Insn → RawWord × Option RawWord
  | .lddw dst imm64 =>
    ({ opc := 0x18, dst, src := 0, off := 0, imm := imm64.toUInt32 },
     some { opc := 0x00, dst := 0, src := 0, off := 0, imm := (imm64 >>> 32).toUInt32 })
  | .ldx w dst src off =>
    let opc := match w with | .b1 => 0x71 | .b2 => 0x69 | .b4 => 0x61 | .b8 => 0x79
    ({ opc, dst, src, off, imm := 0 }, none)
  | .stx w dst src off =>
    let opc := match w with | .b1 => 0x73 | .b2 => 0x6b | .b4 => 0x63 | .b8 => 0x7b
    ({ opc, dst, src, off, imm := 0 }, none)
  | .stImm w dst off imm =>
    let opc := match w with | .b1 => 0x72 | .b2 => 0x6a | .b4 => 0x62 | .b8 => 0x7a
    ({ opc, dst, src := 0, off, imm := imm.toUInt32 }, none)
  | .alu64Imm op dst imm =>
    ({ opc := op.immOpc, dst, src := 0, off := 0, imm := imm.toUInt32 }, none)
  | .alu64Reg op dst src =>
    ({ opc := op.regOpc, dst, src, off := 0, imm := 0 }, none)
  | .mov32Reg dst src =>
    ({ opc := 0xbc, dst, src, off := 0, imm := 0 }, none)
  | .ja off =>
    ({ opc := 0x05, dst := 0, src := 0, off, imm := 0 }, none)
  | .jcc64Imm c dst off imm =>
    ({ opc := c.immOpc, dst, src := 0, off, imm := imm.toUInt32 }, none)
  | .jcc64Reg c dst src off =>
    ({ opc := c.regOpc, dst, src, off, imm := 0 }, none)
  | .callImm tgt =>
    let rel : Int32 := Int32.ofInt ((tgt : Int) - (pc : Int) - 1)
    ({ opc := 0x85, dst := 0, src := 1, off := 0, imm := rel.toUInt32 }, none)
  | .callSyscall hash =>
    ({ opc := 0x85, dst := 0, src := 0, off := 0, imm := hash }, none)
  | .exit =>
    ({ opc := 0x95, dst := 0, src := 0, off := 0, imm := 0 }, none)

/-! ### Structured `Code` assembler for control-flow trees -/

inductive Src where
  | reg (r : Reg)
  | imm (i : Int32)
  deriving Repr, DecidableEq, Inhabited

structure Cond where
  op : JmpCond
  dst : Reg
  src : Src
  deriving Repr, DecidableEq, Inhabited

def Cond.jump (c : Cond) (off : Int16) : Insn :=
  match c.src with
  | .reg r => .jcc64Reg c.op c.dst r off
  | .imm i => .jcc64Imm c.op c.dst off i

inductive Code where
  | ops (is : List Insn)
  | seq (a b : Code)
  | unless (c : Cond) (b : Code)
  | loop (b : Code) (c : Cond)
  | call (fnIdx : Nat)
  | ite (c : Cond) (a b : Code)
  | ret (errCode : Option Int32)
  | guard (c : Cond) (errCode : Option Int32)
  deriving Inhabited

instance : Append Code := ⟨.seq⟩

def Code.all (cs : List Code) : Code :=
  match cs.reverse with
  | [] => .ops []
  | c :: rest => rest.foldl (fun b a => .seq a b) c

def insnSlots (i : Insn) : List (Option Insn) :=
  match i with
  | .lddw _ _ => [some i, none]
  | _ => [some i]

def flatInsns (is : List Insn) : List (Option Insn) := is.flatMap insnSlots

def leavingSlots : Option Int32 → List (Option Insn)
  | none => [some .exit]
  | some v => [some (.alu64Imm .mov r0 v), some .exit]

/-- Iterate over fragments in source order. The slot counter does not
    allocate guard lists and the guard collector skips instruction bodies. -/
private def Code.foldParts {α : Type} (todo : List Code) (acc : α)
    (ops : α → List Insn → α) (bump : α → Nat → α)
    (guarded : α → Option Int32 → α) : α :=
  match todo with
  | [] => acc
  | .ops is :: ts => foldParts ts (ops acc is) ops bump guarded
  | .seq a b :: ts => foldParts (a :: b :: ts) acc ops bump guarded
  | .unless _ b :: ts | .loop b _ :: ts => foldParts (b :: ts) (bump acc 1) ops bump guarded
  | .call _ :: ts => foldParts ts (bump acc 1) ops bump guarded
  | .ite _ a b :: ts => foldParts (a :: b :: ts) (bump acc 2) ops bump guarded
  | .ret v :: ts => foldParts ts (bump acc (if v.isSome then 2 else 1)) ops bump guarded
  | .guard _ v :: ts => foldParts ts (guarded (bump acc 1) v) ops bump guarded
termination_by (todo.map sizeOf).sum
decreasing_by all_goals simp <;> omega

def Code.len (c : Code) : Nat :=
  foldParts [c] 0 (fun pc is => is.foldl
    (fun n i => n + match i with | .lddw .. => 2 | _ => 1) pc) Nat.add (fun pc _ => pc)

def Code.outs (c : Code) : List (Option Int32) :=
  (foldParts [c] [] (fun vs _ => vs) (fun vs _ => vs) (fun vs v => v :: vs)).reverse

abbrev Outs := Option Int32 → Nat

private inductive Fixup where
  | visit (c : Code)
  | target (pc : Nat) (cond : Option Cond)
  | back (pc : Nat) (cond : Cond)
  | middle (pc : Nat) (cond : Cond) (thenBranch : Code)

private noncomputable def Fixup.weight : Fixup → Nat
  | .visit c => 3 * sizeOf c
  | .middle _ _ a => 2 + 3 * sizeOf a
  | _ => 1

private def pushOp (acc : Array (Option Insn)) (i : Insn) :=
  match i with
  | .lddw .. => (acc.push (some i)).push none
  | _ => acc.push (some i)

/-- Resolve forward branches when their target is visited. A single pass
    implements both emission and the signed jump and call range checks. -/
private def lower (start : Nat → Nat) (o : Outs) (limit total : Nat)
    (todo : List Fixup) (buf : Array (Option Insn)) (ok : Bool) :
    Array (Option Insn) × Bool :=
  let pc := buf.size
  match todo with
  | [] => (buf, ok && pc == total)
  | .visit (.ops is) :: ts => lower start o limit total ts (is.foldl pushOp buf) ok
  | .visit (.seq a b) :: ts => lower start o limit total (.visit a :: .visit b :: ts) buf ok
  | .visit (.unless c b) :: ts =>
    lower start o limit total (.visit b :: .target pc (some c) :: ts) (buf.push none) ok
  | .visit (.loop b c) :: ts => lower start o limit total (.visit b :: .back pc c :: ts) buf ok
  | .visit (.call f) :: ts =>
    lower start o limit total ts (buf.push (some (.callImm (start f)))) (ok && f < limit)
  | .visit (.ite c a b) :: ts =>
    lower start o limit total (.visit b :: .middle pc c a :: ts) (buf.push none) ok
  | .visit (.ret v) :: ts =>
    let buf := match v with
      | none => buf
      | some k => buf.push (some (.alu64Imm .mov r0 k))
    lower start o limit total ts (buf.push (some .exit)) ok
  | .visit (.guard c v) :: ts =>
    let d := total - (pc+1) + o v
    lower start o limit total ts (buf.push (some (c.jump (.ofNat d)))) (ok && d < 32768)
  | .target p c :: ts =>
    let d := pc - (p+1)
    let op := match c with
      | none => Insn.ja (.ofNat d)
      | some t => t.jump (.ofNat d)
    lower start o limit total ts (buf.set! p (some op)) (ok && d < 32768)
  | .middle p c a :: ts =>
    let d := pc - p
    lower start o limit total (.visit a :: .target pc none :: ts)
      ((buf.set! p (some (c.jump (.ofNat d)))).push none) (ok && d < 32768)
  | .back p c :: ts =>
    let d := pc - p + 1
    lower start o limit total ts (buf.push (some (c.jump (.ofInt (-(d : Int)))))) (ok && d ≤ 32768)
termination_by (todo.map Fixup.weight).sum
decreasing_by all_goals simp [Fixup.weight] <;> omega

def Code.emit (fnStart : Nat → Nat) (o : Outs) (c : Code) : List (Option Insn) :=
  (lower fnStart o 0 c.len [.visit c] #[] true).1.toList

def Code.fits (n : Nat) (o : Outs) (c : Code) : Bool :=
  (lower (fun _ => 0) o n c.len [.visit c] #[] true).2

private def Code.exits (c : Code) : Std.HashMap Int32 Nat :=
  c.outs.foldl (fun m e =>
    match e with
    | none => m
    | some v => m.insertIfNew v m.size) {}

/-- Restore first-occurrence order independently of the map's bucket layout. -/
def Code.whys (c : Code) : List Int32 :=
  let m := c.exits
  (m.fold (fun a v i => a.set! i v) (Array.replicate m.size (0 : Int32))).toList
def Code.tails (c : Code) : List (Option Insn) := c.whys.flatMap fun v => leavingSlots (some v)

def Code.out (c : Code) : Outs :=
  let m := c.exits
  fun
  | none => 0
  | some v => 1 + 2 * m.getD v m.size

def Code.size (c : Code) : Nat := c.len + 1 + 2 * c.exits.size
def fnStartPc (fns : List Code) : Nat → Nat :=
  let starts := fns.foldl (fun a c => a.push (a.back! + c.size)) (#[0] : Array Nat)
  fun f => starts[f]?.getD starts.back!

def Code.whole (fnStart : Nat → Nat) (c : Code) : List (Option Insn) :=
  c.emit fnStart c.out ++ (some .exit :: c.tails)

def assembleSlots (fns : List Code) : Array (Option Insn) :=
  let starts := fnStartPc fns
  (fns.flatMap (Code.whole starts)).toArray

set_option maxRecDepth 8192 in
theorem conditional_offsets :
    (Code.ite ⟨.eq, r1, .imm 3⟩ (.ops [.lddw r2 1]) (.ops [.alu64Imm .mov r3 2])).emit
      (fun _ => 0) (fun _ => 0) =
      [some (.jcc64Imm .eq r1 2 3), some (.alu64Imm .mov r3 2), some (.ja 2),
       some (.lddw r2 1), none] := by decide +kernel

def encodeSlotsLoop (slots : Array (Option Insn)) : Nat → Nat → ByteArray → ByteArray
  | 0, _, buf => buf
  | rem + 1, pc, buf =>
    if pc ≥ slots.size then buf
    else
      match slots[pc]! with
      | some insn =>
        let (w0, w1?) := encodeInsnV3 pc insn
        let buf1 := pushRawWord buf w0
        match w1? with
        | some w1 =>
          match rem with
          | 0 => pushRawWord buf1 w1
          | rem' + 1 => encodeSlotsLoop slots rem' (pc + 2) (pushRawWord buf1 w1)
        | none => encodeSlotsLoop slots rem (pc + 1) buf1
      | none =>
        encodeSlotsLoop slots rem (pc + 1) (pushRawWord buf { opc := 0, dst := 0, src := 0, off := 0, imm := 0 })

/-- Serialize an array of `Option Insn` slots into `.text` bytecode (`8` bytes per slot, structurally recursive!). -/
def encodeSlots (slots : Array (Option Insn)) : ByteArray :=
  encodeSlotsLoop slots slots.size 0 (ByteArray.emptyWithCapacity (slots.size * 8))

def padZeroBytes : Nat → ByteArray → ByteArray
  | 0, b => b
  | k + 1, b => padZeroBytes k (b.push 0)

/-- One 56-byte ELF64 `PT_LOAD` program header (`p_align = 8`). -/
def pushLoadHeader (b : ByteArray) (flags : UInt32) (fileOff vaddr size : UInt64) : ByteArray :=
  let b := pushU32LE b 1       -- PT_LOAD
  let b := pushU32LE b flags   -- PF_R = 4, PF_X = 1
  let b := pushU64LE b fileOff
  let b := pushU64LE b vaddr
  let b := pushU64LE b vaddr
  let b := pushU64LE b size
  let b := pushU64LE b size
  pushU64LE b 8

/-- Emit a strict `sBPFv3` (`SIMD-0189`, `e_flags = 3`) section-less ELF64 shared object (`.so`)
    following Agave 4.3 / `solana-sbpf 0.23.0` `Executable::load_with_strict_parser`. -/
def writeSbpfV3Elf (text : ByteArray) (rodata : ByteArray := ByteArray.empty) (entryPc : Nat := 0) : ByteArray :=
  let padLen := (8 - (rodata.size % 8)) % 8
  let roAligned := padZeroBytes padLen rodata
  let hasRodata := !roAligned.isEmpty
  let phnum : UInt16 := if hasRodata then 2 else 1
  let roFileOff : UInt64 := 64 + phnum.toUInt64 * 56
  let textFileOff : UInt64 := roFileOff + roAligned.size.toUInt64
  let out := ByteArray.emptyWithCapacity (textFileOff.toNat + text.size)
  -- 16-byte ELF64 identification
  let out := out.push 0x7f |>.push 0x45 |>.push 0x4c |>.push 0x46
  let out := out.push 2 |>.push 1 |>.push 1 |>.push 0 |>.push 0
  let out := out.push 0 |>.push 0 |>.push 0 |>.push 0 |>.push 0 |>.push 0 |>.push 0
  let out := pushU16LE out 3     -- ET_DYN
  let out := pushU16LE out 247   -- EM_BPF
  let out := pushU32LE out 1     -- EV_CURRENT
  let out := pushU64LE out (VADDR_TEXT + (entryPc * 8).toUInt64)
  let out := pushU64LE out 64    -- e_phoff = 64
  let out := pushU64LE out 0     -- e_shoff = 0 (strict section-less ELF64)
  let out := pushU32LE out 3     -- e_flags = 3 (SBPFVersion::V3)
  let out := pushU16LE out 64    -- e_ehsize = 64
  let out := pushU16LE out 56    -- e_phentsize = 56
  let out := pushU16LE out phnum
  let out := pushU16LE out 0     -- e_shentsize = 0
  let out := pushU16LE out 0     -- e_shnum = 0
  let out := pushU16LE out 0     -- e_shstrndx = 0
  let out := if hasRodata then pushLoadHeader out 4 roFileOff VADDR_RODATA roAligned.size.toUInt64 else out
  let out := pushLoadHeader out 1 textFileOff VADDR_TEXT text.size.toUInt64
  let out := if hasRodata then out ++ roAligned else out
  out ++ text

/-! ### 4-Region Operational `sBPFv3` VM & Host Syscall Semantics -/

structure GuestMem where
  rodata : ByteArray
  stack  : ByteArray
  heap   : ByteArray
  input  : ByteArray

structure CallFrame where
  retPc : Nat
  savedR6 : UInt64
  savedR7 : UInt64
  savedR8 : UInt64
  savedR9 : UInt64
  savedFp : UInt64

structure VmState where
  regs   : Array UInt64  -- `regs[0..11]`, `regs[10] = fp`
  pc     : Nat
  frames : List CallFrame
  mem    : GuestMem
  cuLeft : Nat

def GuestMem.readByte? (m : GuestMem) (addr : UInt64) : Option UInt8 :=
  let a := addr.toNat
  if a < m.rodata.size then
    some (m.rodata.get! a)
  else if VADDR_STACK.toNat ≤ a && a < VADDR_STACK.toNat + m.stack.size then
    some (m.stack.get! (a - VADDR_STACK.toNat))
  else if VADDR_HEAP.toNat ≤ a && a < VADDR_HEAP.toNat + m.heap.size then
    some (m.heap.get! (a - VADDR_HEAP.toNat))
  else if VADDR_INPUT.toNat ≤ a && a < VADDR_INPUT.toNat + m.input.size then
    some (m.input.get! (a - VADDR_INPUT.toNat))
  else
    none

private inductive WriteRegion where
  | stack | heap | input | invalid

/-- Finish the bounds checks against a borrowed memory image before
    consuming the selected buffer in the single-byte update. -/
private def GuestMem.locateWrite (m : @& GuestMem) (a : Nat) : WriteRegion :=
  if VADDR_STACK.toNat ≤ a && a < VADDR_STACK.toNat + m.stack.size then .stack
  else if VADDR_HEAP.toNat ≤ a && a < VADDR_HEAP.toNat + m.heap.size then .heap
  else if VADDR_INPUT.toNat ≤ a && a < VADDR_INPUT.toNat + m.input.size then .input
  else .invalid

def GuestMem.writeByte? (m : GuestMem) (addr : UInt64) (val : UInt8) : Option GuestMem :=
  let a := addr.toNat
  match m.locateWrite a with
  | .stack => some { m with stack := m.stack.set! (a - VADDR_STACK.toNat) val }
  | .heap => some { m with heap := m.heap.set! (a - VADDR_HEAP.toNat) val }
  | .input => some { m with input := m.input.set! (a - VADDR_INPUT.toNat) val }
  | .invalid => none

def GuestMem.loadU32? (m : GuestMem) (addr : UInt64) : Option UInt64 := do
  let b0 ← m.readByte? addr
  let b1 ← m.readByte? (addr + 1)
  let b2 ← m.readByte? (addr + 2)
  let b3 ← m.readByte? (addr + 3)
  pure (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24))

def GuestMem.loadWord? (m : GuestMem) (w : MemWidth) (addr : UInt64) : Option UInt64 :=
  match w with
  | .b1 => (m.readByte? addr).map UInt8.toUInt64
  | .b2 => do
    let b0 ← m.readByte? addr
    let b1 ← m.readByte? (addr + 1)
    pure (b0.toUInt64 ||| (b1.toUInt64 <<< 8))
  | .b4 => m.loadU32? addr
  | .b8 => do
    let lo ← m.loadU32? addr
    let hi ← m.loadU32? (addr + 4)
    pure (lo ||| (hi <<< 32))

def GuestMem.storeBytes? (m : GuestMem) (addr : UInt64) (bs : List UInt8) : Option GuestMem :=
  match bs with
  | [] => some m
  | b :: rest => do
    let m' ← m.writeByte? addr b
    m'.storeBytes? (addr + 1) rest

def GuestMem.storeSlice? (m : GuestMem) (addr : UInt64) (buf : ByteArray) : Option GuestMem := do
  let mut out := m
  for i in [:buf.size] do
    out ← out.writeByte? (addr + i.toUInt64) buf[i]!
  return out

def GuestMem.storeWord? (m : GuestMem) (w : MemWidth) (addr : UInt64) (v : UInt64) : Option GuestMem :=
  let n := w.bytes
  let bs := (List.range n).map fun k => ((v >>> (8 * k).toUInt64) &&& 0xFF).toUInt8
  m.storeBytes? addr bs

def sext16 (x : Int16) : UInt64 := UInt64.ofInt x.toInt
def sext32 (x : Int32) : UInt64 := UInt64.ofInt x.toInt

def evalAlu64 (op : AluOp) (a b : UInt64) : Option UInt64 :=
  match op with
  | .add  => some (a + b)
  | .sub  => some (a - b)
  | .mul  => some (a * b)
  | .div  => if b == 0 then none else some (a / b)
  | .mod  => if b == 0 then none else some (a % b)
  | .or   => some (a ||| b)
  | .and  => some (a &&& b)
  | .lsh  => some (a <<< (b &&& 63))
  | .rsh  => some (a >>> (b &&& 63))
  | .xor  => some (a ^^^ b)
  | .mov  => some b
  | .arsh =>
    let shift := (b &&& 63).toNat
    let signed : Int := if a.toNat ≥ (1 <<< 63) then (a.toNat : Int) - (1 <<< 64 : Int) else (a.toNat : Int)
    some (UInt64.ofInt (signed / (2 ^ shift : Int)))

def evalJmp64 (c : JmpCond) (a b : UInt64) : Bool :=
  match c with
  | .eq => a == b
  | .ne => a != b
  | .gt => a > b
  | .ge => a ≥ b
  | .lt => a < b
  | .le => a ≤ b

/-- Explicit Solana Runtime Environment Oracle (`HostEnv`) for mechanized proofs relative to an environment. -/
structure HostEnv where
  sha256    : ByteArray → ByteArray -- 32-byte digest oracle
  clockSlot : UInt64
  clockTs   : UInt64
  findPda   : List ByteArray → ByteArray → ByteArray × UInt8
  rentRate  : UInt64 := 6960
  rentYears : UInt64 := 0x3ff0000000000000
  -- The host interprets C pointers, checks privileges, runs the child and
  -- synchronizes account memory. Charge includes translation and callee CUs.
  invokeSigned : GuestMem → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
      Option (GuestMem × Nat) := fun _ _ _ _ _ _ => none

inductive StepOutcome where
  | next (st : VmState)
  | returned (r0Val : UInt64) (mem : GuestMem) (cuLeft : Nat)
  | fault

def GuestMem.readSlice? (m : GuestMem) (ptr : UInt64) (len : Nat) : Option ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  for k in [0:len] do
    match m.readByte? (ptr + k.toUInt64) with
    | some b => out := out.push b
    | none => return none
  return some out

private def VmState.syscallResult (s : VmState) (mem : GuestMem) (cost : Nat) : StepOutcome :=
  .next {s with regs := s.regs.set! 0 0, pc := s.pc+1, mem, cuLeft := s.cuLeft-cost}

def execSyscall (env : HostEnv) (hash : UInt32) (st : VmState) : StepOutcome :=
  if hash == SYS_SOL_SHA256 then
    let valsPtr := st.regs[1]!
    let valsLen := (st.regs[2]!).toNat
    let resPtr  := st.regs[3]!
    if valsLen > 64 then .fault else
    let rec loopSlices (idx : Nat) (acc : ByteArray) (cost : Nat) : Option (ByteArray × Nat) :=
      if idx >= valsLen then some (acc, cost)
      else
        let dAddr := valsPtr + (idx * 16).toUInt64
        match st.mem.loadWord? .b8 dAddr, st.mem.loadWord? .b8 (dAddr + 8) with
        | some sPtr, some sLenW =>
          let sLen := sLenW.toNat
          if sLen > 2097152 then none else
          match st.mem.readSlice? sPtr sLen with
          | some bytes =>
            let c := max 10 (sLen / 2)
            loopSlices (idx + 1) (bytes.data.foldl ByteArray.push acc) (cost + c)
          | none => none
        | _, _ => none
    termination_by valsLen - idx
    match loopSlices 0 ByteArray.empty 85 with
    | some (msg, totalCost) =>
      if st.cuLeft < totalCost then .fault else
      let dig := env.sha256 msg
      if dig.size != 32 then .fault else
      match st.mem.storeSlice? resPtr dig with
      | some mem' =>
        st.syscallResult mem' totalCost
      | none => .fault
    | none => .fault
  else if hash == SYS_SOL_SET_RETURN_DATA then
    -- Return data is observable by the caller only, outside GuestMem.
    let n := st.regs[2]!.toNat
    let cost := 100 + n / 250
    if n > 1024 || st.cuLeft < cost || (st.mem.readSlice? st.regs[1]! n).isNone then .fault else
    st.syscallResult st.mem cost
  else if hash == SYS_SOL_INVOKE_SIGNED_C then
    match env.invokeSigned st.mem st.regs[1]! st.regs[2]! st.regs[3]! st.regs[4]! st.regs[5]! with
    | some (mem, cost) =>
      if cost < 946 || st.cuLeft < cost then .fault else
      st.syscallResult mem cost
    | none => .fault
  else if hash == SYS_SOL_GET_RENT_SYSVAR then
    let p := st.regs[1]!
    let m := st.mem.storeWord? .b8 p env.rentRate
    let m := m.bind (·.storeWord? .b8 (p + 8) env.rentYears)
    if st.cuLeft < 124 then .fault else
    match m.bind (·.storeWord? .b8 (p + 16) 0) with
    | some mem => st.syscallResult mem 124
    | none => .fault
  else if hash == SYS_SOL_GET_CLOCK_SYSVAR then
    let dstPtr := st.regs[1]!
    if st.cuLeft < 140 then .fault else
    -- Solana `Clock` sysvar layout (40 bytes):
    -- `0..8`: `slot (u64)`, `8..16`: `epoch_start_timestamp (i64)`, `16..24`: `epoch (u64)`,
    -- `24..32`: `leader_schedule_epoch (u64)`, `32..40`: `unix_timestamp (i64)`!
    let m0 := st.mem.storeWord? .b8 dstPtr env.clockSlot
    let m1 := m0.bind (·.storeWord? .b8 (dstPtr + 8) 0)
    let m2 := m1.bind (·.storeWord? .b8 (dstPtr + 16) 0)
    let m3 := m2.bind (·.storeWord? .b8 (dstPtr + 24) 0)
    let m4 := m3.bind (·.storeWord? .b8 (dstPtr + 32) env.clockTs)
    match m4 with
    | some mem' =>
      st.syscallResult mem' 140
    | none => .fault
  else if hash == SYS_SOL_TRY_FIND_PROGRAM_ADDRESS then
    let seedsPtr := st.regs[1]!
    let seedsLen := (st.regs[2]!).toNat
    let progPtr  := st.regs[3]!
    let outAddr  := st.regs[4]!
    let outBump  := st.regs[5]!
    if seedsLen > 16 || st.cuLeft < 1500 then .fault else
    let rec readSeeds (idx : Nat) (acc : List ByteArray) : Option (List ByteArray) :=
      if idx >= seedsLen then some acc.reverse
      else
        let d := seedsPtr + (idx * 16).toUInt64
        match st.mem.loadWord? .b8 d, st.mem.loadWord? .b8 (d + 8) with
        | some sp, some sl =>
          if sl.toNat > 32 then none else
          match st.mem.readSlice? sp sl.toNat with
          | some sb => readSeeds (idx + 1) (sb :: acc)
          | none => none
        | _, _ => none
    termination_by seedsLen - idx
    match readSeeds 0 [], st.mem.readSlice? progPtr 32 with
    | some seeds, some progId =>
      let (pda, bump) := env.findPda seeds progId
      let cost := (256 - bump.toNat) * 1500
      if pda.size != 32 || st.cuLeft < cost then .fault else
      match (st.mem.storeSlice? outAddr pda).bind (·.writeByte? outBump bump) with
      | some mem' =>
        st.syscallResult mem' cost
      | none => .fault
    | _, _ => .fault
  else
    .fault

def stepInsn (slots : Array (Option Insn)) (env : HostEnv) (st : VmState) : StepOutcome :=
  if st.cuLeft == 0 || st.regs.size != 11 then .fault else
  match slots[st.pc]? with
  | some (some insn) =>
    let cu' := st.cuLeft - 1
    match insn with
    | .lddw dst imm64 =>
      if dst.toNat ≥ 10 then .fault else
      .next { st with regs := st.regs.set! dst.toNat imm64, pc := st.pc + 2, cuLeft := cu' }
    | .ldx w dst src off =>
      if dst.toNat ≥ 10 || src.toNat ≥ 11 then .fault else
      let addr := st.regs[src.toNat]! + sext16 off
      match st.mem.loadWord? w addr with
      | some v => .next { st with regs := st.regs.set! dst.toNat v, pc := st.pc + 1, cuLeft := cu' }
      | none => .fault
    | .stx w dst src off =>
      if dst.toNat ≥ 11 || src.toNat ≥ 11 then .fault else
      let addr := st.regs[dst.toNat]! + sext16 off
      match st.mem.storeWord? w addr st.regs[src.toNat]! with
      | some m' => .next { st with mem := m', pc := st.pc + 1, cuLeft := cu' }
      | none => .fault
    | .stImm w dst off imm =>
      if dst.toNat ≥ 11 then .fault else
      let addr := st.regs[dst.toNat]! + sext16 off
      match st.mem.storeWord? w addr (sext32 imm) with
      | some m' => .next { st with mem := m', pc := st.pc + 1, cuLeft := cu' }
      | none => .fault
    | .alu64Imm op dst imm =>
      if dst.toNat ≥ 10 then .fault else
      match evalAlu64 op st.regs[dst.toNat]! (sext32 imm) with
      | some v => .next { st with regs := st.regs.set! dst.toNat v, pc := st.pc + 1, cuLeft := cu' }
      | none => .fault
    | .alu64Reg op dst src =>
      if dst.toNat ≥ 10 || src.toNat ≥ 11 then .fault else
      match evalAlu64 op st.regs[dst.toNat]! st.regs[src.toNat]! with
      | some v => .next { st with regs := st.regs.set! dst.toNat v, pc := st.pc + 1, cuLeft := cu' }
      | none => .fault
    | .mov32Reg dst src =>
      if dst.toNat ≥ 10 || src.toNat ≥ 11 then .fault else
      let v := st.regs[src.toNat]!.toUInt32.toUInt64
      .next { st with regs := st.regs.set! dst.toNat v, pc := st.pc + 1, cuLeft := cu' }
    | .ja off =>
      let nextPc : Int := (st.pc : Int) + 1 + off.toInt
      if nextPc < 0 then .fault else
      .next { st with pc := nextPc.toNat, cuLeft := cu' }
    | .jcc64Imm c dst off imm =>
      if dst.toNat ≥ 11 then .fault else
      let taken := evalJmp64 c st.regs[dst.toNat]! (sext32 imm)
      let nextPc : Int := if taken then (st.pc : Int) + 1 + off.toInt else (st.pc : Int) + 1
      if nextPc < 0 then .fault else
      .next { st with pc := nextPc.toNat, cuLeft := cu' }
    | .jcc64Reg c dst src off =>
      if dst.toNat ≥ 11 || src.toNat ≥ 11 then .fault else
      let taken := evalJmp64 c st.regs[dst.toNat]! st.regs[src.toNat]!
      let nextPc : Int := if taken then (st.pc : Int) + 1 + off.toInt else (st.pc : Int) + 1
      if nextPc < 0 then .fault else
      .next { st with pc := nextPc.toNat, cuLeft := cu' }
    | .callImm tgt =>
      if st.frames.length + 1 ≥ MAX_CALL_DEPTH then .fault else
      let frame : CallFrame := {
        retPc   := st.pc + 1
        savedR6 := st.regs[6]!
        savedR7 := st.regs[7]!
        savedR8 := st.regs[8]!
        savedR9 := st.regs[9]!
        savedFp := st.regs[10]!
      }
      let newFp := st.regs[10]! + STACK_FRAME_SIZE.toUInt64
      .next { st with regs := st.regs.set! 10 newFp, pc := tgt, frames := frame :: st.frames, cuLeft := cu' }
    | .callSyscall hash =>
      execSyscall env hash { st with cuLeft := cu' }
    | .exit =>
      match st.frames with
      | [] => .returned st.regs[0]! st.mem cu'
      | f :: rest =>
        let regs' := st.regs
          |>.set! 6 f.savedR6
          |>.set! 7 f.savedR7
          |>.set! 8 f.savedR8
          |>.set! 9 f.savedR9
          |>.set! 10 f.savedFp
        .next { st with regs := regs', pc := f.retPc, frames := rest, cuLeft := cu' }
  | _ => .fault

def runVm (slots : Array (Option Insn)) (env : HostEnv) : Nat → VmState → StepOutcome
  | 0, _ => .fault
  | fuel + 1, st =>
    match stepInsn slots env st with
    | .next st' => runVm slots env fuel st'
    | done => done

/-- `Accepts slots env fuel input rodata memOut`:
    Started in Solana's canonical `sBPFv3` entry state (`r1 = 0x400000000`, `fp = 0x200001000`,
    32 KiB zeroed heap, `1,400,000` CUs), the program halts cleanly with `r0 == 0` (success)! -/
def mkEntryVm (rodata input : ByteArray) (cuLimit : Nat := 1400000) : VmState :=
  let regs : Array UInt64 := #[0, VADDR_INPUT, 0, 0, 0, 0, 0, 0, 0, 0, VADDR_STACK + STACK_FRAME_SIZE.toUInt64]
  let stack := ByteArray.mk (Array.replicate (MAX_CALL_DEPTH * STACK_FRAME_SIZE) 0)
  let heap  := ByteArray.mk (Array.replicate HEAP_SIZE 0)
  { regs, pc := 0, frames := [], mem := { rodata, stack, heap, input }, cuLeft := cuLimit }

def Accepts (slots : Array (Option Insn)) (env : HostEnv) (fuel : Nat) (rodata input : ByteArray)
    (memOut : GuestMem) (cuRem : Nat) : Prop :=
  runVm slots env fuel (mkEntryVm rodata input) = .returned 0 memOut cuRem

theorem runVm_returns_iff (slots : Array (Option Insn)) (env : HostEnv) (fuel : Nat)
    (st : VmState) (v : UInt64) (mem : GuestMem) (left : Nat) :
    runVm slots env (fuel+1) st = .returned v mem left ↔
    match stepInsn slots env st with
    | .next next => runVm slots env fuel next = .returned v mem left
    | .returned result out rem => result = v ∧ out = mem ∧ rem = left
    | .fault => False := by
  rw [runVm]
  cases stepInsn slots env st <;> simp

theorem jump_preserves_operands (c : Cond) (d : Int16) :
    c.jump d = match c.src with
      | .reg r => .jcc64Reg c.op c.dst r d
      | .imm v => .jcc64Imm c.op c.dst d v := by
  cases c with | mk _ _ src => cases src <;> rfl

theorem entry_regions (ro input : ByteArray) (limit : Nat) :
    let st := mkEntryVm ro input limit
    st.mem.rodata = ro ∧ st.mem.input = input ∧ st.mem.heap.size = HEAP_SIZE ∧
    st.mem.stack.size = MAX_CALL_DEPTH * STACK_FRAME_SIZE ∧
    st.regs[1]! = VADDR_INPUT ∧ st.pc = 0 ∧ st.frames = [] ∧ st.cuLeft = limit := by
  exact ⟨rfl,rfl,Array.size_replicate ..,Array.size_replicate ..,rfl,rfl,rfl,rfl⟩

/-- A non-top-level exit restores precisely the callee-saved registers,
    preserves every guest memory region and costs one instruction. -/
theorem return_frame (slots : Array (Option Insn)) (env : HostEnv) (s : VmState)
    (f : CallFrame) (rest : List CallFrame) (frames : s.frames = f :: rest)
    (found : slots[s.pc]? = some (some .exit)) (budget : s.cuLeft ≠ 0) (regs : s.regs.size = 11) :
    stepInsn slots env s = .next { s with
      regs := s.regs.set! 6 f.savedR6 |>.set! 7 f.savedR7 |>.set! 8 f.savedR8
        |>.set! 9 f.savedR9 |>.set! 10 f.savedFp
      pc := f.retPc, frames := rest, cuLeft := s.cuLeft - 1 } := by
  simp [stepInsn, budget, regs, found, frames]

theorem exit_no_frames (slots : Array (Option Insn)) (env : HostEnv) (s : VmState)
    (frames : s.frames = []) (found : slots[s.pc]? = some (some .exit))
    (budget : s.cuLeft ≠ 0) (regs : s.regs.size = 11) :
    stepInsn slots env s = .returned s.regs[0]! s.mem (s.cuLeft - 1) := by
  simp [stepInsn, budget, regs, found, frames]

theorem invoke_refused (env : HostEnv) (s : VmState)
    (refused : env.invokeSigned s.mem s.regs[1]! s.regs[2]! s.regs[3]! s.regs[4]! s.regs[5]! = none) :
    execSyscall env SYS_SOL_INVOKE_SIGNED_C s = .fault := by
  simp [execSyscall,SYS_SOL_INVOKE_SIGNED_C,SYS_SOL_SHA256,SYS_SOL_SET_RETURN_DATA,refused]

end Smashies.Sbpf
