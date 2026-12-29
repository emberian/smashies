/-
  Smashies.Stm
  GNU AGPL-3.0-only

  Statement & Expression Compiler to Solana `sBPFv3` (`Smashies.Sbpf.Code`):
    - Conventions:
        * At program entry (`pc = 0`), `r1 = 0x400000000` (`VADDR_INPUT`). The entry prologue sets
          `r8 := r1` (`0x400000000`) and `r9 := 0x300000000` (`VADDR_HEAP`), both callee-saved
          across every internal `call` and every Solana host syscall!
        * Expr.eval? reads memory. Emitted expressions use r8 and r9 as bases and
          may save intermediate results in the current stack frame.
        * Statements `Stm` read/write `GuestMem`, invoke `sol_sha256`, `sol_get_clock_sysvar`,
          and `sol_try_find_program_address`, call subroutines, and fail-closed via `must errCode cond`
          (returning `r0 = errCode != 0` so Solana rolls back all transaction writes atomically!).
    - WalkEval defines the successful statement semantics for account traversal.
      Sbpf.Accepts separately defines the execution of assembled machine instructions.
-/

import Smashies.Sbpf

namespace Smashies.Stm

open Smashies.Sbpf

/-- Pure 64-bit word expressions over `GuestMem` (side-effect-free). -/
inductive Expr where
  | lit (v : UInt64)
  | heapAddr (off : UInt16)             -- `0x300000000 + off` (`r9 + off`)
  | inputAddr                           -- `0x400000000` (`r8`)
  | loadHeap (w : MemWidth) (off : UInt16)
  | load (w : MemWidth) (base : Expr) (off : UInt16)
  | bin (op : AluOp) (lhs rhs : Expr)
  deriving Inhabited

instance (n : Nat) : OfNat Expr n := ⟨.lit (UInt64.ofNat n)⟩
instance : Add Expr := ⟨.bin .add⟩
instance : Sub Expr := ⟨.bin .sub⟩
instance : Mul Expr := ⟨.bin .mul⟩

/-- Boolean comparisons on two 64-bit word expressions. -/
structure Test where
  cond : JmpCond
  lhs  : Expr
  rhs  : Expr
  deriving Inhabited

/-- Statements over `(HostEnv, GuestMem)` compiled directly to `sBPFv3` `Code` (zero Rust!). -/
inductive Stm where
  | nop
  | seq (a b : Stm)
  | storeHeap (w : MemWidth) (off : UInt16) (val : Expr)
  | store (w : MemWidth) (base : Expr) (off : UInt16) (val : Expr)
  | must (errCode : Int32) (t : Test)
  | ite (t : Test) (thenBr elseBr : Stm)
  | whileLoop (body : Stm) (continueIf : Test)
  | sha256 (descHeapOff : UInt16) (numSlices : Expr) (outAddr : Expr)
  | getClock (outHeapOff : UInt16)
  | returnDigest (off : UInt16)
  | getRent (outHeapOff : UInt16)
  | invokeSigned (instruction infos count signers groups : UInt16)
  | findPda (seedsHeapOff : UInt16) (numSeeds : UInt16) (progAddr outPdaAddr outBumpAddr : Expr)
  | memcpyWords (dstAddr srcAddr countWords : Expr)
  | memeq32 (errCode : Int32) (addrA addrB : Expr)
  | callFn (fnIdx : Nat) (arg1 arg2 arg3 arg4 : Expr)
  deriving Inhabited

instance : Append Stm := ⟨.seq⟩

def Stm.all (xs : List Stm) : Stm :=
  match xs.reverse with
  | [] => .nop
  | s :: ss => ss.foldl (fun b a => .seq a b) s

/-! ### 1. Clean Denotational / Big-Step Semantics over `(HostEnv, GuestMem)` -/

private inductive EvalJob where
  | visit (e : Expr)
  | load (w : MemWidth) (off : UInt16)
  | combine (op : AluOp)

private noncomputable def EvalJob.cost : EvalJob → Nat
  | .visit e => 2 * sizeOf e
  | _ => 1

private def evalJobs (m : GuestMem) (todo : List EvalJob) (stack : List UInt64) : Option UInt64 :=
  match todo, stack with
  | [], [v] => some v
  | .visit (.lit v) :: ts, vs => evalJobs m ts (v :: vs)
  | .visit (.heapAddr off) :: ts, vs => evalJobs m ts ((VADDR_HEAP + off.toUInt64) :: vs)
  | .visit .inputAddr :: ts, vs => evalJobs m ts (VADDR_INPUT :: vs)
  | .visit (.loadHeap w off) :: ts, vs =>
    match m.loadWord? w (VADDR_HEAP + off.toUInt64) with
    | some v => evalJobs m ts (v :: vs)
    | none => none
  | .visit (.load w base off) :: ts, vs => evalJobs m (.visit base :: .load w off :: ts) vs
  | .load w off :: ts, b :: vs =>
    match m.loadWord? w (b + off.toUInt64) with
    | some v => evalJobs m ts (v :: vs)
    | none => none
  | .visit (.bin op a b) :: ts, vs => evalJobs m (.visit a :: .visit b :: .combine op :: ts) vs
  | .combine op :: ts, b :: a :: vs =>
    match evalAlu64 op a b with
    | some v => evalJobs m ts (v :: vs)
    | none => none
  | _, _ => none
termination_by (todo.map EvalJob.cost).sum
decreasing_by all_goals simp [EvalJob.cost] <;> omega

def Expr.eval? (m : GuestMem) (e : Expr) := evalJobs m [.visit e] []

def Test.eval? (m : GuestMem) (t : Test) : Option Bool := do
  let va ← t.lhs.eval? m
  let vb ← t.rhs.eval? m
  pure (evalJmp64 t.cond va vb)

/-! ### 2. `sBPFv3` Code Generator (`Expr.compile` & `Stm.compile`) -/

def isSigned32 (v : UInt64) : Bool :=
  let s := sext32 v.toUInt32.toInt32
  s == v

def loadConstInsns (dst : Reg) (v : UInt64) : List Insn :=
  if isSigned32 v then
    [.alu64Imm .mov dst v.toUInt32.toInt32]
  else
    [.lddw dst v]

private inductive Job where
  | expr (dst : Reg) (e : Expr)
  | insns (xs : List Insn)

private noncomputable def Job.cost : Job → Nat
  | .expr _ e => 3 * sizeOf e
  | .insns _ => 1

/-- Explicit expression worklist. Each instruction is pushed once, including
    post-order loads and the spill around a non-literal right operand. -/
private def emitJobs (todo : List Job) (acc : Array Insn := #[]) : Array Insn :=
  match todo with
  | [] => acc
  | .insns xs :: ts => emitJobs ts (acc.appendList xs)
  | .expr d (.lit v) :: ts => emitJobs ts (acc.appendList (loadConstInsns d v))
  | .expr d (.heapAddr off) :: ts =>
    let buf := acc.push (.alu64Reg .mov d r9)
    emitJobs ts (if off == 0 then buf else buf.push (.alu64Imm .add d off.toUInt32.toInt32))
  | .expr d .inputAddr :: ts => emitJobs ts (acc.push (.alu64Reg .mov d r8))
  | .expr d (.loadHeap w off) :: ts => emitJobs ts (acc.push (.ldx w d r9 off.toInt16))
  | .expr d (.load w b off) :: ts =>
    emitJobs (.expr d b :: .insns [.ldx w d d off.toInt16] :: ts) acc
  | .expr d (.bin op a b) :: ts =>
    let t := d + 1
    let pos : Int16 := .ofInt (-8 * (d.toNat : Int))
    match _hb : b with
    | .lit v =>
      if op != .sub && isSigned32 v && (op != .div && op != .mod || v != 0) then
        emitJobs (.expr d a :: .insns [.alu64Imm op d v.toUInt32.toInt32] :: ts) acc
      else
        emitJobs (.expr d a :: .expr t b :: .insns [.alu64Reg op d t] :: ts) acc
    | _ =>
      emitJobs (.expr d a :: .insns [.stx .b8 fp d pos] :: .expr t b ::
        .insns [.ldx .b8 d fp pos, .alu64Reg op d t] :: ts) acc
termination_by (todo.map Job.cost).sum
decreasing_by all_goals subst_vars; all_goals simp [Job.cost] <;> omega

private def compileJobs (todo : List Job) := (emitJobs todo).toList

def Expr.compile (dst : Reg) (e : Expr) : List Insn := compileJobs [.expr dst e]

def negateCond : JmpCond → JmpCond
  | .eq => .ne | .ne => .eq
  | .lt => .ge | .ge => .lt
  | .gt => .le | .le => .gt

/-- Compile `t : Test` loading `lhs` into `r1` and `rhs` into `r2` (or immediate). -/
def Test.compileSetup (t : Test) : List Insn × Cond := Id.run do
  if let .lit v := t.rhs then
    if isSigned32 v then
      return (t.lhs.compile r1, ⟨t.cond,r1,.imm v.toUInt32.toInt32⟩)
  return (compileJobs [.expr r1 t.lhs, .insns [.stx .b8 fp r1 (-8)], .expr r2 t.rhs,
    .insns [.ldx .b8 r1 fp (-8)]], ⟨t.cond,r1,.reg r2⟩)

private def compileLeaf : Stm → Code
  | .seq .. | .ite .. | .whileLoop .. => .ret (some 100)
  | .nop => .ops []
  | .storeHeap w off val =>
    .ops (compileJobs [.expr r1 val, .insns [.stx w r9 r1 (Int16.ofUInt16 off)]])
  | .store w base off val =>
    .ops (compileJobs [.expr r1 base, .insns [.stx .b8 fp r1 (-48)], .expr r2 val, .insns [.ldx .b8 r1 fp (-48), .stx w r1 r2 (Int16.ofUInt16 off)]])
  | .must errCode t =>
    let (setup, c) := t.compileSetup
    .seq (.ops setup) (.guard { c with op := negateCond c.op } (some errCode))
  | .sha256 descOff numSlices outAddr =>
    .seq (.ops (
      compileJobs [.expr r1 numSlices, .insns [.stx .b8 fp r1 (-48)],
      .expr r3 outAddr, .insns [.ldx .b8 r2 fp (-48),
       .alu64Reg .mov r1 r9,
       .alu64Imm .add r1 descOff.toUInt32.toInt32,
       .callSyscall SYS_SOL_SHA256]]
    )) (.guard { op := .ne, dst := r0, src := .imm 0 } (some 100))
  | .invokeSigned ix infos n seeds groups =>
    .seq (.ops [
      .alu64Reg .mov r1 r9, .alu64Imm .add r1 ix.toUInt32.toInt32,
      .alu64Reg .mov r2 r9, .alu64Imm .add r2 infos.toUInt32.toInt32,
      .alu64Imm .mov r3 n.toUInt32.toInt32,
      .alu64Reg .mov r4 r9, .alu64Imm .add r4 seeds.toUInt32.toInt32,
      .alu64Imm .mov r5 groups.toUInt32.toInt32,
      .callSyscall SYS_SOL_INVOKE_SIGNED_C])
      (.guard { op := .ne, dst := r0, src := .imm 0 } none)
  | .returnDigest off =>
    .ops [.alu64Reg .mov r1 r9, .alu64Imm .add r1 off.toUInt32.toInt32,
          .alu64Imm .mov r2 32, .callSyscall SYS_SOL_SET_RETURN_DATA]
  | .getRent outOff =>
    .seq (.ops [.alu64Reg .mov r1 r9, .alu64Imm .add r1 outOff.toUInt32.toInt32,
       .callSyscall SYS_SOL_GET_RENT_SYSVAR])
      (.guard { op := .ne, dst := r0, src := .imm 0 } (some 117))
  | .getClock outOff =>
    .seq (.ops [
      .alu64Reg .mov r1 r9,
      .alu64Imm .add r1 outOff.toUInt32.toInt32,
      .callSyscall SYS_SOL_GET_CLOCK_SYSVAR
    ]) (.guard { op := .ne, dst := r0, src := .imm 0 } (some 117))
  | .findPda seedsOff numSeeds progAddr outPda outBump =>
    .seq (.ops (
      compileJobs [.expr r1 progAddr, .insns [.stx .b8 fp r1 (-48)],
      .expr r1 outPda, .insns [.stx .b8 fp r1 (-56)],
      .expr r5 outBump, .insns [.ldx .b8 r3 fp (-48),
       .ldx .b8 r4 fp (-56),
       .alu64Reg .mov r1 r9,
       .alu64Imm .add r1 seedsOff.toUInt32.toInt32,
       .alu64Imm .mov r2 numSeeds.toUInt32.toInt32,
       .callSyscall SYS_SOL_TRY_FIND_PROGRAM_ADDRESS]]
    )) (.guard { op := .ne, dst := r0, src := .imm 0 } (some 115))
  | .memcpyWords dst src cnt =>
    let init :=
      compileJobs [.expr r1 dst, .insns [.stx .b8 fp r1 (-48)],
      .expr r1 src, .insns [.stx .b8 fp r1 (-56)],
      .expr r3 cnt, .insns [.ldx .b8 r1 fp (-48), .ldx .b8 r2 fp (-56)]]
    let stepLoop : Code :=
      .unless { op := .eq, dst := r3, src := .imm 0 }
        (.loop
          (.ops [.ldx .b8 r0 r2 0, .stx .b8 r1 r0 0,
                 .alu64Imm .add r1 8, .alu64Imm .add r2 8, .alu64Imm .add r3 (-1)])
          { op := .ne, dst := r3, src := .imm 0 })
    .seq (.ops init) stepLoop
  | .memeq32 errCode addrA addrB =>
    let init :=
      compileJobs [.expr r1 addrA, .insns [.stx .b8 fp r1 (-48)],
      .expr r2 addrB, .insns [.ldx .b8 r1 fp (-48)]]
    let checks : List Code := [0, 8, 16, 24].map fun off =>
      .seq (.ops [.ldx .b8 r3 r1 (Int16.ofNat off), .ldx .b8 r4 r2 (Int16.ofNat off)])
           (.guard { op := .ne, dst := r3, src := .reg r4 } (some errCode))
    .seq (.ops init) (Code.all checks)
  | .callFn fnIdx a1 a2 a3 a4 =>
    .seq
      (.ops (
        compileJobs [.expr r1 a1, .insns [.stx .b8 fp r1 (-48)],
        .expr r1 a2, .insns [.stx .b8 fp r1 (-56)],
        .expr r1 a3, .insns [.stx .b8 fp r1 (-64)],
        .expr r4 a4, .insns [.ldx .b8 r1 fp (-48), .ldx .b8 r2 fp (-56), .ldx .b8 r3 fp (-64)]]
      ))
      (.seq (.call fnIdx) (.guard { op := .ne, dst := r0, src := .imm 0 } none))

/-- The preorder stack records parents before children. Folding its reverse
    constructs subtrees bottom-up, with the left child at stack top. -/
private def postorder (work acc : List Stm) : List Stm :=
  match work with
  | [] => acc
  | (.seq a b) :: rest => postorder (a::b::rest) (.seq a b :: acc)
  | (.ite t a b) :: rest => postorder (a::b::rest) (.ite t a b :: acc)
  | (.whileLoop b t) :: rest => postorder (b::rest) (.whileLoop b t :: acc)
  | s :: rest => postorder rest (s::acc)
termination_by (work.map sizeOf).sum
decreasing_by all_goals simp <;> first | omega | (cases ‹Stm› <;> simp <;> omega)

private def combine (stack : List Code) (s : Stm) : List Code :=
  match s, stack with
  | .seq .., a::b::ss => .seq a b :: ss
  | .ite t .., a::b::ss =>
    let (setup,c) := t.compileSetup
    .seq (.ops setup) (.ite c a b) :: ss
  | .whileLoop _ t, a::ss =>
    let (setup,c) := t.compileSetup
    .loop (.seq a (.ops setup)) c :: ss
  | _, ss => compileLeaf s :: ss

def Stm.compile (s : Stm) : Code :=
  match (postorder [s] []).foldl combine [] with
  | [c] => c
  | _ => .ret (some 100)

/-- Entrypoint wrapper initializing `r8 := r1` (`0x400000000`) and `r9 := 0x300000000`,
    running `mainBody`, and returning `r0 := 0` (`SUCCESS`). -/
def compileEntryFunction (mainBody : Stm) : Code :=
  .seq
    (.ops [.alu64Reg .mov r8 r1, .lddw r9 VADDR_HEAP])
    (.seq mainBody.compile (.ops [.alu64Imm .mov r0 0]))

end Smashies.Stm
