-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Vm.Sound.Expr
import Smashies.Vm.Sound.Syscalls

namespace Smashies.StmSound

open Smashies.Sbpf
open Smashies.Stm
open Smashies.Layout
open Smashies.World
open Smashies.AccountWalk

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

theorem must_inversion {env : HostEnv} {subs : Subroutines} {err : Int32} {t : Test}
    {m m' : GuestMem} (h : Stm.Exec env subs (.must err t) m m') :
    t.eval? m = some true ∧ m' = m := by
  cases h with
  | must ht => exact ⟨ht, rfl⟩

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

end Smashies.StmSound
