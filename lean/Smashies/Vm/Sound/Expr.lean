-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Vm.Sound.Memory

namespace Smashies.StmSound

open Smashies.Sbpf
open Smashies.Stm
open Smashies.Layout
open Smashies.World
open Smashies.AccountWalk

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

theorem stepInsn_lddw (slots : Array (Option Insn)) (env : HostEnv)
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

theorem stepInsn_stx (slots : Array (Option Insn)) (env : HostEnv)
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

theorem stepInsn_alu64Imm (slots : Array (Option Insn)) (env : HostEnv)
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

theorem stepInsn_alu64Reg (slots : Array (Option Insn)) (env : HostEnv)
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

end Smashies.StmSound
