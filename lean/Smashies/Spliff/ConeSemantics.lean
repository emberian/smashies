-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.PublicWiringBridge

/-!
  Gate-by-gate and tile-by-tile positive-cone circuit semantics for `Spliff.Cone`:
  1. Integer gate uniqueness for `gate` (`(i, -2) :: ts`), mutually-exclusive
     `Choose` (`(e + f) / 2` and `(1 - e + g) / 2`), and 2-row `wide`
     (`(h, -4) :: (l, -2) :: ts`).
  2. Exact operational semantics of `Cone.evaluate` (`evaluate_push` and
     prefix invariance of scoped wires across `Cone.Build`).
  3. Soundness of `addWords` (general `n`-bit ripple carry and non-wrapping
     `66`-bit sums), `lookup` (8-layer 256-entry binary mux tree),
     `mulTile` (`16 × 64 + 64 → 80`-bit schoolbook MAC and 4-column
     `64 × 64 → 128`-bit product), `sigma`, `wideWord`, and `Cone.compression`
     (exact FIPS 180-4 `SHA-256` compression).
  4. Composition with `Cone.diagonal_iff` and `PublicWiringBridge` proving
     that any matrix `(W, V)` satisfying the positive-cone diagonal check and
     `BoundaryEqs` unconditionally forces topological booleanity on `W` and `V`,
     authenticates every multi-block `Smashies.sha256` digest pinned in
     `SpliffStatement`, and evaluates all arithmetic and lookup ports exactly.
-/

namespace Smashies.ConeSemantics
open Spliff SpliffAbi PositiveConeGram.Gates PublicWiringBridge

noncomputable section

/-! ## 1. Primitive Positive-Cone Gate Uniqueness over `ℤ` -/

/-- Integer booleanity predicate `{0, 1}`. -/
def IsBitInt (x : Int) : Prop := x = 0 ∨ x = 1

theorem isBitInt_zero : IsBitInt 0 := Or.inl rfl
theorem isBitInt_one : IsBitInt 1 := Or.inr rfl

theorem isBitInt_bounds {x : Int} (hx : IsBitInt x) : 0 ≤ x ∧ x ≤ 1 := by
  rcases hx with rfl | rfl <;> omega

theorem isBitInt_toNat_lt_two {x : Int} (hx : IsBitInt x) : x.toNat ≤ 1 := by
  rcases hx with rfl | rfl <;> decide

theorem isBitInt_ofNat_toNat {x : Int} (hx : IsBitInt x) : Int.ofNat x.toNat = x := by
  rcases hx with rfl | rfl <;> rfl

private theorem mux_mod2_eq (s x0 x1 : Int)
    (hs : IsBitInt s) (h0 : IsBitInt x0) (h1 : IsBitInt x1) :
    ((1 - s + x0) / 2 + (s + x1) / 2) % 2 = if s.toNat = 0 then x0 else x1 := by
  rcases hs with rfl | rfl <;> rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> decide

private theorem and_div2_toNat (x y : Int) (hx : IsBitInt x) (hy : IsBitInt y) :
    ((x + y) / 2).toNat = x.toNat * y.toNat := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

/-- Williams–Xi 1-row parity-pruned carry uniqueness for `gate` (`(i, -2) :: ts`):
    whenever `0 ≤ s ≤ 3`, booleanity of the virtual parity wire `s - 2 * w_i ∈ {0, 1}`
    alone forces `w_i ∈ {0, 1}`, `w_i = s / 2`, and `s - 2 * w_i = s % 2` over all `w_i ∈ ℤ`. -/
theorem gate_parity_forces_carry (s w_i : Int) (hs : 0 ≤ s ∧ s ≤ 3)
    (hv : IsBitInt (s - 2 * w_i)) :
    IsBitInt w_i ∧ w_i = s / 2 ∧ s - 2 * w_i = s % 2 ∧ 2 * w_i + (s - 2 * w_i) = s := by
  unfold IsBitInt at hv ⊢
  rcases hv with hv0 | hv1 <;> omega

/-- Exact biconditional uniqueness for `gate` (`(i, -2) :: ts`) on `s ∈ {0, 1, 2, 3}`:
    `w_i, v_i ∈ {0, 1}` with `v_i = s - 2 * w_i` holds iff `w_i = s / 2` (exact integer
    carry / 2-AND / 3-Majority) and `v_i = s % 2` (exact parity / 2-XOR / 3-XOR). -/
theorem gate_sum_le_three_unique (s w_i v_i : Int) (hs : 0 ≤ s ∧ s ≤ 3)
    (heq : v_i = s - 2 * w_i) :
    (IsBitInt w_i ∧ IsBitInt v_i) ↔ (w_i = s / 2 ∧ v_i = s % 2) := by
  subst heq
  unfold IsBitInt
  constructor
  · rintro ⟨hw, hv⟩
    rcases hw with rfl | rfl <;> rcases hv with hv0 | hv1 <;> omega
  · rintro ⟨hw, hv⟩
    omega

/-- Mutual exclusion and exactness of the SHA-256 `Choose` / mux AND pair:
    for `e, f, g ∈ {0, 1}`, `f_and = (e + f) / 2` and `g_and = (1 - e + g) / 2`
    are disjoint bits whose sum `f_and + g_and ∈ {0, 1}` never reaches `2` and
    equals `if e = 1 then f else g`. -/
theorem choose_pair_disjoint_and_exact (e f g : Int)
    (he : IsBitInt e) (hf : IsBitInt f) (hg : IsBitInt g) :
    let f_and := (e + f) / 2
    let g_and := (1 - e + g) / 2
    IsBitInt f_and ∧ IsBitInt g_and ∧ IsBitInt (f_and + g_and) ∧
    f_and + g_and ≤ 1 ∧
    f_and + g_and = (if e = 1 then f else g) ∧
    (f_and + g_and) % 2 = (if e = 1 then f else g) := by
  dsimp only
  unfold IsBitInt at he hf hg ⊢
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;> decide

/-- 2-row 5-input skip-adder uniqueness for `wide` (`(h, -4) :: (l, -2) :: ts`):
    when `0 ≤ s ≤ 7`, booleanity of `w_l` (forced by `v[l] = w[l]`) and `v_h = s - 4*w_h - 2*w_l`
    alone forces `w_h ∈ {0, 1}` and uniquely decomposes `s = 4 * w_h + 2 * w_l + v_h`. -/
theorem wide_two_row_forces_high_carry (s w_l w_h : Int) (hs : 0 ≤ s ∧ s ≤ 7)
    (hl : IsBitInt w_l) (hv : IsBitInt (s - 4 * w_h - 2 * w_l)) :
    IsBitInt w_h ∧
    s - 4 * w_h - 2 * w_l = s % 2 ∧
    w_l = (s / 2) % 2 ∧
    w_h = s / 4 ∧
    4 * w_h + 2 * w_l + (s - 4 * w_h - 2 * w_l) = s := by
  unfold IsBitInt at hl hv ⊢
  rcases hl with rfl | rfl <;> rcases hv with hv0 | hv1 <;> omega

/-- Exact biconditional 3-bit binary decomposition for `wide` on `0 ≤ s ≤ 7`:
    `w_l, w_h, v_h ∈ {0, 1}` with `s - 4 * w_h - 2 * w_l = v_h` holds iff
    `v_h = s % 2`, `w_l = (s / 2) % 2`, and `w_h = s / 4`. -/
theorem wide_sum_le_seven_unique (s w_l w_h v_h : Int) (hs : 0 ≤ s ∧ s ≤ 7)
    (heq : s - 4 * w_h - 2 * w_l = v_h) :
    (IsBitInt w_l ∧ IsBitInt w_h ∧ IsBitInt v_h) ↔
    (v_h = s % 2 ∧ w_l = (s / 2) % 2 ∧ w_h = s / 4) := by
  subst heq
  unfold IsBitInt
  constructor
  · rintro ⟨hl, hh, hv⟩
    rcases hl with rfl | rfl <;> rcases hh with rfl | rfl <;> rcases hv with hv0 | hv1 <;> omega
  · rintro ⟨_, hl, hh⟩
    omega

/-! ## 2. Exact Operational Semantics of `Cone.evaluate` & Wire Valuation -/

private theorem array_push_getElem!_lt {α : Type} [Inhabited α] (a : Array α) (x : α)
    (i : Nat) (hi : i < a.size) : (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos (a.push x) i (by simp [Array.size_push]; omega),
      Array.getElem_push_lt hi, getElem!_pos a i hi]

private theorem array_push_getElem!_eq {α : Type} [Inhabited α] (a : Array α) (x : α) :
    (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by simp [Array.size_push]), Array.getElem_push_eq]

/-- Value of a wire index `j` under `(w, v)`, mapping `unitWire ↦ 1`, `noWire ↦ 0`,
    committed wires `< SPLIFF_M` to `w[j]!`, and virtual wires `≥ SPLIFF_M` to `v[j - SPLIFF_M]!`. -/
def wireVal (w v : Array Int) (j : Nat) : Int :=
  if j == Cone.unitWire then 1
  else if j == Cone.noWire then 0
  else if j < SPLIFF_M then w[j]!
  else v[j - SPLIFF_M]!

/-- Sum of `wireVal w v` across a list of wire indices (including `noWire ↦ 0` and `unitWire ↦ 1`). -/
def wireSum (w v : Array Int) : List Nat → Int
  | [] => 0
  | u :: us => wireVal w v u + wireSum w v us

/-- Little-endian natural value of a list of `{0, 1}` integer bit values. -/
def listBitsToNat : List Int → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * listBitsToNat bs

/-- Little-endian natural value of a multi-bit `Cone.Word` under `(w, v)`. -/
def wordVal (w v : Array Int) (word : Cone.Word) : Nat :=
  listBitsToNat (word.toList.map (wireVal w v))

/-- Term lookup inside `Cone.evaluate` for arbitrary unit scalar `one`. -/
def evalTerm (w v : Array Int) (one : Int) (j : Nat) : Int :=
  if j == Cone.unitWire then one else if j < SPLIFF_M then w[j]! else v[j - SPLIFF_M]!

/-- Signed linear combination of `Cone.Terms` matching the inner loop of `Cone.evaluate`. -/
def evalTerms (w v : Array Int) (one : Int) (ts : Cone.Terms) : Int :=
  ts.foldl (fun s jb => s + jb.2 * evalTerm w v one jb.1) 0

/-- Single-row evaluation matching `Cone.evaluate` at row `i`. -/
def evalRow (w v : Array Int) (one : Int) (i : Nat) (row : Cone.Terms) : Int :=
  if row.isEmpty then w[i]! else evalTerms w v one row

private theorem beq_unitWire_false_of_lt_32768 {i : Nat} (hi : i < 32768) :
    (i == Cone.unitWire) = false :=
  beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_trans hi (by decide : 32768 < Cone.unitWire)))

private theorem beq_noWire_false_of_lt_32768 {i : Nat} (hi : i < 32768) :
    (i == Cone.noWire) = false :=
  beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_trans hi (by decide : 32768 < Cone.noWire)))

private theorem vwire_lt_unitWire {i : Nat} (hi : i < 32767) :
    SPLIFF_M + i < Cone.unitWire := by
  have hEq : SPLIFF_M + 32767 = Cone.unitWire := by decide
  rw [← hEq]
  exact Nat.add_lt_add_left hi SPLIFF_M

theorem wireVal_characterization (w v : Array Int) (i : Nat) (hi : i < 32767) :
    wireVal w v Cone.unitWire = 1 ∧
    wireVal w v Cone.noWire = 0 ∧
    wireVal w v i = w[i]! ∧
    wireVal w v (SPLIFF_M + i) = v[i]! := by
  have hi32768 : i < 32768 := Nat.lt_trans hi (by decide)
  have hu1 := beq_unitWire_false_of_lt_32768 hi32768
  have hn1 := beq_noWire_false_of_lt_32768 hi32768
  have hlt : i < SPLIFF_M := hi32768
  have hAddU := vwire_lt_unitWire hi
  have hu2 : (SPLIFF_M + i == Cone.unitWire) = false :=
    beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hAddU)
  have hn2 : (SPLIFF_M + i == Cone.noWire) = false :=
    beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_trans hAddU (by decide : Cone.unitWire < Cone.noWire)))
  have hge : ¬ (SPLIFF_M + i < SPLIFF_M) := Nat.not_lt.mpr (Nat.le_add_right SPLIFF_M i)
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [wireVal, hu1, hn1, hlt]
  · simp [wireVal, hu2, hn2, hge, Nat.add_sub_cancel_left]

private theorem wireVal_committed_of_lt (w v : Array Int) {i : Nat} (hi : i < SPLIFF_M) :
    wireVal w v i = w[i]! := by
  have hi32768 : i < 32768 := by simpa [SPLIFF_M] using hi
  simp [wireVal, beq_unitWire_false_of_lt_32768 hi32768, beq_noWire_false_of_lt_32768 hi32768, hi]

private theorem evalTerm_committed_of_lt (w v : Array Int) (one : Int) {i : Nat} (hi : i < SPLIFF_M) :
    evalTerm w v one i = w[i]! := by
  have hi32768 : i < 32768 := by simpa [SPLIFF_M] using hi
  simp [evalTerm, beq_unitWire_false_of_lt_32768 hi32768, hi]

private theorem evalTerm_eq_wireVal (w v : Array Int) (j : Nat) (hne : j ≠ Cone.noWire) :
    evalTerm w v 1 j = wireVal w v j := by
  have hbf : (j == Cone.noWire) = false := beq_eq_false_iff_ne.mpr hne
  unfold evalTerm wireVal
  by_cases hu : j == Cone.unitWire
  · simp [hu]
  · simp [hu, hbf]

@[simp] private theorem wireVal_unitWire (w v : Array Int) : wireVal w v Cone.unitWire = 1 := rfl
@[simp] private theorem wireVal_noWire (w v : Array Int) : wireVal w v Cone.noWire = 0 := rfl

private theorem evalTerms_foldl_shift (w v : Array Int) (one : Int) (ts : Cone.Terms) (init : Int) :
    ts.foldl (fun s jb => s + jb.2 * evalTerm w v one jb.1) init =
    init + evalTerms w v one ts := by
  induction ts generalizing init with
  | nil => simp [evalTerms]
  | cons jb rest ih =>
    unfold evalTerms
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + jb.2 * evalTerm w v one jb.1), ih (jb.2 * evalTerm w v one jb.1)]
    omega

theorem evalTerms_cons (w v : Array Int) (one : Int) (j : Nat) (b : Int) (ts : Cone.Terms) :
    evalTerms w v one ((j, b) :: ts) = b * evalTerm w v one j + evalTerms w v one ts := by
  unfold evalTerms
  simp only [List.foldl_cons, Int.zero_add]
  exact evalTerms_foldl_shift w v one ts (b * evalTerm w v one j)

private theorem forIn_terms_id (w v : Array Int) (one : Int) (ts : Cone.Terms) (init : Int) :
    (forIn (m := Id) ts init fun (j, b) s =>
      let x := if j == Cone.unitWire then one else if j < SPLIFF_M then w[j]! else v[j - SPLIFF_M]!
      pure (ForInStep.yield (s + b * x))) =
    ts.foldl (fun s jb => s + jb.2 * evalTerm w v one jb.1) init := by
  induction ts generalizing init with
  | nil => rfl
  | cons jb rest ih =>
    rcases jb with ⟨j, b⟩
    simp only [List.forIn_cons, List.foldl_cons]
    exact ih (init + b * evalTerm w v one j)

private theorem evalRow_step_id (d : Cone.Dag) (w v : Array Int) (one : Int) (i : Nat) :
    (forIn (m := Id) d[i]! (if d[i]!.isEmpty then w[i]! else 0) fun (j, b) s =>
      let x := if j == Cone.unitWire then one else if j < SPLIFF_M then w[j]! else v[j - SPLIFF_M]!
      pure (ForInStep.yield (s + b * x))) =
    evalRow w v one i d[i]! := by
  rw [forIn_terms_id]
  unfold evalRow
  cases d[i]! with
  | nil => rfl
  | cons _ _ => rfl

private theorem forIn_list_append_yield {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (xs ys : List α) (init : β) (step : α → β → m β) :
    forIn (xs ++ ys) init (fun a b => do let b' ← step a b; pure (ForInStep.yield b')) =
    (do let b₁ ← forIn xs init (fun a b => do let b' ← step a b; pure (ForInStep.yield b'))
        forIn ys b₁ (fun a b => do let b' ← step a b; pure (ForInStep.yield b'))) := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.cons_append, List.forIn_cons, bind_assoc, pure_bind]
    congr 1
    funext b'
    exact ih b'

private theorem forIn_list_map {m : Type → Type} [Monad m] {α α' β : Type}
    (g : α → α') (xs : List α) (init : β) (f : α' → β → m (ForInStep β)) :
    forIn (xs.map g) init f = forIn xs init (fun a b => f (g a) b) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.forIn_cons]
    congr 1
    funext step
    cases step <;> simp [ih]

private theorem array_toList_eq_map_range' {α : Type} [Inhabited α] (arr : Array α) :
    arr.toList = (List.range' 0 arr.size 1).map (fun i => arr[i]!) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    have hi : i < arr.size := by simpa using hi1
    simp [getElem!_pos arr i hi]

private theorem forIn_array_eq_range' {m : Type → Type} [Monad m] {α β : Type} [Inhabited α]
    (arr : Array α) (init : β) (f : α → β → m (ForInStep β)) :
    forIn arr init f =
    forIn (List.range' 0 arr.size 1) init (fun i acc => f arr[i]! acc) := by
  rw [← Array.forIn_toList, array_toList_eq_map_range', forIn_list_map]

private theorem forIn_id_append {α β : Type} (xs ys : List α) (init : β) (step : α → β → β) :
    (forIn (m := Id) (xs ++ ys) init fun a b => pure (ForInStep.yield (step a b))) =
    (forIn (m := Id) ys
      (Id.run (forIn (m := Id) xs init fun a b => pure (ForInStep.yield (step a b))))
      fun a b => pure (ForInStep.yield (step a b))) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, List.forIn_cons]
    exact ih (step x init)

/-- Exact row-by-row unfolding of `Cone.evaluate` under `Array.push`:
    appending `row` to `d` preserves all existing entries of `Cone.evaluate d w one`
    and pushes `evalRow w (Cone.evaluate d w one) one d.size row`. -/
theorem evaluate_push (d : Cone.Dag) (row : Cone.Terms) (w : Array Int) (one : Int) :
    Cone.evaluate (d.push row) w one =
    (Cone.evaluate d w one).push (evalRow w (Cone.evaluate d w one) one d.size row) := by
  let stepFn : Cone.Dag → Nat → Array Int → Array Int := fun dg i v =>
    let s : Int := Id.run (forIn (m := Id) dg[i]!
      (if dg[i]!.isEmpty then w[i]! else 0) fun (j, b) s =>
        let x := if j == Cone.unitWire then one else if j < SPLIFF_M then w[j]! else v[j - SPLIFF_M]!
        pure (ForInStep.yield (s + b * x)))
    v.push s
  have hEvalEq : ∀ (dg : Cone.Dag),
      Cone.evaluate dg w one =
      Id.run (forIn (m := Id) (List.range' 0 dg.size 1) (#[] : Array Int)
        fun i v => pure (ForInStep.yield (stepFn dg i v))) := by
    intro dg
    unfold Cone.evaluate
    have hCap : (Array.emptyWithCapacity dg.size : Array Int) = #[] := rfl
    rw [hCap]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    have hSz : [:dg.size].size = dg.size := by simp
    rw [hSz]
    rfl
  rw [hEvalEq (d.push row), hEvalEq d]
  have hPushSz : (d.push row).size = d.size + 1 := Array.size_push _
  rw [hPushSz, List.range'_concat, Nat.zero_add, Nat.one_mul]
  rw [forIn_id_append (List.range' 0 d.size 1) [d.size] (#[] : Array Int) (stepFn (d.push row))]
  have hPrefixEq : ∀ k, k ≤ d.size →
      Id.run (forIn (m := Id) (List.range' 0 k 1) (#[] : Array Int)
        fun i v => pure (ForInStep.yield (stepFn (d.push row) i v))) =
      Id.run (forIn (m := Id) (List.range' 0 k 1) (#[] : Array Int)
        fun i v => pure (ForInStep.yield (stepFn d i v))) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range'_concat, Nat.zero_add, Nat.one_mul]
      rw [forIn_id_append (List.range' 0 k 1) [k] #[] (stepFn (d.push row)),
          forIn_id_append (List.range' 0 k 1) [k] #[] (stepFn d), ih (by omega)]
      have hlt : k < d.size := by omega
      change stepFn (d.push row) k _ = stepFn d k _
      dsimp only [stepFn]
      rw [array_push_getElem!_lt d row k hlt]
  rw [hPrefixEq d.size (Nat.le_refl _)]
  let vPre := Id.run (forIn (m := Id) (List.range' 0 d.size 1) (#[] : Array Int)
    fun i v => pure (ForInStep.yield (stepFn d i v)))
  change stepFn (d.push row) d.size vPre = vPre.push (evalRow w vPre one d.size row)
  dsimp only [stepFn]
  have hLastRun :
      Id.run (forIn (m := Id) (d.push row)[d.size]!
        (if (d.push row)[d.size]!.isEmpty then w[d.size]! else 0) fun (j, b) s =>
          let x := if j == Cone.unitWire then one else if j < SPLIFF_M then w[j]! else vPre[j - SPLIFF_M]!
          pure (ForInStep.yield (s + b * x))) =
      evalRow w vPre one d.size row :=
    (evalRow_step_id (d.push row) w vPre one d.size).trans
      (congrArg (evalRow w vPre one d.size) (array_push_getElem!_eq d row))
  exact congrArg vPre.push hLastRun

theorem evaluate_empty (w : Array Int) (one : Int) :
    Cone.evaluate #[] w one = #[] := by
  unfold Cone.evaluate
  simp [Std.Legacy.Range.forIn_eq_forIn_range']

private theorem foldl_push_toList {α : Type} (xs : List α) (acc : Array α) :
    (xs.foldl Array.push acc).toList = acc.toList ++ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, ih (acc.push x), Array.toList_push, List.append_assoc,
      List.singleton_append]

theorem evaluate_size (d : Cone.Dag) (w : Array Int) (one : Int) :
    (Cone.evaluate d w one).size = d.size := by
  have hFoldSize : ∀ (rows : List Cone.Terms) (acc : Cone.Dag),
      (Cone.evaluate acc w one).size = acc.size →
      (Cone.evaluate (rows.foldl Array.push acc) w one).size =
      (rows.foldl Array.push acc).size := by
    intro rows
    induction rows with
    | nil => intro acc h; exact h
    | cons r rest ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih (acc.push r)
      rw [evaluate_push, Array.size_push, Array.size_push, h]
  have hFold : d.toList.foldl Array.push #[] = d := Array.ext' (by
    rw [foldl_push_toList]; simp)
  have := hFoldSize d.toList #[] (by rw [evaluate_empty]; rfl)
  rwa [hFold] at this

/-- DAG prefix ordering: `d₁` is an unmodified prefix of `d₂`. -/
def IsPrefix (d₁ d₂ : Cone.Dag) : Prop :=
  d₁.size ≤ d₂.size ∧ ∀ i < d₁.size, d₂[i]! = d₁[i]!

theorem IsPrefix.refl (d : Cone.Dag) : IsPrefix d d :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem IsPrefix.trans {d₁ d₂ d₃ : Cone.Dag} (h₁₂ : IsPrefix d₁ d₂) (h₂₃ : IsPrefix d₂ d₃) :
    IsPrefix d₁ d₃ := by
  refine ⟨Nat.le_trans h₁₂.1 h₂₃.1, fun i hi => ?_⟩
  rw [h₂₃.2 i (Nat.lt_of_lt_of_le hi h₁₂.1), h₁₂.2 i hi]

theorem IsPrefix.push (d : Cone.Dag) (row : Cone.Terms) : IsPrefix d (d.push row) := by
  refine ⟨by simp [Array.size_push], fun i hi => array_push_getElem!_lt d row i hi⟩

/-- Prefix invariance of `Cone.evaluate`: extending a DAG never changes the
    evaluated virtual wire values at earlier row indices. -/
theorem evaluate_prefix_getElem! {d₁ d₂ : Cone.Dag} (hpre : IsPrefix d₁ d₂)
    (w : Array Int) (one : Int) (i : Nat) (hi : i < d₁.size) :
    (Cone.evaluate d₂ w one)[i]! = (Cone.evaluate d₁ w one)[i]! := by
  have hFoldGet : ∀ (rows : List Cone.Terms) (acc : Cone.Dag),
      i < acc.size →
      (Cone.evaluate (rows.foldl Array.push acc) w one)[i]! =
      (Cone.evaluate acc w one)[i]! := by
    intro rows
    induction rows with
    | nil => intro _ _; rfl
    | cons r rest ih =>
      intro acc hlt
      simp only [List.foldl_cons]
      rw [ih (acc.push r) (by simp [Array.size_push]; omega), evaluate_push,
          array_push_getElem!_lt _ _ i (by rw [evaluate_size]; exact hlt)]
  let suffix := (d₂.extract d₁.size d₂.size).toList
  have hd₂Eq : suffix.foldl Array.push d₁ = d₂ := by
    have hList : (suffix.foldl Array.push d₁).toList = d₂.toList := by
      rw [foldl_push_toList]
      apply List.ext_getElem
      · simp [suffix, hpre.1]
      · intro j hj1 hj2
        have hjLt : j < d₂.size := by simpa using hj2
        by_cases hjPre : j < d₁.size
        · rw [List.getElem_append_left (by simpa using hjPre), Array.getElem_toList,
              Array.getElem_toList]
          have h := (hpre.2 j hjPre).symm
          rwa [getElem!_pos d₁ j hjPre, getElem!_pos d₂ j hjLt] at h
        · have hGe : d₁.toList.length ≤ j := by simp; omega
          rw [List.getElem_append_right hGe]
          simp only [suffix, Array.length_toList, Array.getElem_toList, Array.getElem_extract]
          congr 1; omega
    exact Array.ext' hList
  rw [← hd₂Eq]
  exact hFoldGet suffix d₁ hi

/-- A wire index valid at DAG size `n` (constants `unitWire`/`noWire`, committed wires `< n`,
    or virtual wires `SPLIFF_M + i` with `i < n` and `i < 32767`). -/
def ScopedWire (n : Nat) (u : Nat) : Prop :=
  u = Cone.unitWire ∨ u = Cone.noWire ∨ u < n ∨
  (∃ i, i < n ∧ i < 32767 ∧ u = SPLIFF_M + i)

/-- A concrete (non-`noWire`) wire index valid at DAG size `n`. -/
def RealWire (n : Nat) (u : Nat) : Prop :=
  u = Cone.unitWire ∨ u < n ∨ (∃ i, i < n ∧ i < 32767 ∧ u = SPLIFF_M + i)

theorem ScopedWire.mono {n₁ n₂ u : Nat} (h : ScopedWire n₁ u) (hle : n₁ ≤ n₂) :
    ScopedWire n₂ u := by
  rcases h with h1 | h2 | h3 | ⟨i, hiN, hiB, rfl⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl (Nat.lt_of_lt_of_le h3 hle)))
  · exact Or.inr (Or.inr (Or.inr ⟨i, Nat.lt_of_lt_of_le hiN hle, hiB, rfl⟩))

theorem RealWire.mono {n₁ n₂ u : Nat} (h : RealWire n₁ u) (hle : n₁ ≤ n₂) :
    RealWire n₂ u := by
  rcases h with h1 | h2 | ⟨i, hiN, hiB, rfl⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl (Nat.lt_of_lt_of_le h2 hle))
  · exact Or.inr (Or.inr ⟨i, Nat.lt_of_lt_of_le hiN hle, hiB, rfl⟩)

theorem RealWire.toScoped {n u : Nat} (h : RealWire n u) : ScopedWire n u := by
  rcases h with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr h3))

theorem RealWire.ne_noWire {n u : Nat} (h : RealWire n u) (hn : n ≤ SPLIFF_M) :
    u ≠ Cone.noWire := by
  rcases h with rfl | hlt | ⟨i, _, hiB, rfl⟩
  · decide
  · have h32768 : u < 32768 := Nat.lt_of_lt_of_le hlt (by simpa [SPLIFF_M] using hn)
    exact Nat.ne_of_lt (Nat.lt_trans h32768 (by decide : 32768 < Cone.noWire))
  · exact Nat.ne_of_lt (Nat.lt_trans (vwire_lt_unitWire hiB) (by decide : Cone.unitWire < Cone.noWire))

theorem RealWire.scopedAndNe {n u : Nat} (h : RealWire n u) (hn : n ≤ SPLIFF_M) :
    ScopedWire n u ∧ u ≠ Cone.noWire :=
  ⟨h.toScoped, h.ne_noWire hn⟩

theorem wireVal_prefix_eq {d₁ d₂ : Cone.Dag} (hpre : IsPrefix d₁ d₂)
    (hBound : d₁.size ≤ SPLIFF_M) (w : Array Int) {u : Nat} (hu : ScopedWire d₁.size u) :
    wireVal w (Cone.evaluate d₂ w 1) u = wireVal w (Cone.evaluate d₁ w 1) u := by
  rcases hu with rfl | rfl | hlt | ⟨i, hiN, hiB, rfl⟩
  · rfl
  · rfl
  · have hltM : u < SPLIFF_M := Nat.lt_of_lt_of_le hlt hBound
    rw [wireVal_committed_of_lt _ _ hltM, wireVal_committed_of_lt _ _ hltM]
  · rw [(wireVal_characterization w _ i hiB).2.2.2,
        (wireVal_characterization w _ i hiB).2.2.2]
    exact evaluate_prefix_getElem! hpre w 1 i hiN

theorem evalTerm_prefix_eq {d₁ d₂ : Cone.Dag} (hpre : IsPrefix d₁ d₂)
    (hBound : d₁.size ≤ SPLIFF_M) (w : Array Int) {u : Nat}
    (hu : ScopedWire d₁.size u) (hne : u ≠ Cone.noWire) :
    evalTerm w (Cone.evaluate d₂ w 1) 1 u = wireVal w (Cone.evaluate d₂ w 1) u ∧
    evalTerm w (Cone.evaluate d₁ w 1) 1 u = wireVal w (Cone.evaluate d₂ w 1) u := by
  refine ⟨evalTerm_eq_wireVal w _ u hne, ?_⟩
  rw [evalTerm_eq_wireVal w _ u hne, wireVal_prefix_eq hpre hBound w hu]

/-! ## 3. Multi-Bit Word Value & Bitwise Extraction Lemmas -/

theorem listBitsToNat_append (xs : List Int) (b : Int) :
    listBitsToNat (xs ++ [b]) = listBitsToNat xs + b.toNat * 2 ^ xs.length := by
  induction xs with
  | nil => simp [listBitsToNat]
  | cons x rest ih =>
    simp only [List.cons_append, listBitsToNat, List.length_cons, ih, Nat.pow_succ, Nat.mul_add]
    have hcomm : b.toNat * (2 ^ rest.length * 2) = 2 * (b.toNat * 2 ^ rest.length) := by
      rw [Nat.mul_comm (2 ^ rest.length) 2, ← Nat.mul_assoc, Nat.mul_comm b.toNat 2, Nat.mul_assoc]
    rw [hcomm]; omega

theorem listBitsToNat_lt (xs : List Int) (hbits : ∀ b ∈ xs, IsBitInt b) :
    listBitsToNat xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [listBitsToNat]
  | cons b rest ih =>
    have hb := isBitInt_toNat_lt_two (hbits b (List.mem_cons_self ..))
    have hrest := ih (fun y hy => hbits y (List.mem_cons_of_mem _ hy))
    simp only [listBitsToNat, List.length_cons, Nat.pow_succ]
    omega

theorem wordVal_empty (w v : Array Int) : wordVal w v #[] = 0 := rfl

theorem wordVal_push (w v : Array Int) (word : Cone.Word) (r : Nat) :
    wordVal w v (word.push r) = wordVal w v word + (wireVal w v r).toNat * 2 ^ word.size := by
  unfold wordVal
  rw [Array.toList_push, List.map_append, List.map_singleton, listBitsToNat_append,
      List.length_map, Array.length_toList]

theorem wordVal_append (w v : Array Int) (a b : Cone.Word) :
    wordVal w v (a ++ b) = wordVal w v a + wordVal w v b * 2 ^ a.size := by
  unfold wordVal
  rw [Array.toList_append, List.map_append]
  have haux : ∀ (xs ys : List Int),
      listBitsToNat (xs ++ ys) = listBitsToNat xs + listBitsToNat ys * 2 ^ xs.length := by
    intro xs ys
    induction xs with
    | nil => simp [listBitsToNat]
    | cons x rest ih =>
      simp only [List.cons_append, listBitsToNat, List.length_cons, ih, Nat.pow_succ, Nat.mul_add]
      have hcomm : listBitsToNat ys * (2 ^ rest.length * 2) =
                   2 * (listBitsToNat ys * 2 ^ rest.length) := by
        rw [Nat.mul_comm (2 ^ rest.length) 2, ← Nat.mul_assoc,
            Nat.mul_comm (listBitsToNat ys) 2, Nat.mul_assoc]
      rw [hcomm]; omega
  rw [haux, List.length_map, Array.length_toList]

theorem wordVal_lt (w v : Array Int) (word : Cone.Word)
    (hbits : ∀ i < word.size, IsBitInt (wireVal w v word[i]!)) :
    wordVal w v word < 2 ^ word.size := by
  unfold wordVal
  have hlen : (word.toList.map (wireVal w v)).length = word.size := by simp
  rw [← hlen]
  apply listBitsToNat_lt
  intro b hb
  rcases List.mem_map.mp hb with ⟨u, hu, rfl⟩
  have huArr : u ∈ word := by simpa using hu
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp huArr
  have h := hbits i hi
  rwa [getElem!_pos word i hi] at h

theorem listBitsToNat_bit (xs : List Int) (hbits : ∀ b ∈ xs, IsBitInt b)
    (i : Nat) (hi : i < xs.length) :
    Int.ofNat ((listBitsToNat xs >>> i) % 2) = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    have hbBit := hbits b (List.mem_cons_self ..)
    have hbLe := isBitInt_toNat_lt_two hbBit
    cases i with
    | zero =>
      simp only [Nat.shiftRight_zero, listBitsToNat, List.getElem_cons_zero]
      have hmod : (b.toNat + 2 * listBitsToNat rest) % 2 = b.toNat := by omega
      rw [hmod, isBitInt_ofNat_toNat hbBit]
    | succ i' =>
      simp only [List.length_cons] at hi
      have hdiv : (b.toNat + 2 * listBitsToNat rest) >>> (i' + 1) =
                  listBitsToNat rest >>> i' := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm _ 2,
            ← Nat.div_div_eq_div_mul]
        have h1 : (b.toNat + 2 * listBitsToNat rest) / 2 = listBitsToNat rest := by omega
        rw [h1]
      simp only [listBitsToNat, List.getElem_cons_succ]
      rw [hdiv]
      exact ih (fun y hy => hbits y (List.mem_cons_of_mem _ hy)) i' (by omega)

theorem wordVal_bit (w v : Array Int) (word : Cone.Word)
    (hbits : ∀ k < word.size, IsBitInt (wireVal w v word[k]!))
    (i : Nat) (hi : i < word.size) :
    Int.ofNat ((wordVal w v word >>> i) % 2) = wireVal w v word[i]! := by
  unfold wordVal
  have h := listBitsToNat_bit (word.toList.map (wireVal w v))
    (fun b hb => by
      rcases List.mem_map.mp hb with ⟨u, hu, rfl⟩
      have huArr : u ∈ word := by simpa using hu
      obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp huArr
      have hkBit := hbits k hk
      rwa [getElem!_pos word k hk] at hkBit)
    i (by simp [hi])
  simp only [List.getElem_map, Array.getElem_toList] at h
  rw [h, getElem!_pos word i hi]

theorem wordVal_eq_of_bits (w v : Array Int) (word : Cone.Word) (y : Nat)
    (hy : y < 2 ^ word.size)
    (hbits : ∀ i < word.size, wireVal w v word[i]! = Int.ofNat ((y >>> i) % 2)) :
    (∀ i < word.size, IsBitInt (wireVal w v word[i]!)) ∧ wordVal w v word = y := by
  have hallBits : ∀ i < word.size, IsBitInt (wireVal w v word[i]!) := by
    intro i hi
    rw [hbits i hi]
    unfold IsBitInt
    rcases Nat.mod_two_eq_zero_or_one (y >>> i) with h0 | h1
    · rw [h0]; exact Or.inl rfl
    · rw [h1]; exact Or.inr rfl
  refine ⟨hallBits, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  have hwLt := wordVal_lt w v word hallBits
  by_cases hi : i < word.size
  · have h1 := wordVal_bit w v word hallBits i hi
    rw [hbits i hi] at h1
    have hinj := Int.ofNat.inj h1
    simp only [Nat.testBit, Nat.and_comm 1 (_ >>> i), Nat.and_one_is_mod]
    rw [hinj]
  · have hge : word.size ≤ i := by omega
    have hpow : 2 ^ word.size ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hwLt hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy hpow)]

/-! ## 4. Compositional `Cone.Build` Primitives & Loop Invariant Engine -/

/-- Ambient positive-cone booleanity hypothesis on a full DAG `D`:
    `D.size ≤ SPLIFF_M` and every virtual coordinate of `Cone.evaluate D w 1` is in `{0, 1}`. -/
def AmbientBool (D : Cone.Dag) (w : Array Int) : Prop :=
  D.size ≤ SPLIFF_M ∧ ∀ i < D.size, IsBitInt (Cone.evaluate D w 1)[i]!

theorem ambientBool_of_diagonal {D : Cone.Dag} {w : Array Int}
    (hSz : D.size ≤ SPLIFF_M)
    (hDiag : sqNorm (Cone.evaluate D w 1).toList = (Cone.evaluate D w 1).toList.sum) :
    AmbientBool D w := by
  refine ⟨hSz, fun i hi => ?_⟩
  have hEvSz : i < (Cone.evaluate D w 1).size := by rw [evaluate_size]; exact hi
  have hBit := (Cone.diagonal_iff D w).mp hDiag i hEvSz
  rw [getElem!_pos (Cone.evaluate D w 1) i hEvSz]
  exact hBit

/-! ### 4A. `Cone` Tile Definitions (Matched Definitionally by `rfl` to `Cone.template`) -/

def plusOp (xs : List Nat) : Cone.Terms := (xs.filter (· != Cone.noWire)).map (·, 1)

def gateOp (ts : Cone.Terms) : Cone.Build (Nat × Nat) := fun d =>
  let i := d.size
  ((i, SPLIFF_M + i), d.push ((i, -2) :: ts))

def wideOp (xs : List Nat) : Cone.Build (Nat × Nat × Nat) := do
  let l ← Cone.input
  let h := l + 1
  modify (·.push ((h, -4) :: (l, -2) :: plusOp xs))
  return (l, h, SPLIFF_M + h)

def sigmaOp (w : Cone.Word) (a b c : Nat) (shift := false) : Cone.Build Cone.Word := do
  let mut out := Array.emptyWithCapacity 32
  for i in [:32] do
    let z := if shift && i + c ≥ 32 then Cone.noWire else w[(i + c) % 32]!
    let (_, r) ← gateOp (plusOp [w[(i + a) % 32]!, w[(i + b) % 32]!, z])
    out := out.push r
  return out

def addWordsOp (x y : Cone.Word) : Cone.Build Cone.Word := do
  let mut out := Array.emptyWithCapacity x.size
  let mut carry := Cone.noWire
  for i in [:x.size] do
    let (q, r) ← gateOp (plusOp [x[i]!, y[i]!, carry])
    carry := q
    out := out.push r
  return out

def wideWordOp (xs : Nat → List Nat) : Cone.Build Cone.Word := do
  let mut out := Array.emptyWithCapacity 32
  let mut l := Cone.noWire
  let mut h := Cone.noWire
  let mut prev := Cone.noWire
  for i in [:32] do
    let (p, q, r) ← wideOp (l :: prev :: xs i)
    prev := h
    h := q
    l := p
    out := out.push r
  return out

def mulTileOp : Cone.Build Cone.Word := do
  let xs ← Cone.inputs 16
  let y ← Cone.inputs 64
  let mut acc ← Cone.inputs 64
  let mut out := #[]
  for x in xs do
    let mut high := Cone.noWire
    let mut next := #[]
    for j in [:64] do
      let (p, _) ← gateOp (plusOp [x, y[j]!])
      let (q, r) ← gateOp (plusOp [p, acc[j]!, high])
      high := q
      if j == 0 then out := out.push r else next := next.push r
    acc := next.push high
  return out ++ acc

def lookupOp : Cone.Build Nat := do
  let addr ← Cone.inputs 8
  let mut xs ← Cone.inputs 256
  for s in addr do
    let mut next := #[]
    for i in [:xs.size / 2] do
      let (a, _) ← gateOp [(Cone.unitWire, 1), (s, -1), (xs[2 * i]!, 1)]
      let (b, _) ← gateOp (plusOp [s, xs[2 * i + 1]!])
      let (_, r) ← gateOp (plusOp [a, b])
      next := next.push r
    xs := next
  return xs[0]!

/-! ### 4B. `plusOp`, `Cone.input`, `gateOp`, `wideOp`, and Generic Range Loops -/

theorem evalTerms_plusOp {d D : Cone.Dag} (hpre : IsPrefix d D) (hBound : d.size ≤ SPLIFF_M)
    (w : Array Int) (xs : List Nat) (hScoped : ∀ u ∈ xs, ScopedWire d.size u) :
    evalTerms w (Cone.evaluate D w 1) 1 (plusOp xs) = wireSum w (Cone.evaluate D w 1) xs ∧
    evalTerms w (Cone.evaluate d w 1) 1 (plusOp xs) = wireSum w (Cone.evaluate D w 1) xs := by
  induction xs with
  | nil => simp [plusOp, evalTerms, wireSum]
  | cons u rest ih =>
    have huSc := hScoped u (List.mem_cons_self ..)
    have ⟨ihD, ihd⟩ := ih (fun y hy => hScoped y (List.mem_cons_of_mem _ hy))
    by_cases hno : u = Cone.noWire
    · subst hno
      have hfilt : plusOp (Cone.noWire :: rest) = plusOp rest := by simp [plusOp]
      have hNoVal : wireVal w (Cone.evaluate D w 1) Cone.noWire = 0 := rfl
      rw [hfilt, ihD, ihd]
      simp [wireSum, hNoVal]
    · have hfilt : plusOp (u :: rest) = (u, 1) :: plusOp rest := by
        simp [plusOp, bne_iff_ne.mpr hno]
      have ⟨hTermD, hTermd⟩ := evalTerm_prefix_eq hpre hBound w huSc hno
      rw [hfilt, evalTerms_cons, evalTerms_cons, Int.one_mul, Int.one_mul,
          hTermD, hTermd, ihD, ihd]
      simp [wireSum]

/-- Soundness of `Cone.input` on any initial `d` with `d.size < SPLIFF_M`. -/
theorem input_sound (d : Cone.Dag) :
    let res := Cone.input.run d
    res.1 = d.size ∧ res.2 = d.push [] ∧ IsPrefix d res.2 ∧ res.2.size = d.size + 1 ∧
    RealWire res.2.size res.1 ∧
    (∀ (D : Cone.Dag) (w : Array Int),
      res.2.size ≤ SPLIFF_M → IsPrefix res.2 D → AmbientBool D w →
      wireVal w (Cone.evaluate D w 1) res.1 = w[d.size]! ∧
      (Cone.evaluate D w 1)[d.size]! = w[d.size]! ∧
      IsBitInt w[d.size]! ∧ IsBitInt (wireVal w (Cone.evaluate D w 1) res.1)) := by
  have hRun : Cone.input.run d = (d.size, d.push []) := rfl
  dsimp only
  rw [hRun]
  dsimp only
  refine ⟨rfl, rfl, IsPrefix.push d [], Array.size_push _,
          Or.inr (Or.inl (by rw [Array.size_push]; exact Nat.lt_succ_self _)), ?_⟩
  intro D w hd'Le hpreD hAmb
  have hltM : d.size < SPLIFF_M :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self d.size) (by simpa [Array.size_push] using hd'Le)
  have hltD : d.size < D.size := Nat.lt_of_lt_of_le (by simp) hpreD.1
  have hVeq : (Cone.evaluate D w 1)[d.size]! = (Cone.evaluate (d.push []) w 1)[d.size]! :=
    evaluate_prefix_getElem! hpreD w 1 d.size (by simp)
  rw [evaluate_push, ← evaluate_size d w 1, array_push_getElem!_eq, evaluate_size] at hVeq
  simp only [evalRow, List.isEmpty_nil, ite_true] at hVeq
  have hwVal := wireVal_committed_of_lt w (Cone.evaluate D w 1) hltM
  have hBitV : IsBitInt (Cone.evaluate D w 1)[d.size]! := hAmb.2 d.size hltD
  have hBitW : IsBitInt w[d.size]! := by rwa [hVeq] at hBitV
  rw [hwVal]
  exact ⟨rfl, hVeq, hBitW, hBitW⟩

/-- Soundness of `gateOp ts` on any initial `d` with `d.size < 32767`. -/
theorem gateOp_sound (ts : Cone.Terms) (d : Cone.Dag) (hdLt : d.size < 32767) :
    let res := (gateOp ts).run d
    res.1.1 = d.size ∧ res.1.2 = SPLIFF_M + d.size ∧
    IsPrefix d res.2 ∧ res.2.size = d.size + 1 ∧
    RealWire res.2.size res.1.1 ∧ RealWire res.2.size res.1.2 ∧
    (∀ (D : Cone.Dag) (w : Array Int),
      IsPrefix res.2 D → AmbientBool D w →
      (∀ p ∈ ts, ScopedWire d.size p.1 ∧ p.1 ≠ Cone.noWire) →
      0 ≤ evalTerms w (Cone.evaluate D w 1) 1 ts ∧
      evalTerms w (Cone.evaluate D w 1) 1 ts ≤ 3 →
      let V := Cone.evaluate D w 1
      let s := evalTerms w V 1 ts
      wireVal w V res.1.1 = w[d.size]! ∧
      wireVal w V res.1.2 = V[d.size]! ∧
      IsBitInt w[d.size]! ∧ IsBitInt V[d.size]! ∧
      IsBitInt (wireVal w V res.1.1) ∧ IsBitInt (wireVal w V res.1.2) ∧
      wireVal w V res.1.1 = s / 2 ∧
      wireVal w V res.1.2 = s % 2 ∧
      2 * wireVal w V res.1.1 + wireVal w V res.1.2 = s) := by
  let d' := d.push ((d.size, -2) :: ts)
  have hRun : (gateOp ts).run d = ((d.size, SPLIFF_M + d.size), d') := rfl
  dsimp only
  rw [hRun]
  dsimp only
  have hd'Sz : d'.size = d.size + 1 := Array.size_push _
  have hScQ : RealWire d'.size d.size :=
    Or.inr (Or.inl (by rw [hd'Sz]; exact Nat.lt_succ_self _))
  have hScR : RealWire d'.size (SPLIFF_M + d.size) :=
    Or.inr (Or.inr ⟨d.size, by rw [hd'Sz]; exact Nat.lt_succ_self _, hdLt, rfl⟩)
  refine ⟨rfl, rfl, IsPrefix.push d _, hd'Sz, hScQ, hScR, ?_⟩
  intro D w hpreD hAmb hTs hsBnd
  have hdLtM : d.size < SPLIFF_M := Nat.lt_trans hdLt (by decide)
  have hdLeM : d.size ≤ SPLIFF_M := Nat.le_of_lt hdLtM
  have hpre_dD : IsPrefix d D := IsPrefix.trans (IsPrefix.push d _) hpreD
  let V := Cone.evaluate D w 1
  have hTermsEq : evalTerms w (Cone.evaluate d w 1) 1 ts = evalTerms w V 1 ts := by
    have haux : ∀ (xs : Cone.Terms),
        (∀ p ∈ xs, ScopedWire d.size p.1 ∧ p.1 ≠ Cone.noWire) →
        evalTerms w (Cone.evaluate d w 1) 1 xs = evalTerms w V 1 xs := by
      intro xs hxs
      induction xs with
      | nil =>
        have h01 : evalTerms w (Cone.evaluate d w 1) 1 [] = 0 := rfl
        have h02 : evalTerms w V 1 [] = 0 := rfl
        exact h01.trans h02.symm
      | cons jb rest ih =>
        have ⟨hjSc, hjNe⟩ := hxs jb (List.mem_cons_self ..)
        have ⟨hEqD, hEqd⟩ := evalTerm_prefix_eq hpre_dD hdLeM w hjSc hjNe
        have hTermEq : evalTerm w (Cone.evaluate d w 1) 1 jb.1 = evalTerm w V 1 jb.1 :=
          hEqd.trans hEqD.symm
        rw [evalTerms_cons w (Cone.evaluate d w 1) 1 jb.1 jb.2 rest,
            evalTerms_cons w V 1 jb.1 jb.2 rest, hTermEq,
            ih (fun p hp => hxs p (List.mem_cons_of_mem _ hp))]
    exact haux ts hTs
  let s := evalTerms w V 1 ts
  have hVeq : V[d.size]! = s - 2 * w[d.size]! := by
    have h1 := evaluate_prefix_getElem! hpreD w 1 d.size (by rw [hd'Sz]; exact Nat.lt_succ_self _)
    change V[d.size]! = _ at h1
    rw [h1]
    dsimp only [d']
    rw [evaluate_push, ← evaluate_size d w 1, array_push_getElem!_eq, evaluate_size]
    unfold evalRow
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, evalTerms_cons, hTermsEq]
    rw [evalTerm_committed_of_lt w (Cone.evaluate d w 1) 1 hdLtM]
    dsimp only [s]
    omega
  have hltD : d.size < D.size := Nat.lt_of_lt_of_le (by rw [hd'Sz]; exact Nat.lt_succ_self _) hpreD.1
  have hBitV : IsBitInt V[d.size]! := hAmb.2 d.size hltD
  have hBitDiff : IsBitInt (s - 2 * w[d.size]!) := by rwa [← hVeq]
  obtain ⟨hBitW, hwDiv, hvMod, hSum⟩ := gate_parity_forces_carry s w[d.size]! hsBnd hBitDiff
  have ⟨_, _, hwQ, hwR⟩ := wireVal_characterization w V d.size hdLt
  change wireVal w V d.size = w[d.size]! ∧ wireVal w V (SPLIFF_M + d.size) = V[d.size]! ∧ _
  rw [hwQ, hwR]
  exact ⟨rfl, rfl, hBitW, hBitV, hBitW, hBitV, hwDiv, hVeq.trans hvMod, by rw [hVeq]; exact hSum⟩

/-- Soundness of `gateOp (plusOp xs)` on up to 3 scoped wires whose values sum into `[0, 3]`. -/
theorem gateOp_plus_sound (xs : List Nat) (d : Cone.Dag) (hdLt : d.size < 32767) :
    let res := (gateOp (plusOp xs)).run d
    res.1.1 = d.size ∧ res.1.2 = SPLIFF_M + d.size ∧
    IsPrefix d res.2 ∧ res.2.size = d.size + 1 ∧
    RealWire res.2.size res.1.1 ∧ RealWire res.2.size res.1.2 ∧
    (∀ (D : Cone.Dag) (w : Array Int),
      IsPrefix res.2 D → AmbientBool D w →
      (∀ u ∈ xs, ScopedWire d.size u) →
      0 ≤ wireSum w (Cone.evaluate D w 1) xs ∧ wireSum w (Cone.evaluate D w 1) xs ≤ 3 →
      let V := Cone.evaluate D w 1
      let s := wireSum w V xs
      IsBitInt w[d.size]! ∧ IsBitInt V[d.size]! ∧
      IsBitInt (wireVal w V res.1.1) ∧ IsBitInt (wireVal w V res.1.2) ∧
      wireVal w V res.1.1 = s / 2 ∧
      wireVal w V res.1.2 = s % 2 ∧
      2 * wireVal w V res.1.1 + wireVal w V res.1.2 = s) := by
  have hBase := gateOp_sound (plusOp xs) d hdLt
  refine ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2.1, hBase.2.2.2.2.2.1, ?_⟩
  intro D w hpreD hAmb hSc hsBnd
  have hdLeM : d.size ≤ SPLIFF_M :=
    Nat.le_of_lt (Nat.lt_trans hdLt (by decide))
  have hpre_dD : IsPrefix d D := IsPrefix.trans hBase.2.2.1 hpreD
  have hTsSc : ∀ p ∈ plusOp xs, ScopedWire d.size p.1 ∧ p.1 ≠ Cone.noWire := by
    intro p hp
    simp only [plusOp, List.mem_map, List.mem_filter, bne_iff_ne] at hp
    rcases hp with ⟨u, ⟨huMem, huNe⟩, rfl⟩
    exact ⟨hSc u huMem, huNe⟩
  have ⟨hEvEq, _⟩ := evalTerms_plusOp hpre_dD hdLeM w xs hSc
  have hG := hBase.2.2.2.2.2.2 D w hpreD hAmb hTsSc (by rw [hEvEq]; exact hsBnd)
  change _ ∧ _ ∧ IsBitInt w[d.size]! ∧ _ at hG
  rw [hEvEq] at hG
  exact ⟨hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2.1, hG.2.2.2.2.2.1,
         hG.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.2⟩

/-- Soundness of negated-selector AND `gateOp [(unitWire, 1), (s, -1), (x, 1)]`
    computing `(1 - val(s) + val(x)) / 2` (used in `lookup` and `SHA-256` `Choose`). -/
theorem gateOp_neg_and_sound (s x : Nat) (d : Cone.Dag) (hdLt : d.size < 32767) :
    let res := (gateOp [(Cone.unitWire, 1), (s, -1), (x, 1)]).run d
    res.1.1 = d.size ∧ res.1.2 = SPLIFF_M + d.size ∧
    IsPrefix d res.2 ∧ res.2.size = d.size + 1 ∧
    RealWire res.2.size res.1.1 ∧ RealWire res.2.size res.1.2 ∧
    (∀ (D : Cone.Dag) (w : Array Int),
      IsPrefix res.2 D → AmbientBool D w →
      RealWire d.size s → RealWire d.size x →
      IsBitInt (wireVal w (Cone.evaluate D w 1) s) →
      IsBitInt (wireVal w (Cone.evaluate D w 1) x) →
      let V := Cone.evaluate D w 1
      IsBitInt w[d.size]! ∧ IsBitInt V[d.size]! ∧
      IsBitInt (wireVal w V res.1.1) ∧
      wireVal w V res.1.1 = (1 - wireVal w V s + wireVal w V x) / 2) := by
  have hBase := gateOp_sound [(Cone.unitWire, 1), (s, -1), (x, 1)] d hdLt
  refine ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2.1, hBase.2.2.2.2.2.1, ?_⟩
  intro D w hpreD hAmb hsR hxR hsB hxB
  have hdLeM : d.size ≤ SPLIFF_M :=
    Nat.le_of_lt (Nat.lt_trans hdLt (by decide))
  have hTsSc : ∀ p ∈ ([(Cone.unitWire, 1), (s, -1), (x, 1)] : Cone.Terms),
      ScopedWire d.size p.1 ∧ p.1 ≠ Cone.noWire := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨Or.inl rfl, by decide⟩
    · exact hsR.scopedAndNe hdLeM
    · exact hxR.scopedAndNe hdLeM
  let V := Cone.evaluate D w 1
  have hEv : evalTerms w V 1 [(Cone.unitWire, 1), (s, -1), (x, 1)] =
             1 - wireVal w V s + wireVal w V x := by
    rw [evalTerms_cons, evalTerms_cons, evalTerms_cons]
    simp only [evalTerms, List.foldl_nil]
    rw [evalTerm_eq_wireVal w V Cone.unitWire (by decide),
        evalTerm_eq_wireVal w V s (hsR.ne_noWire hdLeM),
        evalTerm_eq_wireVal w V x (hxR.ne_noWire hdLeM)]
    have hUnit : wireVal w V Cone.unitWire = 1 := rfl
    rw [hUnit]; omega
  have hsBnd : 0 ≤ wireVal w V s ∧ wireVal w V s ≤ 1 := isBitInt_bounds hsB
  have hxBnd : 0 ≤ wireVal w V x ∧ wireVal w V x ≤ 1 := isBitInt_bounds hxB
  have hG := hBase.2.2.2.2.2.2 D w hpreD hAmb hTsSc (by change 0 ≤ evalTerms w V 1 _ ∧ evalTerms w V 1 _ ≤ 3; rw [hEv]; omega)
  change _ ∧ _ ∧ IsBitInt w[d.size]! ∧ _ at hG
  rw [hEv] at hG
  exact ⟨hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2.1, hG.2.2.2.2.2.2.1⟩

attribute [irreducible] wireVal evalTerm

/-- Soundness of `wideOp xs` on any initial `d` with `d.size + 2 ≤ 32767`. -/
theorem wideOp_sound (xs : List Nat) (d : Cone.Dag) (hdLt : d.size + 2 ≤ 32767) :
    let res := (wideOp xs).run d
    res.1.1 = d.size ∧ res.1.2.1 = d.size + 1 ∧ res.1.2.2 = SPLIFF_M + (d.size + 1) ∧
    IsPrefix d res.2 ∧ res.2.size = d.size + 2 ∧
    RealWire res.2.size res.1.1 ∧ RealWire res.2.size res.1.2.1 ∧ RealWire res.2.size res.1.2.2 ∧
    (∀ (D : Cone.Dag) (w : Array Int),
      IsPrefix res.2 D → AmbientBool D w →
      (∀ u ∈ xs, ScopedWire d.size u) →
      0 ≤ wireSum w (Cone.evaluate D w 1) xs ∧ wireSum w (Cone.evaluate D w 1) xs ≤ 7 →
      let V := Cone.evaluate D w 1
      let s := wireSum w V xs
      IsBitInt w[d.size]! ∧ IsBitInt w[d.size + 1]! ∧
      IsBitInt V[d.size]! ∧ IsBitInt V[d.size + 1]! ∧
      IsBitInt (wireVal w V res.1.1) ∧ IsBitInt (wireVal w V res.1.2.1) ∧
      IsBitInt (wireVal w V res.1.2.2) ∧
      wireVal w V res.1.1 = (s / 2) % 2 ∧
      wireVal w V res.1.2.1 = s / 4 ∧
      wireVal w V res.1.2.2 = s % 2 ∧
      4 * wireVal w V res.1.2.1 + 2 * wireVal w V res.1.1 + wireVal w V res.1.2.2 = s) := by
  let d₁ := d.push []
  let rowH : Cone.Terms := (d.size + 1, -4) :: (d.size, -2) :: plusOp xs
  let d₂ := d₁.push rowH
  have hRun : (wideOp xs).run d = ((d.size, d.size + 1, SPLIFF_M + (d.size + 1)), d₂) := rfl
  have hpre1 : IsPrefix d d₁ := IsPrefix.push d []
  have hpre2 : IsPrefix d₁ d₂ := IsPrefix.push d₁ rowH
  have hpre : IsPrefix d d₂ := IsPrefix.trans hpre1 hpre2
  have hd₂Sz : d₂.size = d.size + 2 := by simp [d₂, d₁, Array.size_push]
  have hScL : RealWire d₂.size d.size := Or.inr (Or.inl (by omega))
  have hScH : RealWire d₂.size (d.size + 1) := Or.inr (Or.inl (by omega))
  have hScR : RealWire d₂.size (SPLIFF_M + (d.size + 1)) :=
    Or.inr (Or.inr ⟨d.size + 1, by omega, by omega, rfl⟩)
  refine ⟨rfl, rfl, rfl, hpre, hd₂Sz, hScL, hScH, hScR, ?_⟩
  intro D w hpreD hAmb hSc hsBnd
  have hpre1D : IsPrefix d₁ D := IsPrefix.trans hpre2 hpreD
  have hd₁LeM : d₁.size ≤ SPLIFF_M :=
    Nat.le_of_lt (show d₁.size < 32768 by simp [d₁, Array.size_push]; omega)
  have hIn := (input_sound d).2.2.2.2.2 D w hd₁LeM hpre1D hAmb
  obtain ⟨hwL, hVL, hBitWL, _⟩ := hIn
  have hSc1 : ∀ u ∈ xs, ScopedWire d₁.size u :=
    fun u hu => ScopedWire.mono (hSc u hu) (by simp [d₁, Array.size_push])
  have ⟨_, hPlusD1⟩ := evalTerms_plusOp hpre1D hd₁LeM w xs hSc1
  let V := Cone.evaluate D w 1
  let s := wireSum w V xs
  have hVH : V[d.size + 1]! = s - 4 * w[d.size + 1]! - 2 * w[d.size]! := by
    have h1 := evaluate_prefix_getElem! hpreD w 1 (d.size + 1) (by rw [hRun]; dsimp; omega)
    change V[d.size + 1]! = _ at h1
    have hd₁Sz : d₁.size = d.size + 1 := by simp [d₁, Array.size_push]
    rw [h1, hRun]
    dsimp only [d₂]
    rw [evaluate_push, ← hd₁Sz, ← evaluate_size d₁ w 1, array_push_getElem!_eq, evaluate_size, hd₁Sz]
    unfold evalRow
    simp only [rowH, List.isEmpty_cons, Bool.false_eq_true, ite_false, evalTerms_cons, hPlusD1]
    have hLtH : d.size + 1 < SPLIFF_M := show d.size + 1 < 32768 by omega
    have hLtL : d.size < SPLIFF_M := show d.size < 32768 by omega
    rw [evalTerm_committed_of_lt w _ 1 hLtH, evalTerm_committed_of_lt w _ 1 hLtL]
    dsimp only [s, V]
    omega
  have hltHD : d.size + 1 < D.size := Nat.lt_of_lt_of_le (by rw [hRun]; dsimp; omega) hpreD.1
  have hBitVH : IsBitInt V[d.size + 1]! := hAmb.2 (d.size + 1) hltHD
  have hBitVL : IsBitInt V[d.size]! := by rw [hVL]; exact hBitWL
  obtain ⟨hBitWH, hvMod, hlMod, hhDiv, hDecomp⟩ :=
    wide_two_row_forces_high_carry s w[d.size]! w[d.size + 1]! hsBnd hBitWL (by rwa [← hVH])
  have ⟨_, _, hwH, hwR⟩ := wireVal_characterization w V (d.size + 1) (by omega)
  change wireVal w V d.size = w[d.size]! at hwL
  rw [hRun]; dsimp only
  rw [hwL, hwH, hwR]
  exact ⟨hBitWL, hBitWH, hBitVL, hBitVH, hBitWL, hBitWH, hBitVH,
         hlMod, hhDiv, hVH.trans hvMod, by rw [hVH]; exact hDecomp⟩

@[simp] private theorem id_pure_eq {α : Type} (a : α) : (pure a : Id α) = a := rfl

@[simp] private theorem id_bind_eq {α β : Type} (x : Id α) (f : α → Id β) :
    (x >>= f) = f x := rfl

@[simp] private theorem id_map_eq {α β : Type} (f : α → β) (x : Id α) :
    (f <$> x) = f x := rfl

@[simp] private theorem build_run_pure {α : Type} (a : α) (d : Cone.Dag) :
    (pure a : Cone.Build α).run d = (a, d) := rfl

@[simp] private theorem build_run_bind {α β : Type} (m : Cone.Build α)
    (f : α → Cone.Build β) (d : Cone.Dag) :
    (m >>= f).run d = (f (m.run d).1).run (m.run d).2 := rfl

@[simp] private theorem build_run_map {α β : Type} (f : α → β)
    (m : Cone.Build α) (d : Cone.Dag) :
    (f <$> m).run d = (f (m.run d).1, (m.run d).2) := rfl

/-- Compositional `Cone.Build` invariant induction over `for i in [start : start + count]`. -/
theorem build_forIn_range'_inv {β : Type} (start count : Nat) (init : β)
    (step : Nat → β → Cone.Build β)
    (Str : Nat → β → Cone.Dag → Prop)
    (Sem : Cone.Dag → Array Int → Nat → β → Cone.Dag → Prop)
    (d₀ : Cone.Dag)
    (hStr0 : Str 0 init d₀)
    (hStrStep : ∀ k < count, ∀ acc d,
      Str k acc d →
      let res := (step (start + k) acc).run d
      IsPrefix d res.2 ∧ Str (k + 1) res.1 res.2)
    (hSem0 : ∀ D w, IsPrefix d₀ D → AmbientBool D w → Sem D w 0 init d₀)
    (hSemStep : ∀ D w, AmbientBool D w → ∀ k < count, ∀ acc d,
      let res := (step (start + k) acc).run d
      Str k acc d → Sem D w k acc d → IsPrefix res.2 D →
      Sem D w (k + 1) res.1 res.2) :
    let res :=
      (forIn (m := Cone.Build) (List.range' start count 1) init
        (fun i acc => do let acc' ← step i acc; pure (ForInStep.yield acc'))).run d₀
    IsPrefix d₀ res.2 ∧ Str count res.1 res.2 ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w → Sem D w count res.1 res.2) := by
  induction count with
  | zero =>
    exact ⟨IsPrefix.refl d₀, hStr0, hSem0⟩
  | succ k ih =>
    rw [List.range'_concat, Nat.one_mul]
    rw [forIn_list_append_yield (m := Cone.Build) (List.range' start k 1) [start + k] init step]
    obtain ⟨hPreK, hStrK, hSemK⟩ := ih
      (fun j hj acc d hS => hStrStep j (by omega) acc d hS)
      (fun D w hAmb j hj acc d hS hSm hPD => hSemStep D w hAmb j (by omega) acc d hS hSm hPD)
    let mid := (forIn (m := Cone.Build) (List.range' start k 1) init
      (fun i acc => do let acc' ← step i acc; pure (ForInStep.yield acc'))).run d₀
    let fin := (step (start + k) mid.1).run mid.2
    change IsPrefix d₀ fin.2 ∧ Str (k + 1) fin.1 fin.2 ∧
           (∀ D w, IsPrefix fin.2 D → AmbientBool D w → Sem D w (k + 1) fin.1 fin.2)
    obtain ⟨hStepPre, hStepStr⟩ := hStrStep k (Nat.lt_succ_self k) mid.1 mid.2 hStrK
    refine ⟨IsPrefix.trans hPreK hStepPre, hStepStr, ?_⟩
    intro D w hFinalD hAmb
    have hMidD : IsPrefix mid.2 D := IsPrefix.trans hStepPre hFinalD
    have hMidSem := hSemK D w hMidD hAmb
    exact hSemStep D w hAmb k (Nat.lt_succ_self k) mid.1 mid.2 hStrK hMidSem hFinalD

/-- Specialization of `build_forIn_range'_inv` at `start = 0`, eliminating `0 + k`. -/
theorem build_forIn_range_zero_inv {β : Type} (count : Nat) (init : β)
    (step : Nat → β → Cone.Build β)
    (Str : Nat → β → Cone.Dag → Prop)
    (Sem : Cone.Dag → Array Int → Nat → β → Cone.Dag → Prop)
    (d₀ : Cone.Dag)
    (hStr0 : Str 0 init d₀)
    (hStrStep : ∀ k < count, ∀ acc d,
      Str k acc d →
      let res := (step k acc).run d
      IsPrefix d res.2 ∧ Str (k + 1) res.1 res.2)
    (hSem0 : ∀ D w, IsPrefix d₀ D → AmbientBool D w → Sem D w 0 init d₀)
    (hSemStep : ∀ D w, AmbientBool D w → ∀ k < count, ∀ acc d,
      let res := (step k acc).run d
      Str k acc d → Sem D w k acc d → IsPrefix res.2 D →
      Sem D w (k + 1) res.1 res.2) :
    let res :=
      (forIn (m := Cone.Build) (List.range' 0 count 1) init
        (fun i acc => do let acc' ← step i acc; pure (ForInStep.yield acc'))).run d₀
    IsPrefix d₀ res.2 ∧ Str count res.1 res.2 ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w → Sem D w count res.1 res.2) :=
  build_forIn_range'_inv 0 count init step Str Sem d₀ hStr0
    (fun k hk acc d hS => by simpa only [Nat.zero_add] using hStrStep k hk acc d hS)
    hSem0
    (fun D w hAmb k hk acc d hS hSm hPD => by
      rw [Nat.zero_add] at hPD
      simpa only [Nat.zero_add] using hSemStep D w hAmb k hk acc d hS hSm hPD)

/-- Soundness of `Cone.inputs n`: allocates `n` consecutive input wires `d.size .. d.size + n - 1`,
    each forced to `{0, 1}` under `AmbientBool D w`. -/
theorem inputs_sound (n : Nat) (d : Cone.Dag) :
    let res := (Cone.inputs n).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + n ∧ res.1.size = n ∧
    (∀ i < n, res.1[i]! = d.size + i ∧ RealWire res.2.size res.1[i]!) ∧
    (∀ D w, res.2.size ≤ SPLIFF_M → IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ i < n, wireVal w V res.1[i]! = w[d.size + i]! ∧
                V[d.size + i]! = w[d.size + i]! ∧
                IsBitInt w[d.size + i]! ∧ IsBitInt (wireVal w V res.1[i]!)) ∧
      wordVal w V res.1 = listBitsToNat ((List.range n).map (fun i => w[d.size + i]!))) := by
  intro res
  have hCap : (Array.emptyWithCapacity n : Array Nat) = #[] := rfl
  have hR : [:n].size = n := by simp
  let loopRes := (forIn (m := Cone.Build) (List.range' 0 n 1) (#[] : Cone.Word)
    (fun _ acc => do let u ← Cone.input; pure (ForInStep.yield (acc.push u)))).run d
  have hRunInEq : res = loopRes := by
    dsimp only [res, Cone.inputs]
    rw [hCap]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hR]
    rfl
  let Str : Nat → Cone.Word → Cone.Dag → Prop := fun k acc dk =>
    dk.size = d.size + k ∧ acc.size = k ∧
    ∀ i < k, acc[i]! = d.size + i
  let Sem : Cone.Dag → Array Int → Nat → Cone.Word → Cone.Dag → Prop := fun D w k acc _ =>
    d.size + n ≤ SPLIFF_M →
    let V := Cone.evaluate D w 1
    ∀ i < k, wireVal w V acc[i]! = w[d.size + i]! ∧
             V[d.size + i]! = w[d.size + i]! ∧
             IsBitInt w[d.size + i]! ∧ IsBitInt (wireVal w V acc[i]!)
  have hInv := build_forIn_range_zero_inv n (#[] : Cone.Word)
    (fun _ acc => do let u ← Cone.input; pure (acc.push u))
    Str Sem d
    ⟨Nat.add_zero _, rfl, fun _ h => by omega⟩
    (fun k _ acc dk ⟨hdkSz, haccSz, haccEl⟩ => by
      simp only [build_run_bind, build_run_pure]
      have hIn := input_sound dk
      refine ⟨hIn.2.2.1, ?_, by simp [Array.size_push, haccSz], ?_⟩
      · rw [hIn.2.2.2.1, hdkSz]; omega
      · intro i hi
        by_cases hik : i < k
        · rw [array_push_getElem!_lt acc _ i (by omega)]
          exact haccEl i hik
        · have hieq : i = k := by omega
          subst hieq
          rw [← haccSz, array_push_getElem!_eq, haccSz, hIn.1, hdkSz])
    (fun _ _ _ _ _ _ hi => by omega)
    (fun D w hAmb k hk acc dk ⟨hdkSz, haccSz, _⟩ hSemK hPreD hBound => by
      simp only [build_run_bind, build_run_pure] at hPreD ⊢
      have hLe : (Cone.input.run dk).2.size ≤ SPLIFF_M := by
        rw [(input_sound dk).2.2.2.1, hdkSz]; omega
      have hIn := (input_sound dk).2.2.2.2.2 D w hLe hPreD hAmb
      intro i hi
      by_cases hik : i < k
      · rw [array_push_getElem!_lt acc _ i (by omega)]
        exact hSemK hBound i hik
      · have hieq : i = k := by omega
        subst hieq
        rw [← haccSz, array_push_getElem!_eq, haccSz]
        simpa [hdkSz] using hIn)
  suffices ∀ (p : Cone.Word × Cone.Dag), p = loopRes →
      (IsPrefix d p.2 ∧ p.2.size = d.size + n ∧ p.1.size = n ∧
       (∀ i < n, p.1[i]! = d.size + i ∧ RealWire p.2.size p.1[i]!) ∧
       (∀ D w, p.2.size ≤ SPLIFF_M → IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         (∀ i < n, wireVal w V p.1[i]! = w[d.size + i]! ∧
                   V[d.size + i]! = w[d.size + i]! ∧
                   IsBitInt w[d.size + i]! ∧ IsBitInt (wireVal w V p.1[i]!)) ∧
         wordVal w V p.1 = listBitsToNat ((List.range n).map (fun i => w[d.size + i]!)))) from
    this res hRunInEq
  rintro _ rfl
  obtain ⟨hPre, ⟨hd'Sz, hxsSz, hxsEl⟩, hSem⟩ := hInv
  change loopRes.2.size = d.size + n at hd'Sz
  change loopRes.1.size = n at hxsSz
  change ∀ i < n, loopRes.1[i]! = d.size + i at hxsEl
  refine ⟨hPre, hd'Sz, hxsSz, ?_, ?_⟩
  · intro i hi
    refine ⟨hxsEl i hi, ?_⟩
    rw [hxsEl i hi]
    exact Or.inr (Or.inl (by omega))
  · intro D w hd'Le hPreD hAmb
    have hElSem := hSem D w hPreD hAmb (by omega)
    refine ⟨hElSem, ?_⟩
    unfold wordVal
    have hListEq : loopRes.1.toList.map (wireVal w (Cone.evaluate D w 1)) =
                   (List.range n).map (fun i => w[d.size + i]!) := by
      apply List.ext_getElem
      · simp [hxsSz]
      · intro i _ hi2
        have hi : i < n := by simpa using hi2
        simp only [List.getElem_map, Array.getElem_toList, List.getElem_range]
        rw [← getElem!_pos loopRes.1 i (by omega)]
        exact (hElSem i hi).1
    rw [hListEq]

private def wordPrefixVal (w v : Array Int) (word : Cone.Word) (k : Nat) : Nat :=
  listBitsToNat ((List.range k).map (fun i => wireVal w v word[i]!))

private theorem wordPrefixVal_zero (w v : Array Int) (word : Cone.Word) :
    wordPrefixVal w v word 0 = 0 := rfl

private theorem wordPrefixVal_succ (w v : Array Int) (word : Cone.Word) (k : Nat) :
    wordPrefixVal w v word (k + 1) =
    wordPrefixVal w v word k + (wireVal w v word[k]!).toNat * 2 ^ k := by
  unfold wordPrefixVal
  rw [List.range_succ, List.map_append, List.map_singleton, listBitsToNat_append,
      List.length_map, List.length_range]

private theorem wordPrefixVal_full (w v : Array Int) (word : Cone.Word) :
    wordPrefixVal w v word word.size = wordVal w v word := by
  unfold wordPrefixVal wordVal
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    have hi : i < word.size := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    rw [getElem!_pos word i hi]

/-- Soundness of `addWordsOp x y` for arbitrary `n`-bit boolean words `x, y`:
    emits `n` ripple-carry full-adder gates and satisfies the exact integer
    relation `wordVal w V out + carryBit * 2^n = wordVal w V x + wordVal w V y`. -/
theorem addWords_sound (x y : Cone.Word) (n : Nat) (hxSz : x.size = n) (hySz : y.size = n)
    (d : Cone.Dag) (hdLt : d.size + n ≤ 32767)
    (hxSc : ∀ i < n, RealWire d.size x[i]!)
    (hySc : ∀ i < n, RealWire d.size y[i]!) :
    let res := (addWordsOp x y).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + n ∧ res.1.size = n ∧
    (∀ i < n, RealWire res.2.size res.1[i]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ i < n, IsBitInt (wireVal w V x[i]!)) →
      (∀ i < n, IsBitInt (wireVal w V y[i]!)) →
      (∀ i < n, IsBitInt w[d.size + i]! ∧ IsBitInt V[d.size + i]! ∧
                IsBitInt (wireVal w V res.1[i]!)) ∧
      (∃ carryBit : Nat, carryBit ≤ 1 ∧
        wordVal w V res.1 + carryBit * 2 ^ n = wordVal w V x + wordVal w V y) ∧
      wordVal w V res.1 = (wordVal w V x + wordVal w V y) % 2 ^ n) := by
  intro res
  have hCap : (Array.emptyWithCapacity x.size : Array Nat) = #[] := rfl
  have hR : [:n].size = n := by simp
  let addStep : Nat → (Cone.Word × Nat) → Cone.Build (Cone.Word × Nat) :=
    fun i st => do
      let pr ← gateOp (plusOp [x[i]!, y[i]!, st.2])
      pure (st.1.push pr.2, pr.1)
  obtain ⟨loopRes, hLoopEq⟩ :
      ∃ p, (forIn (m := Cone.Build) (List.range' 0 n 1) ((#[] : Cone.Word), Cone.noWire)
        (fun i st => do let st' ← addStep i st; pure (ForInStep.yield st'))).run d = p :=
    ⟨_, rfl⟩
  have hRunAddEq : res = (loopRes.1.1, loopRes.2) := by
    dsimp only [res, addWordsOp]
    rw [hCap, hxSz]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hR, build_run_bind, build_run_pure]
    rw [← hLoopEq]
    rfl
  let Str : Nat → (Cone.Word × Nat) → Cone.Dag → Prop := fun k st dk =>
    IsPrefix d dk ∧ dk.size = d.size + k ∧ st.1.size = k ∧
    ScopedWire dk.size st.2 ∧ ∀ i < k, RealWire dk.size st.1[i]!
  let Sem : Cone.Dag → Array Int → Nat → (Cone.Word × Nat) → Cone.Dag → Prop :=
    fun D w k st _ =>
      let V := Cone.evaluate D w 1
      ((∀ i < n, IsBitInt (wireVal w V x[i]!)) ∧ (∀ i < n, IsBitInt (wireVal w V y[i]!))) →
      IsBitInt (wireVal w V st.2) ∧
      (∀ i < k, IsBitInt w[d.size + i]! ∧ IsBitInt V[d.size + i]! ∧
                IsBitInt (wireVal w V st.1[i]!)) ∧
      wordVal w V st.1 + (wireVal w V st.2).toNat * 2 ^ k =
        wordPrefixVal w V x k + wordPrefixVal w V y k
  have hInv := build_forIn_range_zero_inv n ((#[] : Cone.Word), Cone.noWire)
    addStep Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, rfl, Or.inr (Or.inl rfl), fun _ h => by omega⟩
    (fun k hk st dk ⟨hPreDk, hdkSz, houtSz, hCarrySc, houtSc⟩ => by
      simp only [addStep, build_run_bind, build_run_pure]
      have hG := gateOp_plus_sound [x[k]!, y[k]!, st.2] dk (by omega)
      refine ⟨hG.2.2.1, IsPrefix.trans hPreDk hG.2.2.1, by rw [hG.2.2.2.1, hdkSz]; omega,
              by simp [Array.size_push, houtSz], hG.2.2.2.2.1.toScoped, ?_⟩
      intro i hi
      by_cases hik : i < k
      · rw [array_push_getElem!_lt st.1 _ i (by omega)]
        exact RealWire.mono (houtSc i hik) hG.2.2.1.1
      · have hieq : i = k := by omega
        rw [hieq, ← houtSz, array_push_getElem!_eq, houtSz]
        exact hG.2.2.2.2.2.1)
    (fun _ _ _ _ _ => ⟨by rw [wireVal_noWire]; exact isBitInt_zero, fun _ h => by omega,
      by simp [wireVal_noWire, listBitsToNat, wordVal, wordPrefixVal]⟩)
    (fun D w hAmb k hk st dk ⟨hPreDk, hdkSz, houtSz, hCarrySc, _⟩ hSemK hPreD => by
      simp only [addStep, build_run_bind, build_run_pure] at hPreD ⊢
      intro hXY
      obtain ⟨hCarryBit, hPrevBits, hPrevSum⟩ := hSemK hXY
      have hxBit := hXY.1 k hk
      have hyBit := hXY.2 k hk
      have hxB := isBitInt_bounds hxBit
      have hyB := isBitInt_bounds hyBit
      have hcB := isBitInt_bounds hCarryBit
      have hListSc : ∀ u ∈ [x[k]!, y[k]!, st.2], ScopedWire dk.size u := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact ScopedWire.mono (hxSc k hk).toScoped hPreDk.1
        · exact ScopedWire.mono (hySc k hk).toScoped hPreDk.1
        · exact hCarrySc
      obtain ⟨gRes, hgEq⟩ : ∃ p, (gateOp (plusOp [x[k]!, y[k]!, st.2])).run dk = p := ⟨_, rfl⟩
      rw [hgEq] at hPreD ⊢
      have hGBase := gateOp_plus_sound [x[k]!, y[k]!, st.2] dk (by omega)
      dsimp only at hGBase; rw [hgEq] at hGBase
      have hG := hGBase.2.2.2.2.2.2 D w hPreD hAmb hListSc (by simp only [wireSum]; omega)
      obtain ⟨hBitWk, hBitVk, hBitQ, hBitR, _, _, hGateLin⟩ := hG
      refine ⟨hBitQ, ?_, ?_⟩
      · intro i hi
        by_cases hik : i < k
        · rw [array_push_getElem!_lt st.1 _ i (by omega)]
          exact hPrevBits i hik
        · have hieq : i = k := by omega
          rw [hieq, ← houtSz, array_push_getElem!_eq, houtSz, ← hdkSz]
          exact ⟨hBitWk, hBitVk, hBitR⟩
      · dsimp only
        rw [wordVal_push, houtSz, wordPrefixVal_succ, wordPrefixVal_succ]
        simp only [wireSum] at hGateLin
        have hNatLin :
            2 * (wireVal w (Cone.evaluate D w 1) gRes.1.1).toNat +
            (wireVal w (Cone.evaluate D w 1) gRes.1.2).toNat =
            (wireVal w (Cone.evaluate D w 1) x[k]!).toNat +
            (wireVal w (Cone.evaluate D w 1) y[k]!).toNat +
            (wireVal w (Cone.evaluate D w 1) st.2).toNat := by
          have := isBitInt_ofNat_toNat hBitQ
          have := isBitInt_ofNat_toNat hBitR
          have := isBitInt_ofNat_toNat hxBit
          have := isBitInt_ofNat_toNat hyBit
          have := isBitInt_ofNat_toNat hCarryBit
          omega
        have hMul := congrArg (· * 2 ^ k) hNatLin
        have hPow2 : 2 * ((wireVal w (Cone.evaluate D w 1) gRes.1.1).toNat * 2 ^ k) =
                     (wireVal w (Cone.evaluate D w 1) gRes.1.1).toNat * 2 ^ (k + 1) := by
          rw [Nat.mul_comm 2 _, Nat.pow_succ, Nat.mul_assoc]
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2 _ (2 ^ k), hPow2] at hMul
        omega)
  suffices ∀ (p : Cone.Word × Cone.Dag), p = (loopRes.1.1, loopRes.2) →
      (IsPrefix d p.2 ∧ p.2.size = d.size + n ∧ p.1.size = n ∧
       (∀ i < n, RealWire p.2.size p.1[i]!) ∧
       (∀ D w, IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         (∀ i < n, IsBitInt (wireVal w V x[i]!)) →
         (∀ i < n, IsBitInt (wireVal w V y[i]!)) →
         (∀ i < n, IsBitInt w[d.size + i]! ∧ IsBitInt V[d.size + i]! ∧
                   IsBitInt (wireVal w V p.1[i]!)) ∧
         (∃ carryBit : Nat, carryBit ≤ 1 ∧
           wordVal w V p.1 + carryBit * 2 ^ n = wordVal w V x + wordVal w V y) ∧
         wordVal w V p.1 = (wordVal w V x + wordVal w V y) % 2 ^ n)) from
    this res hRunAddEq
  rintro _ rfl
  rw [hLoopEq] at hInv
  obtain ⟨hPre, ⟨_, hd'Sz, houtSz, _, houtSc⟩, hSem⟩ := hInv
  refine ⟨hPre, hd'Sz, houtSz, houtSc, ?_⟩
  intro D w hPreD hAmb V hxBits hyBits
  obtain ⟨hCarryBit, hOutBits, hSumEq⟩ := hSem D w hPreD hAmb ⟨hxBits, hyBits⟩
  rw [← hxSz, wordPrefixVal_full, hxSz, ← hySz, wordPrefixVal_full, hySz] at hSumEq
  have hcLe : (wireVal w (Cone.evaluate D w 1) loopRes.1.2).toNat ≤ 1 := isBitInt_toNat_lt_two hCarryBit
  have houtLt : wordVal w (Cone.evaluate D w 1) loopRes.1.1 < 2 ^ n := by
    rw [← houtSz]
    exact wordVal_lt w _ loopRes.1.1 (fun i hi => (hOutBits i (by omega)).2.2)
  refine ⟨hOutBits, ⟨(wireVal w (Cone.evaluate D w 1) loopRes.1.2).toNat, hcLe, hSumEq⟩, ?_⟩
  rw [← hSumEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt houtLt]

/-- Non-wrapping `66`-bit addition corollary for `ports.sums`: any two summands `< 2^64`
    satisfy `wordVal w V out = wordVal w V x + wordVal w V y` with zero modular wraparound. -/
theorem addWords_66_no_wrap (x y : Cone.Word) (hxSz : x.size = 66) (hySz : y.size = 66)
    (d : Cone.Dag) (hdLt : d.size + 66 ≤ 32767)
    (hxSc : ∀ i < 66, RealWire d.size x[i]!)
    (hySc : ∀ i < 66, RealWire d.size y[i]!)
    (D : Cone.Dag) (w : Array Int)
    (hPreD : IsPrefix ((addWordsOp x y).run d).2 D) (hAmb : AmbientBool D w)
    (hxBits : ∀ i < 66, IsBitInt (wireVal w (Cone.evaluate D w 1) x[i]!))
    (hyBits : ∀ i < 66, IsBitInt (wireVal w (Cone.evaluate D w 1) y[i]!))
    (hxLt : wordVal w (Cone.evaluate D w 1) x < 2 ^ 64)
    (hyLt : wordVal w (Cone.evaluate D w 1) y < 2 ^ 64) :
    wordVal w (Cone.evaluate D w 1) ((addWordsOp x y).run d).1 =
    wordVal w (Cone.evaluate D w 1) x + wordVal w (Cone.evaluate D w 1) y := by
  have hMod := ((addWords_sound x y 66 hxSz hySz d hdLt hxSc hySc).2.2.2.2
    D w hPreD hAmb hxBits hyBits).2.2
  rw [hMod, Nat.mod_eq_of_lt (by omega)]

private def lookupLayerLoop (s : Nat) (xs : Cone.Word) : Cone.Build Cone.Word :=
  forIn (m := Cone.Build) [:xs.size / 2] (#[] : Cone.Word) fun i next => do
    let (a, _) ← gateOp [(Cone.unitWire, 1), (s, -1), (xs[2 * i]!, 1)]
    let (b, _) ← gateOp (plusOp [s, xs[2 * i + 1]!])
    let (_, r) ← gateOp (plusOp [a, b])
    pure (ForInStep.yield (next.push r))

/-- Single 2-to-1 mux layer inside `lookupOp`: selects `xs[2 * i + sBit]!` across `m` pairs. -/
private theorem lookup_layer_sound (s : Nat) (xs : Cone.Word) (m : Nat)
    (hxsSz : xs.size = 2 * m) (d : Cone.Dag) (hdLt : d.size + 3 * m ≤ 32767)
    (hsSc : RealWire d.size s) (hxsSc : ∀ j < 2 * m, RealWire d.size xs[j]!) :
    let res := (lookupLayerLoop s xs).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 3 * m ∧ res.1.size = m ∧
    (∀ i < m, RealWire res.2.size res.1[i]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      IsBitInt (wireVal w V s) →
      (∀ j < 2 * m, IsBitInt (wireVal w V xs[j]!)) →
      (∀ j < 3 * m, IsBitInt w[d.size + j]! ∧ IsBitInt V[d.size + j]!) ∧
      (∀ i < m, IsBitInt (wireVal w V res.1[i]!) ∧
                wireVal w V res.1[i]! = wireVal w V xs[2 * i + (wireVal w V s).toNat]!)) := by
  unfold lookupLayerLoop
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hR : [:xs.size / 2].size = m := by simp; omega
  rw [hR]
  let muxStep : Nat → Cone.Word → Cone.Build Cone.Word := fun i next => do
    let (a, _) ← gateOp [(Cone.unitWire, 1), (s, -1), (xs[2 * i]!, 1)]
    let (b, _) ← gateOp (plusOp [s, xs[2 * i + 1]!])
    let (_, r) ← gateOp (plusOp [a, b])
    pure (next.push r)
  let Str : Nat → Cone.Word → Cone.Dag → Prop := fun k acc dk =>
    IsPrefix d dk ∧ dk.size = d.size + 3 * k ∧ acc.size = k ∧
    ∀ i < k, RealWire dk.size acc[i]!
  let Sem : Cone.Dag → Array Int → Nat → Cone.Word → Cone.Dag → Prop := fun D w k acc _ =>
    let V := Cone.evaluate D w 1
    (IsBitInt (wireVal w V s) ∧ ∀ j < 2 * m, IsBitInt (wireVal w V xs[j]!)) →
    (∀ j < 3 * k, IsBitInt w[d.size + j]! ∧ IsBitInt V[d.size + j]!) ∧
    (∀ i < k, IsBitInt (wireVal w V acc[i]!) ∧
              wireVal w V acc[i]! = wireVal w V xs[2 * i + (wireVal w V s).toNat]!)
  have hInv := build_forIn_range_zero_inv m (#[] : Cone.Word) muxStep Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, rfl, fun _ h => by omega⟩
    (fun k hk acc dk ⟨hPreDk, hdkSz, haccSz, haccSc⟩ => by
      simp only [muxStep, build_run_bind, build_run_pure]
      have hG1 := gateOp_neg_and_sound s xs[2 * k]! dk (by omega)
      let step1 := (gateOp [(Cone.unitWire, 1), (s, -1), (xs[2 * k]!, 1)]).run dk
      have hG2 := gateOp_plus_sound [s, xs[2 * k + 1]!] step1.2 (by rw [hG1.2.2.2.1]; omega)
      let step2 := (gateOp (plusOp [s, xs[2 * k + 1]!])).run step1.2
      have hG3 := gateOp_plus_sound [step1.1.1, step2.1.1] step2.2 (by rw [hG2.2.2.2.1, hG1.2.2.2.1]; omega)
      let step3 := (gateOp (plusOp [step1.1.1, step2.1.1])).run step2.2
      have hPreStep : IsPrefix dk step3.2 := IsPrefix.trans hG1.2.2.1 (IsPrefix.trans hG2.2.2.1 hG3.2.2.1)
      refine ⟨hPreStep, IsPrefix.trans hPreDk hPreStep, ?_, by rw [Array.size_push, haccSz], ?_⟩
      · change step3.2.size = d.size + 3 * (k + 1)
        rw [hG3.2.2.2.1, hG2.2.2.2.1, hG1.2.2.2.1, hdkSz]; omega
      · intro i hi
        change RealWire step3.2.size ((acc.push step3.1.2)[i]!)
        by_cases hik : i < k
        · rw [array_push_getElem!_lt acc step3.1.2 i (by omega)]
          exact RealWire.mono (haccSc i hik) hPreStep.1
        · have hieq : i = k := by omega
          subst hieq
          rw [← haccSz, array_push_getElem!_eq]
          exact hG3.2.2.2.2.2.1)
    (fun _ _ _ _ _ => ⟨fun _ h => by omega, fun _ h => by omega⟩)
    (fun D w hAmb k hk acc dk ⟨hPreDk, hdkSz, haccSz, _⟩ hSemK hPreD ⟨hsBit, hxsBits⟩ => by
      simp only [muxStep, build_run_bind, build_run_pure] at hPreD ⊢
      obtain ⟨hPrevWV, hPrevOut⟩ := hSemK ⟨hsBit, hxsBits⟩
      let V := Cone.evaluate D w 1
      have hG1B := gateOp_neg_and_sound s xs[2 * k]! dk (by omega)
      let step1 := (gateOp [(Cone.unitWire, 1), (s, -1), (xs[2 * k]!, 1)]).run dk
      have hG2B := gateOp_plus_sound [s, xs[2 * k + 1]!] step1.2 (by rw [hG1B.2.2.2.1]; omega)
      let step2 := (gateOp (plusOp [s, xs[2 * k + 1]!])).run step1.2
      have hG3B := gateOp_plus_sound [step1.1.1, step2.1.1] step2.2
        (by rw [hG2B.2.2.2.1, hG1B.2.2.2.1]; omega)
      let step3 := (gateOp (plusOp [step1.1.1, step2.1.1])).run step2.2
      have hPre2D : IsPrefix step2.2 D := IsPrefix.trans hG3B.2.2.1 hPreD
      have hPre1D : IsPrefix step1.2 D := IsPrefix.trans hG2B.2.2.1 hPre2D
      have hx0Bit := hxsBits (2 * k) (by omega)
      have hx1Bit := hxsBits (2 * k + 1) (by omega)
      have hS1 := hG1B.2.2.2.2.2.2 D w hPre1D hAmb
        (RealWire.mono hsSc hPreDk.1) (RealWire.mono (hxsSc (2 * k) (by omega)) hPreDk.1)
        hsBit hx0Bit
      have hSc2 : ∀ u ∈ [s, xs[2 * k + 1]!], ScopedWire step1.2.size u := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ScopedWire.mono hsSc.toScoped (Nat.le_trans hPreDk.1 hG1B.2.2.1.1)
        · exact ScopedWire.mono (hxsSc (2 * k + 1) (by omega)).toScoped (Nat.le_trans hPreDk.1 hG1B.2.2.1.1)
      have hsBnd := isBitInt_bounds hsBit
      have hx1Bnd := isBitInt_bounds hx1Bit
      have hS2 := hG2B.2.2.2.2.2.2 D w hPre2D hAmb hSc2 (by simp only [wireSum]; omega)
      have hSc3 : ∀ u ∈ [step1.1.1, step2.1.1], ScopedWire step2.2.size u := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ScopedWire.mono hG1B.2.2.2.2.1.toScoped hG2B.2.2.1.1
        · exact hG2B.2.2.2.2.1.toScoped
      have haBnd : 0 ≤ wireVal w (Cone.evaluate D w 1) step1.1.1 ∧
                   wireVal w (Cone.evaluate D w 1) step1.1.1 ≤ 1 := isBitInt_bounds hS1.2.2.1
      have hbBnd : 0 ≤ wireVal w (Cone.evaluate D w 1) step2.1.1 ∧
                   wireVal w (Cone.evaluate D w 1) step2.1.1 ≤ 1 := isBitInt_bounds hS2.2.2.1
      have hS3 := hG3B.2.2.2.2.2.2 D w hPreD hAmb hSc3 (by simp only [wireSum]; omega)
      refine ⟨?_, ?_⟩
      · intro j hj
        by_cases hjk : j < 3 * k
        · exact hPrevWV j hjk
        · have hcase : j = 3 * k ∨ j = 3 * k + 1 ∨ j = 3 * k + 2 := by omega
          rcases hcase with rfl | rfl | rfl
          · rw [← hdkSz]; exact ⟨hS1.1, hS1.2.1⟩
          · have hIdx : step1.2.size = d.size + (3 * k + 1) := by rw [hG1B.2.2.2.1, hdkSz]; omega
            rw [← hIdx]; exact ⟨hS2.1, hS2.2.1⟩
          · have hIdx : step2.2.size = d.size + (3 * k + 2) := by
              rw [hG2B.2.2.2.1, hG1B.2.2.2.1, hdkSz]; omega
            rw [← hIdx]; exact ⟨hS3.1, hS3.2.1⟩
      · intro i hi
        change IsBitInt (wireVal w V ((acc.push step3.1.2)[i]!)) ∧
               wireVal w V ((acc.push step3.1.2)[i]!) = _
        by_cases hik : i < k
        · rw [array_push_getElem!_lt acc step3.1.2 i (by omega)]
          exact hPrevOut i hik
        · have hieq : i = k := by omega
          subst hieq
          rw [← haccSz, array_push_getElem!_eq, haccSz]
          refine ⟨hS3.2.2.2.1, ?_⟩
          have hValR := hS3.2.2.2.2.2.1
          have hValA := hS1.2.2.2
          have hValB := hS2.2.2.2.2.1
          simp only [wireSum] at hValB hValR
          rw [hValR, Int.add_zero, hValA, hValB, Int.add_zero,
              mux_mod2_eq _ _ _ hsBit hx0Bit hx1Bit]
          rcases hsBit with hs0 | hs1
          · rw [hs0]; simp
          · rw [hs1]; simp)
  obtain ⟨hPre, ⟨_, hd'Sz, hnextSz, hnextSc⟩, hSem⟩ := hInv
  refine ⟨hPre, hd'Sz, hnextSz, hnextSc, ?_⟩
  intro D w hPreD hAmb hsBit hxsBits
  exact hSem D w hPreD hAmb ⟨hsBit, hxsBits⟩

/-- Soundness of `lookupOp`: 8-layer 256-to-1 binary mux tree (`8 + 256 + 765 = 1,029` rows)
    forcing `wireVal w V selected = w[d.size + 8 + addrVal]!` on any boolean `(w, V)`. -/
theorem lookup_sound (d : Cone.Dag) (hdLt : d.size + 1029 ≤ 32767) :
    let res := lookupOp.run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 1029 ∧ RealWire res.2.size res.1 ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      let addrVal := listBitsToNat ((List.range 8).map (fun i => w[d.size + i]!))
      addrVal < 256 ∧
      (∀ j < 1029, IsBitInt w[d.size + j]! ∧ IsBitInt V[d.size + j]!) ∧
      IsBitInt (wireVal w V res.1) ∧
      wireVal w V res.1 = w[d.size + 8 + addrVal]!) := by
  obtain ⟨addrRes, hAddrEq⟩ : ∃ p, (Cone.inputs 8).run d = p := ⟨_, rfl⟩
  have hInAddr := inputs_sound 8 d
  dsimp only at hInAddr; rw [hAddrEq] at hInAddr
  obtain ⟨tblRes, hTblEq⟩ : ∃ p, (Cone.inputs 256).run addrRes.2 = p := ⟨_, rfl⟩
  have hInTbl := inputs_sound 256 addrRes.2
  dsimp only at hInTbl; rw [hTblEq] at hInTbl
  have hAddrSz : addrRes.1.size = 8 := hInAddr.2.2.1
  have hTblSz : tblRes.1.size = 256 := hInTbl.2.2.1
  have hdTblSz : tblRes.2.size = d.size + 264 := by
    have h1 : addrRes.2.size = d.size + 8 := hInAddr.2.1
    have h2 : tblRes.2.size = addrRes.2.size + 256 := hInTbl.2.1
    omega
  let loopAct := forIn (m := Cone.Build) (List.range' 0 8 1) tblRes.1 fun lvl xs => do
    let next ← lookupLayerLoop addrRes.1[lvl]! xs
    pure (ForInStep.yield next)
  obtain ⟨loopRes, hLoopEq⟩ : ∃ p, loopAct.run tblRes.2 = p := ⟨_, rfl⟩
  have hForEq :
      (forIn (m := Cone.Build) addrRes.1 tblRes.1 fun s xs => do
        let next ← forIn (m := Cone.Build) [:xs.size / 2] (#[] : Cone.Word) fun i next => do
          let (a, _) ← gateOp [(Cone.unitWire, 1), (s, -1), (xs[2 * i]!, 1)]
          let (b, _) ← gateOp (plusOp [s, xs[2 * i + 1]!])
          let (_, r) ← gateOp (plusOp [a, b])
          pure (ForInStep.yield (next.push r))
        pure (ForInStep.yield next)) = loopAct := by
    dsimp only [loopAct, lookupLayerLoop]
    rw [forIn_array_eq_range', hAddrSz]
  have hRunEq : lookupOp.run d = (loopRes.1[0]!, loopRes.2) := by
    unfold lookupOp
    simp only [build_run_bind, build_run_pure]
    rw [hAddrEq, hTblEq, hForEq, hLoopEq]
  let Str : Nat → Cone.Word → Cone.Dag → Prop := fun lvl xs dl =>
    lvl ≤ 8 ∧ IsPrefix tblRes.2 dl ∧
    dl.size = d.size + 264 + 3 * (256 - 2 ^ (8 - lvl)) ∧
    xs.size = 2 ^ (8 - lvl) ∧
    ∀ i < 2 ^ (8 - lvl), RealWire dl.size xs[i]!
  let Sem : Cone.Dag → Array Int → Nat → Cone.Word → Cone.Dag → Prop :=
    fun D w lvl xs _ =>
      let V := Cone.evaluate D w 1
      ((∀ i < 8, IsBitInt (wireVal w V addrRes.1[i]!)) ∧
       (∀ j < 256, IsBitInt (wireVal w V tblRes.1[j]!))) →
      (∀ j < 3 * (256 - 2 ^ (8 - lvl)),
        IsBitInt w[d.size + 264 + j]! ∧ IsBitInt V[d.size + 264 + j]!) ∧
      (∀ i < 2 ^ (8 - lvl),
        IsBitInt (wireVal w V xs[i]!) ∧
        wireVal w V xs[i]! =
          wireVal w V tblRes.1[i * 2 ^ lvl + wordPrefixVal w V addrRes.1 lvl]!)
  have hPowSplit : ∀ lvl < 8,
      2 ^ (8 - lvl) = 2 * 2 ^ (8 - (lvl + 1)) ∧
      1 ≤ 2 ^ (8 - (lvl + 1)) ∧ 2 ^ (8 - (lvl + 1)) ≤ 128 := by
    intro lvl hlvl
    rcases (show lvl = 0 ∨ lvl = 1 ∨ lvl = 2 ∨ lvl = 3 ∨ lvl = 4 ∨ lvl = 5 ∨ lvl = 6 ∨ lvl = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hLoop := build_forIn_range_zero_inv 8 tblRes.1
    (fun lvl xs => lookupLayerLoop addrRes.1[lvl]! xs)
    Str Sem tblRes.2
    ⟨by decide, IsPrefix.refl _, by rw [hdTblSz], hTblSz, fun i hi =>
      RealWire.mono (hInTbl.2.2.2.1 i hi).2 (Nat.le_refl _)⟩
    (fun lvl hlvl xs dl ⟨_, hPreDl, hdlSz, hxsSz, hxsSc⟩ => by
      obtain ⟨hTwoM, hMpos, hMle⟩ := hPowSplit lvl hlvl
      let m := 2 ^ (8 - (lvl + 1))
      have hsSc : RealWire dl.size addrRes.1[lvl]! :=
        RealWire.mono (hInAddr.2.2.2.1 lvl hlvl).2 (Nat.le_trans hInTbl.1.1 hPreDl.1)
      have hLay := lookup_layer_sound addrRes.1[lvl]! xs m (hxsSz.trans hTwoM) dl
        (by rw [hdlSz, hTwoM]; dsimp only [m] at hMpos hMle ⊢; omega) hsSc
        (fun j hj => hxsSc j (by omega))
      refine ⟨hLay.1, by omega, IsPrefix.trans hPreDl hLay.1, ?_, hLay.2.2.1, hLay.2.2.2.1⟩
      rw [hLay.2.1, hdlSz, hTwoM]
      dsimp only [m] at hMpos hMle ⊢
      omega)
    (fun _ _ _ _ ⟨_, hTblBits⟩ =>
      ⟨fun _ h => by simp at h,
       fun i hi => ⟨hTblBits i hi, by simp [wordPrefixVal, listBitsToNat]⟩⟩)
    (fun D w hAmb lvl hlvl xs dl ⟨_, hPreDl, hdlSz, hxsSz, hxsSc⟩ hSemL hPreD ⟨hAddrBits, hTblBits⟩ => by
      obtain ⟨hPrevWV, hPrevXs⟩ := hSemL ⟨hAddrBits, hTblBits⟩
      obtain ⟨hTwoM, hMpos, hMle⟩ := hPowSplit lvl hlvl
      let m := 2 ^ (8 - (lvl + 1))
      have hsSc : RealWire dl.size addrRes.1[lvl]! :=
        RealWire.mono (hInAddr.2.2.2.1 lvl hlvl).2 (Nat.le_trans hInTbl.1.1 hPreDl.1)
      have hLay := (lookup_layer_sound addrRes.1[lvl]! xs m (hxsSz.trans hTwoM) dl
        (by rw [hdlSz, hTwoM]; dsimp only [m] at hMpos hMle ⊢; omega) hsSc
        (fun j hj => hxsSc j (by omega))).2.2.2.2
        D w hPreD hAmb (hAddrBits lvl hlvl) (fun j hj => (hPrevXs j (by omega)).1)
      obtain ⟨hStepWV, hStepNext⟩ := hLay
      refine ⟨?_, ?_⟩
      · intro j hj
        by_cases hjOld : j < 3 * (256 - 2 ^ (8 - lvl))
        · exact hPrevWV j hjOld
        · have hjSub : j - 3 * (256 - 2 ^ (8 - lvl)) < 3 * m := by
            dsimp only [m] at hTwoM hMpos hMle ⊢; omega
          have h := hStepWV (j - 3 * (256 - 2 ^ (8 - lvl))) hjSub
          rw [hdlSz] at h
          have hIdxEq : d.size + 264 + 3 * (256 - 2 ^ (8 - lvl)) +
                        (j - 3 * (256 - 2 ^ (8 - lvl))) = d.size + 264 + j := by omega
          rwa [hIdxEq] at h
      · intro i hi
        obtain ⟨hBitNext, hEqNext⟩ := hStepNext i hi
        refine ⟨hBitNext, ?_⟩
        let sBit := (wireVal w (Cone.evaluate D w 1) addrRes.1[lvl]!).toNat
        have hsLe : sBit ≤ 1 := isBitInt_toNat_lt_two (hAddrBits lvl hlvl)
        have hIdxLt : 2 * i + sBit < 2 ^ (8 - lvl) := by
          have : 2 * i + sBit < 2 * m := by omega
          omega
        rw [hEqNext, (hPrevXs (2 * i + sBit) hIdxLt).2, wordPrefixVal_succ]
        have hArith : (2 * i + sBit) * 2 ^ lvl + wordPrefixVal w (Cone.evaluate D w 1) addrRes.1 lvl =
                      i * 2 ^ (lvl + 1) +
                      (wordPrefixVal w (Cone.evaluate D w 1) addrRes.1 lvl + sBit * 2 ^ lvl) := by
          rw [Nat.pow_succ, Nat.add_mul, ← Nat.mul_assoc i (2 ^ lvl) 2,
              Nat.mul_comm (i * 2 ^ lvl) 2, Nat.mul_assoc 2 i (2 ^ lvl)]
          omega
        rw [hArith])
  intro res
  suffices ∀ (p : Nat × Cone.Dag), p = (loopRes.1[0]!, loopRes.2) →
      (IsPrefix d p.2 ∧ p.2.size = d.size + 1029 ∧ RealWire p.2.size p.1 ∧
       (∀ D w, IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         let addrVal := listBitsToNat ((List.range 8).map (fun i => w[d.size + i]!))
         addrVal < 256 ∧
         (∀ j < 1029, IsBitInt w[d.size + j]! ∧ IsBitInt V[d.size + j]!) ∧
         IsBitInt (wireVal w V p.1) ∧
         wireVal w V p.1 = w[d.size + 8 + addrVal]!)) from
    this res hRunEq
  rintro _ rfl
  dsimp only [loopAct] at hLoopEq
  rw [hLoopEq] at hLoop
  obtain ⟨hPreLoop, ⟨_, _, hd'Sz, hxs8Sz, hxs8Sc⟩, hSemLoop⟩ := hLoop
  have hPreTotal : IsPrefix d loopRes.2 :=
    IsPrefix.trans hInAddr.1 (IsPrefix.trans hInTbl.1 hPreLoop)
  have hd'SzSimp : d.size + 264 + 3 * (256 - 2 ^ (8 - 8)) = d.size + 1029 := by omega
  rw [hd'SzSimp] at hd'Sz
  refine ⟨hPreTotal, hd'Sz, hxs8Sc 0 (by decide), ?_⟩
  intro D w hPreD hAmb
  have hPreTblD : IsPrefix tblRes.2 D := IsPrefix.trans hPreLoop hPreD
  have hPreAddrD : IsPrefix addrRes.2 D := IsPrefix.trans hInTbl.1 hPreTblD
  have hAddrLeM : addrRes.2.size ≤ SPLIFF_M :=
    Nat.le_of_lt (show addrRes.2.size < 32768 by rw [hInAddr.2.1]; omega)
  have hTblLeM : tblRes.2.size ≤ SPLIFF_M :=
    Nat.le_of_lt (show tblRes.2.size < 32768 by rw [hdTblSz]; omega)
  have hAddrS := hInAddr.2.2.2.2 D w hAddrLeM hPreAddrD hAmb
  have hTblS := hInTbl.2.2.2.2 D w hTblLeM hPreTblD hAmb
  obtain ⟨hMuxWV, hMuxSel⟩ := hSemLoop D w hPreD hAmb
    ⟨fun i hi => (hAddrS.1 i hi).2.2.2, fun j hj => (hTblS.1 j hj).2.2.2⟩
  have hAddrValEq : wordPrefixVal w (Cone.evaluate D w 1) addrRes.1 8 =
                    listBitsToNat ((List.range 8).map (fun i => w[d.size + i]!)) := by
    have h1 := wordPrefixVal_full w (Cone.evaluate D w 1) addrRes.1
    rw [hAddrSz] at h1
    exact h1.trans hAddrS.2
  have hAddrLt : listBitsToNat ((List.range 8).map (fun i => w[d.size + i]!)) < 256 := by
    rw [← hAddrS.2]
    have := wordVal_lt w (Cone.evaluate D w 1) addrRes.1 (fun i hi => (hAddrS.1 i (by omega)).2.2.2)
    rwa [hAddrSz] at this
  obtain ⟨hSelBit, hSelEq⟩ := hMuxSel 0 (by decide)
  rw [Nat.zero_mul, Nat.zero_add, hAddrValEq] at hSelEq
  rw [(hTblS.1 _ hAddrLt).1, hInAddr.2.1] at hSelEq
  refine ⟨hAddrLt, ?_, hSelBit, hSelEq⟩
  intro j hj
  by_cases hj8 : j < 8
  · exact ⟨(hAddrS.1 j hj8).2.2.1, by rw [(hAddrS.1 j hj8).2.1]; exact (hAddrS.1 j hj8).2.2.1⟩
  · by_cases hj264 : j < 264
    · have hSub := hTblS.1 (j - 8) (by omega)
      rw [hInAddr.2.1] at hSub
      have hIdx : d.size + 8 + (j - 8) = d.size + j := by omega
      rw [hIdx] at hSub
      exact ⟨hSub.2.2.1, by rw [hSub.2.1]; exact hSub.2.2.1⟩
    · have hSub := hMuxWV (j - 264) (by omega)
      have hIdx : d.size + 264 + (j - 264) = d.size + j := by omega
      rwa [hIdx] at hSub

/-- Policy table lookup specialization matching `SpliffTrace.column`: when the 256
    table inputs encode `Policy.bit table idx`, `lookupOp` outputs `Policy.bit table addrVal`. -/
theorem lookup_policy_bit_sound (d : Cone.Dag) (hdLt : d.size + 1029 ≤ 32767)
    (D : Cone.Dag) (w : Array Int) (table : ByteArray)
    (hPreD : IsPrefix (lookupOp.run d).2 D) (hAmb : AmbientBool D w)
    (hTblLoad : ∀ idx < 256, w[d.size + 8 + idx]! = Int.ofNat (Policy.bit table idx)) :
    wireVal w (Cone.evaluate D w 1) (lookupOp.run d).1 =
    Int.ofNat (Policy.bit table (listBitsToNat ((List.range 8).map (fun i => w[d.size + i]!)))) := by
  have hL := (lookup_sound d hdLt).2.2.2 D w hPreD hAmb
  rw [hL.2.2.2, hTblLoad _ hL.1]

private def mulRowLoop (x : Nat) (y acc out : Cone.Word) :
    Cone.Build (Cone.Word × Nat × Cone.Word) :=
  forIn (m := Cone.Build) [:64] (out, Cone.noWire, (#[] : Cone.Word))
    fun j st => do
      let (p, _) ← gateOp (plusOp [x, y[j]!])
      let (q, r) ← gateOp (plusOp [p, acc[j]!, st.2.1])
      if j == 0 then
        pure (ForInStep.yield (st.1.push r, q, st.2.2))
      else
        pure (ForInStep.yield (st.1, q, st.2.2.push r))

/-- Single 64-bit inner schoolbook MAC row of `mulTileOp` (matching Lean's `do` mutable-state
    tuple `(out, high, next)`): computes `out' = out.push r₀` and `acc' = next.push high`. -/
private theorem mulTile_row_sound (x : Nat) (y acc out : Cone.Word)
    (hySz : y.size = 64) (haccSz : acc.size = 64)
    (d : Cone.Dag) (hdLt : d.size + 128 ≤ 32767)
    (hxSc : RealWire d.size x)
    (hySc : ∀ j < 64, RealWire d.size y[j]!)
    (haccSc : ∀ j < 64, RealWire d.size acc[j]!)
    (houtSc : ∀ i < out.size, RealWire d.size out[i]!) :
    let res := (mulRowLoop x y acc out).run d
    let out' := res.1.1
    let acc' := res.1.2.2.push res.1.2.1
    IsPrefix d res.2 ∧ res.2.size = d.size + 128 ∧
    out'.size = out.size + 1 ∧ acc'.size = 64 ∧
    (∀ i < out'.size, RealWire res.2.size out'[i]!) ∧
    (∀ j < 64, RealWire res.2.size acc'[j]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      IsBitInt (wireVal w V x) →
      (∀ j < 64, IsBitInt (wireVal w V y[j]!)) →
      (∀ j < 64, IsBitInt (wireVal w V acc[j]!)) →
      (∀ i < out.size, IsBitInt (wireVal w V out[i]!)) →
      (∀ t < 128, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ i < out'.size, IsBitInt (wireVal w V out'[i]!)) ∧
      (∀ j < 64, IsBitInt (wireVal w V acc'[j]!)) ∧
      wordVal w V out' + wordVal w V acc' * 2 ^ (out.size + 1) =
        wordVal w V out +
        ((wireVal w V x).toNat * wordVal w V y + wordVal w V acc) * 2 ^ out.size) := by
  unfold mulRowLoop
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hR : [:64].size = 64 := by simp
  rw [hR]
  let rowStep : Nat → (Cone.Word × Nat × Cone.Word) → Cone.Build (Cone.Word × Nat × Cone.Word) :=
    fun j st => do
      let (p, _) ← gateOp (plusOp [x, y[j]!])
      let (q, r) ← gateOp (plusOp [p, acc[j]!, st.2.1])
      pure (if j == 0 then (st.1.push r, q, st.2.2) else (st.1, q, st.2.2.push r))
  have hBodyEq :
      (fun j (st : Cone.Word × Nat × Cone.Word) => do
        let (p, _) ← gateOp (plusOp [x, y[j]!])
        let (q, r) ← gateOp (plusOp [p, acc[j]!, st.2.1])
        if j == 0 then
          pure (ForInStep.yield (st.1.push r, q, st.2.2))
        else
          pure (ForInStep.yield (st.1, q, st.2.2.push r))) =
      (fun j st => do let st' ← rowStep j st; pure (ForInStep.yield st')) := by
    funext j st
    dsimp only [rowStep]
    by_cases hj0 : j == 0 <;> simp [hj0]
  rw [hBodyEq]
  let Str : Nat → (Cone.Word × Nat × Cone.Word) → Cone.Dag → Prop := fun k st dk =>
    IsPrefix d dk ∧ dk.size = d.size + 2 * k ∧
    ScopedWire dk.size st.2.1 ∧
    (k > 0 → RealWire dk.size st.2.1) ∧
    st.2.2.size = k - 1 ∧
    st.1.size = (if k = 0 then out.size else out.size + 1) ∧
    (∀ j < st.2.2.size, RealWire dk.size st.2.2[j]!) ∧
    (∀ i < st.1.size, RealWire dk.size st.1[i]!)
  let Sem : Cone.Dag → Array Int → Nat → (Cone.Word × Nat × Cone.Word) → Cone.Dag → Prop :=
    fun D w k st _ =>
      (IsBitInt (wireVal w (Cone.evaluate D w 1) x) ∧
       (∀ j < 64, IsBitInt (wireVal w (Cone.evaluate D w 1) y[j]!)) ∧
       (∀ j < 64, IsBitInt (wireVal w (Cone.evaluate D w 1) acc[j]!)) ∧
       (∀ i < out.size, IsBitInt (wireVal w (Cone.evaluate D w 1) out[i]!))) →
      IsBitInt (wireVal w (Cone.evaluate D w 1) st.2.1) ∧
      (∀ t < 2 * k, IsBitInt w[d.size + t]! ∧ IsBitInt (Cone.evaluate D w 1)[d.size + t]!) ∧
      (∀ j < st.2.2.size, IsBitInt (wireVal w (Cone.evaluate D w 1) st.2.2[j]!)) ∧
      (∀ i < st.1.size, IsBitInt (wireVal w (Cone.evaluate D w 1) st.1[i]!)) ∧
      wordVal w (Cone.evaluate D w 1) st.1 +
        (wordVal w (Cone.evaluate D w 1) st.2.2 * 2 +
          (wireVal w (Cone.evaluate D w 1) st.2.1).toNat * 2 ^ k) * 2 ^ out.size =
        wordVal w (Cone.evaluate D w 1) out +
        ((wireVal w (Cone.evaluate D w 1) x).toNat * wordPrefixVal w (Cone.evaluate D w 1) y k +
          wordPrefixVal w (Cone.evaluate D w 1) acc k) * 2 ^ out.size
  have hInv := build_forIn_range_zero_inv 64 (out, Cone.noWire, (#[] : Cone.Word))
    rowStep Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, Or.inr (Or.inl rfl), fun h => by omega,
     rfl, rfl, fun _ h => by simp at h, houtSc⟩
    (fun k hk st dk ⟨hPreDk, hdkSz, _, _, hNextSz, hOutCurSz, hNextSc, hOutCurSc⟩ => by
      simp only [rowStep, build_run_bind, build_run_pure]
      have hG1 := gateOp_plus_sound [x, y[k]!] dk (by omega)
      let s1 := (gateOp (plusOp [x, y[k]!])).run dk
      have hG2 := gateOp_plus_sound [s1.1.1, acc[k]!, st.2.1] s1.2 (by rw [hG1.2.2.2.1]; omega)
      let s2 := (gateOp (plusOp [s1.1.1, acc[k]!, st.2.1])).run s1.2
      have hPreStep : IsPrefix dk s2.2 := IsPrefix.trans hG1.2.2.1 hG2.2.2.1
      refine ⟨hPreStep, IsPrefix.trans hPreDk hPreStep, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change s2.2.size = d.size + 2 * (k + 1)
        rw [hG2.2.2.2.1, hG1.2.2.2.1, hdkSz]; omega
      · by_cases hk0 : k = 0
        · have hbf0 : (k == 0) = true := beq_iff_eq.mpr hk0
          simp only [hbf0, ite_true]
          exact hG2.2.2.2.2.1.toScoped
        · have hbf : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
          simp only [hbf, Bool.false_eq_true, ite_false]
          exact hG2.2.2.2.2.1.toScoped
      · intro _
        by_cases hk0 : k = 0
        · have hbf0 : (k == 0) = true := beq_iff_eq.mpr hk0
          simp only [hbf0, ite_true]
          exact hG2.2.2.2.2.1
        · have hbf : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
          simp only [hbf, Bool.false_eq_true, ite_false]
          exact hG2.2.2.2.2.1
      · by_cases hk0 : k = 0 <;> simp [hk0, hNextSz] <;> omega
      · by_cases hk0 : k = 0 <;> simp [hk0, hOutCurSz]
      · by_cases hk0 : k = 0
        · subst hk0; simp [hNextSz]
        · have hbf : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
          simp only [hbf, Bool.false_eq_true, ite_false]
          intro j hj
          rw [Array.size_push] at hj
          by_cases hSub : j < st.2.2.size
          · rw [array_push_getElem!_lt st.2.2 s2.1.2 j hSub]
            exact RealWire.mono (hNextSc j hSub) hPreStep.1
          · have hjeq : j = st.2.2.size := by omega
            subst hjeq; rw [array_push_getElem!_eq]; exact hG2.2.2.2.2.2.1
      · by_cases hk0 : k = 0
        · subst hk0
          simp only [beq_self_eq_true, ite_true]
          intro i hi
          rw [Array.size_push] at hi
          by_cases hSub : i < st.1.size
          · rw [array_push_getElem!_lt st.1 s2.1.2 i hSub]
            exact RealWire.mono (hOutCurSc i hSub) hPreStep.1
          · have hieq : i = st.1.size := by omega
            subst hieq; rw [array_push_getElem!_eq]; exact hG2.2.2.2.2.2.1
        · have hbf : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
          simp only [hbf, Bool.false_eq_true, ite_false]
          intro i hi; exact RealWire.mono (hOutCurSc i hi) hPreStep.1)
    (fun _ _ _ _ ⟨_, _, _, houtBits⟩ =>
      ⟨by rw [wireVal_noWire]; exact isBitInt_zero, fun _ h => by omega,
       fun _ h => by simp at h, houtBits,
       by simp [wireVal_noWire, listBitsToNat, wordVal, wordPrefixVal]⟩)
    (fun D w hAmb k hk st dk ⟨hPreDk, hdkSz, hHighSc, _, hNextSz, hOutCurSz, _, _⟩ hSemK hPreD => by
      simp only [rowStep, build_run_bind, build_run_pure] at hPreD ⊢
      intro hIn
      obtain ⟨hHighBit, hPrevWV, hNextBits, hOutCurBits, hPrevEq⟩ := hSemK hIn
      obtain ⟨hxBit, hyBits, haccBits, _⟩ := hIn
      obtain ⟨s1, hs1Eq⟩ : ∃ p, (gateOp (plusOp [x, y[k]!])).run dk = p := ⟨_, rfl⟩
      have hG1B := gateOp_plus_sound [x, y[k]!] dk (by omega)
      dsimp only at hG1B; rw [hs1Eq] at hG1B hPreD ⊢
      obtain ⟨s2, hs2Eq⟩ : ∃ p, (gateOp (plusOp [s1.1.1, acc[k]!, st.2.1])).run s1.2 = p := ⟨_, rfl⟩
      have hG2B := gateOp_plus_sound [s1.1.1, acc[k]!, st.2.1] s1.2 (by rw [hG1B.2.2.2.1]; omega)
      dsimp only at hG2B; rw [hs2Eq] at hG2B hPreD ⊢
      have hPre1D : IsPrefix s1.2 D := IsPrefix.trans hG2B.2.2.1 hPreD
      have hSc1 : ∀ u ∈ [x, y[k]!], ScopedWire dk.size u := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ScopedWire.mono hxSc.toScoped hPreDk.1
        · exact ScopedWire.mono (hySc k hk).toScoped hPreDk.1
      have hykBit := hyBits k hk
      have hacckBit := haccBits k hk
      have hxBnd := isBitInt_bounds hxBit
      have hykBnd := isBitInt_bounds hykBit
      have hS1 := hG1B.2.2.2.2.2.2 D w hPre1D hAmb hSc1 (by simp only [wireSum]; omega)
      have hSc2 : ∀ u ∈ [s1.1.1, acc[k]!, st.2.1], ScopedWire s1.2.size u := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact hG1B.2.2.2.2.1.toScoped
        · exact ScopedWire.mono (haccSc k hk).toScoped (Nat.le_trans hPreDk.1 hG1B.2.2.1.1)
        · exact ScopedWire.mono hHighSc hG1B.2.2.1.1
      have hpBnd := isBitInt_bounds hS1.2.2.1
      have hacckBnd := isBitInt_bounds hacckBit
      have hhBnd := isBitInt_bounds hHighBit
      have hS2 := hG2B.2.2.2.2.2.2 D w hPreD hAmb hSc2 (by simp only [wireSum]; omega)
      have hAndNat : (wireVal w (Cone.evaluate D w 1) s1.1.1).toNat =
                     (wireVal w (Cone.evaluate D w 1) x).toNat *
                     (wireVal w (Cone.evaluate D w 1) y[k]!).toNat := by
        have hDiv := hS1.2.2.2.2.1
        simp only [wireSum, Int.add_zero] at hDiv
        rw [hDiv]
        exact and_div2_toNat _ _ hxBit hykBit
      have hFA : 2 * (wireVal w (Cone.evaluate D w 1) s2.1.1).toNat +
                 (wireVal w (Cone.evaluate D w 1) s2.1.2).toNat =
                 (wireVal w (Cone.evaluate D w 1) x).toNat *
                 (wireVal w (Cone.evaluate D w 1) y[k]!).toNat +
                 (wireVal w (Cone.evaluate D w 1) acc[k]!).toNat +
                 (wireVal w (Cone.evaluate D w 1) st.2.1).toNat := by
        have hLin := hS2.2.2.2.2.2.2
        simp only [wireSum] at hLin
        have := isBitInt_ofNat_toNat hS2.2.2.1
        have := isBitInt_ofNat_toNat hS2.2.2.2.1
        have := isBitInt_ofNat_toNat hS1.2.2.1
        have := isBitInt_ofNat_toNat hacckBit
        have := isBitInt_ofNat_toNat hHighBit
        rw [← hAndNat]
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · by_cases hk0 : k = 0
        · have hbf0 : (k == 0) = true := beq_iff_eq.mpr hk0
          simp only [hbf0, ite_true]; exact hS2.2.2.1
        · have hbf : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
          simp only [hbf, Bool.false_eq_true, ite_false]; exact hS2.2.2.1
      · intro t ht
        by_cases htOld : t < 2 * k
        · exact hPrevWV t htOld
        · have hcase : t = 2 * k ∨ t = 2 * k + 1 := by omega
          rcases hcase with rfl | rfl
          · rw [← hdkSz]; exact ⟨hS1.1, hS1.2.1⟩
          · have hIdx : s1.2.size = d.size + (2 * k + 1) := by rw [hG1B.2.2.2.1, hdkSz]; omega
            rw [← hIdx]; exact ⟨hS2.1, hS2.2.1⟩
      · by_cases hk0 : k = 0
        · have hbf0 : (k == 0) = true := beq_iff_eq.mpr hk0
          simp only [hbf0, ite_true]; exact hNextBits
        · have hbf : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
          simp only [hbf, Bool.false_eq_true, ite_false]
          intro j hj
          rw [Array.size_push] at hj
          by_cases hSub : j < st.2.2.size
          · rw [array_push_getElem!_lt st.2.2 s2.1.2 j hSub]; exact hNextBits j hSub
          · have hjeq : j = st.2.2.size := by omega
            subst hjeq; rw [array_push_getElem!_eq]; exact hS2.2.2.2.1
      · by_cases hk0 : k = 0
        · have hbf0 : (k == 0) = true := beq_iff_eq.mpr hk0
          simp only [hbf0, ite_true]
          intro i hi
          rw [Array.size_push] at hi
          by_cases hSub : i < st.1.size
          · rw [array_push_getElem!_lt st.1 s2.1.2 i hSub]; exact hOutCurBits i hSub
          · have hieq : i = st.1.size := by omega
            subst hieq; rw [array_push_getElem!_eq]; exact hS2.2.2.2.1
        · have hbf : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
          simp only [hbf, Bool.false_eq_true, ite_false]; exact hOutCurBits
      · rw [wordPrefixVal_succ, wordPrefixVal_succ]
        by_cases hk0 : k = 0
        · have hbf0 : (k == 0) = true := beq_iff_eq.mpr hk0
          have hOut0 : st.1.size = out.size := by simpa [hk0] using hOutCurSz
          have hNext0 : wordVal w (Cone.evaluate D w 1) st.2.2 = 0 := by
            cases hList : st.2.2.toList with
            | nil => unfold wordVal; rw [hList]; rfl
            | cons _ _ =>
              have := congrArg List.length hList
              simp [hNextSz, hk0] at this
          simp only [hbf0, ite_true]
          rw [wordVal_push, hOut0, hNext0, hk0]
          rw [hk0, hNext0] at hPrevEq
          rw [hk0] at hFA
          simp only [wordPrefixVal_zero, Nat.mul_zero, Nat.zero_mul, Nat.zero_add,
            Nat.pow_zero, Nat.pow_one, Nat.mul_one] at hPrevEq ⊢
          have hMul := congrArg (· * 2 ^ out.size) hFA
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_comm 2 _] at hMul
          rw [Nat.add_mul]
          omega
        · have hbf : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
          have hkPos : 1 ≤ k := by omega
          have hPowK : 2 ^ (k - 1) * 2 = 2 ^ k := by
            conv => rhs; rw [← Nat.sub_add_cancel hkPos, Nat.pow_succ]
          simp only [hbf, Bool.false_eq_true, ite_false]
          rw [wordVal_push, hNextSz, Nat.add_mul _ _ 2, Nat.mul_assoc _ (2 ^ (k - 1)) 2, hPowK,
              Nat.add_mul _ _ (2 ^ out.size), Nat.add_mul _ _ (2 ^ out.size)]
          rw [Nat.add_mul _ _ (2 ^ out.size), Nat.add_mul _ _ (2 ^ out.size)] at hPrevEq
          have hMulFA := congrArg (fun u => u * 2 ^ k * 2 ^ out.size) hFA
          have hPowSucc : 2 * (wireVal w (Cone.evaluate D w 1) s2.1.1).toNat * 2 ^ k =
                          (wireVal w (Cone.evaluate D w 1) s2.1.1).toNat * 2 ^ (k + 1) := by
            rw [Nat.mul_comm 2 _, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k), ← Nat.pow_succ]
          rw [Nat.add_mul, hPowSucc, Nat.add_mul, Nat.add_mul, Nat.add_mul,
              Nat.add_mul, Nat.add_mul] at hMulFA
          rw [Nat.mul_add ((wireVal w (Cone.evaluate D w 1) x).toNat),
              ← Nat.mul_assoc ((wireVal w (Cone.evaluate D w 1) x).toNat),
              Nat.add_mul, Nat.add_mul, Nat.add_mul]
          omega)
  obtain ⟨res, hResEq⟩ :
      ∃ p, (forIn (m := Cone.Build) (List.range' 0 64 1) (out, Cone.noWire, (#[] : Cone.Word))
        (fun j st => do let st' ← rowStep j st; pure (ForInStep.yield st'))).run d = p :=
    ⟨_, rfl⟩
  rw [hResEq] at hInv ⊢
  obtain ⟨hPre, ⟨_, hd'Sz, _, hHighReal, hNextSz, hOut'Sz, hNextSc, hOut'Sc⟩, hSem⟩ := hInv
  have hHighR := hHighReal (by decide)
  simp only [show (64 : Nat) = 0 ↔ False by decide, ite_false] at hOut'Sz
  refine ⟨hPre, hd'Sz, hOut'Sz, by simp [Array.size_push, hNextSz], hOut'Sc, ?_, ?_⟩
  · intro j hj
    by_cases hj63 : j < 63
    · rw [array_push_getElem!_lt _ _ j (by omega)]
      exact hNextSc j (by omega)
    · have hjeq : j = 63 := by omega
      subst hjeq
      have h63 : res.1.2.2.size = 63 := hNextSz
      rw [← h63, array_push_getElem!_eq]
      exact hHighR
  · intro D w hPreD hAmb hxBit hyBits haccBits houtBits
    obtain ⟨hHighBit, hWV, hNextBits, hOut'Bits, hEq64⟩ :=
      hSem D w hPreD hAmb ⟨hxBit, hyBits, haccBits, houtBits⟩
    rw [← hySz, wordPrefixVal_full, hySz, ← haccSz, wordPrefixVal_full, haccSz] at hEq64
    refine ⟨hWV, hOut'Bits, ?_, ?_⟩
    · intro j hj
      by_cases hj63 : j < 63
      · rw [array_push_getElem!_lt _ _ j (by omega)]
        exact hNextBits j (by omega)
      · have hjeq : j = 63 := by omega
        subst hjeq
        have h63 : res.1.2.2.size = 63 := hNextSz
        rw [← h63, array_push_getElem!_eq]
        exact hHighBit
    · have h63 : res.1.2.2.size = 63 := hNextSz
      have hPow64 : 2 ^ 63 * 2 = 2 ^ 64 := rfl
      rw [wordVal_push, h63, Nat.pow_succ 2 out.size, Nat.mul_comm (2 ^ out.size) 2,
          ← Nat.mul_assoc _ 2 (2 ^ out.size), Nat.add_mul _ _ 2,
          Nat.mul_assoc _ (2 ^ 63) 2, hPow64]
      exact hEq64

private theorem build_bind_pure_assoc {α β γ : Type}
    (m : Cone.Build α) (f : α → β) (g : β → Cone.Build γ) :
    (do let b ← (do let a ← m; pure (f a)); g b) = (do let a ← m; g (f a)) := rfl

set_option maxRecDepth 4096 in
/-- Soundness of `mulTileOp` (`16 + 64 + 64 + 2,048 = 2,192` rows):
    forces the 80-bit `ports.product` output word to equal `accVal + xSlice * yVal`
    over `ℕ` with zero wraparound. -/
theorem mulTile_sound (d : Cone.Dag) (hdLt : d.size + 2192 ≤ 32767) :
    let res := mulTileOp.run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 2192 ∧ res.1.size = 80 ∧
    (∀ i < 80, RealWire res.2.size res.1[i]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      let xSlice := listBitsToNat ((List.range 16).map (fun i => w[d.size + i]!))
      let yVal := listBitsToNat ((List.range 64).map (fun i => w[d.size + 16 + i]!))
      let accVal := listBitsToNat ((List.range 64).map (fun i => w[d.size + 80 + i]!))
      xSlice < 2 ^ 16 ∧ yVal < 2 ^ 64 ∧ accVal < 2 ^ 64 ∧
      (∀ t < 2192, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ i < 80, IsBitInt (wireVal w V res.1[i]!)) ∧
      wordVal w V res.1 = accVal + xSlice * yVal) := by
  obtain ⟨xRes, hXEq⟩ : ∃ p, (Cone.inputs 16).run d = p := ⟨_, rfl⟩
  have hInX := inputs_sound 16 d
  dsimp only at hInX; rw [hXEq] at hInX
  obtain ⟨yRes, hYEq⟩ : ∃ p, (Cone.inputs 64).run xRes.2 = p := ⟨_, rfl⟩
  have hInY := inputs_sound 64 xRes.2
  dsimp only at hInY; rw [hYEq] at hInY
  obtain ⟨accRes, hAccEq⟩ : ∃ p, (Cone.inputs 64).run yRes.2 = p := ⟨_, rfl⟩
  have hInAcc := inputs_sound 64 yRes.2
  dsimp only at hInAcc; rw [hAccEq] at hInAcc
  have hxSz : xRes.1.size = 16 := hInX.2.2.1
  have hySz : yRes.1.size = 64 := hInY.2.2.1
  have haccSz : accRes.1.size = 64 := hInAcc.2.2.1
  have hdAccSz : accRes.2.size = d.size + 144 := by
    have h1 : xRes.2.size = d.size + 16 := hInX.2.1
    have h2 : yRes.2.size = xRes.2.size + 64 := hInY.2.1
    have h3 : accRes.2.size = yRes.2.size + 64 := hInAcc.2.1
    omega
  let outerBody : Nat → (Cone.Word × Cone.Word) → Cone.Build (Cone.Word × Cone.Word) :=
    fun m st => do
      let inner ← mulRowLoop xRes.1[m]! yRes.1 st.1 st.2
      pure (inner.2.2.push inner.2.1, inner.1)
  let loopAct := forIn (m := Cone.Build) (List.range' 0 16 1) (accRes.1, (#[] : Cone.Word))
    fun m st => do let st' ← outerBody m st; pure (ForInStep.yield st')
  obtain ⟨finalRun, hFinalEq⟩ : ∃ p, loopAct.run accRes.2 = p := ⟨_, rfl⟩
  have hForMulEq :
      (forIn (m := Cone.Build) xRes.1 (accRes.1, (#[] : Cone.Word)) fun x st => do
        let inner ←
          forIn (m := Cone.Build) [:64] (st.2, Cone.noWire, (#[] : Cone.Word))
            fun j ist => do
              let (p, _) ← gateOp (plusOp [x, yRes.1[j]!])
              let (q, r) ← gateOp (plusOp [p, st.1[j]!, ist.2.1])
              if j == 0 then
                pure (ForInStep.yield (ist.1.push r, q, ist.2.2))
              else
                pure (ForInStep.yield (ist.1, q, ist.2.2.push r))
        pure (ForInStep.yield (inner.2.2.push inner.2.1, inner.1))) = loopAct := by
    dsimp only [loopAct, outerBody]
    rw [forIn_array_eq_range', hxSz]
    apply congrArg (forIn (m := Cone.Build) (List.range' 0 16 1) (accRes.1, (#[] : Cone.Word)))
    funext m st
    rw [build_bind_pure_assoc]
    rfl
  have hMulRunEq : mulTileOp.run d = (finalRun.1.2 ++ finalRun.1.1, finalRun.2) := by
    unfold mulTileOp
    simp only [build_run_bind, build_run_pure]
    rw [hXEq, hYEq, hAccEq, hForMulEq, hFinalEq]
  let Str : Nat → (Cone.Word × Cone.Word) → Cone.Dag → Prop := fun m st dm =>
    IsPrefix accRes.2 dm ∧ dm.size = d.size + 144 + 128 * m ∧
    st.1.size = 64 ∧ st.2.size = m ∧
    (∀ j < 64, RealWire dm.size st.1[j]!) ∧
    (∀ i < m, RealWire dm.size st.2[i]!)
  let Sem : Cone.Dag → Array Int → Nat → (Cone.Word × Cone.Word) → Cone.Dag → Prop :=
    fun D w m st _ =>
      ((∀ i < 16, IsBitInt (wireVal w (Cone.evaluate D w 1) xRes.1[i]!)) ∧
       (∀ j < 64, IsBitInt (wireVal w (Cone.evaluate D w 1) yRes.1[j]!)) ∧
       (∀ j < 64, IsBitInt (wireVal w (Cone.evaluate D w 1) accRes.1[j]!))) →
      (∀ t < 128 * m, IsBitInt w[d.size + 144 + t]! ∧ IsBitInt (Cone.evaluate D w 1)[d.size + 144 + t]!) ∧
      (∀ j < 64, IsBitInt (wireVal w (Cone.evaluate D w 1) st.1[j]!)) ∧
      (∀ i < m, IsBitInt (wireVal w (Cone.evaluate D w 1) st.2[i]!)) ∧
      wordVal w (Cone.evaluate D w 1) st.2 + wordVal w (Cone.evaluate D w 1) st.1 * 2 ^ m =
        wordVal w (Cone.evaluate D w 1) accRes.1 +
        wordPrefixVal w (Cone.evaluate D w 1) xRes.1 m * wordVal w (Cone.evaluate D w 1) yRes.1
  have hOuter := build_forIn_range_zero_inv 16 (accRes.1, (#[] : Cone.Word))
    outerBody Str Sem accRes.2
    ⟨IsPrefix.refl _, by rw [hdAccSz], haccSz, rfl,
     fun j hj => (hInAcc.2.2.2.1 j hj).2, fun _ h => by omega⟩
    (fun m hm st dm ⟨hPreDm, hdmSz, haccCurSz, houtCurSz, haccCurSc, houtCurSc⟩ => by
      simp only [outerBody, build_run_bind, build_run_pure]
      have hxSc : RealWire dm.size xRes.1[m]! :=
        RealWire.mono (hInX.2.2.2.1 m hm).2
          (Nat.le_trans hInY.1.1 (Nat.le_trans hInAcc.1.1 hPreDm.1))
      have hySc : ∀ j < 64, RealWire dm.size yRes.1[j]! := fun j hj =>
        RealWire.mono (hInY.2.2.2.1 j hj).2 (Nat.le_trans hInAcc.1.1 hPreDm.1)
      have hRow := mulTile_row_sound xRes.1[m]! yRes.1 st.1 st.2 hySz haccCurSz dm
        (by rw [hdmSz]; omega) hxSc hySc haccCurSc (by rw [houtCurSz]; exact houtCurSc)
      refine ⟨hRow.1, IsPrefix.trans hPreDm hRow.1, by rw [hRow.2.1, hdmSz]; omega,
              hRow.2.2.2.1, by rw [hRow.2.2.1, houtCurSz],
              hRow.2.2.2.2.2.1, ?_⟩
      intro i hi
      exact hRow.2.2.2.2.1 i (by rw [hRow.2.2.1, houtCurSz]; exact hi))
    (fun _ _ _ _ ⟨_, _, haccBits⟩ =>
      ⟨fun _ h => by omega, haccBits, fun _ h => by omega,
       by simp [listBitsToNat, wordVal, wordPrefixVal]⟩)
    (fun D w hAmb m hm st dm
         ⟨hPreDm, hdmSz, haccCurSz, houtCurSz, haccCurSc, houtCurSc⟩ hSemM hPreD => by
      simp only [outerBody, build_run_bind, build_run_pure] at hPreD ⊢
      intro hAllIn
      obtain ⟨hPrevWV, haccCurBits, houtCurBits, hPrevEq⟩ := hSemM hAllIn
      obtain ⟨hxBits, hyBits, _⟩ := hAllIn
      have hxSc : RealWire dm.size xRes.1[m]! :=
        RealWire.mono (hInX.2.2.2.1 m hm).2
          (Nat.le_trans hInY.1.1 (Nat.le_trans hInAcc.1.1 hPreDm.1))
      have hySc : ∀ j < 64, RealWire dm.size yRes.1[j]! := fun j hj =>
        RealWire.mono (hInY.2.2.2.1 j hj).2 (Nat.le_trans hInAcc.1.1 hPreDm.1)
      have hRow := mulTile_row_sound xRes.1[m]! yRes.1 st.1 st.2 hySz haccCurSz dm
        (by rw [hdmSz]; omega) hxSc hySc haccCurSc (by rw [houtCurSz]; exact houtCurSc)
      have hRowSem := hRow.2.2.2.2.2.2 D w hPreD hAmb (hxBits m hm) hyBits haccCurBits
        (by rw [houtCurSz]; exact houtCurBits)
      obtain ⟨hStepWV, houtNextBits, haccNextBits, hRowEq⟩ := hRowSem
      refine ⟨?_, haccNextBits, ?_, ?_⟩
      · intro t ht
        by_cases htOld : t < 128 * m
        · exact hPrevWV t htOld
        · have hSub := hStepWV (t - 128 * m) (by omega)
          rw [hdmSz] at hSub
          have hIdx : d.size + 144 + 128 * m + (t - 128 * m) = d.size + 144 + t := by omega
          rwa [hIdx] at hSub
      · intro i hi
        exact houtNextBits i (by rw [hRow.2.2.1, houtCurSz]; exact hi)
      · rw [houtCurSz] at hRowEq
        rw [hRowEq, wordPrefixVal_succ, Nat.add_mul, Nat.add_mul,
            Nat.mul_right_comm _ (2 ^ m) (wordVal w (Cone.evaluate D w 1) yRes.1)]
        omega)
  intro res
  suffices ∀ (p : Cone.Word × Cone.Dag), p = (finalRun.1.2 ++ finalRun.1.1, finalRun.2) →
      (IsPrefix d p.2 ∧ p.2.size = d.size + 2192 ∧ p.1.size = 80 ∧
       (∀ i < 80, RealWire p.2.size p.1[i]!) ∧
       (∀ D w, IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         let xSlice := listBitsToNat ((List.range 16).map (fun i => w[d.size + i]!))
         let yVal := listBitsToNat ((List.range 64).map (fun i => w[d.size + 16 + i]!))
         let accVal := listBitsToNat ((List.range 64).map (fun i => w[d.size + 80 + i]!))
         xSlice < 2 ^ 16 ∧ yVal < 2 ^ 64 ∧ accVal < 2 ^ 64 ∧
         (∀ t < 2192, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
         (∀ i < 80, IsBitInt (wireVal w V p.1[i]!)) ∧
         wordVal w V p.1 = accVal + xSlice * yVal)) from
    this res hMulRunEq
  rintro _ rfl
  dsimp only [loopAct] at hFinalEq
  rw [hFinalEq] at hOuter
  obtain ⟨hPreLoop, ⟨_, hd'Sz, haccFSz, houtFSz, haccFSc, houtFSc⟩, hSemLoop⟩ := hOuter
  change ∀ j < 64, RealWire finalRun.2.size finalRun.1.1[j]! at haccFSc
  change ∀ i < 16, RealWire finalRun.2.size finalRun.1.2[i]! at houtFSc
  have hPreTotal : IsPrefix d finalRun.2 :=
    IsPrefix.trans hInX.1 (IsPrefix.trans hInY.1 (IsPrefix.trans hInAcc.1 hPreLoop))
  have hd'Sz2192 : d.size + 144 + 128 * 16 = d.size + 2192 :=
    (Nat.add_assoc d.size 144 (128 * 16)).trans
      (congrArg (d.size + ·) (by decide : 144 + 128 * 16 = 2192))
  rw [hd'Sz2192] at hd'Sz
  have hProdSz : (finalRun.1.2 ++ finalRun.1.1).size = 80 := by
    rw [Array.size_append, houtFSz, haccFSz]
  refine ⟨hPreTotal, hd'Sz, hProdSz, ?_, ?_⟩
  · intro i hi
    by_cases hi16 : i < 16
    · have hLt : i < finalRun.1.2.size := by omega
      rw [getElem!_pos (finalRun.1.2 ++ finalRun.1.1) i (by omega),
          Array.getElem_append_left hLt, ← getElem!_pos finalRun.1.2 i hLt]
      exact houtFSc i hi16
    · have hSub : i - 16 < finalRun.1.1.size := by omega
      have hGe : finalRun.1.2.size ≤ i := by omega
      rw [getElem!_pos (finalRun.1.2 ++ finalRun.1.1) i (by omega),
          Array.getElem_append_right hGe]
      simp only [houtFSz]
      rw [← getElem!_pos finalRun.1.1 (i - 16) hSub]
      exact haccFSc (i - 16) (by omega)
  · intro D w hPreD hAmb
    have hPreAccD : IsPrefix accRes.2 D := IsPrefix.trans hPreLoop hPreD
    have hPreYD : IsPrefix yRes.2 D := IsPrefix.trans hInAcc.1 hPreAccD
    have hPreXD : IsPrefix xRes.2 D := IsPrefix.trans hInY.1 hPreYD
    have hxLeM : xRes.2.size ≤ SPLIFF_M :=
      Nat.le_of_lt (show xRes.2.size < 32768 by rw [hInX.2.1]; omega)
    have hyLeM : yRes.2.size ≤ SPLIFF_M :=
      Nat.le_of_lt (show yRes.2.size < 32768 by have h1 := hInX.2.1; have h2 := hInY.2.1; omega)
    have haccLeM : accRes.2.size ≤ SPLIFF_M :=
      Nat.le_of_lt (show accRes.2.size < 32768 by rw [hdAccSz]; omega)
    have hXS := hInX.2.2.2.2 D w hxLeM hPreXD hAmb
    have hYS := hInY.2.2.2.2 D w hyLeM hPreYD hAmb
    have hAccS := hInAcc.2.2.2.2 D w haccLeM hPreAccD hAmb
    obtain ⟨hGateWV, haccFBits, houtFBits, hFinalEq⟩ := hSemLoop D w hPreD hAmb
      ⟨fun i hi => (hXS.1 i hi).2.2.2,
       fun j hj => (hYS.1 j hj).2.2.2,
       fun j hj => (hAccS.1 j hj).2.2.2⟩
    have hXW : wordPrefixVal w (Cone.evaluate D w 1) xRes.1 16 =
               wordVal w (Cone.evaluate D w 1) xRes.1 := by
      have h1 := wordPrefixVal_full w (Cone.evaluate D w 1) xRes.1
      rwa [hxSz] at h1
    rw [hXW] at hFinalEq
    have hxLt : wordVal w (Cone.evaluate D w 1) xRes.1 < 2 ^ 16 := by
      rw [← hxSz]; exact wordVal_lt w _ xRes.1 (fun i hi => (hXS.1 i (by omega)).2.2.2)
    have hyLt : wordVal w (Cone.evaluate D w 1) yRes.1 < 2 ^ 64 := by
      rw [← hySz]; exact wordVal_lt w _ yRes.1 (fun i hi => (hYS.1 i (by omega)).2.2.2)
    have haccLt : wordVal w (Cone.evaluate D w 1) accRes.1 < 2 ^ 64 := by
      rw [← haccSz]; exact wordVal_lt w _ accRes.1 (fun i hi => (hAccS.1 i (by omega)).2.2.2)
    have hyValEq : wordVal w (Cone.evaluate D w 1) yRes.1 =
                   listBitsToNat ((List.range 64).map (fun i => w[d.size + 16 + i]!)) := by
      rw [hYS.2, hInX.2.1]
    have haccValEq : wordVal w (Cone.evaluate D w 1) accRes.1 =
                     listBitsToNat ((List.range 64).map (fun i => w[d.size + 80 + i]!)) := by
      rw [hAccS.2, hInY.2.1, hInX.2.1]
    rw [hXS.2] at hxLt hFinalEq
    rw [hyValEq] at hyLt hFinalEq
    rw [haccValEq] at haccLt hFinalEq
    refine ⟨hxLt, hyLt, haccLt, ?_, ?_, ?_⟩
    · intro t ht
      by_cases ht16 : t < 16
      · exact ⟨(hXS.1 t ht16).2.2.1, by rw [(hXS.1 t ht16).2.1]; exact (hXS.1 t ht16).2.2.1⟩
      · by_cases ht80 : t < 80
        · have hSub := hYS.1 (t - 16) (by omega)
          rw [hInX.2.1] at hSub
          have hIdx : d.size + 16 + (t - 16) = d.size + t := by omega
          rw [hIdx] at hSub
          exact ⟨hSub.2.2.1, by rw [hSub.2.1]; exact hSub.2.2.1⟩
        · by_cases ht144 : t < 144
          · have hSub := hAccS.1 (t - 80) (by omega)
            rw [hInY.2.1, hInX.2.1] at hSub
            have hIdx : d.size + 16 + 64 + (t - 80) = d.size + t := by omega
            rw [hIdx] at hSub
            exact ⟨hSub.2.2.1, by rw [hSub.2.1]; exact hSub.2.2.1⟩
          · have hSub := hGateWV (t - 144) (by omega)
            have hIdx : d.size + 144 + (t - 144) = d.size + t := by omega
            rwa [hIdx] at hSub
    · intro i hi
      by_cases hi16 : i < 16
      · have hLt : i < finalRun.1.2.size := by omega
        rw [getElem!_pos (finalRun.1.2 ++ finalRun.1.1) i (by omega),
            Array.getElem_append_left hLt, ← getElem!_pos finalRun.1.2 i hLt]
        exact houtFBits i hi16
      · have hSub : i - 16 < finalRun.1.1.size := by omega
        have hGe : finalRun.1.2.size ≤ i := by omega
        rw [getElem!_pos (finalRun.1.2 ++ finalRun.1.1) i (by omega),
            Array.getElem_append_right hGe]
        simp only [houtFSz]
        rw [← getElem!_pos finalRun.1.1 (i - 16) hSub]
        exact haccFBits (i - 16) (by omega)
    · rw [wordVal_append, houtFSz]
      exact hFinalEq

/-- Exact 4-column `64 × 64 → 128`-bit multiplication reconstruction (`shift = 0, 16, 32, 48`):
    chaining four `mulTile` columns with `acc₀ = 0` and `acc_{m+1} = p_m >>> 16`
    reconstructs the exact 128-bit natural product `x * y` with zero wraparound,
    and every intermediate carry accumulator fits in `< 2^64` and agrees identically
    with `SpliffTrace.column`'s closed formula `(x % 2^(16*m) * y) >>> (16*m)`. -/
theorem four_column_mul64x64_sound (x y p0 p1 p2 p3 : Nat)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (hp0 : p0 = 0 + (x % 2 ^ 16) * y)
    (hp1 : p1 = (p0 >>> 16) + ((x >>> 16) % 2 ^ 16) * y)
    (hp2 : p2 = (p1 >>> 16) + ((x >>> 32) % 2 ^ 16) * y)
    (hp3 : p3 = (p2 >>> 16) + ((x >>> 48) % 2 ^ 16) * y) :
    (p0 >>> 16) < 2 ^ 64 ∧
    (p1 >>> 16) < 2 ^ 64 ∧
    (p2 >>> 16) < 2 ^ 64 ∧
    p3 < 2 ^ 80 ∧
    (p1 >>> 16) = ((x % 2 ^ 32) * y) >>> 32 ∧
    (p2 >>> 16) = ((x % 2 ^ 48) * y) >>> 48 ∧
    (p0 % 2 ^ 16) + (p1 % 2 ^ 16) * 2 ^ 16 + (p2 % 2 ^ 16) * 2 ^ 32 + p3 * 2 ^ 48 = x * y ∧
    x * y < 2 ^ 128 := by
  simp only [Nat.shiftRight_eq_div_pow] at hp1 hp2 hp3 ⊢
  let x0 := x % 65536
  let x1 := (x / 65536) % 65536
  let x2 := (x / 4294967296) % 65536
  let x3 := (x / 281474976710656) % 65536
  have hxDecomp : x = x0 + x1 * 65536 + x2 * 4294967296 + x3 * 281474976710656 := by
    dsimp only [x0, x1, x2, x3]; omega
  have hx32 : x % 4294967296 = x0 + x1 * 65536 := by
    dsimp only [x0, x1]; omega
  have hx48 : x % 281474976710656 = x0 + x1 * 65536 + x2 * 4294967296 := by
    dsimp only [x0, x1, x2]; omega
  have hp0Eq : p0 = x0 * y := by simpa [x0] using hp0
  have hp1Eq : p1 = p0 / 65536 + x1 * y := by simpa [x1] using hp1
  have hp2Eq : p2 = p1 / 65536 + x2 * y := by simpa [x2] using hp2
  have hp3Eq : p3 = p2 / 65536 + x3 * y := by simpa [x3] using hp3
  have hx0Le : x0 ≤ 65535 := by dsimp [x0]; omega
  have hx1Le : x1 ≤ 65535 := by dsimp [x1]; omega
  have hx2Le : x2 ≤ 65535 := by dsimp [x2]; omega
  have hx3Le : x3 ≤ 65535 := by dsimp [x3]; omega
  have hyLe : y ≤ 2 ^ 64 - 1 := by omega
  have hB0 : x0 * y ≤ 65535 * (2 ^ 64 - 1) := Nat.mul_le_mul hx0Le hyLe
  have hB1 : x1 * y ≤ 65535 * (2 ^ 64 - 1) := Nat.mul_le_mul hx1Le hyLe
  have hB2 : x2 * y ≤ 65535 * (2 ^ 64 - 1) := Nat.mul_le_mul hx2Le hyLe
  have hB3 : x3 * y ≤ 65535 * (2 ^ 64 - 1) := Nat.mul_le_mul hx3Le hyLe
  have hComb1 : (p0 % 65536) + p1 * 65536 = (x0 + x1 * 65536) * y := by
    rw [hp1Eq, Nat.add_mul, Nat.add_mul (x0) (x1 * 65536) y]
    have hDivMod : p0 % 65536 + p0 / 65536 * 65536 = p0 := by omega
    have hAssoc : x1 * y * 65536 = x1 * 65536 * y := by
      rw [Nat.mul_assoc, Nat.mul_comm y 65536, ← Nat.mul_assoc]
    rw [← Nat.add_assoc, hDivMod, hp0Eq, hAssoc]
  have hComb2 : (p0 % 65536) + (p1 % 65536) * 65536 + p2 * 4294967296 =
                (x0 + x1 * 65536 + x2 * 4294967296) * y := by
    rw [hp2Eq, Nat.add_mul (p1 / 65536), Nat.add_mul (x0 + x1 * 65536)]
    have hSplit1 : (p1 % 65536) * 65536 + (p1 / 65536) * 4294967296 = p1 * 65536 := by omega
    have hAssoc : x2 * y * 4294967296 = x2 * 4294967296 * y := by
      rw [Nat.mul_assoc, Nat.mul_comm y 4294967296, ← Nat.mul_assoc]
    omega
  have hComb3 : (p0 % 65536) + (p1 % 65536) * 65536 + (p2 % 65536) * 4294967296 +
                p3 * 281474976710656 = x * y := by
    rw [hp3Eq, Nat.add_mul (p2 / 65536)]
    have hSplit2 : (p2 % 65536) * 4294967296 + (p2 / 65536) * 281474976710656 =
                   p2 * 4294967296 := by omega
    have hAssoc : x3 * y * 281474976710656 = x3 * 281474976710656 * y := by
      rw [Nat.mul_assoc, Nat.mul_comm y 281474976710656, ← Nat.mul_assoc]
    have hRhs : (x0 + x1 * 65536 + x2 * 4294967296) * y + x3 * 281474976710656 * y = x * y := by
      rw [← Nat.add_mul, ← hxDecomp]
    omega
  have hProdLt : x * y < 2 ^ 128 := by
    have := Nat.mul_le_mul (show x ≤ 2 ^ 64 - 1 by omega) hyLe
    omega
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, hComb3, hProdLt⟩
  · rw [hx32, ← hComb1]; omega
  · rw [hx48, ← hComb2]; omega

/-! ## 6. FIPS 180-4 SHA-256 `Cone.compression` Soundness (`27,648` Rows) -/

def shaRot (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- FIPS 180-4 `Σ₀ / Σ₁ / σ₀ / σ₁` 3-way rotation/shift XOR operator. -/
def shaSigma (x : UInt32) (a b c : Nat) (shift : Bool) : UInt32 :=
  shaRot x a.toUInt32 ^^^ shaRot x b.toUInt32 ^^^
    (if shift then x >>> c.toUInt32 else shaRot x c.toUInt32)

/-- FIPS 180-4 `Ch(e, f, g)` operator matching `Sha256.compress` and `sha256CompressWords`. -/
def shaCh (e f g : UInt32) : UInt32 := g ^^^ (e &&& (f ^^^ g))

/-- FIPS 180-4 `Maj(a, b, c)` operator matching `Sha256.compress` and `sha256CompressWords`. -/
def shaMaj (a b c : UInt32) : UInt32 := (a &&& b) ^^^ ((a ^^^ b) &&& c)

theorem shr_mod2_eq_testBit_toNat (n i : Nat) :
    (n >>> i) % 2 = (n.testBit i).toNat := by
  simp only [Nat.testBit]
  rw [Nat.and_comm 1 (n >>> i), Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (n >>> i) with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

private theorem uint32_shift_mod32 (n : Nat) (hn : 0 < n ∧ n < 32) :
    n.toUInt32.toNat % 32 = n ∧ ((32 : UInt32) - n.toUInt32).toNat % 32 = 32 - n := by
  have h1 : n.toUInt32.toNat = n := Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)
  have h32 : (32 : UInt32).toNat = 32 := rfl
  have hle : n.toUInt32 ≤ (32 : UInt32) := by
    rw [UInt32.le_iff_toNat_le, h1, h32]; omega
  have h2 : ((32 : UInt32) - n.toUInt32).toNat = 32 - n := by
    rw [UInt32.toNat_sub_of_le _ _ hle, h1, h32]
  exact ⟨by rw [h1]; omega, by rw [h2]; omega⟩

private theorem shaRot_testBit (x : UInt32) (n : Nat) (hn : 0 < n ∧ n < 32)
    (i : Nat) (hi : i < 32) :
    ((shaRot x n.toUInt32).toNat).testBit i = x.toNat.testBit ((i + n) % 32) := by
  unfold shaRot
  obtain ⟨hn1, hn2⟩ := uint32_shift_mod32 n hn
  rw [UInt32.toNat_or, Nat.testBit_or, UInt32.toNat_shiftRight, hn1,
      UInt32.toNat_shiftLeft, hn2, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  have hi32 : decide (i < 32) = true := decide_eq_true hi
  rw [hi32, Bool.true_and]
  by_cases hlt : i + n < 32
  · have hmod : (i + n) % 32 = i + n := Nat.mod_eq_of_lt hlt
    have hnge : decide (i ≥ 32 - n) = false := decide_eq_false (by omega)
    rw [hnge, Bool.false_and, Bool.or_false, hmod, Nat.add_comm]
  · have hmod : (i + n) % 32 = i - (32 - n) := by omega
    have hge : decide (i ≥ 32 - n) = true := decide_eq_true (by omega)
    have hhi : x.toNat.testBit (n + i) = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hhi, hge, Bool.true_and, Bool.false_or, hmod]

private theorem shaShr_testBit (x : UInt32) (n : Nat) (hn : 0 < n ∧ n < 32)
    (i : Nat) :
    ((x >>> n.toUInt32).toNat).testBit i =
    if i + n ≥ 32 then false else x.toNat.testBit ((i + n) % 32) := by
  obtain ⟨hn1, _⟩ := uint32_shift_mod32 n hn
  rw [UInt32.toNat_shiftRight, hn1, Nat.testBit_shiftRight, Nat.add_comm n i]
  by_cases hge : i + n ≥ 32
  · simp only [hge, ite_true]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) hge))
  · simp only [hge, ite_false]
    have hlt : i + n < 32 := by omega
    rw [Nat.mod_eq_of_lt hlt]

private theorem xor3_bool_mod2 (b1 b2 b3 : Bool) :
    Int.ofNat (((b1 ^^ b2) ^^ b3).toNat) =
    (Int.ofNat b1.toNat + Int.ofNat b2.toNat + Int.ofNat b3.toNat) % 2 := by
  cases b1 <;> cases b2 <;> cases b3 <;> rfl

private theorem choose_bool_sum_eq (be bf bg : Bool) :
    (Int.ofNat be.toNat + Int.ofNat bf.toNat) / 2 +
    (1 - Int.ofNat be.toNat + Int.ofNat bg.toNat) / 2 =
    Int.ofNat (bg ^^ (be && (bf ^^ bg))).toNat := by
  cases be <;> cases bf <;> cases bg <;> decide

private theorem maj_bool_div2_eq (ba bb bc : Bool) :
    (Int.ofNat ba.toNat + Int.ofNat bb.toNat + Int.ofNat bc.toNat) / 2 =
    Int.ofNat ((ba && bb) ^^ ((ba ^^ bb) && bc)).toNat := by
  cases ba <;> cases bb <;> cases bc <;> decide

theorem shaCh_bit_eq (e f g : UInt32) (i : Nat) :
    Int.ofNat (((shaCh e f g).toNat >>> i) % 2) =
    (Int.ofNat ((e.toNat >>> i) % 2) + Int.ofNat ((f.toNat >>> i) % 2)) / 2 +
    (1 - Int.ofNat ((e.toNat >>> i) % 2) + Int.ofNat ((g.toNat >>> i) % 2)) / 2 := by
  rw [shr_mod2_eq_testBit_toNat (shaCh e f g).toNat i,
      shr_mod2_eq_testBit_toNat e.toNat i,
      shr_mod2_eq_testBit_toNat f.toNat i,
      shr_mod2_eq_testBit_toNat g.toNat i]
  unfold shaCh
  rw [UInt32.toNat_xor, Nat.testBit_xor, UInt32.toNat_and, Nat.testBit_and,
      UInt32.toNat_xor, Nat.testBit_xor]
  exact (choose_bool_sum_eq _ _ _).symm

theorem shaMaj_bit_eq (a b c : UInt32) (i : Nat) :
    Int.ofNat (((shaMaj a b c).toNat >>> i) % 2) =
    (Int.ofNat ((a.toNat >>> i) % 2) + Int.ofNat ((b.toNat >>> i) % 2) +
      Int.ofNat ((c.toNat >>> i) % 2)) / 2 := by
  rw [shr_mod2_eq_testBit_toNat (shaMaj a b c).toNat i,
      shr_mod2_eq_testBit_toNat a.toNat i,
      shr_mod2_eq_testBit_toNat b.toNat i,
      shr_mod2_eq_testBit_toNat c.toNat i]
  unfold shaMaj
  rw [UInt32.toNat_xor, Nat.testBit_xor, UInt32.toNat_and, Nat.testBit_and,
      UInt32.toNat_and, Nat.testBit_and, UInt32.toNat_xor, Nat.testBit_xor]
  exact (maj_bool_div2_eq _ _ _).symm

theorem const_wire_val_eq (w v : Array Int) (c : UInt32) (i : Nat) (hi : i < 32) :
    let kw := if (c >>> i.toUInt32) &&& 1 == 1 then Cone.unitWire else Cone.noWire
    ScopedWire 0 kw ∧
    IsBitInt (wireVal w v kw) ∧
    wireVal w v kw = Int.ofNat ((c.toNat >>> i) % 2) := by
  intro kw
  have hiMod : i.toUInt32.toNat % 32 = i := by
    have h1 : i.toUInt32.toNat = i := Nat.mod_eq_of_lt (by omega : i < 2 ^ 32)
    rw [h1]; omega
  have hToNat : ((c >>> i.toUInt32) &&& 1).toNat = (c.toNat >>> i) % 2 := by
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight, hiMod]
    change (c.toNat >>> i) &&& 1 = (c.toNat >>> i) % 2
    rw [Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (c.toNat >>> i) with h0 | h1
  · have hne : ((c >>> i.toUInt32) &&& 1 == 1) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq
      have := congrArg UInt32.toNat heq
      rw [hToNat, h0] at this
      contradiction
    dsimp only [kw]; rw [hne]; simp only [Bool.false_eq_true, ite_false]
    exact ⟨Or.inr (Or.inl rfl), by rw [wireVal_noWire]; exact isBitInt_zero,
           by rw [wireVal_noWire, h0]; rfl⟩
  · have heq : ((c >>> i.toUInt32) &&& 1 == 1) = true := by
      apply beq_iff_eq.mpr
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change ((c >>> i.toUInt32) &&& 1).toNat = (1 : UInt32).toNat
      rw [hToNat, h1]; rfl
    dsimp only [kw]; rw [heq]; simp only [ite_true]
    exact ⟨Or.inl rfl, by rw [wireVal_unitWire]; exact isBitInt_one,
           by rw [wireVal_unitWire, h1]; rfl⟩

private theorem build_bind_pure_assoc_local {α β γ : Type}
    (m : Cone.Build α) (f : α → β) (g : β → Cone.Build γ) :
    (do let b ← (do let a ← m; pure (f a)); g b) = (do let a ← m; g (f a)) := rfl

/-- Soundness of `sigmaOp xWord a b c shift` (`32` rows):
    evaluates exact 32-bit `ROTR^a ⊕ ROTR^b ⊕ ROTR^c` when `shift = false`
    and `ROTR^a ⊕ ROTR^b ⊕ SHR^c` when `shift = true`. -/
theorem sigma_sound (xWord : Cone.Word) (hxSz : xWord.size = 32)
    (a b c : Nat) (ha : 0 < a ∧ a < 32) (hb : 0 < b ∧ b < 32) (hc : 0 < c ∧ c < 32)
    (shift : Bool) (d : Cone.Dag) (hdLt : d.size + 32 ≤ 32767)
    (hxSc : ∀ i < 32, RealWire d.size xWord[i]!) :
    let res := (sigmaOp xWord a b c shift).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 32 ∧ res.1.size = 32 ∧
    (∀ i < 32, RealWire res.2.size res.1[i]!) ∧
    (∀ D w (x : UInt32), IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ i < 32, IsBitInt (wireVal w V xWord[i]!)) →
      wordVal w V xWord = x.toNat →
      (∀ i < 32, IsBitInt w[d.size + i]! ∧ IsBitInt V[d.size + i]! ∧
                IsBitInt (wireVal w V res.1[i]!)) ∧
      wordVal w V res.1 = (shaSigma x a b c shift).toNat) := by
  intro res
  have hCap : (Array.emptyWithCapacity 32 : Cone.Word) = #[] := rfl
  have hR : [:32].size = 32 := by simp
  let sigStep : Nat → Cone.Word → Cone.Build Cone.Word := fun i out => do
    let z := if shift && decide (i + c ≥ 32) then Cone.noWire else xWord[(i + c) % 32]!
    let pr ← gateOp (plusOp [xWord[(i + a) % 32]!, xWord[(i + b) % 32]!, z])
    pure (out.push pr.2)
  obtain ⟨loopRes, hLoopEq⟩ :
      ∃ p, (forIn (m := Cone.Build) (List.range' 0 32 1) (#[] : Cone.Word)
        (fun i out => do let out' ← sigStep i out; pure (ForInStep.yield out'))).run d = p :=
    ⟨_, rfl⟩
  have hBodyEq :
      (forIn (m := Cone.Build) (List.range' 0 32 1) (#[] : Cone.Word) fun i out => do
        let z := if shift && decide (i + c ≥ 32) then Cone.noWire else xWord[(i + c) % 32]!
        let (_, r) ← gateOp (plusOp [xWord[(i + a) % 32]!, xWord[(i + b) % 32]!, z])
        pure (ForInStep.yield (out.push r))) =
      (forIn (m := Cone.Build) (List.range' 0 32 1) (#[] : Cone.Word)
        fun i out => do let out' ← sigStep i out; pure (ForInStep.yield out')) := by
    apply congrArg (forIn (m := Cone.Build) (List.range' 0 32 1) (#[] : Cone.Word))
    funext i out
    dsimp only [sigStep]
    rw [build_bind_pure_assoc_local]
  have hRunEq : res = loopRes := by
    dsimp only [res, sigmaOp]
    rw [hCap]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hR, build_run_bind, build_run_pure]
    rw [hBodyEq, hLoopEq]
    cases loopRes; rfl
  let Str : Nat → Cone.Word → Cone.Dag → Prop := fun k out dk =>
    IsPrefix d dk ∧ dk.size = d.size + k ∧ out.size = k ∧
    ∀ i < k, RealWire dk.size out[i]!
  let Sem : Cone.Dag → Array Int → Nat → Cone.Word → Cone.Dag → Prop := fun D w k out _ =>
    (∀ i < 32, IsBitInt (wireVal w (Cone.evaluate D w 1) xWord[i]!)) →
    ∀ i < k,
      let V := Cone.evaluate D w 1
      let z := if shift && decide (i + c ≥ 32) then Cone.noWire else xWord[(i + c) % 32]!
      IsBitInt w[d.size + i]! ∧ IsBitInt V[d.size + i]! ∧
      IsBitInt (wireVal w V out[i]!) ∧
      wireVal w V out[i]! =
        (wireVal w V xWord[(i + a) % 32]! + wireVal w V xWord[(i + b) % 32]! + wireVal w V z) % 2
  have hInv := build_forIn_range_zero_inv 32 (#[] : Cone.Word) sigStep Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, rfl, fun _ h => by omega⟩
    (fun k hk out dk ⟨hPreDk, hdkSz, houtSz, houtSc⟩ => by
      simp only [sigStep, build_run_bind, build_run_pure]
      let z := if shift && decide (k + c ≥ 32) then Cone.noWire else xWord[(k + c) % 32]!
      have hG := gateOp_plus_sound [xWord[(k + a) % 32]!, xWord[(k + b) % 32]!, z] dk (by omega)
      refine ⟨hG.2.2.1, IsPrefix.trans hPreDk hG.2.2.1, by rw [hG.2.2.2.1, hdkSz]; omega,
              by simp [Array.size_push, houtSz], ?_⟩
      intro i hi
      by_cases hik : i < k
      · rw [array_push_getElem!_lt out _ i (by omega)]
        exact RealWire.mono (houtSc i hik) hG.2.2.1.1
      · have hieq : i = k := by omega
        subst hieq
        rw [← houtSz, array_push_getElem!_eq, houtSz]
        exact hG.2.2.2.2.2.1)
    (fun _ _ _ _ _ _ h => by omega)
    (fun D w hAmb k hk out dk ⟨hPreDk, hdkSz, houtSz, _⟩ hSemK hPreD => by
      simp only [sigStep, build_run_bind, build_run_pure] at hPreD ⊢
      intro hxBits
      have hPrev := hSemK hxBits
      let z := if shift && decide (k + c ≥ 32) then Cone.noWire else xWord[(k + c) % 32]!
      have haMod : (k + a) % 32 < 32 := Nat.mod_lt _ (by decide)
      have hbMod : (k + b) % 32 < 32 := Nat.mod_lt _ (by decide)
      have hcMod : (k + c) % 32 < 32 := Nat.mod_lt _ (by decide)
      have hzSc : ScopedWire dk.size z := by
        dsimp only [z]
        split
        · exact Or.inr (Or.inl rfl)
        · exact ScopedWire.mono (hxSc _ hcMod).toScoped hPreDk.1
      have hzBit : IsBitInt (wireVal w (Cone.evaluate D w 1) z) := by
        dsimp only [z]
        split
        · rw [wireVal_noWire]; exact isBitInt_zero
        · exact hxBits _ hcMod
      have hScList : ∀ u ∈ [xWord[(k + a) % 32]!, xWord[(k + b) % 32]!, z], ScopedWire dk.size u := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact ScopedWire.mono (hxSc _ haMod).toScoped hPreDk.1
        · exact ScopedWire.mono (hxSc _ hbMod).toScoped hPreDk.1
        · exact hzSc
      have haB := isBitInt_bounds (hxBits _ haMod)
      have hbB := isBitInt_bounds (hxBits _ hbMod)
      have hzB := isBitInt_bounds hzBit
      obtain ⟨gRes, hgEq⟩ :
          ∃ p, (gateOp (plusOp [xWord[(k + a) % 32]!, xWord[(k + b) % 32]!, z])).run dk = p :=
        ⟨_, rfl⟩
      have hGB := gateOp_plus_sound [xWord[(k + a) % 32]!, xWord[(k + b) % 32]!, z] dk (by omega)
      dsimp only at hGB; rw [hgEq] at hGB hPreD ⊢
      have hG := hGB.2.2.2.2.2.2 D w hPreD hAmb hScList (by simp only [wireSum]; omega)
      intro i hi
      by_cases hik : i < k
      · rw [array_push_getElem!_lt out _ i (by omega)]
        exact hPrev i hik
      · have hieq : i = k := by omega
        subst hieq
        rw [← houtSz, array_push_getElem!_eq, houtSz, ← hdkSz]
        refine ⟨hG.1, hG.2.1, hG.2.2.2.1, ?_⟩
        have hModEq := hG.2.2.2.2.2.1
        simp only [wireSum, Int.add_zero] at hModEq
        rw [hModEq, Int.add_assoc])
  suffices ∀ (p : Cone.Word × Cone.Dag), p = loopRes →
      (IsPrefix d p.2 ∧ p.2.size = d.size + 32 ∧ p.1.size = 32 ∧
       (∀ i < 32, RealWire p.2.size p.1[i]!) ∧
       (∀ D w (x : UInt32), IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         (∀ i < 32, IsBitInt (wireVal w V xWord[i]!)) →
         wordVal w V xWord = x.toNat →
         (∀ i < 32, IsBitInt w[d.size + i]! ∧ IsBitInt V[d.size + i]! ∧
                   IsBitInt (wireVal w V p.1[i]!)) ∧
         wordVal w V p.1 = (shaSigma x a b c shift).toNat)) from
    this res hRunEq
  rintro p hpEq
  subst p
  rw [hLoopEq] at hInv
  obtain ⟨hPre, ⟨_, hd'Sz, houtSz, houtSc⟩, hSem⟩ := hInv
  refine ⟨hPre, hd'Sz, houtSz, houtSc, ?_⟩
  intro D w x hPreD hAmb V hxBits hxVal
  have hEl := hSem D w hPreD hAmb hxBits
  refine ⟨fun i hi => ⟨(hEl i hi).1, (hEl i hi).2.1, (hEl i hi).2.2.1⟩, ?_⟩
  have hBitAt : ∀ k < 32,
      wireVal w V xWord[k]! = Int.ofNat ((x.toNat.testBit k).toNat) := by
    intro k hk
    have h1 := wordVal_bit w V xWord (by rw [hxSz]; exact hxBits) k (by rw [hxSz]; exact hk)
    rw [hxVal, shr_mod2_eq_testBit_toNat] at h1
    exact h1.symm
  refine (wordVal_eq_of_bits w V loopRes.1 (shaSigma x a b c shift).toNat
    (by rw [houtSz]; exact (shaSigma x a b c shift).toNat_lt) ?_).2
  intro i hi
  have hi32 : i < 32 := by omega
  rw [(hEl i hi32).2.2.2, shr_mod2_eq_testBit_toNat]
  unfold shaSigma
  rw [UInt32.toNat_xor, Nat.testBit_xor, UInt32.toNat_xor, Nat.testBit_xor,
      shaRot_testBit x a ha i hi32, shaRot_testBit x b hb i hi32,
      hBitAt ((i + a) % 32) (Nat.mod_lt _ (by decide)),
      hBitAt ((i + b) % 32) (Nat.mod_lt _ (by decide))]
  cases shift
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    rw [shaRot_testBit x c hc i hi32, hBitAt ((i + c) % 32) (Nat.mod_lt _ (by decide)),
        xor3_bool_mod2]
  · simp only [Bool.true_and, ite_true]
    rw [shaShr_testBit x c hc i]
    by_cases hge : i + c ≥ 32
    · simp only [hge, decide_true, ite_true, wireVal_noWire]
      change (Int.ofNat _ + Int.ofNat _ + Int.ofNat (false.toNat)) % 2 = _
      rw [← xor3_bool_mod2]
    · simp only [hge, decide_false, Bool.false_eq_true, ite_false]
      rw [hBitAt ((i + c) % 32) (Nat.mod_lt _ (by decide)), xor3_bool_mod2]

/-- Weighted natural sum of per-bit wire sums `∑_{i < k} (wireSum w v (xs i)).toNat * 2^i`. -/
def bitWeightedSum (w v : Array Int) (xs : Nat → List Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bitWeightedSum w v xs k + (wireSum w v (xs k)).toNat * 2 ^ k

private theorem int_wide_toNat_decomp (p q r l pr s : Int)
    (hp : IsBitInt p) (hq : IsBitInt q) (hr : IsBitInt r)
    (hl : IsBitInt l) (hpr : IsBitInt pr) (hs : 0 ≤ s)
    (hEq : 4 * q + 2 * p + r = l + (pr + s)) :
    4 * q.toNat + 2 * p.toNat + r.toNat = l.toNat + pr.toNat + s.toNat := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
    rcases hl with rfl | rfl <;> rcases hpr with rfl | rfl <;> omega

private theorem wideWord_step_arith (outVal pNat qNat rNat lNat hNat prevNat sNat bws k : Nat)
    (hDecomp : 4 * qNat + 2 * pNat + rNat = lNat + prevNat + sNat)
    (hPrev : outVal + (lNat + prevNat + 2 * hNat) * 2 ^ k = bws) :
    outVal + rNat * 2 ^ k + (pNat + hNat + 2 * qNat) * 2 ^ (k + 1) = bws + sNat * 2 ^ k := by
  have hFac : rNat + (pNat + hNat + 2 * qNat) * 2 = (lNat + prevNat + 2 * hNat) + sNat := by
    omega
  have hPow : rNat * 2 ^ k + (pNat + hNat + 2 * qNat) * 2 ^ (k + 1) =
              (rNat + (pNat + hNat + 2 * qNat) * 2) * 2 ^ k := by
    rw [Nat.pow_succ, ← Nat.mul_assoc (pNat + hNat + 2 * qNat) (2 ^ k) 2,
        Nat.mul_comm (pNat + hNat + 2 * qNat) (2 ^ k),
        Nat.mul_assoc (2 ^ k) (pNat + hNat + 2 * qNat) 2,
        Nat.mul_comm (2 ^ k) ((pNat + hNat + 2 * qNat) * 2), ← Nat.add_mul]
  rw [Nat.add_assoc, hPow, hFac, Nat.add_mul, ← Nat.add_assoc, hPrev]

/-- Soundness of `wideWordOp xs` (`64` rows):
    across 32 bit positions with 2-position carry delay `(l, h, prev)`, whenever
    each `xs i` is scoped and `0 ≤ wireSum w V (xs i) ≤ 5`, any boolean `(w, V)`
    forces `wordVal w V out = (bitWeightedSum w V xs 32) % 2^32`. -/
theorem wideWord_sound (xs : Nat → List Nat)
    (d : Cone.Dag) (hdLt : d.size + 64 ≤ 32767)
    (hxsSc : ∀ i < 32, ∀ u ∈ xs i, ScopedWire d.size u) :
    let res := (wideWordOp xs).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 64 ∧ res.1.size = 32 ∧
    (∀ i < 32, RealWire res.2.size res.1[i]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ i < 32, 0 ≤ wireSum w V (xs i) ∧ wireSum w V (xs i) ≤ 5) →
      (∀ t < 64, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ i < 32, IsBitInt (wireVal w V res.1[i]!)) ∧
      wordVal w V res.1 = (bitWeightedSum w V xs 32) % 2 ^ 32) := by
  intro res
  have hCap : (Array.emptyWithCapacity 32 : Cone.Word) = #[] := rfl
  have hR : [:32].size = 32 := by simp
  let wStep : Nat → (Cone.Word × Nat × Nat × Nat) → Cone.Build (Cone.Word × Nat × Nat × Nat) :=
    fun i st => do
      let pqr ← wideOp (st.2.1 :: st.2.2.2 :: xs i)
      pure (st.1.push pqr.2.2, pqr.1, pqr.2.1, st.2.2.1)
  obtain ⟨loopRes, hLoopEq⟩ :
      ∃ p, (forIn (m := Cone.Build) (List.range' 0 32 1)
        ((#[] : Cone.Word), Cone.noWire, Cone.noWire, Cone.noWire)
        (fun i st => do let st' ← wStep i st; pure (ForInStep.yield st'))).run d = p :=
    ⟨_, rfl⟩
  have hBodyEq :
      (forIn (m := Cone.Build) (List.range' 0 32 1)
        ((#[] : Cone.Word), Cone.noWire, Cone.noWire, Cone.noWire) fun i st => do
          let (p, q, r) ← wideOp (st.2.1 :: st.2.2.2 :: xs i)
          pure (ForInStep.yield (st.1.push r, p, q, st.2.2.1))) =
      (forIn (m := Cone.Build) (List.range' 0 32 1)
        ((#[] : Cone.Word), Cone.noWire, Cone.noWire, Cone.noWire)
        fun i st => do let st' ← wStep i st; pure (ForInStep.yield st')) := by
    apply congrArg (forIn (m := Cone.Build) (List.range' 0 32 1)
      ((#[] : Cone.Word), Cone.noWire, Cone.noWire, Cone.noWire))
    funext i st
    dsimp only [wStep]
    rw [build_bind_pure_assoc_local]
  have hRunEq : res = (loopRes.1.1, loopRes.2) := by
    dsimp only [res, wideWordOp]
    rw [hCap]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hR, build_run_bind, build_run_pure]
    rw [hBodyEq, hLoopEq]
  let Str : Nat → (Cone.Word × Nat × Nat × Nat) → Cone.Dag → Prop := fun k st dk =>
    IsPrefix d dk ∧ dk.size = d.size + 2 * k ∧ st.1.size = k ∧
    ScopedWire dk.size st.2.1 ∧ ScopedWire dk.size st.2.2.1 ∧ ScopedWire dk.size st.2.2.2 ∧
    ∀ i < k, RealWire dk.size st.1[i]!
  let Sem : Cone.Dag → Array Int → Nat → (Cone.Word × Nat × Nat × Nat) → Cone.Dag → Prop :=
    fun D w k st _ =>
      (∀ i < 32, 0 ≤ wireSum w (Cone.evaluate D w 1) (xs i) ∧
                 wireSum w (Cone.evaluate D w 1) (xs i) ≤ 5) →
      let V := Cone.evaluate D w 1
      IsBitInt (wireVal w V st.2.1) ∧
      IsBitInt (wireVal w V st.2.2.1) ∧
      IsBitInt (wireVal w V st.2.2.2) ∧
      (∀ t < 2 * k, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ i < k, IsBitInt (wireVal w V st.1[i]!)) ∧
      wordVal w V st.1 +
        ((wireVal w V st.2.1).toNat + (wireVal w V st.2.2.2).toNat +
          2 * (wireVal w V st.2.2.1).toNat) * 2 ^ k =
        bitWeightedSum w V xs k
  have hInv := build_forIn_range_zero_inv 32
    ((#[] : Cone.Word), Cone.noWire, Cone.noWire, Cone.noWire) wStep Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, rfl,
     Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), fun _ h => by omega⟩
    (fun k hk st dk ⟨hPreDk, hdkSz, houtSz, hlSc, hhSc, hpSc, houtSc⟩ => by
      simp only [wStep, build_run_bind, build_run_pure]
      have hW := wideOp_sound (st.2.1 :: st.2.2.2 :: xs k) dk (by omega)
      refine ⟨hW.2.2.2.1, IsPrefix.trans hPreDk hW.2.2.2.1,
              by rw [hW.2.2.2.2.1, hdkSz]; omega,
              by simp [Array.size_push, houtSz],
              hW.2.2.2.2.2.1.toScoped, hW.2.2.2.2.2.2.1.toScoped,
              ScopedWire.mono hhSc hW.2.2.2.1.1, ?_⟩
      intro i hi
      by_cases hik : i < k
      · rw [array_push_getElem!_lt st.1 _ i (by omega)]
        exact RealWire.mono (houtSc i hik) hW.2.2.2.1.1
      · have hieq : i = k := by omega
        subst hieq
        rw [← houtSz, array_push_getElem!_eq, houtSz]
        exact hW.2.2.2.2.2.2.2.1)
    (fun _ _ _ _ _ =>
      ⟨by rw [wireVal_noWire]; exact isBitInt_zero,
       by rw [wireVal_noWire]; exact isBitInt_zero,
       by rw [wireVal_noWire]; exact isBitInt_zero,
       fun _ h => by omega, fun _ h => by omega,
       by simp [wordVal, listBitsToNat, bitWeightedSum]⟩)
    (fun D w hAmb k hk st dk ⟨hPreDk, hdkSz, houtSz, hlSc, _, hpSc, _⟩ hSemK hPreD => by
      simp only [wStep, build_run_bind, build_run_pure] at hPreD ⊢
      intro hXsBnd
      obtain ⟨hlBit, hhBit, hpBit, hPrevWV, houtBits, hPrevEq⟩ := hSemK hXsBnd
      obtain ⟨wRes, hwEq⟩ : ∃ p, (wideOp (st.2.1 :: st.2.2.2 :: xs k)).run dk = p := ⟨_, rfl⟩
      have hWB := wideOp_sound (st.2.1 :: st.2.2.2 :: xs k) dk (by omega)
      dsimp only at hWB; rw [hwEq] at hWB hPreD ⊢
      have hListSc : ∀ u ∈ st.2.1 :: st.2.2.2 :: xs k, ScopedWire dk.size u := by
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | rfl | hmem
        · exact hlSc
        · exact hpSc
        · exact ScopedWire.mono (hxsSc k hk u hmem) hPreDk.1
      have hlB := isBitInt_bounds hlBit
      have hpB := isBitInt_bounds hpBit
      have hxkB := hXsBnd k hk
      have hWS := hWB.2.2.2.2.2.2.2.2 D w hPreD hAmb hListSc (by simp only [wireSum]; omega)
      obtain ⟨hWL, hWH, hVL, hVH, hPBit, hQBit, hRBit, _, _, _, hDecomp⟩ := hWS
      refine ⟨hPBit, hQBit, hhBit, ?_, ?_, ?_⟩
      · intro t ht
        by_cases htOld : t < 2 * k
        · exact hPrevWV t htOld
        · have hcase : t = 2 * k ∨ t = 2 * k + 1 := by omega
          rcases hcase with rfl | rfl
          · rw [← hdkSz]; exact ⟨hWL, hVL⟩
          · have hIdx : dk.size + 1 = d.size + (2 * k + 1) := by omega
            rw [← hIdx]; exact ⟨hWH, hVH⟩
      · intro i hi
        by_cases hik : i < k
        · rw [array_push_getElem!_lt st.1 _ i (by omega)]
          exact houtBits i hik
        · have hieq : i = k := by omega
          subst hieq
          rw [← houtSz, array_push_getElem!_eq]
          exact hRBit
      · rw [wordVal_push, houtSz]
        dsimp only [bitWeightedSum]
        simp only [wireSum] at hDecomp
        have hNatDecomp := int_wide_toNat_decomp _ _ _ _ _ _
          hPBit hQBit hRBit hlBit hpBit hxkB.1 hDecomp
        exact wideWord_step_arith _ _ _ _ _ _ _ _ _ k hNatDecomp hPrevEq)
  suffices ∀ (p : Cone.Word × Cone.Dag), p = (loopRes.1.1, loopRes.2) →
      (IsPrefix d p.2 ∧ p.2.size = d.size + 64 ∧ p.1.size = 32 ∧
       (∀ i < 32, RealWire p.2.size p.1[i]!) ∧
       (∀ D w, IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         (∀ i < 32, 0 ≤ wireSum w V (xs i) ∧ wireSum w V (xs i) ≤ 5) →
         (∀ t < 64, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
         (∀ i < 32, IsBitInt (wireVal w V p.1[i]!)) ∧
         wordVal w V p.1 = (bitWeightedSum w V xs 32) % 2 ^ 32)) from
    this res hRunEq
  rintro p hpEq
  subst p
  rw [hLoopEq] at hInv
  obtain ⟨hPre, ⟨_, hd'Sz, houtSz, _, _, _, houtSc⟩, hSem⟩ := hInv
  refine ⟨hPre, hd'Sz, houtSz, houtSc, ?_⟩
  intro D w hPreD hAmb V hXsBnd
  obtain ⟨_, _, _, hWV, houtBits, hEq32⟩ := hSem D w hPreD hAmb hXsBnd
  have houtLt : wordVal w V loopRes.1.1 < 2 ^ 32 := by
    rw [← houtSz]
    exact wordVal_lt w V loopRes.1.1 (fun i hi => houtBits i (by omega))
  refine ⟨hWV, houtBits, ?_⟩
  rw [← hEq32, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt houtLt]

def u32PrefixVal (x : UInt32) (k : Nat) : Nat :=
  listBitsToNat ((List.range k).map (fun i => Int.ofNat ((x.toNat >>> i) % 2)))

theorem u32PrefixVal_zero (x : UInt32) : u32PrefixVal x 0 = 0 := rfl

theorem u32PrefixVal_succ (x : UInt32) (k : Nat) :
    u32PrefixVal x (k + 1) = u32PrefixVal x k + ((x.toNat >>> k) % 2) * 2 ^ k := by
  unfold u32PrefixVal
  rw [List.range_succ, List.map_append, List.map_singleton, listBitsToNat_append,
      List.length_map, List.length_range]
  rfl

theorem u32PrefixVal_full (x : UInt32) : u32PrefixVal x 32 = x.toNat := by
  let xs := (List.range 32).map (fun i => Int.ofNat ((x.toNat >>> i) % 2))
  change listBitsToNat xs = x.toNat
  have hlen : xs.length = 32 := by simp [xs]
  have hbits : ∀ b ∈ xs, IsBitInt b := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
    rcases Nat.mod_two_eq_zero_or_one (x.toNat >>> i) with h0 | h1
    · rw [h0]; exact isBitInt_zero
    · rw [h1]; exact isBitInt_one
  have hlt : listBitsToNat xs < 2 ^ 32 := by
    rw [← hlen]; exact listBitsToNat_lt xs hbits
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · have h1 := listBitsToNat_bit xs hbits i (by rw [hlen]; exact hi)
    simp only [xs, List.getElem_map, List.getElem_range] at h1
    have hinj := Int.ofNat.inj h1
    simp only [Nat.testBit]
    rw [Nat.and_comm 1 (listBitsToNat xs >>> i), Nat.and_one_is_mod,
        Nat.and_comm 1 (x.toNat >>> i), Nat.and_one_is_mod]
    dsimp only [xs]
    rw [hinj]
  · have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt hpow)]

theorem bitWeightedSum_eq_rec (w v : Array Int) (xs : Nat → List Nat)
    (f : Nat → Nat) (hf0 : f 0 = 0)
    (hfStep : ∀ k < 32, f (k + 1) = f k + (wireSum w v (xs k)).toNat * 2 ^ k) :
    bitWeightedSum w v xs 32 = f 32 := by
  have haux : ∀ k ≤ 32, bitWeightedSum w v xs k = f k := by
    intro k hk
    induction k with
    | zero => exact hf0.symm
    | succ k ih =>
      dsimp only [bitWeightedSum]
      rw [ih (by omega), hfStep k (by omega)]
  exact haux 32 (Nat.le_refl _)

/-! ### 5A. Equivalence of `PublicWiringBridge.multiBlockFold` and `Smashies.sha256` -/

private def padDataBytes (msg : ByteArray) : ByteArray := Id.run do
  let bits := msg.size.toUInt64 * 8
  let pad := (119 - msg.size % 64) % 64
  let mut data := msg.push 128
  for _ in [:pad] do data := data.push 0
  for i in [:8] do data := data.push (bits >>> (56 - i.toUInt64 * 8)).toUInt8
  return data

private def extractBlockWords (data : ByteArray) (pos : Nat) : Array UInt32 := Id.run do
  let mut blk := Array.emptyWithCapacity 16
  for j in [:16] do
    let idx := pos + j * 4
    blk := blk.push ((data[idx]!.toUInt32 <<< 24) ||| (data[idx + 1]!.toUInt32 <<< 16) |||
      (data[idx + 2]!.toUInt32 <<< 8) ||| data[idx + 3]!.toUInt32)
  return blk

theorem forIn_id_singleton {α β : Type} (x : α) (b : β) (step : α → β → β) :
    Id.run (forIn (m := Id) [x] b fun a acc => pure (ForInStep.yield (step a acc))) =
    step x b := rfl

private theorem forIn_id_push_byte_size (n : Nat) (init : ByteArray) (f : Nat → UInt8) :
    (Id.run (forIn (m := Id) (List.range' 0 n 1) init
      fun i acc => pure (ForInStep.yield (acc.push (f i))))).size = init.size + n := by
  induction n with
  | zero => exact (Nat.add_zero _).symm
  | succ k ih =>
    rw [List.range'_concat, Nat.zero_add, Nat.one_mul,
        forIn_id_append (List.range' 0 k 1) [k] init (fun i acc => acc.push (f i)),
        forIn_id_singleton, ByteArray.size_push, ih]
    omega

private theorem padDataBytes_size_div64_pos (msg : ByteArray) :
    1 ≤ (padDataBytes msg).size / 64 := by
  let s1 := Id.run (forIn (m := Id) [:(119 - msg.size % 64) % 64] (msg.push 128)
    fun _ acc => pure (ForInStep.yield (acc.push 0)))
  have hs1 : s1.size = (msg.push 128).size + (119 - msg.size % 64) % 64 := by
    dsimp only [s1]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hR : [:(119 - msg.size % 64) % 64].size = (119 - msg.size % 64) % 64 := by simp
    rw [hR]
    exact forIn_id_push_byte_size _ _ _
  have hs2 : (padDataBytes msg).size = s1.size + 8 := by
    change (Id.run (forIn (m := Id) [:8] s1 _)).size = s1.size + 8
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hR : [:8].size = 8 := by simp
    rw [hR]
    exact forIn_id_push_byte_size _ _ _
  rw [hs2, hs1, ByteArray.size_push]
  omega

private theorem extractBlockWords_size (data : ByteArray) (pos : Nat) :
    (extractBlockWords data pos).size = 16 := by
  have haux : ∀ k (init : Array UInt32),
      (Id.run (forIn (m := Id) (List.range' 0 k 1) init
        fun j acc => pure (ForInStep.yield (acc.push
          ((data[pos + j * 4]!.toUInt32 <<< 24) ||| (data[pos + j * 4 + 1]!.toUInt32 <<< 16) |||
            (data[pos + j * 4 + 2]!.toUInt32 <<< 8) ||| data[pos + j * 4 + 3]!.toUInt32))))).size =
      init.size + k := by
    intro k init
    induction k with
    | zero => exact (Nat.add_zero _).symm
    | succ m ih =>
      rw [List.range'_concat, Nat.zero_add, Nat.one_mul,
          forIn_id_append (List.range' 0 m 1) [m] init _,
          forIn_id_singleton, Array.size_push, ih]
      omega
  unfold extractBlockWords
  have hCap : (Array.emptyWithCapacity 16 : Array UInt32) = #[] := rfl
  have hR : [:16].size = 16 := by simp
  simp only [hCap, Std.Legacy.Range.forIn_eq_forIn_range', hR]
  exact haux 16 #[]

theorem array_ofFn_fin_getElem! {α : Type} {n : Nat} [Inhabited α] (arr : Array α)
    (hsz : arr.size = n) : Array.ofFn (fun i : Fin n => arr[i.val]!) = arr := by
  apply Array.ext
  · simp [hsz]
  · intro i _ hi2
    simp only [Array.getElem_ofFn]
    exact getElem!_pos arr i hi2

private theorem sha256CompressWords_size (st blk : Array UInt32) :
    (sha256CompressWords st blk).size = 8 := rfl

private def compressMirror (s : Array UInt32) (msg : ByteArray) (pos : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.emptyWithCapacity 64
  for j in [:16] do
    let i := pos + j * 4
    w := w.push ((msg[i]!.toUInt32 <<< 24) ||| (msg[i + 1]!.toUInt32 <<< 16) |||
      (msg[i + 2]!.toUInt32 <<< 8) ||| msg[i + 3]!.toUInt32)
  for i in [16:64] do
    let x := w[i - 15]!
    let y := w[i - 2]!
    w := w.push (w[i - 16]! + (shaRot x 7 ^^^ shaRot x 18 ^^^ (x >>> 3)) +
      w[i - 7]! + (shaRot y 17 ^^^ shaRot y 19 ^^^ (y >>> 10)))
  let mut a := s[0]!; let mut b := s[1]!; let mut c := s[2]!; let mut d := s[3]!
  let mut e := s[4]!; let mut f := s[5]!; let mut g := s[6]!; let mut h := s[7]!
  for i in [:64] do
    let t := h + (shaRot e 6 ^^^ shaRot e 11 ^^^ shaRot e 25) +
      (g ^^^ (e &&& (f ^^^ g))) + Sha256.constants[i]! + w[i]!
    let u := (shaRot a 2 ^^^ shaRot a 13 ^^^ shaRot a 22) + ((a &&& b) ^^^ ((a ^^^ b) &&& c))
    h := g; g := f; f := e; e := d + t; d := c; c := b; b := a; a := t + u
  return #[s[0]! + a, s[1]! + b, s[2]! + c, s[3]! + d,
           s[4]! + e, s[5]! + f, s[6]! + g, s[7]! + h]

private theorem compressMirror_eq_sha256CompressWords (s : Array UInt32)
    (data : ByteArray) (pos : Nat) :
    compressMirror s data pos = sha256CompressWords s (extractBlockWords data pos) := rfl

private def finalStateMirror (msg : ByteArray) : Array UInt32 := Id.run do
  let bits := msg.size.toUInt64 * 8
  let pad := (119 - msg.size % 64) % 64
  let mut data := msg.push 128
  for _ in [:pad] do data := data.push 0
  for i in [:8] do data := data.push (bits >>> (56 - i.toUInt64 * 8)).toUInt8
  let mut state := Sha256.initial
  for i in [:data.size / 64] do state := compressMirror state data (64 * i)
  return state

private theorem finalStateMirror_eq (msg : ByteArray) :
    finalStateMirror msg =
    Id.run (forIn (m := Id) [:(padDataBytes msg).size / 64] Sha256.initial
      fun i state => pure (ForInStep.yield
        (sha256CompressWords state (extractBlockWords (padDataBytes msg) (64 * i))))) := by
  have h1 : finalStateMirror msg =
      Id.run (forIn (m := Id) [:(padDataBytes msg).size / 64] Sha256.initial
        fun i state => pure (ForInStep.yield
          (compressMirror state (padDataBytes msg) (64 * i)))) := rfl
  rw [h1]
  apply congrArg (forIn (m := Id) [:(padDataBytes msg).size / 64] Sha256.initial)
  funext i state
  rw [compressMirror_eq_sha256CompressWords]

private theorem padMessageWords_eq_map_range (msg : ByteArray) :
    padMessageWords msg =
    (List.range ((padDataBytes msg).size / 64)).map
      (fun b => extractBlockWords (padDataBytes msg) (64 * b)) := by
  let data := padDataBytes msg
  have hRaw : padMessageWords msg =
      (Id.run (forIn (m := Id) [:data.size / 64] ([] : List (Array UInt32))
        fun b out => pure (ForInStep.yield (extractBlockWords data (64 * b) :: out)))).reverse := rfl
  rw [hRaw, Std.Legacy.Range.forIn_eq_forIn_range']
  have hSz : [:data.size / 64].size = data.size / 64 := by simp
  rw [hSz]
  have haux : ∀ k,
      (Id.run (forIn (m := Id) (List.range' 0 k 1) ([] : List (Array UInt32))
        fun b out => pure (ForInStep.yield (extractBlockWords data (64 * b) :: out)))).reverse =
      (List.range k).map (fun b => extractBlockWords data (64 * b)) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [List.range'_concat, Nat.zero_add, Nat.one_mul,
          forIn_id_append (List.range' 0 m 1) [m] []
            (fun b out => extractBlockWords data (64 * b) :: out),
          List.range_succ, List.map_append, List.map_singleton]
      change (extractBlockWords data (64 * m) ::
        Id.run (forIn (m := Id) (List.range' 0 m 1) [] _)).reverse = _
      rw [List.reverse_cons, ih]
  exact haux (data.size / 64)

/-- Exact equivalence between `PublicWiringBridge`'s declarative multi-block Merkle–Damgård
    fold (`multiBlockFold sha256Compress initialShaState (padMessageBlocks msg)`) and
    the executable `Smashies.sha256 msg` implementation for every `msg : ByteArray`. -/
theorem multiblock_fold_eq_sha256 (msg : ByteArray) :
    padMessageBlocks msg ≠ [] ∧
    stateToBytes (multiBlockFold sha256Compress initialShaState (padMessageBlocks msg)) =
      Smashies.sha256 msg := by
  let data := padDataBytes msg
  have hBlocksEq : padMessageBlocks msg =
      (List.range (data.size / 64)).map
        (fun b (j : Fin 16) => (extractBlockWords data (64 * b))[j.val]!) := by
    unfold padMessageBlocks
    rw [padMessageWords_eq_map_range, List.map_map]
    rfl
  have hPos : 1 ≤ data.size / 64 := padDataBytes_size_div64_pos msg
  have hNonEmpty : padMessageBlocks msg ≠ [] := by
    intro hNil
    have := congrArg List.length (hBlocksEq.symm.trans hNil)
    simp at this
    omega
  refine ⟨hNonEmpty, ?_⟩
  have hShaEq : Smashies.sha256 msg =
      (let state := finalStateMirror msg
       ByteArray.mk <| Array.ofFn fun i : Fin 32 =>
         (state[i.val / 4]! >>> (24 - (i.val % 4).toUInt32 * 8)).toUInt8) := rfl
  rw [hShaEq, hBlocksEq]
  dsimp only
  rw [finalStateMirror_eq msg, Std.Legacy.Range.forIn_eq_forIn_range']
  have hSz : [:(padDataBytes msg).size / 64].size = data.size / 64 := by simp [data]
  rw [hSz]
  have hFoldAux : ∀ k,
      Id.run (forIn (m := Id) (List.range' 0 k 1) Sha256.initial
        fun i state => pure (ForInStep.yield
          (sha256CompressWords state (extractBlockWords data (64 * i))))) =
      Array.ofFn (multiBlockFold sha256Compress initialShaState
        ((List.range k).map (fun b (j : Fin 16) => (extractBlockWords data (64 * b))[j.val]!))) := by
    intro k
    induction k with
    | zero =>
      change Sha256.initial = Array.ofFn initialShaState
      decide
    | succ m ih =>
      rw [List.range'_concat, Nat.zero_add, Nat.one_mul,
          forIn_id_append (List.range' 0 m 1) [m] Sha256.initial _,
          forIn_id_singleton, List.range_succ, List.map_append, List.map_singleton]
      have hFoldApp : ∀ (xs : List ShaBlock) (b : ShaBlock) (st : ShaState),
          multiBlockFold sha256Compress st (xs ++ [b]) =
          sha256Compress (multiBlockFold sha256Compress st xs) b := by
        intro xs b st
        induction xs generalizing st with
        | nil => rfl
        | cons x rest ihx => exact ihx (sha256Compress st x)
      rw [hFoldApp, ih]
      unfold sha256Compress
      dsimp only
      rw [array_ofFn_fin_getElem! (extractBlockWords data (64 * m)) (extractBlockWords_size data (64 * m)),
          array_ofFn_fin_getElem! _ (sha256CompressWords_size _ _)]
  rw [hFoldAux (data.size / 64)]
  let stFin := multiBlockFold sha256Compress initialShaState
    ((List.range (data.size / 64)).map
      (fun b (j : Fin 16) => (extractBlockWords data (64 * b))[j.val]!))
  unfold stateToBytes
  apply congrArg ByteArray.mk
  apply congrArg Array.ofFn
  funext i
  have hwLt : i.val / 4 < (Array.ofFn stFin).size := by simp; omega
  rw [getElem!_pos (Array.ofFn stFin) (i.val / 4) hwLt, Array.getElem_ofFn]

def DataWire (n : Nat) (u : Nat) : Prop :=
  (u < n ∧ u < 32767) ∨ (∃ i, i < n ∧ i < 32767 ∧ u = SPLIFF_M + i)

theorem DataWire.mono {n₁ n₂ u : Nat} (h : DataWire n₁ u) (hle : n₁ ≤ n₂) : DataWire n₂ u := by
  rcases h with ⟨h1, h2⟩ | ⟨i, h1, h2, rfl⟩
  · exact Or.inl ⟨Nat.lt_of_lt_of_le h1 hle, h2⟩
  · exact Or.inr ⟨i, Nat.lt_of_lt_of_le h1 hle, h2, rfl⟩

theorem DataWire.toReal {n u : Nat} (h : DataWire n u) : RealWire n u := by
  rcases h with ⟨h1, _⟩ | h2
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

theorem DataWire.portWire_eq_wireVal {n u : Nat} (h : DataWire n u)
    (tr : BitTrace) (col : Nat) (w v : Array Int)
    (hTr : ∀ j < 32767, tr.w col j = w[j]! ∧ tr.v col j = v[j]!) :
    portWire tr col u = wireVal w v u := by
  rcases h with ⟨_, huB⟩ | ⟨i, _, hiB, rfl⟩
  · have hltM : u < SPLIFF_M := Nat.lt_trans huB (by decide : 32767 < SPLIFF_M)
    unfold portWire
    simp only [hltM, ite_true]
    rw [(hTr u huB).1, (wireVal_characterization w v u huB).2.2.1]
  · have hgeM : ¬ (SPLIFF_M + i < SPLIFF_M) := by omega
    unfold portWire
    simp only [hgeM, ite_false, Nat.add_sub_cancel_left]
    rw [(hTr i hiB).2, (wireVal_characterization w v i hiB).2.2.2]

theorem addWords_dataWires (x y : Cone.Word) (n : Nat) (hxSz : x.size = n)
    (d : Cone.Dag) (hdLt : d.size + n ≤ 32767) :
    let res := (addWordsOp x y).run d
    ∀ i < n, DataWire res.2.size res.1[i]! := by
  intro res
  have hCap : (Array.emptyWithCapacity x.size : Array Nat) = #[] := rfl
  have hR : [:n].size = n := by simp
  let addStep : Nat → (Cone.Word × Nat) → Cone.Build (Cone.Word × Nat) :=
    fun i st => do
      let pr ← gateOp (plusOp [x[i]!, y[i]!, st.2])
      pure (st.1.push pr.2, pr.1)
  obtain ⟨loopRes, hLoopEq⟩ :
      ∃ p, (forIn (m := Cone.Build) (List.range' 0 n 1) ((#[] : Cone.Word), Cone.noWire)
        (fun i st => do let st' ← addStep i st; pure (ForInStep.yield st'))).run d = p :=
    ⟨_, rfl⟩
  have hBodyEq :
      (forIn (m := Cone.Build) (List.range' 0 n 1) ((#[] : Cone.Word), Cone.noWire) fun i st => do
        let (q, r) ← gateOp (plusOp [x[i]!, y[i]!, st.2])
        pure (ForInStep.yield (st.1.push r, q))) =
      (forIn (m := Cone.Build) (List.range' 0 n 1) ((#[] : Cone.Word), Cone.noWire)
        fun i st => do let st' ← addStep i st; pure (ForInStep.yield st')) := by
    apply congrArg (forIn (m := Cone.Build) (List.range' 0 n 1) ((#[] : Cone.Word), Cone.noWire))
    funext i st
    dsimp only [addStep]
    rfl
  have hRunEq : res = (loopRes.1.1, loopRes.2) := by
    dsimp only [res, addWordsOp]
    rw [hCap, hxSz]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hR, build_run_bind, build_run_pure]
    rw [hBodyEq, hLoopEq]
  let Str : Nat → (Cone.Word × Nat) → Cone.Dag → Prop := fun k st dk =>
    dk.size = d.size + k ∧ st.1.size = k ∧ ∀ i < k, DataWire dk.size st.1[i]!
  have hInv := build_forIn_range_zero_inv n ((#[] : Cone.Word), Cone.noWire)
    addStep Str (fun _ _ _ _ _ => True) d
    ⟨Nat.add_zero _, rfl, fun _ h => by omega⟩
    (fun k hk st dk ⟨hdkSz, houtSz, houtDW⟩ => by
      simp only [addStep, build_run_bind, build_run_pure]
      have hG := gateOp_plus_sound [x[k]!, y[k]!, st.2] dk (by omega)
      refine ⟨hG.2.2.1, by rw [hG.2.2.2.1, hdkSz]; omega, by simp [Array.size_push, houtSz], ?_⟩
      intro i hi
      by_cases hik : i < k
      · rw [array_push_getElem!_lt st.1 _ i (by omega)]
        exact DataWire.mono (houtDW i hik) hG.2.2.1.1
      · have hieq : i = k := by omega
        subst hieq
        rw [← houtSz, array_push_getElem!_eq, houtSz, hG.2.1]
        exact Or.inr ⟨dk.size, by rw [hG.2.2.2.1]; omega, by omega, rfl⟩)
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial)
  rw [hLoopEq] at hInv
  rw [hRunEq]
  exact hInv.2.1.2.2

/-- 32-bit boolean word predicate matching a `UInt32` value in little-endian bit order. -/
def WordMatchesU32 (w V : Array Int) (W : Cone.Word) (u : UInt32) : Prop :=
  W.size = 32 ∧ (∀ i < 32, IsBitInt (wireVal w V W[i]!)) ∧ wordVal w V W = u.toNat

theorem wordMatchesU32_bit {w V : Array Int} {W : Cone.Word} {u : UInt32}
    (h : WordMatchesU32 w V W u) (i : Nat) (hi : i < 32) :
    wireVal w V W[i]! = Int.ofNat ((u.toNat >>> i) % 2) ∧
    (wireVal w V W[i]!).toNat = (u.toNat >>> i) % 2 := by
  have h1 := wordVal_bit w V W (by rw [h.1]; exact h.2.1) i (by rw [h.1]; exact hi)
  rw [h.2.2] at h1
  refine ⟨h1.symm, ?_⟩
  rw [← h1]; rfl

theorem addWords32_u32_sound (x y : Cone.Word) (hxSz : x.size = 32) (hySz : y.size = 32)
    (d : Cone.Dag) (hdLt : d.size + 32 ≤ 32767)
    (hxSc : ∀ i < 32, RealWire d.size x[i]!)
    (hySc : ∀ i < 32, RealWire d.size y[i]!) :
    let res := (addWordsOp x y).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 32 ∧ res.1.size = 32 ∧
    (∀ i < 32, DataWire res.2.size res.1[i]!) ∧
    (∀ i < 32, RealWire res.2.size res.1[i]!) ∧
    (∀ D w (ux uy : UInt32), IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      WordMatchesU32 w V x ux → WordMatchesU32 w V y uy →
      (∀ t < 32, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      WordMatchesU32 w V res.1 (ux + uy)) := by
  have hA := addWords_sound x y 32 hxSz hySz d hdLt hxSc hySc
  have hDW := addWords_dataWires x y 32 hxSz d hdLt
  refine ⟨hA.1, hA.2.1, hA.2.2.1, hDW, hA.2.2.2.1, ?_⟩
  intro D w ux uy hPreD hAmb V hxM hyM
  have hS := hA.2.2.2.2 D w hPreD hAmb hxM.2.1 hyM.2.1
  refine ⟨fun t ht => ⟨(hS.1 t ht).1, (hS.1 t ht).2.1⟩,
          hA.2.2.1, fun i hi => (hS.1 i hi).2.2, ?_⟩
  rw [hS.2.2, hxM.2.2, hyM.2.2, UInt32.toNat_add]

private theorem u32_add4_toNat_mod (u1 u2 u3 u4 : UInt32) :
    (u1.toNat + u2.toNat + u3.toNat + u4.toNat) % 2 ^ 32 = (u1 + u2 + u3 + u4).toNat := by
  simp only [UInt32.toNat_add]
  omega

private theorem u32_add3_assoc_toNat_mod (u1 u2 u3 : UInt32) :
    (u1.toNat + u2.toNat + u3.toNat) % 2 ^ 32 = (u1 + (u2 + u3)).toNat := by
  simp only [UInt32.toNat_add]
  omega

private theorem u32_add5_toNat_mod (u1 u2 u3 u4 u5 : UInt32) :
    (u1.toNat + u2.toNat + u3.toNat + u4.toNat + u5.toNat) % 2 ^ 32 =
    (u1 + u2 + u3 + u4 + u5).toNat := by
  simp only [UInt32.toNat_add]
  omega

theorem wideWord_sum4_u32_sound (w1 w2 w3 w4 : Cone.Word)
    (d : Cone.Dag) (hdLt : d.size + 64 ≤ 32767)
    (h1Sc : ∀ i < 32, RealWire d.size w1[i]!)
    (h2Sc : ∀ i < 32, RealWire d.size w2[i]!)
    (h3Sc : ∀ i < 32, RealWire d.size w3[i]!)
    (h4Sc : ∀ i < 32, RealWire d.size w4[i]!) :
    let res := (wideWordOp (fun i => [w1[i]!, w2[i]!, w3[i]!, w4[i]!])).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 64 ∧ res.1.size = 32 ∧
    (∀ i < 32, RealWire res.2.size res.1[i]!) ∧
    (∀ D w (u1 u2 u3 u4 : UInt32), IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      WordMatchesU32 w V w1 u1 → WordMatchesU32 w V w2 u2 →
      WordMatchesU32 w V w3 u3 → WordMatchesU32 w V w4 u4 →
      (∀ t < 64, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      WordMatchesU32 w V res.1 (u1 + u2 + u3 + u4)) := by
  let xs : Nat → List Nat := fun i => [w1[i]!, w2[i]!, w3[i]!, w4[i]!]
  have hW := wideWord_sound xs d hdLt (fun i hi u hu => by
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact (h1Sc i hi).toScoped
    · exact (h2Sc i hi).toScoped
    · exact (h3Sc i hi).toScoped
    · exact (h4Sc i hi).toScoped)
  refine ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, ?_⟩
  intro D w u1 u2 u3 u4 hPreD hAmb V hm1 hm2 hm3 hm4
  have hBnd : ∀ i < 32, 0 ≤ wireSum w V (xs i) ∧ wireSum w V (xs i) ≤ 5 := by
    intro i hi
    have b1 := isBitInt_bounds (hm1.2.1 i hi)
    have b2 := isBitInt_bounds (hm2.2.1 i hi)
    have b3 := isBitInt_bounds (hm3.2.1 i hi)
    have b4 := isBitInt_bounds (hm4.2.1 i hi)
    simp only [xs, wireSum]; omega
  obtain ⟨hWV, houtBits, houtVal⟩ := hW.2.2.2.2 D w hPreD hAmb hBnd
  refine ⟨hWV, hW.2.2.1, houtBits, ?_⟩
  have hRec := bitWeightedSum_eq_rec w V xs
    (fun k => u32PrefixVal u1 k + u32PrefixVal u2 k + u32PrefixVal u3 k + u32PrefixVal u4 k)
    rfl
    (fun k hk => by
      rw [u32PrefixVal_succ, u32PrefixVal_succ, u32PrefixVal_succ, u32PrefixVal_succ]
      have e1 := (wordMatchesU32_bit hm1 k hk).1
      have e2 := (wordMatchesU32_bit hm2 k hk).1
      have e3 := (wordMatchesU32_bit hm3 k hk).1
      have e4 := (wordMatchesU32_bit hm4 k hk).1
      have hSum : (wireSum w V (xs k)).toNat =
          (u1.toNat >>> k) % 2 + (u2.toNat >>> k) % 2 +
          (u3.toNat >>> k) % 2 + (u4.toNat >>> k) % 2 := by
        simp only [xs, wireSum, e1, e2, e3, e4, Int.add_zero, Int.ofNat_eq_natCast]
        norm_cast
        rw [← Nat.add_assoc, ← Nat.add_assoc]
        rfl
      rw [hSum, Nat.add_mul, Nat.add_mul, Nat.add_mul]
      omega)
  rw [houtVal, hRec, u32PrefixVal_full, u32PrefixVal_full, u32PrefixVal_full,
      u32PrefixVal_full, u32_add4_toNat_mod]

theorem wideWord_sum3_u32_sound (w1 w2 w3 : Cone.Word)
    (d : Cone.Dag) (hdLt : d.size + 64 ≤ 32767)
    (h1Sc : ∀ i < 32, RealWire d.size w1[i]!)
    (h2Sc : ∀ i < 32, RealWire d.size w2[i]!)
    (h3Sc : ∀ i < 32, RealWire d.size w3[i]!) :
    let res := (wideWordOp (fun i => [w1[i]!, w2[i]!, w3[i]!])).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 64 ∧ res.1.size = 32 ∧
    (∀ i < 32, RealWire res.2.size res.1[i]!) ∧
    (∀ D w (u1 u2 u3 : UInt32), IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      WordMatchesU32 w V w1 u1 → WordMatchesU32 w V w2 u2 → WordMatchesU32 w V w3 u3 →
      (∀ t < 64, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      WordMatchesU32 w V res.1 (u1 + (u2 + u3))) := by
  let xs : Nat → List Nat := fun i => [w1[i]!, w2[i]!, w3[i]!]
  have hW := wideWord_sound xs d hdLt (fun i hi u hu => by
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact (h1Sc i hi).toScoped
    · exact (h2Sc i hi).toScoped
    · exact (h3Sc i hi).toScoped)
  refine ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, ?_⟩
  intro D w u1 u2 u3 hPreD hAmb V hm1 hm2 hm3
  have hBnd : ∀ i < 32, 0 ≤ wireSum w V (xs i) ∧ wireSum w V (xs i) ≤ 5 := by
    intro i hi
    have b1 := isBitInt_bounds (hm1.2.1 i hi)
    have b2 := isBitInt_bounds (hm2.2.1 i hi)
    have b3 := isBitInt_bounds (hm3.2.1 i hi)
    simp only [xs, wireSum]; omega
  obtain ⟨hWV, houtBits, houtVal⟩ := hW.2.2.2.2 D w hPreD hAmb hBnd
  refine ⟨hWV, hW.2.2.1, houtBits, ?_⟩
  have hRec := bitWeightedSum_eq_rec w V xs
    (fun k => u32PrefixVal u1 k + u32PrefixVal u2 k + u32PrefixVal u3 k)
    rfl
    (fun k hk => by
      rw [u32PrefixVal_succ, u32PrefixVal_succ, u32PrefixVal_succ]
      have e1 := (wordMatchesU32_bit hm1 k hk).1
      have e2 := (wordMatchesU32_bit hm2 k hk).1
      have e3 := (wordMatchesU32_bit hm3 k hk).1
      have hSum : (wireSum w V (xs k)).toNat =
          (u1.toNat >>> k) % 2 + (u2.toNat >>> k) % 2 + (u3.toNat >>> k) % 2 := by
        simp only [xs, wireSum, e1, e2, e3, Int.add_zero, Int.ofNat_eq_natCast]
        norm_cast
        rw [← Nat.add_assoc]
        rfl
      rw [hSum, Nat.add_mul, Nat.add_mul]
      omega)
  rw [houtVal, hRec, u32PrefixVal_full, u32PrefixVal_full, u32PrefixVal_full,
      u32_add3_assoc_toNat_mod]

theorem wideWord_t1_u32_sound (v7 t wj : Cone.Word) (ch : Array (Nat × Nat)) (kj : UInt32)
    (d : Cone.Dag) (hdLt : d.size + 64 ≤ 32767)
    (hv7Sc : ∀ i < 32, RealWire d.size v7[i]!)
    (htSc : ∀ i < 32, RealWire d.size t[i]!)
    (hchSc : ∀ i < 32, RealWire d.size ch[i]!.1 ∧ RealWire d.size ch[i]!.2)
    (hwjSc : ∀ i < 32, RealWire d.size wj[i]!) :
    let xs : Nat → List Nat := fun i =>
      let k := if (kj >>> i.toUInt32) &&& 1 == 1 then Cone.unitWire else Cone.noWire
      [v7[i]!, t[i]!, ch[i]!.1, ch[i]!.2, k, wj[i]!]
    let res := (wideWordOp xs).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 64 ∧ res.1.size = 32 ∧
    (∀ i < 32, RealWire res.2.size res.1[i]!) ∧
    (∀ D w (uh ut uch uw : UInt32), IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      WordMatchesU32 w V v7 uh → WordMatchesU32 w V t ut → WordMatchesU32 w V wj uw →
      (∀ i < 32, wireVal w V ch[i]!.1 + wireVal w V ch[i]!.2 =
                 Int.ofNat (((uch.toNat) >>> i) % 2)) →
      (∀ r < 64, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      WordMatchesU32 w V res.1 (uh + ut + uch + kj + uw)) := by
  intro xs
  have hW := wideWord_sound xs d hdLt (fun i hi u hu => by
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hv7Sc i hi).toScoped
    · exact (htSc i hi).toScoped
    · exact (hchSc i hi).1.toScoped
    · exact (hchSc i hi).2.toScoped
    · exact ScopedWire.mono (const_wire_val_eq #[] #[] kj i hi).1 (Nat.zero_le _)
    · exact (hwjSc i hi).toScoped)
  refine ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, ?_⟩
  intro D w uh ut uch uw hPreD hAmb V hmh hmt hmw hchEq
  have hXsVal : ∀ i < 32,
      wireSum w V (xs i) =
      Int.ofNat (((uh.toNat >>> i) % 2) + ((ut.toNat >>> i) % 2) +
                 ((uch.toNat >>> i) % 2) + ((kj.toNat >>> i) % 2) +
                 ((uw.toNat >>> i) % 2)) := by
    intro i hi
    have eh := (wordMatchesU32_bit hmh i hi).1
    have et := (wordMatchesU32_bit hmt i hi).1
    have ew := (wordMatchesU32_bit hmw i hi).1
    have ek := (const_wire_val_eq w V kj i hi).2.2
    have ech := hchEq i hi
    simp only [xs, wireSum, eh, et, ew, Int.add_zero]
    rw [ek]
    have hChAssoc :
        wireVal w V ch[i]!.1 +
          (wireVal w V ch[i]!.2 + (Int.ofNat (kj.toNat >>> i % 2) + Int.ofNat (uw.toNat >>> i % 2))) =
        (wireVal w V ch[i]!.1 + wireVal w V ch[i]!.2) +
          (Int.ofNat (kj.toNat >>> i % 2) + Int.ofNat (uw.toNat >>> i % 2)) := by omega
    rw [hChAssoc, ech]
    simp only [Int.ofNat_eq_natCast]
    omega
  have hBnd : ∀ i < 32, 0 ≤ wireSum w V (xs i) ∧ wireSum w V (xs i) ≤ 5 := by
    intro i hi
    rw [hXsVal i hi]
    simp only [Int.ofNat_eq_natCast]
    omega
  obtain ⟨hWV, houtBits, houtVal⟩ := hW.2.2.2.2 D w hPreD hAmb hBnd
  refine ⟨hWV, hW.2.2.1, houtBits, ?_⟩
  have hRec := bitWeightedSum_eq_rec w V xs
    (fun k => u32PrefixVal uh k + u32PrefixVal ut k + u32PrefixVal uch k +
              u32PrefixVal kj k + u32PrefixVal uw k)
    rfl
    (fun k hk => by
      rw [u32PrefixVal_succ, u32PrefixVal_succ, u32PrefixVal_succ,
          u32PrefixVal_succ, u32PrefixVal_succ, hXsVal k hk]
      have hToNat : (Int.ofNat (((uh.toNat >>> k) % 2) + ((ut.toNat >>> k) % 2) +
          ((uch.toNat >>> k) % 2) + ((kj.toNat >>> k) % 2) +
          ((uw.toNat >>> k) % 2))).toNat =
          ((uh.toNat >>> k) % 2) + ((ut.toNat >>> k) % 2) +
          ((uch.toNat >>> k) % 2) + ((kj.toNat >>> k) % 2) +
          ((uw.toNat >>> k) % 2) := rfl
      rw [hToNat, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
      omega)
  rw [houtVal, hRec, u32PrefixVal_full, u32PrefixVal_full, u32PrefixVal_full,
      u32PrefixVal_full, u32PrefixVal_full, u32_add5_toNat_mod]

private theorem build_bind_pure_assoc_c {α β γ : Type}
    (m : Cone.Build α) (f : α → β) (g : β → Cone.Build γ) :
    (do let b ← (do let a ← m; pure (f a)); g b) = (do let a ← m; g (f a)) := rfl

/-! ### 6A. `Cone.compression` Sub-Loops -/

def inputsWordsLoop (n : Nat) : Cone.Build (Array Cone.Word) :=
  forIn (m := Cone.Build) [:n] (#[] : Array Cone.Word) fun _ acc => do
    let w ← Cone.inputs 32
    pure (ForInStep.yield (acc.push w))

theorem inputsWordsLoop_sound (n : Nat) (d : Cone.Dag)
    (hdLt : d.size + 32 * n ≤ 32767) :
    let res := (inputsWordsLoop n).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 32 * n ∧ res.1.size = n ∧
    (∀ k < n, res.1[k]!.size = 32 ∧ ∀ i < 32, RealWire res.2.size res.1[k]![i]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ t < 32 * n, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ k < n, (∀ i < 32, IsBitInt (wireVal w V res.1[k]![i]!) ∧
                           wireVal w V res.1[k]![i]! = w[d.size + 32 * k + i]!) ∧
                wordVal w V res.1[k]! =
                  listBitsToNat ((List.range 32).map (fun i => w[d.size + 32 * k + i]!)))) := by
  unfold inputsWordsLoop
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hR : [:n].size = n := by simp
  rw [hR]
  let stepFn : Nat → Array Cone.Word → Cone.Build (Array Cone.Word) := fun _ acc => do
    let w ← Cone.inputs 32
    pure (acc.push w)
  let Str : Nat → Array Cone.Word → Cone.Dag → Prop := fun m acc dm =>
    IsPrefix d dm ∧ dm.size = d.size + 32 * m ∧ acc.size = m ∧
    ∀ k < m, acc[k]!.size = 32 ∧ ∀ i < 32, RealWire dm.size acc[k]![i]!
  let Sem : Cone.Dag → Array Int → Nat → Array Cone.Word → Cone.Dag → Prop :=
    fun D w m acc _ =>
      let V := Cone.evaluate D w 1
      (∀ t < 32 * m, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ k < m, (∀ i < 32, IsBitInt (wireVal w V acc[k]![i]!) ∧
                           wireVal w V acc[k]![i]! = w[d.size + 32 * k + i]!) ∧
                wordVal w V acc[k]! =
                  listBitsToNat ((List.range 32).map (fun i => w[d.size + 32 * k + i]!)))
  have hInv := build_forIn_range_zero_inv n (#[] : Array Cone.Word) stepFn Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, rfl, fun _ h => by omega⟩
    (fun m hm acc dm ⟨hPreDm, hdmSz, haccSz, haccSc⟩ => by
      simp only [stepFn, build_run_bind, build_run_pure]
      have hIn := inputs_sound 32 dm
      refine ⟨hIn.1, IsPrefix.trans hPreDm hIn.1, by rw [hIn.2.1, hdmSz]; omega,
              by simp [Array.size_push, haccSz], ?_⟩
      intro k hk
      by_cases hkm : k < m
      · rw [array_push_getElem!_lt acc _ k (by omega)]
        exact ⟨(haccSc k hkm).1, fun i hi => RealWire.mono ((haccSc k hkm).2 i hi) hIn.1.1⟩
      · have hkeq : k = m := by omega
        subst hkeq
        rw [← haccSz, array_push_getElem!_eq]
        exact ⟨hIn.2.2.1, fun i hi => (hIn.2.2.2.1 i hi).2⟩)
    (fun _ _ _ _ => ⟨fun _ h => by omega, fun _ h => by omega⟩)
    (fun D w hAmb m hm acc dm ⟨hPreDm, hdmSz, haccSz, _⟩ hSemM hPreD => by
      simp only [stepFn, build_run_bind, build_run_pure] at hPreD ⊢
      obtain ⟨hPrevWV, hPrevK⟩ := hSemM
      obtain ⟨inRes, hinEq⟩ : ∃ p, (Cone.inputs 32).run dm = p := ⟨_, rfl⟩
      have hIn := inputs_sound 32 dm
      dsimp only at hIn; rw [hinEq] at hIn hPreD ⊢
      have hLeM : inRes.2.size ≤ SPLIFF_M :=
        Nat.le_of_lt (Nat.lt_of_le_of_lt (by rw [hIn.2.1, hdmSz]; omega : inRes.2.size ≤ 32767)
          (by decide : 32767 < SPLIFF_M))
      have hInS := hIn.2.2.2.2 D w hLeM hPreD hAmb
      refine ⟨?_, ?_⟩
      · intro t ht
        by_cases htOld : t < 32 * m
        · exact hPrevWV t htOld
        · have hSub := hInS.1 (t - 32 * m) (by omega)
          rw [hdmSz] at hSub
          have hIdx : d.size + 32 * m + (t - 32 * m) = d.size + t := by omega
          rw [hIdx] at hSub
          exact ⟨hSub.2.2.1, by rw [hSub.2.1]; exact hSub.2.2.1⟩
      · intro k hk
        by_cases hkm : k < m
        · rw [array_push_getElem!_lt acc _ k (by omega)]
          exact hPrevK k hkm
        · have hkeq : k = m := by omega
          subst hkeq
          rw [← haccSz, array_push_getElem!_eq, haccSz]
          refine ⟨fun i hi => ?_, ?_⟩
          · have hEl := hInS.1 i hi
            rw [hdmSz] at hEl
            exact ⟨hEl.2.2.2, hEl.1⟩
          · rw [hInS.2, hdmSz])
  exact ⟨hInv.1, hInv.2.1.2.1, hInv.2.1.2.2.1, hInv.2.1.2.2.2, hInv.2.2⟩

/-- Pure message-schedule expansion loop (`j ∈ 16..63`) matching `sha256CompressWords`. -/
def shaScheduleWords (blk : Array UInt32) : Array UInt32 :=
  Id.run <| forIn (m := Id) [16:64] blk fun i w =>
    let x := w[i - 15]!
    let y := w[i - 2]!
    pure (ForInStep.yield (w.push (w[i - 16]! + (shaRot x 7 ^^^ shaRot x 18 ^^^ (x >>> 3)) +
      w[i - 7]! + (shaRot y 17 ^^^ shaRot y 19 ^^^ (y >>> 10)))))

def msgScheduleBuild (wInit : Array Cone.Word) : Cone.Build (Array Cone.Word) :=
  forIn (m := Cone.Build) [16:64] wInit fun j w => do
    let s ← sigmaOp w[j - 15]! 7 18 3 true
    let t ← sigmaOp w[j - 2]! 17 19 10 true
    let u ← wideWordOp fun i => [w[j - 16]![i]!, s[i]!, w[j - 7]![i]!, t[i]!]
    pure (ForInStep.yield (w.push u))

theorem msgScheduleBuild_sound (wInit : Array Cone.Word) (hwSz : wInit.size = 16)
    (d : Cone.Dag) (hdLt : d.size + 6144 ≤ 32767)
    (hwSc : ∀ k < 16, wInit[k]!.size = 32 ∧ ∀ i < 32, RealWire d.size wInit[k]![i]!) :
    let res := (msgScheduleBuild wInit).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 6144 ∧ res.1.size = 64 ∧
    (∀ k < 64, res.1[k]!.size = 32 ∧ ∀ i < 32, RealWire res.2.size res.1[k]![i]!) ∧
    (∀ D w (blk : Array UInt32), blk.size = 16 → IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ k < 16, WordMatchesU32 w V wInit[k]! blk[k]!) →
      (∀ t < 6144, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ k < 64, WordMatchesU32 w V res.1[k]! (shaScheduleWords blk)[k]!)) := by
  unfold msgScheduleBuild
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hCount : [16:64].size = 48 := by decide
  rw [hCount]
  let pureStep : Nat → Array UInt32 → Array UInt32 := fun j uArr =>
    let x := uArr[j - 15]!
    let y := uArr[j - 2]!
    uArr.push (uArr[j - 16]! + shaSigma x 7 18 3 true + uArr[j - 7]! + shaSigma y 17 19 10 true)
  let purePrefix : Array UInt32 → Nat → Array UInt32 := fun blk k =>
    Id.run (forIn (m := Id) (List.range' 16 k 1) blk
      fun j uArr => pure (ForInStep.yield (pureStep j uArr)))
  have hPurePrefixSz : ∀ blk, blk.size = 16 → ∀ k ≤ 48, (purePrefix blk k).size = 16 + k := by
    intro blk hblkSz k _
    induction k with
    | zero => exact hblkSz
    | succ m ih =>
      dsimp only [purePrefix]
      rw [List.range'_concat, Nat.one_mul,
          forIn_id_append (List.range' 16 m 1) [16 + m] blk pureStep,
          forIn_id_singleton]
      dsimp only [pureStep]
      rw [Array.size_push, ih (by omega)]; omega
  have hPureScheduleEq : ∀ blk, purePrefix blk 48 = shaScheduleWords blk := by
    intro blk
    unfold shaScheduleWords
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hCount]
    rfl
  let schStep : Nat → Array Cone.Word → Cone.Build (Array Cone.Word) := fun j wArr => do
    let s ← sigmaOp wArr[j - 15]! 7 18 3 true
    let t ← sigmaOp wArr[j - 2]! 17 19 10 true
    let u ← wideWordOp fun i => [wArr[j - 16]![i]!, s[i]!, wArr[j - 7]![i]!, t[i]!]
    pure (wArr.push u)
  let Str : Nat → Array Cone.Word → Cone.Dag → Prop := fun m wArr dm =>
    IsPrefix d dm ∧ dm.size = d.size + 128 * m ∧ wArr.size = 16 + m ∧
    ∀ k < 16 + m, wArr[k]!.size = 32 ∧ ∀ i < 32, RealWire dm.size wArr[k]![i]!
  let Sem : Cone.Dag → Array Int → Nat → Array Cone.Word → Cone.Dag → Prop :=
    fun D w m wArr _ =>
      ∀ (blk : Array UInt32), blk.size = 16 →
        (∀ k < 16, WordMatchesU32 w (Cone.evaluate D w 1) wInit[k]! blk[k]!) →
        (∀ r < 128 * m, IsBitInt w[d.size + r]! ∧ IsBitInt (Cone.evaluate D w 1)[d.size + r]!) ∧
        (∀ k < 16 + m, WordMatchesU32 w (Cone.evaluate D w 1) wArr[k]! (purePrefix blk m)[k]!)
  have hInv := build_forIn_range'_inv 16 48 wInit schStep Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, hwSz, hwSc⟩
    (fun m hm wArr dm ⟨hPreDm, hdmSz, hwArrSz, hwArrSc⟩ => by
      let j := 16 + m
      simp only [schStep, build_run_bind, build_run_pure]
      have h15 : j - 15 < 16 + m := by dsimp [j]; omega
      have h2 : j - 2 < 16 + m := by dsimp [j]; omega
      have h16 : j - 16 < 16 + m := by dsimp [j]; omega
      have h7 : j - 7 < 16 + m := by dsimp [j]; omega
      obtain ⟨sRes, hsEq⟩ : ∃ p, (sigmaOp wArr[j - 15]! 7 18 3 true).run dm = p := ⟨_, rfl⟩
      have hS1 := sigma_sound wArr[j - 15]! (hwArrSc _ h15).1 7 18 3
        (by decide) (by decide) (by decide) true dm (by omega) (hwArrSc _ h15).2
      dsimp only at hS1; rw [hsEq] at hS1 ⊢
      obtain ⟨tRes, htEq⟩ : ∃ p, (sigmaOp wArr[j - 2]! 17 19 10 true).run sRes.2 = p := ⟨_, rfl⟩
      have hS2 := sigma_sound wArr[j - 2]! (hwArrSc _ h2).1 17 19 10
        (by decide) (by decide) (by decide) true sRes.2
        (by rw [hS1.2.1]; omega)
        (fun i hi => RealWire.mono ((hwArrSc _ h2).2 i hi) hS1.1.1)
      dsimp only at hS2; rw [htEq] at hS2 ⊢
      have hPreDmT : IsPrefix dm tRes.2 := IsPrefix.trans hS1.1 hS2.1
      obtain ⟨uRes, huEq⟩ :
          ∃ p, (wideWordOp (fun i => [wArr[j - 16]![i]!, sRes.1[i]!, wArr[j - 7]![i]!, tRes.1[i]!])).run tRes.2 = p :=
        ⟨_, rfl⟩
      have hW := wideWord_sum4_u32_sound wArr[j - 16]! sRes.1 wArr[j - 7]! tRes.1 tRes.2
        (by rw [hS2.2.1, hS1.2.1]; omega)
        (fun i hi => RealWire.mono ((hwArrSc _ h16).2 i hi) hPreDmT.1)
        (fun i hi => RealWire.mono (hS1.2.2.2.1 i hi) hS2.1.1)
        (fun i hi => RealWire.mono ((hwArrSc _ h7).2 i hi) hPreDmT.1)
        hS2.2.2.2.1
      dsimp only at hW; rw [huEq] at hW ⊢
      have hPreStep : IsPrefix dm uRes.2 := IsPrefix.trans hPreDmT hW.1
      refine ⟨hPreStep, IsPrefix.trans hPreDm hPreStep,
              by rw [hW.2.1, hS2.2.1, hS1.2.1, hdmSz]; omega,
              by simp [Array.size_push, hwArrSz]; omega, ?_⟩
      intro k hk
      by_cases hkOld : k < 16 + m
      · rw [array_push_getElem!_lt wArr uRes.1 k (by omega)]
        exact ⟨(hwArrSc k hkOld).1,
               fun i hi => RealWire.mono ((hwArrSc k hkOld).2 i hi) hPreStep.1⟩
      · have hkeq : k = 16 + m := by omega
        subst hkeq
        rw [← hwArrSz, array_push_getElem!_eq]
        exact ⟨hW.2.2.1, hW.2.2.2.1⟩)
    (fun _ _ _ _ _ _ hInit => ⟨fun _ h => by omega, hInit⟩)
    (fun D w hAmb m hm wArr dm ⟨hPreDm, hdmSz, hwArrSz, hwArrSc⟩ hSemM hPreD => by
      let j := 16 + m
      simp only [schStep, build_run_bind, build_run_pure] at hPreD ⊢
      intro blk hblkSz hInit
      obtain ⟨hPrevWV, hPrevWords⟩ := hSemM blk hblkSz hInit
      have h15 : j - 15 < 16 + m := by dsimp [j]; omega
      have h2 : j - 2 < 16 + m := by dsimp [j]; omega
      have h16 : j - 16 < 16 + m := by dsimp [j]; omega
      have h7 : j - 7 < 16 + m := by dsimp [j]; omega
      obtain ⟨sRes, hsEq⟩ : ∃ p, (sigmaOp wArr[j - 15]! 7 18 3 true).run dm = p := ⟨_, rfl⟩
      have hS1 := sigma_sound wArr[j - 15]! (hwArrSc _ h15).1 7 18 3
        (by decide) (by decide) (by decide) true dm (by omega) (hwArrSc _ h15).2
      dsimp only at hS1; rw [hsEq] at hS1 hPreD ⊢
      obtain ⟨tRes, htEq⟩ : ∃ p, (sigmaOp wArr[j - 2]! 17 19 10 true).run sRes.2 = p := ⟨_, rfl⟩
      have hS2 := sigma_sound wArr[j - 2]! (hwArrSc _ h2).1 17 19 10
        (by decide) (by decide) (by decide) true sRes.2
        (by rw [hS1.2.1]; omega)
        (fun i hi => RealWire.mono ((hwArrSc _ h2).2 i hi) hS1.1.1)
      dsimp only at hS2; rw [htEq] at hS2 hPreD ⊢
      have hPreDmT : IsPrefix dm tRes.2 := IsPrefix.trans hS1.1 hS2.1
      obtain ⟨uRes, huEq⟩ :
          ∃ p, (wideWordOp (fun i => [wArr[j - 16]![i]!, sRes.1[i]!, wArr[j - 7]![i]!, tRes.1[i]!])).run tRes.2 = p :=
        ⟨_, rfl⟩
      have hW := wideWord_sum4_u32_sound wArr[j - 16]! sRes.1 wArr[j - 7]! tRes.1 tRes.2
        (by rw [hS2.2.1, hS1.2.1]; omega)
        (fun i hi => RealWire.mono ((hwArrSc _ h16).2 i hi) hPreDmT.1)
        (fun i hi => RealWire.mono (hS1.2.2.2.1 i hi) hS2.1.1)
        (fun i hi => RealWire.mono ((hwArrSc _ h7).2 i hi) hPreDmT.1)
        hS2.2.2.2.1
      dsimp only at hW; rw [huEq] at hW hPreD ⊢
      have hPreTD : IsPrefix tRes.2 D := IsPrefix.trans hW.1 hPreD
      have hPreSD : IsPrefix sRes.2 D := IsPrefix.trans hS2.1 hPreTD
      let pArr := purePrefix blk m
      have hpSz : pArr.size = 16 + m := hPurePrefixSz blk hblkSz m (by omega)
      have hm15 := hPrevWords (j - 15) h15
      have hm2 := hPrevWords (j - 2) h2
      have hm16 := hPrevWords (j - 16) h16
      have hm7 := hPrevWords (j - 7) h7
      have hS1Sem := hS1.2.2.2.2 D w pArr[j - 15]! hPreSD hAmb hm15.2.1 hm15.2.2
      have hS2Sem := hS2.2.2.2.2 D w pArr[j - 2]! hPreTD hAmb hm2.2.1 hm2.2.2
      have hmS : WordMatchesU32 w (Cone.evaluate D w 1) sRes.1 (shaSigma pArr[j - 15]! 7 18 3 true) :=
        ⟨hS1.2.2.1, fun i hi => (hS1Sem.1 i hi).2.2, hS1Sem.2⟩
      have hmT : WordMatchesU32 w (Cone.evaluate D w 1) tRes.1 (shaSigma pArr[j - 2]! 17 19 10 true) :=
        ⟨hS2.2.2.1, fun i hi => (hS2Sem.1 i hi).2.2, hS2Sem.2⟩
      have hWSem := hW.2.2.2.2 D w pArr[j - 16]!
        (shaSigma pArr[j - 15]! 7 18 3 true) pArr[j - 7]!
        (shaSigma pArr[j - 2]! 17 19 10 true) hPreD hAmb hm16 hmS hm7 hmT
      have hPureNext : purePrefix blk (m + 1) =
          pArr.push (pArr[j - 16]! + shaSigma pArr[j - 15]! 7 18 3 true +
            pArr[j - 7]! + shaSigma pArr[j - 2]! 17 19 10 true) := by
        dsimp only [purePrefix]
        rw [List.range'_concat, Nat.one_mul,
            forIn_id_append (List.range' 16 m 1) [16 + m] blk pureStep,
            forIn_id_singleton]
      refine ⟨?_, ?_⟩
      · intro r hr
        by_cases hrOld : r < 128 * m
        · exact hPrevWV r hrOld
        · by_cases hr32 : r < 128 * m + 32
          · have hSub := hS1Sem.1 (r - 128 * m) (by omega)
            rw [hdmSz] at hSub
            have hIdx : d.size + 128 * m + (r - 128 * m) = d.size + r := by omega
            rw [hIdx] at hSub; exact ⟨hSub.1, hSub.2.1⟩
          · by_cases hr64 : r < 128 * m + 64
            · have hSub := hS2Sem.1 (r - (128 * m + 32)) (by omega)
              rw [hS1.2.1, hdmSz] at hSub
              have hIdx : d.size + 128 * m + 32 + (r - (128 * m + 32)) = d.size + r := by omega
              rw [hIdx] at hSub; exact ⟨hSub.1, hSub.2.1⟩
            · have hSub := hWSem.1 (r - (128 * m + 64)) (by omega)
              rw [hS2.2.1, hS1.2.1, hdmSz] at hSub
              have hIdx : d.size + 128 * m + 32 + 32 + (r - (128 * m + 64)) = d.size + r := by omega
              rwa [hIdx] at hSub
      · rw [hPureNext]
        intro k hk
        by_cases hkOld : k < 16 + m
        · rw [array_push_getElem!_lt wArr uRes.1 k (by omega),
              array_push_getElem!_lt pArr _ k (by omega)]
          exact hPrevWords k hkOld
        · have hkeq : k = 16 + m := by omega
          subst hkeq
          rw [← hwArrSz, array_push_getElem!_eq, hwArrSz, ← hpSz, array_push_getElem!_eq]
          exact hWSem.2)
  obtain ⟨hPre, ⟨_, hd'Sz, hw64Sz, hw64Sc⟩, hSem⟩ := hInv
  have hd'Sz6144 : d.size + 128 * 48 = d.size + 6144 :=
    congrArg (d.size + ·) (by decide : 128 * 48 = 6144)
  rw [hd'Sz6144] at hd'Sz
  have h64 : 16 + 48 = 64 := rfl
  rw [h64] at hw64Sz hw64Sc
  refine ⟨hPre, hd'Sz, hw64Sz, hw64Sc, ?_⟩
  intro D w blk hblkSz hPreD hAmb hInit
  have hRes := hSem D w hPreD hAmb blk hblkSz hInit
  rw [hPureScheduleEq blk] at hRes
  exact hRes

def chMajLoop (a e v1 v2 v5 v6 : Cone.Word) : Cone.Build (Array (Nat × Nat) × Cone.Word) :=
  forIn (m := Cone.Build) [:32] ((#[] : Array (Nat × Nat)), (#[] : Cone.Word)) fun i st => do
    let (f, _) ← gateOp (plusOp [e[i]!, v5[i]!])
    let (g, _) ← gateOp [(Cone.unitWire, 1), (e[i]!, -1), (v6[i]!, 1)]
    let ch := st.1.push (f, g)
    let (m, _) ← gateOp (plusOp [a[i]!, v1[i]!, v2[i]!])
    let maj := st.2.push m
    pure (ForInStep.yield (ch, maj))

theorem chMajLoop_sound (a e v1 v2 v5 v6 : Cone.Word)
    (d : Cone.Dag) (hdLt : d.size + 96 ≤ 32767)
    (haSc : ∀ i < 32, RealWire d.size a[i]!)
    (heSc : ∀ i < 32, RealWire d.size e[i]!)
    (h1Sc : ∀ i < 32, RealWire d.size v1[i]!)
    (h2Sc : ∀ i < 32, RealWire d.size v2[i]!)
    (h5Sc : ∀ i < 32, RealWire d.size v5[i]!)
    (h6Sc : ∀ i < 32, RealWire d.size v6[i]!) :
    let res := (chMajLoop a e v1 v2 v5 v6).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 96 ∧
    res.1.1.size = 32 ∧ res.1.2.size = 32 ∧
    (∀ i < 32, RealWire res.2.size res.1.1[i]!.1 ∧ RealWire res.2.size res.1.1[i]!.2) ∧
    (∀ i < 32, RealWire res.2.size res.1.2[i]!) ∧
    (∀ D w (ua ub uc ue uf ug : UInt32), IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      WordMatchesU32 w V a ua → WordMatchesU32 w V v1 ub → WordMatchesU32 w V v2 uc →
      WordMatchesU32 w V e ue → WordMatchesU32 w V v5 uf → WordMatchesU32 w V v6 ug →
      (∀ r < 96, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ i < 32, wireVal w V res.1.1[i]!.1 + wireVal w V res.1.1[i]!.2 =
                 Int.ofNat (((shaCh ue uf ug).toNat >>> i) % 2)) ∧
      WordMatchesU32 w V res.1.2 (shaMaj ua ub uc)) := by
  intro res
  have hR : [:32].size = 32 := by simp
  let cmStep : Nat → (Array (Nat × Nat) × Cone.Word) → Cone.Build (Array (Nat × Nat) × Cone.Word) :=
    fun i st => do
      let pr1 ← gateOp (plusOp [e[i]!, v5[i]!])
      let pr2 ← gateOp [(Cone.unitWire, 1), (e[i]!, -1), (v6[i]!, 1)]
      let pr3 ← gateOp (plusOp [a[i]!, v1[i]!, v2[i]!])
      pure (st.1.push (pr1.1, pr2.1), st.2.push pr3.1)
  obtain ⟨loopRes, hLoopEq⟩ :
      ∃ p, (forIn (m := Cone.Build) (List.range' 0 32 1)
        ((#[] : Array (Nat × Nat)), (#[] : Cone.Word))
        (fun i st => do let st' ← cmStep i st; pure (ForInStep.yield st'))).run d = p :=
    ⟨_, rfl⟩
  have hBodyEq :
      (forIn (m := Cone.Build) (List.range' 0 32 1)
        ((#[] : Array (Nat × Nat)), (#[] : Cone.Word)) fun i st => do
          let (f, _) ← gateOp (plusOp [e[i]!, v5[i]!])
          let (g, _) ← gateOp [(Cone.unitWire, 1), (e[i]!, -1), (v6[i]!, 1)]
          let (m, _) ← gateOp (plusOp [a[i]!, v1[i]!, v2[i]!])
          pure (ForInStep.yield (st.1.push (f, g), st.2.push m))) =
      (forIn (m := Cone.Build) (List.range' 0 32 1)
        ((#[] : Array (Nat × Nat)), (#[] : Cone.Word))
        fun i st => do let st' ← cmStep i st; pure (ForInStep.yield st')) := by
    apply congrArg (forIn (m := Cone.Build) (List.range' 0 32 1)
      ((#[] : Array (Nat × Nat)), (#[] : Cone.Word)))
    funext i st
    rfl
  have hRunEq : res = loopRes := by
    dsimp only [res, chMajLoop]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hR]
    rw [hBodyEq, hLoopEq]
  let Str : Nat → (Array (Nat × Nat) × Cone.Word) → Cone.Dag → Prop := fun k st dk =>
    IsPrefix d dk ∧ dk.size = d.size + 3 * k ∧ st.1.size = k ∧ st.2.size = k ∧
    (∀ i < k, RealWire dk.size st.1[i]!.1 ∧ RealWire dk.size st.1[i]!.2) ∧
    (∀ i < k, RealWire dk.size st.2[i]!)
  let Sem : Cone.Dag → Array Int → Nat → (Array (Nat × Nat) × Cone.Word) → Cone.Dag → Prop :=
    fun D w k st _ =>
      ∀ (ua ub uc ue uf ug : UInt32),
        WordMatchesU32 w (Cone.evaluate D w 1) a ua →
        WordMatchesU32 w (Cone.evaluate D w 1) v1 ub →
        WordMatchesU32 w (Cone.evaluate D w 1) v2 uc →
        WordMatchesU32 w (Cone.evaluate D w 1) e ue →
        WordMatchesU32 w (Cone.evaluate D w 1) v5 uf →
        WordMatchesU32 w (Cone.evaluate D w 1) v6 ug →
        (∀ r < 3 * k, IsBitInt w[d.size + r]! ∧ IsBitInt (Cone.evaluate D w 1)[d.size + r]!) ∧
        (∀ i < k, wireVal w (Cone.evaluate D w 1) st.1[i]!.1 +
                  wireVal w (Cone.evaluate D w 1) st.1[i]!.2 =
                  Int.ofNat (((shaCh ue uf ug).toNat >>> i) % 2)) ∧
        (∀ i < k, IsBitInt (wireVal w (Cone.evaluate D w 1) st.2[i]!) ∧
                  wireVal w (Cone.evaluate D w 1) st.2[i]! =
                    Int.ofNat (((shaMaj ua ub uc).toNat >>> i) % 2))
  have hInv := build_forIn_range_zero_inv 32 ((#[] : Array (Nat × Nat)), (#[] : Cone.Word))
    cmStep Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, rfl, rfl, fun _ h => by omega, fun _ h => by omega⟩
    (fun k hk st dk ⟨hPreDk, hdkSz, hchSz, hmajSz, hchSc, hmajSc⟩ => by
      simp only [cmStep, build_run_bind, build_run_pure]
      obtain ⟨s1, hs1Eq⟩ : ∃ p, (gateOp (plusOp [e[k]!, v5[k]!])).run dk = p := ⟨_, rfl⟩
      have hG1 := gateOp_plus_sound [e[k]!, v5[k]!] dk (by omega)
      dsimp only at hG1; rw [hs1Eq] at hG1 ⊢
      obtain ⟨s2, hs2Eq⟩ : ∃ p, (gateOp [(Cone.unitWire, 1), (e[k]!, -1), (v6[k]!, 1)]).run s1.2 = p :=
        ⟨_, rfl⟩
      have hG2 := gateOp_neg_and_sound e[k]! v6[k]! s1.2 (by rw [hG1.2.2.2.1]; omega)
      dsimp only at hG2; rw [hs2Eq] at hG2 ⊢
      obtain ⟨s3, hs3Eq⟩ : ∃ p, (gateOp (plusOp [a[k]!, v1[k]!, v2[k]!])).run s2.2 = p := ⟨_, rfl⟩
      have hG3 := gateOp_plus_sound [a[k]!, v1[k]!, v2[k]!] s2.2
        (by rw [hG2.2.2.2.1, hG1.2.2.2.1]; omega)
      dsimp only at hG3; rw [hs3Eq] at hG3 ⊢
      have hPreStep : IsPrefix dk s3.2 :=
        IsPrefix.trans hG1.2.2.1 (IsPrefix.trans hG2.2.2.1 hG3.2.2.1)
      refine ⟨hPreStep, IsPrefix.trans hPreDk hPreStep,
              by rw [hG3.2.2.2.1, hG2.2.2.2.1, hG1.2.2.2.1, hdkSz]; omega,
              by simp [Array.size_push, hchSz],
              by simp [Array.size_push, hmajSz], ?_, ?_⟩
      · intro i hi
        by_cases hik : i < k
        · rw [array_push_getElem!_lt st.1 _ i (by omega)]
          exact ⟨RealWire.mono (hchSc i hik).1 hPreStep.1,
                 RealWire.mono (hchSc i hik).2 hPreStep.1⟩
        · have hieq : i = k := by omega
          subst hieq
          rw [← hchSz, array_push_getElem!_eq]
          exact ⟨RealWire.mono hG1.2.2.2.2.1 (Nat.le_trans hG2.2.2.1.1 hG3.2.2.1.1),
                 RealWire.mono hG2.2.2.2.2.1 hG3.2.2.1.1⟩
      · intro i hi
        by_cases hik : i < k
        · rw [array_push_getElem!_lt st.2 _ i (by omega)]
          exact RealWire.mono (hmajSc i hik) hPreStep.1
        · have hieq : i = k := by omega
          subst hieq
          rw [← hmajSz, array_push_getElem!_eq]
          exact hG3.2.2.2.2.1)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩)
    (fun D w hAmb k hk st dk ⟨hPreDk, hdkSz, hchSz, hmajSz, _, _⟩ hSemK hPreD => by
      simp only [cmStep, build_run_bind, build_run_pure] at hPreD ⊢
      intro ua ub uc ue uf ug hma hmb hmc hme hmf hmg
      obtain ⟨hPrevWV, hPrevCh, hPrevMaj⟩ := hSemK ua ub uc ue uf ug hma hmb hmc hme hmf hmg
      obtain ⟨s1, hs1Eq⟩ : ∃ p, (gateOp (plusOp [e[k]!, v5[k]!])).run dk = p := ⟨_, rfl⟩
      have hG1 := gateOp_plus_sound [e[k]!, v5[k]!] dk (by omega)
      dsimp only at hG1; rw [hs1Eq] at hG1 hPreD ⊢
      obtain ⟨s2, hs2Eq⟩ : ∃ p, (gateOp [(Cone.unitWire, 1), (e[k]!, -1), (v6[k]!, 1)]).run s1.2 = p :=
        ⟨_, rfl⟩
      have hG2 := gateOp_neg_and_sound e[k]! v6[k]! s1.2 (by rw [hG1.2.2.2.1]; omega)
      dsimp only at hG2; rw [hs2Eq] at hG2 hPreD ⊢
      obtain ⟨s3, hs3Eq⟩ : ∃ p, (gateOp (plusOp [a[k]!, v1[k]!, v2[k]!])).run s2.2 = p := ⟨_, rfl⟩
      have hG3 := gateOp_plus_sound [a[k]!, v1[k]!, v2[k]!] s2.2
        (by rw [hG2.2.2.2.1, hG1.2.2.2.1]; omega)
      dsimp only at hG3; rw [hs3Eq] at hG3 hPreD ⊢
      have hPre2D : IsPrefix s2.2 D := IsPrefix.trans hG3.2.2.1 hPreD
      have hPre1D : IsPrefix s1.2 D := IsPrefix.trans hG2.2.2.1 hPre2D
      have heBnd := isBitInt_bounds (hme.2.1 k hk)
      have hfBnd := isBitInt_bounds (hmf.2.1 k hk)
      have haBnd := isBitInt_bounds (hma.2.1 k hk)
      have hbBnd := isBitInt_bounds (hmb.2.1 k hk)
      have hcBnd := isBitInt_bounds (hmc.2.1 k hk)
      have hSc1 : ∀ u ∈ [e[k]!, v5[k]!], ScopedWire dk.size u := by
        intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ScopedWire.mono (heSc k hk).toScoped hPreDk.1
        · exact ScopedWire.mono (h5Sc k hk).toScoped hPreDk.1
      have hS1 := hG1.2.2.2.2.2.2 D w hPre1D hAmb hSc1 (by simp only [wireSum]; omega)
      have hS2 := hG2.2.2.2.2.2.2 D w hPre2D hAmb
        (RealWire.mono (heSc k hk) (Nat.le_trans hPreDk.1 hG1.2.2.1.1))
        (RealWire.mono (h6Sc k hk) (Nat.le_trans hPreDk.1 hG1.2.2.1.1))
        (hme.2.1 k hk) (hmg.2.1 k hk)
      have hSc3 : ∀ u ∈ [a[k]!, v1[k]!, v2[k]!], ScopedWire s2.2.size u := by
        intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact ScopedWire.mono (haSc k hk).toScoped
            (Nat.le_trans hPreDk.1 (Nat.le_trans hG1.2.2.1.1 hG2.2.2.1.1))
        · exact ScopedWire.mono (h1Sc k hk).toScoped
            (Nat.le_trans hPreDk.1 (Nat.le_trans hG1.2.2.1.1 hG2.2.2.1.1))
        · exact ScopedWire.mono (h2Sc k hk).toScoped
            (Nat.le_trans hPreDk.1 (Nat.le_trans hG1.2.2.1.1 hG2.2.2.1.1))
      have hS3 := hG3.2.2.2.2.2.2 D w hPreD hAmb hSc3 (by simp only [wireSum]; omega)
      refine ⟨?_, ?_, ?_⟩
      · intro r hr
        by_cases hrOld : r < 3 * k
        · exact hPrevWV r hrOld
        · have hcase : r = 3 * k ∨ r = 3 * k + 1 ∨ r = 3 * k + 2 := by omega
          rcases hcase with rfl | rfl | rfl
          · rw [← hdkSz]; exact ⟨hS1.1, hS1.2.1⟩
          · have hIdx : s1.2.size = d.size + (3 * k + 1) := by rw [hG1.2.2.2.1, hdkSz]; omega
            rw [← hIdx]; exact ⟨hS2.1, hS2.2.1⟩
          · have hIdx : s2.2.size = d.size + (3 * k + 2) := by
              rw [hG2.2.2.2.1, hG1.2.2.2.1, hdkSz]; omega
            rw [← hIdx]; exact ⟨hS3.1, hS3.2.1⟩
      · intro i hi
        by_cases hik : i < k
        · rw [array_push_getElem!_lt st.1 _ i (by omega)]
          exact hPrevCh i hik
        · have hieq : i = k := by omega
          subst hieq
          rw [← hchSz, array_push_getElem!_eq, hchSz]
          dsimp only
          have hValF := hS1.2.2.2.2.1
          have hValG := hS2.2.2.2
          simp only [wireSum, Int.add_zero] at hValF
          rw [hValF, hValG,
              (wordMatchesU32_bit hme i hk).1,
              (wordMatchesU32_bit hmf i hk).1,
              (wordMatchesU32_bit hmg i hk).1,
              ← shaCh_bit_eq ue uf ug i]
      · intro i hi
        by_cases hik : i < k
        · rw [array_push_getElem!_lt st.2 _ i (by omega)]
          exact hPrevMaj i hik
        · have hieq : i = k := by omega
          subst hieq
          rw [← hmajSz, array_push_getElem!_eq, hmajSz]
          refine ⟨hS3.2.2.1, ?_⟩
          have hValM := hS3.2.2.2.2.1
          simp only [wireSum, Int.add_zero] at hValM
          rw [hValM, ← Int.add_assoc,
              (wordMatchesU32_bit hma i hk).1,
              (wordMatchesU32_bit hmb i hk).1,
              (wordMatchesU32_bit hmc i hk).1,
              ← shaMaj_bit_eq ua ub uc i])
  suffices ∀ (p : (Array (Nat × Nat) × Cone.Word) × Cone.Dag), p = loopRes →
      (IsPrefix d p.2 ∧ p.2.size = d.size + 96 ∧
       p.1.1.size = 32 ∧ p.1.2.size = 32 ∧
       (∀ i < 32, RealWire p.2.size p.1.1[i]!.1 ∧ RealWire p.2.size p.1.1[i]!.2) ∧
       (∀ i < 32, RealWire p.2.size p.1.2[i]!) ∧
       (∀ D w (ua ub uc ue uf ug : UInt32), IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         WordMatchesU32 w V a ua → WordMatchesU32 w V v1 ub → WordMatchesU32 w V v2 uc →
         WordMatchesU32 w V e ue → WordMatchesU32 w V v5 uf → WordMatchesU32 w V v6 ug →
         (∀ r < 96, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
         (∀ i < 32, wireVal w V p.1.1[i]!.1 + wireVal w V p.1.1[i]!.2 =
                    Int.ofNat (((shaCh ue uf ug).toNat >>> i) % 2)) ∧
         WordMatchesU32 w V p.1.2 (shaMaj ua ub uc))) from
    this res hRunEq
  rintro p hpEq
  subst p
  rw [hLoopEq] at hInv
  obtain ⟨hPre, ⟨_, hd'Sz, hch32Sz, hmaj32Sz, hch32Sc, hmaj32Sc⟩, hSem⟩ := hInv
  refine ⟨hPre, hd'Sz, hch32Sz, hmaj32Sz, hch32Sc, hmaj32Sc, ?_⟩
  intro D w ua ub uc ue uf ug hPreD hAmb V hma hmb hmc hme hmf hmg
  obtain ⟨hWV, hChEq, hMajBits⟩ := hSem D w hPreD hAmb ua ub uc ue uf ug hma hmb hmc hme hmf hmg
  refine ⟨hWV, hChEq, hmaj32Sz, fun i hi => (hMajBits i hi).1, ?_⟩
  exact (wordVal_eq_of_bits w V loopRes.1.2 (shaMaj ua ub uc).toNat
    (by rw [hmaj32Sz]; exact (shaMaj ua ub uc).toNat_lt)
    (fun i hi => (hMajBits i (by omega)).2)).2

/-- Pure 8-tuple round state matching `PublicWiringBridge.sha256CompressWords`. -/
abbrev ShaRoundTuple := UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32

def shaTupleWord (t : ShaRoundTuple) : Nat → UInt32
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | 3 => t.2.2.2.1
  | 4 => t.2.2.2.2.1
  | 5 => t.2.2.2.2.2.1
  | 6 => t.2.2.2.2.2.2.1
  | _ => t.2.2.2.2.2.2.2

def shaPureRoundStep (wSched : Array UInt32) (j : Nat) (t : ShaRoundTuple) : ShaRoundTuple :=
  let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2.1
  let e := t.2.2.2.2.1; let f := t.2.2.2.2.2.1; let g := t.2.2.2.2.2.2.1; let h := t.2.2.2.2.2.2.2
  let t1 := h + shaSigma e 6 11 25 false + shaCh e f g + Sha256.constants[j]! + wSched[j]!
  let u := shaSigma a 2 13 22 false + shaMaj a b c
  (t1 + u, a, b, c, d + t1, e, f, g)

def shaRoundStepBuild (wWords : Array Cone.Word) (j : Nat)
    (v : Array Cone.Word) : Cone.Build (Array Cone.Word) := do
  let a := v[0]!
  let e := v[4]!
  let s ← sigmaOp a 2 13 22
  let t ← sigmaOp e 6 11 25
  let cm ← chMajLoop a e v[1]! v[2]! v[5]! v[6]!
  let ch := cm.1
  let maj := cm.2
  let t1 ← wideWordOp fun i =>
    let k := if (Sha256.constants[j]! >>> i.toUInt32) &&& 1 == 1 then Cone.unitWire else Cone.noWire
    [v[7]![i]!, t[i]!, ch[i]!.1, ch[i]!.2, k, wWords[j]![i]!]
  let nextE ← addWordsOp v[3]! t1
  let nextA ← wideWordOp fun i => [t1[i]!, s[i]!, maj[i]!]
  pure #[nextA, a, v[1]!, v[2]!, nextE, e, v[5]!, v[6]!]

theorem shaRoundStepBuild_sound (wWords : Array Cone.Word) (j : Nat) (_hj : j < 64)
    (v : Array Cone.Word) (_hvSz : v.size = 8)
    (d : Cone.Dag) (hdLt : d.size + 320 ≤ 32767)
    (hwjSc : wWords[j]!.size = 32 ∧ ∀ i < 32, RealWire d.size wWords[j]![i]!)
    (hvSc : ∀ k < 8, v[k]!.size = 32 ∧ ∀ i < 32, RealWire d.size v[k]![i]!) :
    let res := (shaRoundStepBuild wWords j v).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 320 ∧ res.1.size = 8 ∧
    (∀ k < 8, res.1[k]!.size = 32 ∧ ∀ i < 32, RealWire res.2.size res.1[k]![i]!) ∧
    (∀ D w (wSched : Array UInt32) (tup : ShaRoundTuple),
      IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      WordMatchesU32 w V wWords[j]! wSched[j]! →
      (∀ k < 8, WordMatchesU32 w V v[k]! (shaTupleWord tup k)) →
      (∀ r < 320, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ k < 8, WordMatchesU32 w V res.1[k]! (shaTupleWord (shaPureRoundStep wSched j tup) k))) := by
  intro res
  obtain ⟨sRes, hsEq⟩ : ∃ p, (sigmaOp v[0]! 2 13 22 false).run d = p := ⟨_, rfl⟩
  have hS := sigma_sound v[0]! (hvSc 0 (by decide)).1 2 13 22
    (by decide) (by decide) (by decide) false d (by omega) (hvSc 0 (by decide)).2
  dsimp only at hS; rw [hsEq] at hS
  obtain ⟨tRes, htEq⟩ : ∃ p, (sigmaOp v[4]! 6 11 25 false).run sRes.2 = p := ⟨_, rfl⟩
  have hT := sigma_sound v[4]! (hvSc 4 (by decide)).1 6 11 25
    (by decide) (by decide) (by decide) false sRes.2 (by rw [hS.2.1]; omega)
    (fun i hi => RealWire.mono ((hvSc 4 (by decide)).2 i hi) hS.1.1)
  dsimp only at hT; rw [htEq] at hT
  have hPreDT : IsPrefix d tRes.2 := IsPrefix.trans hS.1 hT.1
  obtain ⟨cmRes, hcmEq⟩ : ∃ p, (chMajLoop v[0]! v[4]! v[1]! v[2]! v[5]! v[6]!).run tRes.2 = p :=
    ⟨_, rfl⟩
  have hCM := chMajLoop_sound v[0]! v[4]! v[1]! v[2]! v[5]! v[6]! tRes.2
    (by rw [hT.2.1, hS.2.1]; omega)
    (fun i hi => RealWire.mono ((hvSc 0 (by decide)).2 i hi) hPreDT.1)
    (fun i hi => RealWire.mono ((hvSc 4 (by decide)).2 i hi) hPreDT.1)
    (fun i hi => RealWire.mono ((hvSc 1 (by decide)).2 i hi) hPreDT.1)
    (fun i hi => RealWire.mono ((hvSc 2 (by decide)).2 i hi) hPreDT.1)
    (fun i hi => RealWire.mono ((hvSc 5 (by decide)).2 i hi) hPreDT.1)
    (fun i hi => RealWire.mono ((hvSc 6 (by decide)).2 i hi) hPreDT.1)
  dsimp only at hCM; rw [hcmEq] at hCM
  have hPreDCM : IsPrefix d cmRes.2 := IsPrefix.trans hPreDT hCM.1
  obtain ⟨t1Res, ht1Eq⟩ :
      ∃ p, (wideWordOp (fun i =>
        let k := if (Sha256.constants[j]! >>> i.toUInt32) &&& 1 == 1 then Cone.unitWire else Cone.noWire
        [v[7]![i]!, tRes.1[i]!, cmRes.1.1[i]!.1, cmRes.1.1[i]!.2, k, wWords[j]![i]!])).run cmRes.2 = p :=
    ⟨_, rfl⟩
  have hT1 := wideWord_t1_u32_sound v[7]! tRes.1 wWords[j]! cmRes.1.1 Sha256.constants[j]! cmRes.2
    (by rw [hCM.2.1, hT.2.1, hS.2.1]; omega)
    (fun i hi => RealWire.mono ((hvSc 7 (by decide)).2 i hi) hPreDCM.1)
    (fun i hi => RealWire.mono (hT.2.2.2.1 i hi) hCM.1.1)
    hCM.2.2.2.2.1
    (fun i hi => RealWire.mono (hwjSc.2 i hi) hPreDCM.1)
  dsimp only at hT1; rw [ht1Eq] at hT1
  have hPreDT1 : IsPrefix d t1Res.2 := IsPrefix.trans hPreDCM hT1.1
  obtain ⟨neRes, hneEq⟩ : ∃ p, (addWordsOp v[3]! t1Res.1).run t1Res.2 = p := ⟨_, rfl⟩
  have hNE := addWords32_u32_sound v[3]! t1Res.1 (hvSc 3 (by decide)).1 hT1.2.2.1 t1Res.2
    (by rw [hT1.2.1, hCM.2.1, hT.2.1, hS.2.1]; omega)
    (fun i hi => RealWire.mono ((hvSc 3 (by decide)).2 i hi) hPreDT1.1)
    hT1.2.2.2.1
  dsimp only at hNE; rw [hneEq] at hNE
  have hPreDNE : IsPrefix d neRes.2 := IsPrefix.trans hPreDT1 hNE.1
  obtain ⟨naRes, hnaEq⟩ :
      ∃ p, (wideWordOp (fun i => [t1Res.1[i]!, sRes.1[i]!, cmRes.1.2[i]!])).run neRes.2 = p :=
    ⟨_, rfl⟩
  have hNA := wideWord_sum3_u32_sound t1Res.1 sRes.1 cmRes.1.2 neRes.2
    (by rw [hNE.2.1, hT1.2.1, hCM.2.1, hT.2.1, hS.2.1]; omega)
    (fun i hi => RealWire.mono (hT1.2.2.2.1 i hi) hNE.1.1)
    (fun i hi => RealWire.mono (hS.2.2.2.1 i hi)
      (Nat.le_trans hT.1.1 (Nat.le_trans hCM.1.1 (Nat.le_trans hT1.1.1 hNE.1.1))))
    (fun i hi => RealWire.mono (hCM.2.2.2.2.2.1 i hi) (Nat.le_trans hT1.1.1 hNE.1.1))
  dsimp only at hNA; rw [hnaEq] at hNA
  have hRunEq :
      res = (#[naRes.1, v[0]!, v[1]!, v[2]!, neRes.1, v[4]!, v[5]!, v[6]!], naRes.2) := by
    dsimp only [res, shaRoundStepBuild]
    simp only [build_run_bind, build_run_pure]
    rw [hsEq, htEq, hcmEq, ht1Eq, hneEq, hnaEq]
  suffices ∀ (p : Array Cone.Word × Cone.Dag),
      p = (#[naRes.1, v[0]!, v[1]!, v[2]!, neRes.1, v[4]!, v[5]!, v[6]!], naRes.2) →
      (IsPrefix d p.2 ∧ p.2.size = d.size + 320 ∧ p.1.size = 8 ∧
       (∀ k < 8, p.1[k]!.size = 32 ∧ ∀ i < 32, RealWire p.2.size p.1[k]![i]!) ∧
       (∀ D w (wSched : Array UInt32) (tup : ShaRoundTuple),
         IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         WordMatchesU32 w V wWords[j]! wSched[j]! →
         (∀ k < 8, WordMatchesU32 w V v[k]! (shaTupleWord tup k)) →
         (∀ r < 320, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
         (∀ k < 8, WordMatchesU32 w V p.1[k]! (shaTupleWord (shaPureRoundStep wSched j tup) k)))) from
    this res hRunEq
  rintro p hpEq
  subst p
  have hPreTotal : IsPrefix d naRes.2 := IsPrefix.trans hPreDNE hNA.1
  have hSz320 : naRes.2.size = d.size + 320 := by
    rw [hNA.2.1, hNE.2.1, hT1.2.1, hCM.2.1, hT.2.1, hS.2.1]
  refine ⟨hPreTotal, hSz320, rfl, ?_, ?_⟩
  · intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hNA.2.2.1, hNA.2.2.2.1⟩
    · exact ⟨(hvSc 0 (by decide)).1, fun i hi => RealWire.mono ((hvSc 0 (by decide)).2 i hi) hPreTotal.1⟩
    · exact ⟨(hvSc 1 (by decide)).1, fun i hi => RealWire.mono ((hvSc 1 (by decide)).2 i hi) hPreTotal.1⟩
    · exact ⟨(hvSc 2 (by decide)).1, fun i hi => RealWire.mono ((hvSc 2 (by decide)).2 i hi) hPreTotal.1⟩
    · exact ⟨hNE.2.2.1, fun i hi => RealWire.mono (hNE.2.2.2.2.1 i hi) hNA.1.1⟩
    · exact ⟨(hvSc 4 (by decide)).1, fun i hi => RealWire.mono ((hvSc 4 (by decide)).2 i hi) hPreTotal.1⟩
    · exact ⟨(hvSc 5 (by decide)).1, fun i hi => RealWire.mono ((hvSc 5 (by decide)).2 i hi) hPreTotal.1⟩
    · exact ⟨(hvSc 6 (by decide)).1, fun i hi => RealWire.mono ((hvSc 6 (by decide)).2 i hi) hPreTotal.1⟩
  · intro D w wSched tup hPreD hAmb V hmw hvMatch
    have hPreNED : IsPrefix neRes.2 D := IsPrefix.trans hNA.1 hPreD
    have hPreT1D : IsPrefix t1Res.2 D := IsPrefix.trans hNE.1 hPreNED
    have hPreCMD : IsPrefix cmRes.2 D := IsPrefix.trans hT1.1 hPreT1D
    have hPreTD : IsPrefix tRes.2 D := IsPrefix.trans hCM.1 hPreCMD
    have hPreSD : IsPrefix sRes.2 D := IsPrefix.trans hT.1 hPreTD
    have hm0 := hvMatch 0 (by decide)
    have hm1 := hvMatch 1 (by decide)
    have hm2 := hvMatch 2 (by decide)
    have hm3 := hvMatch 3 (by decide)
    have hm4 := hvMatch 4 (by decide)
    have hm5 := hvMatch 5 (by decide)
    have hm6 := hvMatch 6 (by decide)
    have hm7 := hvMatch 7 (by decide)
    have hSSem := hS.2.2.2.2 D w tup.1 hPreSD hAmb hm0.2.1 hm0.2.2
    have hTSem := hT.2.2.2.2 D w tup.2.2.2.2.1 hPreTD hAmb hm4.2.1 hm4.2.2
    have hmS : WordMatchesU32 w (Cone.evaluate D w 1) sRes.1 (shaSigma tup.1 2 13 22 false) :=
      ⟨hS.2.2.1, fun i hi => (hSSem.1 i hi).2.2, hSSem.2⟩
    have hmT : WordMatchesU32 w (Cone.evaluate D w 1) tRes.1 (shaSigma tup.2.2.2.2.1 6 11 25 false) :=
      ⟨hT.2.2.1, fun i hi => (hTSem.1 i hi).2.2, hTSem.2⟩
    have hCMSem := hCM.2.2.2.2.2.2 D w tup.1 tup.2.1 tup.2.2.1
      tup.2.2.2.2.1 tup.2.2.2.2.2.1 tup.2.2.2.2.2.2.1 hPreCMD hAmb
      hm0 hm1 hm2 hm4 hm5 hm6
    have hT1Sem := hT1.2.2.2.2 D w tup.2.2.2.2.2.2.2
      (shaSigma tup.2.2.2.2.1 6 11 25 false)
      (shaCh tup.2.2.2.2.1 tup.2.2.2.2.2.1 tup.2.2.2.2.2.2.1)
      wSched[j]! hPreT1D hAmb hm7 hmT hmw hCMSem.2.1
    have hNESem := hNE.2.2.2.2.2 D w tup.2.2.2.1 _ hPreNED hAmb hm3 hT1Sem.2
    have hNASem := hNA.2.2.2.2 D w _ _ _ hPreD hAmb hT1Sem.2 hmS hCMSem.2.2
    refine ⟨?_, ?_⟩
    · intro r hr
      by_cases hr32 : r < 32
      · exact ⟨(hSSem.1 r hr32).1, (hSSem.1 r hr32).2.1⟩
      · by_cases hr64 : r < 64
        · have hSub := hTSem.1 (r - 32) (by omega)
          rw [hS.2.1] at hSub
          have hIdx : d.size + 32 + (r - 32) = d.size + r := by omega
          rw [hIdx] at hSub; exact ⟨hSub.1, hSub.2.1⟩
        · by_cases hr160 : r < 160
          · have hSub := hCMSem.1 (r - 64) (by omega)
            rw [hT.2.1, hS.2.1] at hSub
            have hIdx : d.size + 32 + 32 + (r - 64) = d.size + r := by omega
            rwa [hIdx] at hSub
          · by_cases hr224 : r < 224
            · have hSub := hT1Sem.1 (r - 160) (by omega)
              rw [hCM.2.1, hT.2.1, hS.2.1] at hSub
              have hIdx : d.size + 32 + 32 + 96 + (r - 160) = d.size + r := by omega
              rwa [hIdx] at hSub
            · by_cases hr256 : r < 256
              · have hSub := hNESem.1 (r - 224) (by omega)
                rw [hT1.2.1, hCM.2.1, hT.2.1, hS.2.1] at hSub
                have hIdx : d.size + 32 + 32 + 96 + 64 + (r - 224) = d.size + r := by omega
                rwa [hIdx] at hSub
              · have hSub := hNASem.1 (r - 256) (by omega)
                rw [hNE.2.1, hT1.2.1, hCM.2.1, hT.2.1, hS.2.1] at hSub
                have hIdx : d.size + 32 + 32 + 96 + 64 + 32 + (r - 256) = d.size + r := by omega
                rwa [hIdx] at hSub
    · intro k hk
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hNASem.2
      · exact hm0
      · exact hm1
      · exact hm2
      · exact hNESem.2
      · exact hm4
      · exact hm5
      · exact hm6

/-! ### 6C. 64-Round Loop, 8-Word Feed-Forward, & `compression_sound` -/

def shaInitTuple (st : Array UInt32) : ShaRoundTuple :=
  (st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!)

def shaPureRoundsPrefix (wSched : Array UInt32) (init : ShaRoundTuple) (k : Nat) : ShaRoundTuple :=
  Id.run <| forIn (m := Id) (List.range' 0 k 1) init
    fun j tup => pure (ForInStep.yield (shaPureRoundStep wSched j tup))

def shaRoundsBuild (wWords ivWords : Array Cone.Word) : Cone.Build (Array Cone.Word) :=
  forIn (m := Cone.Build) [:64] ivWords fun j v => do
    let v' ← shaRoundStepBuild wWords j v
    pure (ForInStep.yield v')

theorem shaRoundsBuild_sound (wWords ivWords : Array Cone.Word)
    (hivSz : ivWords.size = 8)
    (d : Cone.Dag) (hdLt : d.size + 20480 ≤ 32767)
    (hwSc : ∀ j < 64, wWords[j]!.size = 32 ∧ ∀ i < 32, RealWire d.size wWords[j]![i]!)
    (hivSc : ∀ k < 8, ivWords[k]!.size = 32 ∧ ∀ i < 32, RealWire d.size ivWords[k]![i]!) :
    let res := (shaRoundsBuild wWords ivWords).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 20480 ∧ res.1.size = 8 ∧
    (∀ k < 8, res.1[k]!.size = 32 ∧ ∀ i < 32, RealWire res.2.size res.1[k]![i]!) ∧
    (∀ D w (wSched : Array UInt32) (initTup : ShaRoundTuple),
      IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ j < 64, WordMatchesU32 w V wWords[j]! wSched[j]!) →
      (∀ k < 8, WordMatchesU32 w V ivWords[k]! (shaTupleWord initTup k)) →
      (∀ r < 20480, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ k < 8, WordMatchesU32 w V res.1[k]!
        (shaTupleWord (shaPureRoundsPrefix wSched initTup 64) k))) := by
  intro res
  have hR : [:64].size = 64 := by simp
  obtain ⟨loopRes, hLoopEq⟩ :
      ∃ p, (forIn (m := Cone.Build) (List.range' 0 64 1) ivWords
        (fun j v => do let v' ← shaRoundStepBuild wWords j v; pure (ForInStep.yield v'))).run d = p :=
    ⟨_, rfl⟩
  have hRunEq : res = loopRes := by
    dsimp only [res, shaRoundsBuild]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hR]
    rw [hLoopEq]
  let Str : Nat → Array Cone.Word → Cone.Dag → Prop := fun m v dm =>
    IsPrefix d dm ∧ dm.size = d.size + 320 * m ∧ v.size = 8 ∧
    ∀ k < 8, v[k]!.size = 32 ∧ ∀ i < 32, RealWire dm.size v[k]![i]!
  let Sem : Cone.Dag → Array Int → Nat → Array Cone.Word → Cone.Dag → Prop :=
    fun D w m v _ =>
      ∀ (wSched : Array UInt32) (initTup : ShaRoundTuple),
        (∀ j < 64, WordMatchesU32 w (Cone.evaluate D w 1) wWords[j]! wSched[j]!) →
        (∀ k < 8, WordMatchesU32 w (Cone.evaluate D w 1) ivWords[k]! (shaTupleWord initTup k)) →
        (∀ r < 320 * m, IsBitInt w[d.size + r]! ∧ IsBitInt (Cone.evaluate D w 1)[d.size + r]!) ∧
        (∀ k < 8, WordMatchesU32 w (Cone.evaluate D w 1) v[k]!
          (shaTupleWord (shaPureRoundsPrefix wSched initTup m) k))
  have hInv := build_forIn_range_zero_inv 64 ivWords (shaRoundStepBuild wWords) Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, hivSz, hivSc⟩
    (fun m hm v dm ⟨hPreDm, hdmSz, hvSz, hvSc⟩ => by
      have hStep := shaRoundStepBuild_sound wWords m hm v hvSz dm (by omega)
        ⟨(hwSc m hm).1, fun i hi => RealWire.mono ((hwSc m hm).2 i hi) hPreDm.1⟩ hvSc
      exact ⟨hStep.1, IsPrefix.trans hPreDm hStep.1,
             by rw [hStep.2.1, hdmSz]; omega, hStep.2.2.1, hStep.2.2.2.1⟩)
    (fun _ _ _ _ _ _ _ hInit => ⟨fun _ h => by omega, hInit⟩)
    (fun D w hAmb m hm v dm ⟨hPreDm, hdmSz, hvSz, hvSc⟩ hSemM hPreD => by
      intro wSched initTup hwMatch hivMatch
      obtain ⟨hPrevWV, hPrevTup⟩ := hSemM wSched initTup hwMatch hivMatch
      have hStep := shaRoundStepBuild_sound wWords m hm v hvSz dm (by omega)
        ⟨(hwSc m hm).1, fun i hi => RealWire.mono ((hwSc m hm).2 i hi) hPreDm.1⟩ hvSc
      have hStepSem := hStep.2.2.2.2 D w wSched (shaPureRoundsPrefix wSched initTup m)
        hPreD hAmb (hwMatch m hm) hPrevTup
      have hPureNext : shaPureRoundsPrefix wSched initTup (m + 1) =
          shaPureRoundStep wSched m (shaPureRoundsPrefix wSched initTup m) := by
        unfold shaPureRoundsPrefix
        rw [List.range'_concat, Nat.zero_add, Nat.one_mul,
            forIn_id_append (List.range' 0 m 1) [m] initTup (shaPureRoundStep wSched),
            forIn_id_singleton]
      refine ⟨?_, ?_⟩
      · intro r hr
        by_cases hrOld : r < 320 * m
        · exact hPrevWV r hrOld
        · have hSub := hStepSem.1 (r - 320 * m) (by omega)
          rw [hdmSz] at hSub
          have hIdx : d.size + 320 * m + (r - 320 * m) = d.size + r := by omega
          rwa [hIdx] at hSub
      · rw [hPureNext]; exact hStepSem.2)
  suffices ∀ (p : Array Cone.Word × Cone.Dag), p = loopRes →
      (IsPrefix d p.2 ∧ p.2.size = d.size + 20480 ∧ p.1.size = 8 ∧
       (∀ k < 8, p.1[k]!.size = 32 ∧ ∀ i < 32, RealWire p.2.size p.1[k]![i]!) ∧
       (∀ D w (wSched : Array UInt32) (initTup : ShaRoundTuple),
         IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         (∀ j < 64, WordMatchesU32 w V wWords[j]! wSched[j]!) →
         (∀ k < 8, WordMatchesU32 w V ivWords[k]! (shaTupleWord initTup k)) →
         (∀ r < 20480, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
         (∀ k < 8, WordMatchesU32 w V p.1[k]!
           (shaTupleWord (shaPureRoundsPrefix wSched initTup 64) k)))) from
    this res hRunEq
  rintro p hpEq
  subst p
  rw [hLoopEq] at hInv
  obtain ⟨hPre, ⟨_, hd'Sz, hv64Sz, hv64Sc⟩, hSem⟩ := hInv
  have hd'20480 : d.size + 320 * 64 = d.size + 20480 :=
    congrArg (d.size + ·) (by decide : 320 * 64 = 20480)
  rw [hd'20480] at hd'Sz
  refine ⟨hPre, hd'Sz, hv64Sz, hv64Sc, ?_⟩
  intro D w wSched initTup hPreD hAmb _ hwMatch hivMatch
  exact hSem D w hPreD hAmb wSched initTup hwMatch hivMatch

private theorem forIn_push_word_eq_append (word out : Cone.Word) (d : Cone.Dag) :
    (forIn (m := Cone.Build) word out (fun wire acc => pure (ForInStep.yield (acc.push wire)))).run d =
    (out ++ word, d) := by
  rw [← Array.forIn_toList]
  have haux : ∀ (xs : List Nat) (acc : Cone.Word),
      (forIn (m := Cone.Build) xs acc (fun wire a => pure (ForInStep.yield (a.push wire)))).run d =
      (Array.mk (acc.toList ++ xs), d) := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      simp
    | cons x rest ih =>
      intro acc
      simp only [List.forIn_cons, build_run_bind, build_run_pure]
      rw [ih (acc.push x)]
      simp [Array.toList_push, List.append_assoc]
  rw [haux word.toList out]
  congr 1
  exact Array.ext' (by simp [Array.toList_append])

def feedForwardBuild (vWords ivWords : Array Cone.Word) : Cone.Build Cone.Word :=
  forIn (m := Cone.Build) [:8] (#[] : Cone.Word) fun i out => do
    let sumWord ← addWordsOp vWords[i]! ivWords[i]!
    let out' ← forIn (m := Cone.Build) sumWord out fun wire acc =>
      pure (ForInStep.yield (acc.push wire))
    pure (ForInStep.yield out')

theorem feedForwardBuild_sound (vWords ivWords : Array Cone.Word)
    (d : Cone.Dag) (hdLt : d.size + 256 ≤ 32767)
    (hvSc : ∀ k < 8, vWords[k]!.size = 32 ∧ ∀ i < 32, RealWire d.size vWords[k]![i]!)
    (hivSc : ∀ k < 8, ivWords[k]!.size = 32 ∧ ∀ i < 32, RealWire d.size ivWords[k]![i]!) :
    let res := (feedForwardBuild vWords ivWords).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 256 ∧ res.1.size = 256 ∧
    (∀ bit < 256, DataWire res.2.size res.1[bit]!) ∧
    (∀ D w (vTup : ShaRoundTuple) (stArr : Array UInt32),
      IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ k < 8, WordMatchesU32 w V vWords[k]! (shaTupleWord vTup k)) →
      (∀ k < 8, WordMatchesU32 w V ivWords[k]! stArr[k]!) →
      (∀ r < 256, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ bit < 256, IsBitInt (wireVal w V res.1[bit]!) ∧
        wireVal w V res.1[bit]! =
          Int.ofNat ((((stArr[bit / 32]! + shaTupleWord vTup (bit / 32)).toNat) >>> (bit % 32)) % 2))) := by
  intro res
  have hR : [:8].size = 8 := by simp
  let ffStep : Nat → Cone.Word → Cone.Build Cone.Word := fun i out => do
    let sumWord ← addWordsOp vWords[i]! ivWords[i]!
    forIn (m := Cone.Build) sumWord out fun wire acc =>
      pure (ForInStep.yield (acc.push wire))
  obtain ⟨loopRes, hLoopEq⟩ :
      ∃ p, (forIn (m := Cone.Build) (List.range' 0 8 1) (#[] : Cone.Word)
        (fun i out => do let out' ← ffStep i out; pure (ForInStep.yield out'))).run d = p :=
    ⟨_, rfl⟩
  have hBodyEq :
      (forIn (m := Cone.Build) (List.range' 0 8 1) (#[] : Cone.Word) fun i out => do
        let sumWord ← addWordsOp vWords[i]! ivWords[i]!
        let out' ← forIn (m := Cone.Build) sumWord out fun wire acc =>
          pure (ForInStep.yield (acc.push wire))
        pure (ForInStep.yield out')) =
      (forIn (m := Cone.Build) (List.range' 0 8 1) (#[] : Cone.Word)
        fun i out => do let out' ← ffStep i out; pure (ForInStep.yield out')) := by
    apply congrArg (forIn (m := Cone.Build) (List.range' 0 8 1) (#[] : Cone.Word))
    funext i out
    dsimp only [ffStep]
    rw [bind_assoc]
  have hRunEq : res = loopRes := by
    dsimp only [res, feedForwardBuild]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hR]
    rw [hBodyEq, hLoopEq]
  let Str : Nat → Cone.Word → Cone.Dag → Prop := fun m out dm =>
    IsPrefix d dm ∧ dm.size = d.size + 32 * m ∧ out.size = 32 * m ∧
    ∀ bit < 32 * m, DataWire dm.size out[bit]!
  let Sem : Cone.Dag → Array Int → Nat → Cone.Word → Cone.Dag → Prop :=
    fun D w m out _ =>
      ∀ (vTup : ShaRoundTuple) (stArr : Array UInt32),
        (∀ k < 8, WordMatchesU32 w (Cone.evaluate D w 1) vWords[k]! (shaTupleWord vTup k)) →
        (∀ k < 8, WordMatchesU32 w (Cone.evaluate D w 1) ivWords[k]! stArr[k]!) →
        (∀ r < 32 * m, IsBitInt w[d.size + r]! ∧ IsBitInt (Cone.evaluate D w 1)[d.size + r]!) ∧
        (∀ bit < 32 * m,
          IsBitInt (wireVal w (Cone.evaluate D w 1) out[bit]!) ∧
          wireVal w (Cone.evaluate D w 1) out[bit]! =
            Int.ofNat ((((stArr[bit / 32]! + shaTupleWord vTup (bit / 32)).toNat) >>> (bit % 32)) % 2))
  have hInv := build_forIn_range_zero_inv 8 (#[] : Cone.Word) ffStep Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, rfl, fun _ h => by omega⟩
    (fun m hm out dm ⟨hPreDm, hdmSz, houtSz, houtDW⟩ => by
      simp only [ffStep, build_run_bind, forIn_push_word_eq_append]
      obtain ⟨addRes, hAddEq⟩ : ∃ p, (addWordsOp vWords[m]! ivWords[m]!).run dm = p := ⟨_, rfl⟩
      have hA := addWords32_u32_sound vWords[m]! ivWords[m]! (hvSc m hm).1 (hivSc m hm).1 dm
        (by omega)
        (fun i hi => RealWire.mono ((hvSc m hm).2 i hi) hPreDm.1)
        (fun i hi => RealWire.mono ((hivSc m hm).2 i hi) hPreDm.1)
      dsimp only at hA; rw [hAddEq] at hA ⊢
      refine ⟨hA.1, IsPrefix.trans hPreDm hA.1,
              by rw [hA.2.1, hdmSz]; omega,
              by rw [Array.size_append, houtSz, hA.2.2.1]; omega, ?_⟩
      intro bit hbit
      by_cases hbOld : bit < 32 * m
      · have hLt : bit < out.size := by omega
        rw [getElem!_pos (out ++ addRes.1) bit (by rw [Array.size_append, houtSz, hA.2.2.1]; omega),
            Array.getElem_append_left hLt, ← getElem!_pos out bit hLt]
        exact DataWire.mono (houtDW bit hbOld) hA.1.1
      · have hGe : out.size ≤ bit := by omega
        have hSub : bit - 32 * m < addRes.1.size := by omega
        rw [getElem!_pos (out ++ addRes.1) bit (by rw [Array.size_append, houtSz, hA.2.2.1]; omega),
            Array.getElem_append_right hGe]
        simp only [houtSz]
        rw [← getElem!_pos addRes.1 (bit - 32 * m) hSub]
        exact hA.2.2.2.1 (bit - 32 * m) (by omega))
    (fun _ _ _ _ _ _ _ _ => ⟨fun _ h => by omega, fun _ h => by omega⟩)
    (fun D w hAmb m hm out dm ⟨hPreDm, hdmSz, houtSz, _⟩ hSemM hPreD => by
      simp only [ffStep, build_run_bind, forIn_push_word_eq_append] at hPreD ⊢
      intro vTup stArr hvM hivM
      obtain ⟨hPrevWV, hPrevBits⟩ := hSemM vTup stArr hvM hivM
      obtain ⟨addRes, hAddEq⟩ : ∃ p, (addWordsOp vWords[m]! ivWords[m]!).run dm = p := ⟨_, rfl⟩
      have hA := addWords32_u32_sound vWords[m]! ivWords[m]! (hvSc m hm).1 (hivSc m hm).1 dm
        (by omega)
        (fun i hi => RealWire.mono ((hvSc m hm).2 i hi) hPreDm.1)
        (fun i hi => RealWire.mono ((hivSc m hm).2 i hi) hPreDm.1)
      dsimp only at hA; rw [hAddEq] at hA hPreD ⊢
      have hASem := hA.2.2.2.2.2 D w (shaTupleWord vTup m) stArr[m]! hPreD hAmb
        (hvM m hm) (hivM m hm)
      refine ⟨?_, ?_⟩
      · intro r hr
        by_cases hrOld : r < 32 * m
        · exact hPrevWV r hrOld
        · have hSub := hASem.1 (r - 32 * m) (by omega)
          rw [hdmSz] at hSub
          have hIdx : d.size + 32 * m + (r - 32 * m) = d.size + r := by omega
          rwa [hIdx] at hSub
      · intro bit hbit
        by_cases hbOld : bit < 32 * m
        · have hLt : bit < out.size := by omega
          rw [getElem!_pos (out ++ addRes.1) bit (by rw [Array.size_append, houtSz, hA.2.2.1]; omega),
              Array.getElem_append_left hLt, ← getElem!_pos out bit hLt]
          exact hPrevBits bit hbOld
        · have hGe : out.size ≤ bit := by omega
          have hSub : bit - 32 * m < 32 := by omega
          have hSubSz : bit - 32 * m < addRes.1.size := by omega
          rw [getElem!_pos (out ++ addRes.1) bit (by rw [Array.size_append, houtSz, hA.2.2.1]; omega),
              Array.getElem_append_right hGe]
          simp only [houtSz]
          rw [← getElem!_pos addRes.1 (bit - 32 * m) hSubSz]
          have hDiv : bit / 32 = m := by omega
          have hMod : bit % 32 = bit - 32 * m := by omega
          have hAddComm : shaTupleWord vTup m + stArr[m]! = stArr[m]! + shaTupleWord vTup m :=
            UInt32.add_comm _ _
          have hMatchComm : WordMatchesU32 w (Cone.evaluate D w 1) addRes.1
              (stArr[m]! + shaTupleWord vTup m) := by
            rw [← hAddComm]; exact hASem.2
          rw [hDiv, hMod]
          exact ⟨hMatchComm.2.1 _ hSub, (wordMatchesU32_bit hMatchComm _ hSub).1⟩)
  suffices ∀ (p : Cone.Word × Cone.Dag), p = loopRes →
      (IsPrefix d p.2 ∧ p.2.size = d.size + 256 ∧ p.1.size = 256 ∧
       (∀ bit < 256, DataWire p.2.size p.1[bit]!) ∧
       (∀ D w (vTup : ShaRoundTuple) (stArr : Array UInt32),
         IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         (∀ k < 8, WordMatchesU32 w V vWords[k]! (shaTupleWord vTup k)) →
         (∀ k < 8, WordMatchesU32 w V ivWords[k]! stArr[k]!) →
         (∀ r < 256, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
         (∀ bit < 256, IsBitInt (wireVal w V p.1[bit]!) ∧
           wireVal w V p.1[bit]! =
             Int.ofNat ((((stArr[bit / 32]! + shaTupleWord vTup (bit / 32)).toNat) >>> (bit % 32)) % 2)))) from
    this res hRunEq
  rintro p hpEq
  subst p
  rw [hLoopEq] at hInv
  obtain ⟨hPre, ⟨_, hd'Sz, hout256Sz, hout256DW⟩, hSem⟩ := hInv
  refine ⟨hPre, hd'Sz, hout256Sz, hout256DW, ?_⟩
  intro D w vTup stArr hPreD hAmb _ hvM hivM
  exact hSem D w hPreD hAmb vTup stArr hvM hivM

theorem sha256CompressWords_eq_pure (stArr blkArr : Array UInt32) :
    let wSched := shaScheduleWords blkArr
    let finTup := shaPureRoundsPrefix wSched (shaInitTuple stArr) 64
    ∀ k < 8, (sha256CompressWords stArr blkArr)[k]! = stArr[k]! + shaTupleWord finTup k := by
  intro wSched finTup
  have hStepEq : ∀ (w : Array UInt32) (i : Nat) (tup : ShaRoundTuple),
      (let rot := fun (x n : UInt32) => (x >>> n) ||| (x <<< (32 - n))
       let a := tup.1; let b := tup.2.1; let c := tup.2.2.1; let d := tup.2.2.2.1
       let e := tup.2.2.2.2.1; let f := tup.2.2.2.2.2.1; let g := tup.2.2.2.2.2.2.1
       let h := tup.2.2.2.2.2.2.2
       let t := h + (rot e 6 ^^^ rot e 11 ^^^ rot e 25) +
         (g ^^^ (e &&& (f ^^^ g))) + Sha256.constants[i]! + w[i]!
       let u := (rot a 2 ^^^ rot a 13 ^^^ rot a 22) + ((a &&& b) ^^^ ((a ^^^ b) &&& c))
       pure (ForInStep.yield (t + u, a, b, c, d + t, e, f, g)) : Id (ForInStep ShaRoundTuple)) =
      pure (ForInStep.yield (shaPureRoundStep w i tup)) := by
    intro w i tup
    rfl
  have hLoopsEq : ∀ (w : Array UInt32),
      Id.run (forIn (m := Id) [:64] (shaInitTuple stArr) fun i tup =>
        let rot := fun (x n : UInt32) => (x >>> n) ||| (x <<< (32 - n))
        let a := tup.1; let b := tup.2.1; let c := tup.2.2.1; let d := tup.2.2.2.1
        let e := tup.2.2.2.2.1; let f := tup.2.2.2.2.2.1; let g := tup.2.2.2.2.2.2.1
        let h := tup.2.2.2.2.2.2.2
        let t := h + (rot e 6 ^^^ rot e 11 ^^^ rot e 25) +
          (g ^^^ (e &&& (f ^^^ g))) + Sha256.constants[i]! + w[i]!
        let u := (rot a 2 ^^^ rot a 13 ^^^ rot a 22) + ((a &&& b) ^^^ ((a ^^^ b) &&& c))
        pure (ForInStep.yield (t + u, a, b, c, d + t, e, f, g))) =
      shaPureRoundsPrefix w (shaInitTuple stArr) 64 := by
    intro w
    have hCongr :
        forIn (m := Id) [:64] (shaInitTuple stArr) (fun i tup =>
          let rot := fun (x n : UInt32) => (x >>> n) ||| (x <<< (32 - n))
          let a := tup.1; let b := tup.2.1; let c := tup.2.2.1; let d := tup.2.2.2.1
          let e := tup.2.2.2.2.1; let f := tup.2.2.2.2.2.1; let g := tup.2.2.2.2.2.2.1
          let h := tup.2.2.2.2.2.2.2
          let t := h + (rot e 6 ^^^ rot e 11 ^^^ rot e 25) +
            (g ^^^ (e &&& (f ^^^ g))) + Sha256.constants[i]! + w[i]!
          let u := (rot a 2 ^^^ rot a 13 ^^^ rot a 22) + ((a &&& b) ^^^ ((a ^^^ b) &&& c))
          pure (ForInStep.yield (t + u, a, b, c, d + t, e, f, g))) =
        forIn (m := Id) [:64] (shaInitTuple stArr) (fun i tup =>
          pure (ForInStep.yield (shaPureRoundStep w i tup))) :=
      congrArg (forIn (m := Id) [:64] (shaInitTuple stArr))
        (funext fun i => funext fun tup => hStepEq w i tup)
    change Id.run _ = shaPureRoundsPrefix w (shaInitTuple stArr) 64
    rw [hCongr]
    unfold shaPureRoundsPrefix
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have h64 : [:64].size = 64 := by simp
    rw [h64]
  have hDef : sha256CompressWords stArr blkArr =
      (let s := finTup
       #[stArr[0]! + s.1, stArr[1]! + s.2.1,
         stArr[2]! + s.2.2.1, stArr[3]! + s.2.2.2.1,
         stArr[4]! + s.2.2.2.2.1, stArr[5]! + s.2.2.2.2.2.1,
         stArr[6]! + s.2.2.2.2.2.2.1, stArr[7]! + s.2.2.2.2.2.2.2]) := by
    let rotFn := fun (x n : UInt32) => (x >>> n) ||| (x <<< (32 - n))
    have hSchedEq :
        Id.run (forIn (m := Id) [16:64] blkArr fun i w =>
          let x := w[i - 15]!
          let y := w[i - 2]!
          pure (ForInStep.yield (w.push (w[i - 16]! + (rotFn x 7 ^^^ rotFn x 18 ^^^ (x >>> 3)) +
            w[i - 7]! + (rotFn y 17 ^^^ rotFn y 19 ^^^ (y >>> 10)))))) = wSched := by
      dsimp only [wSched, shaScheduleWords]
      apply congrArg (forIn (m := Id) [16:64] blkArr)
      funext i w
      rfl
    unfold sha256CompressWords
    change Id.run (do
      let w ← forIn (m := Id) [16:64] blkArr fun i w =>
        let x := w[i - 15]!
        let y := w[i - 2]!
        pure (ForInStep.yield (w.push (w[i - 16]! + (rotFn x 7 ^^^ rotFn x 18 ^^^ (x >>> 3)) +
          w[i - 7]! + (rotFn y 17 ^^^ rotFn y 19 ^^^ (y >>> 10)))))
      let s ← forIn (m := Id) [:64] (shaInitTuple stArr) fun i tup =>
        let a := tup.1; let b := tup.2.1; let c := tup.2.2.1; let d := tup.2.2.2.1
        let e := tup.2.2.2.2.1; let f := tup.2.2.2.2.2.1; let g := tup.2.2.2.2.2.2.1
        let h := tup.2.2.2.2.2.2.2
        let t := h + (rotFn e 6 ^^^ rotFn e 11 ^^^ rotFn e 25) +
          (g ^^^ (e &&& (f ^^^ g))) + Sha256.constants[i]! + w[i]!
        let u := (rotFn a 2 ^^^ rotFn a 13 ^^^ rotFn a 22) + ((a &&& b) ^^^ ((a ^^^ b) &&& c))
        pure (ForInStep.yield (t + u, a, b, c, d + t, e, f, g))
      pure #[stArr[0]! + s.1, stArr[1]! + s.2.1,
             stArr[2]! + s.2.2.1, stArr[3]! + s.2.2.2.1,
             stArr[4]! + s.2.2.2.2.1, stArr[5]! + s.2.2.2.2.2.1,
             stArr[6]! + s.2.2.2.2.2.2.1, stArr[7]! + s.2.2.2.2.2.2.2]) = _
    change (let w := Id.run (forIn (m := Id) [16:64] blkArr fun i w =>
              let x := w[i - 15]!
              let y := w[i - 2]!
              pure (ForInStep.yield (w.push (w[i - 16]! + (rotFn x 7 ^^^ rotFn x 18 ^^^ (x >>> 3)) +
                w[i - 7]! + (rotFn y 17 ^^^ rotFn y 19 ^^^ (y >>> 10))))))
            let s := Id.run (forIn (m := Id) [:64] (shaInitTuple stArr) fun i tup =>
              let a := tup.1; let b := tup.2.1; let c := tup.2.2.1; let d := tup.2.2.2.1
              let e := tup.2.2.2.2.1; let f := tup.2.2.2.2.2.1; let g := tup.2.2.2.2.2.2.1
              let h := tup.2.2.2.2.2.2.2
              let t := h + (rotFn e 6 ^^^ rotFn e 11 ^^^ rotFn e 25) +
                (g ^^^ (e &&& (f ^^^ g))) + Sha256.constants[i]! + w[i]!
              let u := (rotFn a 2 ^^^ rotFn a 13 ^^^ rotFn a 22) + ((a &&& b) ^^^ ((a ^^^ b) &&& c))
              pure (ForInStep.yield (t + u, a, b, c, d + t, e, f, g)))
            #[stArr[0]! + s.1, stArr[1]! + s.2.1,
              stArr[2]! + s.2.2.1, stArr[3]! + s.2.2.2.1,
              stArr[4]! + s.2.2.2.2.1, stArr[5]! + s.2.2.2.2.2.1,
              stArr[6]! + s.2.2.2.2.2.2.1, stArr[7]! + s.2.2.2.2.2.2.2]) = _
    rw [hSchedEq]
    dsimp only [rotFn]
    rw [hLoopsEq wSched]
  obtain ⟨sFin, hsFinEq⟩ : ∃ s, finTup = s := ⟨_, rfl⟩
  rw [hsFinEq] at hDef ⊢
  intro k hk
  rw [hDef]
  dsimp only
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem bind_congr_eq {α β : Type} {m₁ m₂ : Cone.Build α} {f₁ f₂ : α → Cone.Build β}
    (hm : m₁ = m₂) (hf : ∀ a, f₁ a = f₂ a) :
    (m₁ >>= f₁) = (m₂ >>= f₂) := by
  subst hm
  exact congrArg (Bind.bind m₁) (funext hf)

private theorem bind_congr_eq' {α β : Type} {m₁ m₂ : Cone.Build α} {f₁ f₂ : α → Cone.Build β}
    (hm : m₁ = m₂) (hf : ∀ a, f₁ a = f₂ a) :
    (m₁ >>= f₁) = (m₂ >>= f₂) := by
  subst hm
  exact congrArg (Bind.bind m₁) (funext hf)

private theorem run_bind_step {α β : Type} (m : Cone.Build α) (f : α → Cone.Build β) (s : Cone.Dag)
    {r : α × Cone.Dag} (hr : m.run s = r) :
    (m >>= f).run s = (f r.1).run r.2 := by
  cases hr; rfl

def compMirror : Cone.Build Cone.Word :=
  Bind.bind (inputsWordsLoop 8) fun iv =>
  Bind.bind (inputsWordsLoop 16) fun w0 =>
  Bind.bind (msgScheduleBuild w0) fun wSched =>
  Bind.bind (shaRoundsBuild wSched iv) fun vFin =>
  feedForwardBuild vFin iv

theorem cone_compression_eq_compMirror : Cone.compression = compMirror := by
  unfold Cone.compression compMirror
  refine bind_congr_eq' ?_ (fun iv => ?_)
  · unfold inputsWordsLoop; apply congrArg (forIn (m := Cone.Build) [:8] #[]); funext _ acc; rfl
  refine bind_congr_eq' ?_ (fun w0 => ?_)
  · unfold inputsWordsLoop; apply congrArg (forIn (m := Cone.Build) [:16] #[]); funext _ acc; rfl
  refine bind_congr_eq' ?_ (fun wSched => ?_)
  · unfold msgScheduleBuild; apply congrArg (forIn (m := Cone.Build) [16:64] w0); funext j w; rfl
  refine bind_congr_eq' ?_ (fun vFin => ?_)
  · unfold shaRoundsBuild; apply congrArg (forIn (m := Cone.Build) [:64] iv); funext j v
    unfold shaRoundStepBuild chMajLoop; simp only [bind_assoc, pure_bind]
    apply congrArg (Bind.bind (sigmaOp v[0]! 2 13 22)); funext s
    apply congrArg (Bind.bind (sigmaOp v[4]! 6 11 25)); funext t
    refine bind_congr_eq' ?_ (fun cm => rfl)
    apply congrArg (forIn (m := Cone.Build) [:32] (#[], #[])); funext i st; rfl
  · unfold feedForwardBuild; simp only [bind_pure]
    apply congrArg (forIn (m := Cone.Build) [:8] #[]); funext i out
    apply congrArg (Bind.bind (addWordsOp vFin[i]! iv[i]!)); funext sumWord; rfl

private theorem inputsWordsLoop_sound_of_eq (n : Nat) (d : Cone.Dag)
    (hdLt : d.size + 32 * n ≤ 32767) {res : Array Cone.Word × Cone.Dag}
    (hEq : (inputsWordsLoop n).run d = res) :
    IsPrefix d res.2 ∧ res.2.size = d.size + 32 * n ∧ res.1.size = n ∧
    (∀ k < n, res.1[k]!.size = 32 ∧ ∀ i < 32, RealWire res.2.size res.1[k]![i]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ t < 32 * n, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ k < n, (∀ i < 32, IsBitInt (wireVal w V res.1[k]![i]!) ∧
                           wireVal w V res.1[k]![i]! = w[d.size + 32 * k + i]!) ∧
                wordVal w V res.1[k]! =
                  listBitsToNat ((List.range 32).map (fun i => w[d.size + 32 * k + i]!)))) := by
  cases hEq
  exact inputsWordsLoop_sound n d hdLt

private theorem msgScheduleBuild_sound_of_eq (wInit : Array Cone.Word) (hwSz : wInit.size = 16)
    (d : Cone.Dag) (hdLt : d.size + 6144 ≤ 32767)
    (hwSc : ∀ k < 16, wInit[k]!.size = 32 ∧ ∀ i < 32, RealWire d.size wInit[k]![i]!)
    {res : Array Cone.Word × Cone.Dag} (hEq : (msgScheduleBuild wInit).run d = res) :
    IsPrefix d res.2 ∧ res.2.size = d.size + 6144 ∧ res.1.size = 64 ∧
    (∀ k < 64, res.1[k]!.size = 32 ∧ ∀ i < 32, RealWire res.2.size res.1[k]![i]!) ∧
    (∀ D w (blk : Array UInt32), blk.size = 16 → IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ k < 16, WordMatchesU32 w V wInit[k]! blk[k]!) →
      (∀ t < 6144, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ k < 64, WordMatchesU32 w V res.1[k]! (shaScheduleWords blk)[k]!)) := by
  cases hEq
  exact msgScheduleBuild_sound wInit hwSz d hdLt hwSc

private theorem shaRoundsBuild_sound_of_eq (wWords ivWords : Array Cone.Word)
    (hivSz : ivWords.size = 8)
    (d : Cone.Dag) (hdLt : d.size + 20480 ≤ 32767)
    (hwSc : ∀ j < 64, wWords[j]!.size = 32 ∧ ∀ i < 32, RealWire d.size wWords[j]![i]!)
    (hivSc : ∀ k < 8, ivWords[k]!.size = 32 ∧ ∀ i < 32, RealWire d.size ivWords[k]![i]!)
    {res : Array Cone.Word × Cone.Dag} (hEq : (shaRoundsBuild wWords ivWords).run d = res) :
    IsPrefix d res.2 ∧ res.2.size = d.size + 20480 ∧ res.1.size = 8 ∧
    (∀ k < 8, res.1[k]!.size = 32 ∧ ∀ i < 32, RealWire res.2.size res.1[k]![i]!) ∧
    (∀ D w (wSched : Array UInt32) (initTup : ShaRoundTuple),
      IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ j < 64, WordMatchesU32 w V wWords[j]! wSched[j]!) →
      (∀ k < 8, WordMatchesU32 w V ivWords[k]! (shaTupleWord initTup k)) →
      (∀ r < 20480, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ k < 8, WordMatchesU32 w V res.1[k]!
        (shaTupleWord (shaPureRoundsPrefix wSched initTup 64) k))) := by
  cases hEq
  exact shaRoundsBuild_sound wWords ivWords hivSz d hdLt hwSc hivSc

private theorem feedForwardBuild_sound_of_eq (vWords ivWords : Array Cone.Word)
    (d : Cone.Dag) (hdLt : d.size + 256 ≤ 32767)
    (hvSc : ∀ k < 8, vWords[k]!.size = 32 ∧ ∀ i < 32, RealWire d.size vWords[k]![i]!)
    (hivSc : ∀ k < 8, ivWords[k]!.size = 32 ∧ ∀ i < 32, RealWire d.size ivWords[k]![i]!)
    {res : Cone.Word × Cone.Dag} (hEq : (feedForwardBuild vWords ivWords).run d = res) :
    IsPrefix d res.2 ∧ res.2.size = d.size + 256 ∧ res.1.size = 256 ∧
    (∀ bit < 256, DataWire res.2.size res.1[bit]!) ∧
    (∀ D w (vTup : ShaRoundTuple) (stArr : Array UInt32),
      IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ k < 8, WordMatchesU32 w V vWords[k]! (shaTupleWord vTup k)) →
      (∀ k < 8, WordMatchesU32 w V ivWords[k]! stArr[k]!) →
      (∀ r < 256, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ bit < 256, IsBitInt (wireVal w V res.1[bit]!) ∧
        wireVal w V res.1[bit]! =
          Int.ofNat ((((stArr[bit / 32]! + shaTupleWord vTup (bit / 32)).toNat) >>> (bit % 32)) % 2))) := by
  cases hEq
  exact feedForwardBuild_sound vWords ivWords d hdLt hvSc hivSc

private theorem sha256CompressWords_eq_pure_of_eq (stArr blkArr wSched : Array UInt32)
    (finTup : ShaRoundTuple)
    (hwEq : shaScheduleWords blkArr = wSched)
    (hfEq : shaPureRoundsPrefix wSched (shaInitTuple stArr) 64 = finTup) :
    ∀ k < 8, (sha256CompressWords stArr blkArr)[k]! = stArr[k]! + shaTupleWord finTup k := by
  subst hfEq; subst hwEq
  exact sha256CompressWords_eq_pure stArr blkArr

set_option maxRecDepth 2048 in
theorem compression_sound (d : Cone.Dag) (hdLt : d.size + 27648 ≤ 32767) :
    let res := Cone.compression.run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 27648 ∧ res.1.size = 256 ∧
    (∀ bit < 256, DataWire res.2.size res.1[bit]!) ∧
    (∀ D w (st : ShaState) (blk : ShaBlock),
      IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ bit < 256, w[d.size + bit]! = stateBits st bit) →
      (∀ k : Fin 16, ∀ i < 32,
        w[d.size + 256 + 32 * k.val + i]! = Int.ofNat (((blk k).toNat >>> i) % 2)) →
      (∀ r < 27648, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ bit < 256, IsBitInt (wireVal w V res.1[bit]!) ∧
                    wireVal w V res.1[bit]! = stateBits (sha256Compress st blk) bit)) := by
  suffices ∀ {p : Cone.Word × Cone.Dag}, Cone.compression.run d = p →
      (IsPrefix d p.2 ∧ p.2.size = d.size + 27648 ∧ p.1.size = 256 ∧
       (∀ bit < 256, DataWire p.2.size p.1[bit]!) ∧
       (∀ D w (st : ShaState) (blk : ShaBlock),
         IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         (∀ bit < 256, w[d.size + bit]! = stateBits st bit) →
         (∀ k : Fin 16, ∀ i < 32,
           w[d.size + 256 + 32 * k.val + i]! = Int.ofNat (((blk k).toNat >>> i) % 2)) →
         (∀ r < 27648, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
         (∀ bit < 256, IsBitInt (wireVal w V p.1[bit]!) ∧
                       wireVal w V p.1[bit]! = stateBits (sha256Compress st blk) bit))) from
    this rfl
  intro p hpEq
  rw [cone_compression_eq_compMirror] at hpEq
  unfold compMirror at hpEq
  obtain ⟨ivRes, hivEq⟩ : ∃ r : Array Cone.Word × Cone.Dag, (inputsWordsLoop 8).run d = r := ⟨_, rfl⟩
  rw [run_bind_step _ _ _ hivEq] at hpEq
  have hIV := inputsWordsLoop_sound_of_eq 8 d (by omega) hivEq
  obtain ⟨w0Res, hw0Eq⟩ : ∃ r : Array Cone.Word × Cone.Dag, (inputsWordsLoop 16).run ivRes.2 = r := ⟨_, rfl⟩
  rw [run_bind_step _ _ _ hw0Eq] at hpEq
  have hW0 := inputsWordsLoop_sound_of_eq 16 ivRes.2 (by rw [hIV.2.1]; omega) hw0Eq
  obtain ⟨wsRes, hwsEq⟩ : ∃ r : Array Cone.Word × Cone.Dag, (msgScheduleBuild w0Res.1).run w0Res.2 = r := ⟨_, rfl⟩
  rw [run_bind_step _ _ _ hwsEq] at hpEq
  have hWS := msgScheduleBuild_sound_of_eq w0Res.1 hW0.2.2.1 w0Res.2
    (by rw [hW0.2.1, hIV.2.1]; omega) hW0.2.2.2.1 hwsEq
  have hPreIVWS : IsPrefix ivRes.2 wsRes.2 := IsPrefix.trans hW0.1 hWS.1
  obtain ⟨rdRes, hrdEq⟩ : ∃ r : Array Cone.Word × Cone.Dag, (shaRoundsBuild wsRes.1 ivRes.1).run wsRes.2 = r := ⟨_, rfl⟩
  rw [run_bind_step _ _ _ hrdEq] at hpEq
  have hRD := shaRoundsBuild_sound_of_eq wsRes.1 ivRes.1 hIV.2.2.1 wsRes.2
    (by rw [hWS.2.1, hW0.2.1, hIV.2.1]; omega)
    hWS.2.2.2.1
    (fun k hk => ⟨(hIV.2.2.2.1 k hk).1,
                  fun i hi => RealWire.mono ((hIV.2.2.2.1 k hk).2 i hi) hPreIVWS.1⟩)
    hrdEq
  have hPreIVRD : IsPrefix ivRes.2 rdRes.2 := IsPrefix.trans hPreIVWS hRD.1
  have hFF := feedForwardBuild_sound_of_eq rdRes.1 ivRes.1 rdRes.2
    (by rw [hRD.2.1, hWS.2.1, hW0.2.1, hIV.2.1]; omega)
    hRD.2.2.2.1
    (fun k hk => ⟨(hIV.2.2.2.1 k hk).1,
                  fun i hi => RealWire.mono ((hIV.2.2.2.1 k hk).2 i hi) hPreIVRD.1⟩)
    hpEq
  have hPreTotal : IsPrefix d p.2 :=
    IsPrefix.trans hIV.1 (IsPrefix.trans hPreIVRD hFF.1)
  have hSz27648 : p.2.size = d.size + 27648 := by
    have h1 := hIV.2.1
    have h2 := hW0.2.1
    have h3 := hWS.2.1
    have h4 := hRD.2.1
    have h5 := hFF.2.1
    omega
  refine ⟨hPreTotal, hSz27648, hFF.2.2.1, hFF.2.2.2.1, ?_⟩
  intro D w st blk hPreD hAmb V hivLoad hblkLoad
  have hPreRDD : IsPrefix rdRes.2 D := IsPrefix.trans hFF.1 hPreD
  have hPreWSD : IsPrefix wsRes.2 D := IsPrefix.trans hRD.1 hPreRDD
  have hPreW0D : IsPrefix w0Res.2 D := IsPrefix.trans hWS.1 hPreWSD
  have hPreIVD : IsPrefix ivRes.2 D := IsPrefix.trans hW0.1 hPreW0D
  have hIVSem := hIV.2.2.2.2 D w hPreIVD hAmb
  have hW0Sem := hW0.2.2.2.2 D w hPreW0D hAmb
  let stArr := Array.ofFn st
  let blkArr := Array.ofFn blk
  have hstArrGet : ∀ k (hk : k < 8), stArr[k]! = st ⟨k, hk⟩ := by
    intro k hk
    dsimp only [stArr]
    rw [getElem!_pos (Array.ofFn st) k (by simp [hk]), Array.getElem_ofFn]
  have hblkArrGet : ∀ k (hk : k < 16), blkArr[k]! = blk ⟨k, hk⟩ := by
    intro k hk
    dsimp only [blkArr]
    rw [getElem!_pos (Array.ofFn blk) k (by simp [hk]), Array.getElem_ofFn]
  have hivMatch : ∀ k < 8, WordMatchesU32 w V ivRes.1[k]! stArr[k]! := by
    intro k hk
    have hSzK := (hIV.2.2.2.1 k hk).1
    have hBitsK : ∀ i < 32,
        wireVal w V ivRes.1[k]![i]! = Int.ofNat (((stArr[k]!.toNat) >>> i) % 2) := by
      intro i hi
      rw [((hIVSem.2 k hk).1 i hi).2, Nat.add_assoc, hivLoad (32 * k + i) (by omega),
          hstArrGet k hk]
      have hDiv : (32 * k + i) / 32 = k := by omega
      have hMod : (32 * k + i) % 32 = i := by omega
      simp [stateBits, hDiv, hMod, hk]
    have hValK := wordVal_eq_of_bits w V ivRes.1[k]! stArr[k]!.toNat
      (by rw [hSzK]; exact stArr[k]!.toNat_lt) (by rw [hSzK]; exact hBitsK)
    exact ⟨hSzK, by rw [← hSzK]; exact hValK.1, hValK.2⟩
  have hw0Match : ∀ k < 16, WordMatchesU32 w V w0Res.1[k]! blkArr[k]! := by
    intro k hk
    have hSzK := (hW0.2.2.2.1 k hk).1
    have hBitsK : ∀ i < 32,
        wireVal w V w0Res.1[k]![i]! = Int.ofNat (((blkArr[k]!.toNat) >>> i) % 2) := by
      intro i hi
      rw [((hW0Sem.2 k hk).1 i hi).2, hIV.2.1]
      have hLoad := hblkLoad ⟨k, hk⟩ i hi
      rwa [hblkArrGet k hk]
    have hValK := wordVal_eq_of_bits w V w0Res.1[k]! blkArr[k]!.toNat
      (by rw [hSzK]; exact blkArr[k]!.toNat_lt) (by rw [hSzK]; exact hBitsK)
    exact ⟨hSzK, by rw [← hSzK]; exact hValK.1, hValK.2⟩
  have hivMatchTup : ∀ k < 8, WordMatchesU32 w V ivRes.1[k]! (shaTupleWord (shaInitTuple stArr) k) := by
    intro k hk
    have hEq : shaTupleWord (shaInitTuple stArr) k = stArr[k]! := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hEq]; exact hivMatch k hk
  obtain ⟨wSched, hwSchedEq⟩ : ∃ w, shaScheduleWords blkArr = w := ⟨_, rfl⟩
  obtain ⟨finTup, hFinTupEq⟩ : ∃ t, shaPureRoundsPrefix wSched (shaInitTuple stArr) 64 = t := ⟨_, rfl⟩
  have hPureEqAll := sha256CompressWords_eq_pure_of_eq stArr blkArr wSched finTup hwSchedEq hFinTupEq
  have hWSSem := hWS.2.2.2.2 D w blkArr (by simp [blkArr]) hPreWSD hAmb hw0Match
  rw [hwSchedEq] at hWSSem
  have hRDSem := hRD.2.2.2.2 D w wSched (shaInitTuple stArr)
    hPreRDD hAmb hWSSem.2 hivMatchTup
  rw [hFinTupEq] at hRDSem
  have hFFSem := hFF.2.2.2.2 D w finTup stArr hPreD hAmb hRDSem.2 hivMatch
  refine ⟨?_, ?_⟩
  · intro r hr
    by_cases hr256 : r < 256
    · exact hIVSem.1 r hr256
    · by_cases hr768 : r < 768
      · have hSub := hW0Sem.1 (r - 256) (by omega)
        rw [hIV.2.1] at hSub
        have hIdx : d.size + 32 * 8 + (r - 256) = d.size + r := by omega
        rwa [hIdx] at hSub
      · by_cases hr6912 : r < 6912
        · have hSub := hWSSem.1 (r - 768) (by omega)
          rw [hW0.2.1, hIV.2.1] at hSub
          have hIdx : d.size + 32 * 8 + 32 * 16 + (r - 768) = d.size + r := by omega
          rwa [hIdx] at hSub
        · by_cases hr27392 : r < 27392
          · have hSub := hRDSem.1 (r - 6912) (by omega)
            rw [hWS.2.1, hW0.2.1, hIV.2.1] at hSub
            have hIdx : d.size + 32 * 8 + 32 * 16 + 6144 + (r - 6912) = d.size + r := by omega
            rwa [hIdx] at hSub
          · have hSub := hFFSem.1 (r - 27392) (by omega)
            rw [hRD.2.1, hWS.2.1, hW0.2.1, hIV.2.1] at hSub
            have hIdx : d.size + 32 * 8 + 32 * 16 + 6144 + 20480 + (r - 27392) = d.size + r := by omega
            rwa [hIdx] at hSub
  · intro bit hbit
    obtain ⟨hBitOut, hValOut⟩ := hFFSem.2 bit hbit
    refine ⟨hBitOut, ?_⟩
    rw [hValOut]
    have hDiv8 : bit / 32 < 8 := by omega
    have hWordEq := hPureEqAll (bit / 32) hDiv8
    unfold stateBits sha256Compress
    simp only [hDiv8, dite_true]
    dsimp only [stArr, blkArr] at hWordEq
    rw [← hWordEq]

/-! ## 7. Complete `32,768`-Row `Cone.template` / `Cone.dag` End-to-End Soundness -/

private theorem array_push_getElem!_lt' {α : Type} [Inhabited α] (a : Array α) (x : α)
    (i : Nat) (hi : i < a.size) : (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos (a.push x) i (by simp [Array.size_push]; omega),
      Array.getElem_push_lt hi, getElem!_pos a i hi]

private theorem array_push_getElem!_eq' {α : Type} [Inhabited α] (a : Array α) (x : α) :
    (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by simp [Array.size_push]), Array.getElem_push_eq]

private theorem bind_congr_eq'' {α β : Type} {m₁ m₂ : Cone.Build α} {f₁ f₂ : α → Cone.Build β}
    (hm : m₁ = m₂) (hf : ∀ a, f₁ a = f₂ a) :
    (m₁ >>= f₁) = (m₂ >>= f₂) := by
  subst hm
  exact congrArg (Bind.bind m₁) (funext hf)

private theorem run_bind_step' {α β : Type} (m : Cone.Build α) (f : α → Cone.Build β) (s : Cone.Dag)
    {r : α × Cone.Dag} (hr : m.run s = r) :
    (m >>= f).run s = (f r.1).run r.2 := by
  cases hr; rfl

@[simp] private theorem build_run_pure' {α : Type} (a : α) (d : Cone.Dag) :
    (pure a : Cone.Build α).run d = (a, d) := rfl

@[simp] private theorem build_run_bind' {α β : Type} (m : Cone.Build α)
    (f : α → Cone.Build β) (d : Cone.Dag) :
    (m >>= f).run d = (f (m.run d).1).run (m.run d).2 := rfl

def sumsLoopBuild : Cone.Build (Array Cone.Word) :=
  forIn (m := Cone.Build) [:9] (#[] : Array Cone.Word) fun _ sums => do
    let x ← Cone.inputs 66
    let y ← Cone.inputs 66
    let z ← addWordsOp x y
    pure (ForInStep.yield (sums.push z))

theorem sumsLoopBuild_sound (d : Cone.Dag) (hdLt : d.size + 1782 ≤ 32767) :
    let res := sumsLoopBuild.run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 1782 ∧ res.1.size = 9 ∧
    (∀ s < 9, res.1[s]!.size = 66 ∧ ∀ i < 66, RealWire res.2.size res.1[s]![i]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ r < 1782, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ s < 9,
        let xVal := listBitsToNat ((List.range 66).map (fun i => w[d.size + 198 * s + i]!))
        let yVal := listBitsToNat ((List.range 66).map (fun i => w[d.size + 198 * s + 66 + i]!))
        (∀ i < 66, IsBitInt (wireVal w V res.1[s]![i]!)) ∧
        wordVal w V res.1[s]! = (xVal + yVal) % 2 ^ 66 ∧
        (xVal < 2 ^ 64 → yVal < 2 ^ 64 → wordVal w V res.1[s]! = xVal + yVal))) := by
  unfold sumsLoopBuild
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hR : [:9].size = 9 := by simp
  rw [hR]
  let stepFn : Nat → Array Cone.Word → Cone.Build (Array Cone.Word) := fun _ sums => do
    let x ← Cone.inputs 66
    let y ← Cone.inputs 66
    let z ← addWordsOp x y
    pure (sums.push z)
  let Str : Nat → Array Cone.Word → Cone.Dag → Prop := fun m sums dm =>
    IsPrefix d dm ∧ dm.size = d.size + 198 * m ∧ sums.size = m ∧
    ∀ s < m, sums[s]!.size = 66 ∧ ∀ i < 66, RealWire dm.size sums[s]![i]!
  let Sem : Cone.Dag → Array Int → Nat → Array Cone.Word → Cone.Dag → Prop :=
    fun D w m sums _ =>
      let V := Cone.evaluate D w 1
      (∀ r < 198 * m, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ s < m,
        let xVal := listBitsToNat ((List.range 66).map (fun i => w[d.size + 198 * s + i]!))
        let yVal := listBitsToNat ((List.range 66).map (fun i => w[d.size + 198 * s + 66 + i]!))
        (∀ i < 66, IsBitInt (wireVal w V sums[s]![i]!)) ∧
        wordVal w V sums[s]! = (xVal + yVal) % 2 ^ 66 ∧
        (xVal < 2 ^ 64 → yVal < 2 ^ 64 → wordVal w V sums[s]! = xVal + yVal))
  have hInv := build_forIn_range_zero_inv 9 (#[] : Array Cone.Word) stepFn Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, rfl, fun _ h => by omega⟩
    (fun m hm sums dm ⟨hPreDm, hdmSz, hsumsSz, hsumsSc⟩ => by
      simp only [stepFn, build_run_bind', build_run_pure']
      obtain ⟨xRes, hxEq⟩ : ∃ p : Cone.Word × Cone.Dag, (Cone.inputs 66).run dm = p := ⟨_, rfl⟩
      have hX := inputs_sound 66 dm
      dsimp only at hX; rw [hxEq] at hX ⊢
      obtain ⟨yRes, hyEq⟩ : ∃ p : Cone.Word × Cone.Dag, (Cone.inputs 66).run xRes.2 = p := ⟨_, rfl⟩
      have hY := inputs_sound 66 xRes.2
      dsimp only at hY; rw [hyEq] at hY ⊢
      have hPreXY : IsPrefix dm yRes.2 := IsPrefix.trans hX.1 hY.1
      obtain ⟨zRes, hzEq⟩ : ∃ p : Cone.Word × Cone.Dag, (addWordsOp xRes.1 yRes.1).run yRes.2 = p := ⟨_, rfl⟩
      have hZ := addWords_sound xRes.1 yRes.1 66 hX.2.2.1 hY.2.2.1 yRes.2
        (by rw [hY.2.1, hX.2.1]; omega)
        (fun i hi => RealWire.mono (hX.2.2.2.1 i hi).2 hY.1.1)
        (fun i hi => (hY.2.2.2.1 i hi).2)
      dsimp only at hZ; rw [hzEq] at hZ ⊢
      have hPreStep : IsPrefix dm zRes.2 := IsPrefix.trans hPreXY hZ.1
      refine ⟨hPreStep, IsPrefix.trans hPreDm hPreStep,
              by rw [hZ.2.1, hY.2.1, hX.2.1, hdmSz]; omega,
              by simp [Array.size_push, hsumsSz], ?_⟩
      intro s hs
      by_cases hsOld : s < m
      · rw [array_push_getElem!_lt' sums zRes.1 s (by omega)]
        exact ⟨(hsumsSc s hsOld).1,
               fun i hi => RealWire.mono ((hsumsSc s hsOld).2 i hi) hPreStep.1⟩
      · have hseq : s = m := by omega
        subst hseq
        rw [← hsumsSz, array_push_getElem!_eq']
        exact ⟨hZ.2.2.1, hZ.2.2.2.1⟩)
    (fun _ _ _ _ => ⟨fun _ h => by omega, fun _ h => by omega⟩)
    (fun D w hAmb m hm sums dm ⟨hPreDm, hdmSz, hsumsSz, _⟩ hSemM hPreD => by
      simp only [stepFn, build_run_bind', build_run_pure'] at hPreD ⊢
      obtain ⟨hPrevWV, hPrevS⟩ := hSemM
      obtain ⟨xRes, hxEq⟩ : ∃ p : Cone.Word × Cone.Dag, (Cone.inputs 66).run dm = p := ⟨_, rfl⟩
      have hX := inputs_sound 66 dm
      dsimp only at hX; rw [hxEq] at hX hPreD ⊢
      obtain ⟨yRes, hyEq⟩ : ∃ p : Cone.Word × Cone.Dag, (Cone.inputs 66).run xRes.2 = p := ⟨_, rfl⟩
      have hY := inputs_sound 66 xRes.2
      dsimp only at hY; rw [hyEq] at hY hPreD ⊢
      obtain ⟨zRes, hzEq⟩ : ∃ p : Cone.Word × Cone.Dag, (addWordsOp xRes.1 yRes.1).run yRes.2 = p := ⟨_, rfl⟩
      have hZ := addWords_sound xRes.1 yRes.1 66 hX.2.2.1 hY.2.2.1 yRes.2
        (by rw [hY.2.1, hX.2.1]; omega)
        (fun i hi => RealWire.mono (hX.2.2.2.1 i hi).2 hY.1.1)
        (fun i hi => (hY.2.2.2.1 i hi).2)
      dsimp only at hZ; rw [hzEq] at hZ hPreD ⊢
      have hPreYD : IsPrefix yRes.2 D := IsPrefix.trans hZ.1 hPreD
      have hPreXD : IsPrefix xRes.2 D := IsPrefix.trans hY.1 hPreYD
      have hXLeM : xRes.2.size ≤ SPLIFF_M :=
        Nat.le_of_lt (Nat.lt_of_le_of_lt (by rw [hX.2.1, hdmSz]; omega : xRes.2.size ≤ 32767)
          (by decide : 32767 < SPLIFF_M))
      have hYLeM : yRes.2.size ≤ SPLIFF_M :=
        Nat.le_of_lt (Nat.lt_of_le_of_lt (by rw [hY.2.1, hX.2.1, hdmSz]; omega : yRes.2.size ≤ 32767)
          (by decide : 32767 < SPLIFF_M))
      have hXSem := hX.2.2.2.2 D w hXLeM hPreXD hAmb
      have hYSem := hY.2.2.2.2 D w hYLeM hPreYD hAmb
      have hZSem := hZ.2.2.2.2 D w hPreD hAmb
        (fun i hi => (hXSem.1 i hi).2.2.2)
        (fun i hi => (hYSem.1 i hi).2.2.2)
      refine ⟨?_, ?_⟩
      · intro r hr
        by_cases hrOld : r < 198 * m
        · exact hPrevWV r hrOld
        · by_cases hr66 : r < 198 * m + 66
          · have hSub := hXSem.1 (r - 198 * m) (by omega)
            rw [hdmSz] at hSub
            have hIdx : d.size + 198 * m + (r - 198 * m) = d.size + r := by omega
            rw [hIdx] at hSub
            exact ⟨hSub.2.2.1, by rw [hSub.2.1]; exact hSub.2.2.1⟩
          · by_cases hr132 : r < 198 * m + 132
            · have hSub := hYSem.1 (r - (198 * m + 66)) (by omega)
              rw [hX.2.1, hdmSz] at hSub
              have hIdx : d.size + 198 * m + 66 + (r - (198 * m + 66)) = d.size + r := by omega
              rw [hIdx] at hSub
              exact ⟨hSub.2.2.1, by rw [hSub.2.1]; exact hSub.2.2.1⟩
            · have hSub := hZSem.1 (r - (198 * m + 132)) (by omega)
              rw [hY.2.1, hX.2.1, hdmSz] at hSub
              have hIdx : d.size + 198 * m + 66 + 66 + (r - (198 * m + 132)) = d.size + r := by omega
              rw [hIdx] at hSub
              exact ⟨hSub.1, hSub.2.1⟩
      · intro s hs
        by_cases hsOld : s < m
        · rw [array_push_getElem!_lt' sums zRes.1 s (by omega)]
          exact hPrevS s hsOld
        · have hseq : s = m := by omega
          subst hseq
          rw [← hsumsSz, array_push_getElem!_eq', hsumsSz]
          have hxValEq : wordVal w (Cone.evaluate D w 1) xRes.1 =
              listBitsToNat ((List.range 66).map (fun i => w[d.size + 198 * s + i]!)) := by
            rw [hXSem.2, hdmSz]
          have hyValEq : wordVal w (Cone.evaluate D w 1) yRes.1 =
              listBitsToNat ((List.range 66).map (fun i => w[d.size + 198 * s + 66 + i]!)) := by
            rw [hYSem.2, hX.2.1, hdmSz]
          refine ⟨fun i hi => (hZSem.1 i hi).2.2, ?_, ?_⟩
          · rw [hZSem.2.2, hxValEq, hyValEq]
          · intro hxLt hyLt
            rw [hZSem.2.2, hxValEq, hyValEq, Nat.mod_eq_of_lt (by omega)])
  obtain ⟨hPre, ⟨_, hd'Sz, hsums9Sz, hsums9Sc⟩, hSem⟩ := hInv
  have hd'1782 : d.size + 198 * 9 = d.size + 1782 :=
    congrArg (d.size + ·) (by decide : 198 * 9 = 1782)
  rw [hd'1782] at hd'Sz
  exact ⟨hPre, hd'Sz, hsums9Sz, hsums9Sc, fun D w hPreD hAmb => hSem D w hPreD hAmb⟩

def templateTailBuild (digest product : Cone.Word) (selected : Nat) (sums : Array Cone.Word) :
    Cone.Build Cone.Ports := do
  let n := (← get).size
  discard (Cone.inputs (SPLIFF_M - n))
  return ⟨digest, product, selected, sums⟩

theorem templateTailBuild_run (digest product : Cone.Word) (selected : Nat)
    (sums : Array Cone.Word) (d : Cone.Dag) :
    (templateTailBuild digest product selected sums).run d =
    (⟨digest, product, selected, sums⟩, ((Cone.inputs (SPLIFF_M - d.size)).run d).2) := by
  rfl

def templateBuildMirror : Cone.Build Cone.Ports :=
  Bind.bind Cone.compression fun digest =>
  Bind.bind mulTileOp fun product =>
  Bind.bind lookupOp fun selected =>
  Bind.bind sumsLoopBuild fun sums =>
  templateTailBuild digest product selected sums

private theorem letFun_id_run {α β : Type} (x y : α) (f : α → β) (h : x = y) :
    (have b := x; (pure (f b) : Id β).run) = f y := by
  subst h; rfl

theorem cone_template_eq_mirror : Cone.template = templateBuildMirror.run #[] := by
  unfold Cone.template
  apply letFun_id_run _ templateBuildMirror (fun b => StateT.run b #[])
  unfold templateBuildMirror templateTailBuild
  refine bind_congr_eq'' rfl (fun digest => ?_)
  refine bind_congr_eq'' ?_ (fun product => ?_)
  · unfold mulTileOp
    refine bind_congr_eq'' rfl (fun xs => ?_)
    refine bind_congr_eq'' rfl (fun y => ?_)
    refine bind_congr_eq'' rfl (fun acc => ?_)
    refine bind_congr_eq'' ?_ (fun st => rfl)
    apply congrArg (forIn (m := Cone.Build) xs (acc, #[]))
    funext x st
    refine bind_congr_eq'' ?_ (fun inner => rfl)
    apply congrArg (forIn (m := Cone.Build) [:64] (st.2, Cone.noWire, #[]))
    funext j st2
    rfl
  refine bind_congr_eq'' ?_ (fun selected => ?_)
  · unfold lookupOp
    refine bind_congr_eq'' rfl (fun addr => ?_)
    refine bind_congr_eq'' rfl (fun xs => ?_)
    refine bind_congr_eq'' ?_ (fun fin => rfl)
    apply congrArg (forIn (m := Cone.Build) addr xs)
    funext s cur
    refine bind_congr_eq'' ?_ (fun next => rfl)
    apply congrArg (forIn (m := Cone.Build) [:cur.size / 2] #[])
    funext i next
    rfl
  refine bind_congr_eq'' ?_ (fun sums => rfl)
  unfold sumsLoopBuild
  apply congrArg (forIn (m := Cone.Build) [:9] #[])
  funext _ sums
  refine bind_congr_eq'' rfl (fun x => ?_)
  refine bind_congr_eq'' rfl (fun y => ?_)
  refine bind_congr_eq'' ?_ (fun z => rfl)
  unfold addWordsOp
  refine bind_congr_eq'' ?_ (fun st => rfl)
  apply congrArg (forIn (m := Cone.Build) [:x.size] (Array.emptyWithCapacity x.size, Cone.noWire))
  funext i st
  rfl

private theorem compression_sound_of_eq (d : Cone.Dag) (hdLt : d.size + 27648 ≤ 32767)
    {res : Cone.Word × Cone.Dag} (hEq : Cone.compression.run d = res) :
    IsPrefix d res.2 ∧ res.2.size = d.size + 27648 ∧ res.1.size = 256 ∧
    (∀ bit < 256, DataWire res.2.size res.1[bit]!) ∧
    (∀ D w (st : ShaState) (blk : ShaBlock),
      IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ bit < 256, w[d.size + bit]! = stateBits st bit) →
      (∀ k : Fin 16, ∀ i < 32,
        w[d.size + 256 + 32 * k.val + i]! = Int.ofNat (((blk k).toNat >>> i) % 2)) →
      (∀ r < 27648, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ bit < 256, IsBitInt (wireVal w V res.1[bit]!) ∧
                    wireVal w V res.1[bit]! = stateBits (sha256Compress st blk) bit)) := by
  cases hEq
  exact compression_sound d hdLt

set_option maxRecDepth 2048 in
private theorem compression_all_rows_bool (d : Cone.Dag) (hdLt : d.size + 27648 ≤ 32767)
    {res : Cone.Word × Cone.Dag} (hEq : Cone.compression.run d = res)
    (D : Cone.Dag) (w : Array Int) (hPreD : IsPrefix res.2 D) (hAmb : AmbientBool D w) :
    ∀ r < 27648, IsBitInt w[d.size + r]! ∧ IsBitInt (Cone.evaluate D w 1)[d.size + r]! := by
  have hC := compression_sound_of_eq d hdLt hEq
  -- Notice rows d.size .. d.size + 767 are empty input rows `[]` created by `inputsWordsLoop 8` and `inputsWordsLoop 16`:
  have hpEq := hEq
  rw [cone_compression_eq_compMirror] at hpEq
  unfold compMirror at hpEq
  obtain ⟨ivRes, hivEq⟩ : ∃ r : Array Cone.Word × Cone.Dag, (inputsWordsLoop 8).run d = r := ⟨_, rfl⟩
  rw [run_bind_step' _ _ _ hivEq] at hpEq
  have hIV := inputsWordsLoop_sound 8 d (by omega)
  dsimp only at hIV; rw [hivEq] at hIV
  obtain ⟨w0Res, hw0Eq⟩ : ∃ r : Array Cone.Word × Cone.Dag, (inputsWordsLoop 16).run ivRes.2 = r := ⟨_, rfl⟩
  rw [run_bind_step' _ _ _ hw0Eq] at hpEq
  have hW0 := inputsWordsLoop_sound 16 ivRes.2 (by rw [hIV.2.1]; omega)
  dsimp only at hW0; rw [hw0Eq] at hW0
  obtain ⟨wsRes, hwsEq⟩ : ∃ r : Array Cone.Word × Cone.Dag, (msgScheduleBuild w0Res.1).run w0Res.2 = r := ⟨_, rfl⟩
  rw [run_bind_step' _ _ _ hwsEq] at hpEq
  have hWS := msgScheduleBuild_sound w0Res.1 hW0.2.2.1 w0Res.2 (by rw [hW0.2.1, hIV.2.1]; omega) hW0.2.2.2.1
  dsimp only at hWS; rw [hwsEq] at hWS
  have hPreIVWS : IsPrefix ivRes.2 wsRes.2 := IsPrefix.trans hW0.1 hWS.1
  obtain ⟨rdRes, hrdEq⟩ : ∃ r : Array Cone.Word × Cone.Dag, (shaRoundsBuild wsRes.1 ivRes.1).run wsRes.2 = r := ⟨_, rfl⟩
  rw [run_bind_step' _ _ _ hrdEq] at hpEq
  have hRD := shaRoundsBuild_sound wsRes.1 ivRes.1 hIV.2.2.1 wsRes.2
    (by rw [hWS.2.1, hW0.2.1, hIV.2.1]; omega)
    hWS.2.2.2.1
    (fun k hk => ⟨(hIV.2.2.2.1 k hk).1, fun i hi => RealWire.mono ((hIV.2.2.2.1 k hk).2 i hi) hPreIVWS.1⟩)
  dsimp only at hRD; rw [hrdEq] at hRD
  have hPreIVRD : IsPrefix ivRes.2 rdRes.2 := IsPrefix.trans hPreIVWS hRD.1
  have hFF := feedForwardBuild_sound rdRes.1 ivRes.1 rdRes.2
    (by rw [hRD.2.1, hWS.2.1, hW0.2.1, hIV.2.1]; omega)
    hRD.2.2.2.1
    (fun k hk => ⟨(hIV.2.2.2.1 k hk).1, fun i hi => RealWire.mono ((hIV.2.2.2.1 k hk).2 i hi) hPreIVRD.1⟩)
  dsimp only at hFF; rw [hpEq] at hFF
  have hPreW0Res : IsPrefix w0Res.2 res.2 := IsPrefix.trans hWS.1 (IsPrefix.trans hRD.1 hFF.1)
  have hPreW0D : IsPrefix w0Res.2 D := IsPrefix.trans hPreW0Res hPreD
  have hPreIVD : IsPrefix ivRes.2 D := IsPrefix.trans hW0.1 hPreW0D
  have hIVSem := (hIV.2.2.2.2 D w hPreIVD hAmb).1
  have hW0Sem := (hW0.2.2.2.2 D w hPreW0D hAmb).1
  have h768Bit : ∀ r < 768, IsBitInt w[d.size + r]! := by
    intro r hr
    by_cases hr256 : r < 256
    · exact (hIVSem r hr256).1
    · have hSub := (hW0Sem (r - 256) (by omega)).1
      rw [hIV.2.1] at hSub
      have hIdx : d.size + 32 * 8 + (r - 256) = d.size + r := by omega
      rwa [hIdx] at hSub
  let wordAt : Nat → UInt32 := fun base =>
    UInt32.ofNat (listBitsToNat ((List.range 32).map (fun i => w[base + i]!)))
  let stW : ShaState := fun k => wordAt (d.size + 32 * k.val)
  let blkW : ShaBlock := fun k => wordAt (d.size + 256 + 32 * k.val)
  have hWordAtBit : ∀ base, (∀ i < 32, IsBitInt w[base + i]!) →
      ∀ i < 32, Int.ofNat (((wordAt base).toNat >>> i) % 2) = w[base + i]! := by
    intro base hBits i hi
    have hListBits : ∀ b ∈ (List.range 32).map (fun j => w[base + j]!), IsBitInt b := by
      intro b hb
      rcases List.mem_map.mp hb with ⟨j, hj, rfl⟩
      exact hBits j (List.mem_range.mp hj)
    have hLt32 : listBitsToNat ((List.range 32).map (fun j => w[base + j]!)) < 2 ^ 32 := by
      have := listBitsToNat_lt _ hListBits
      simpa using this
    have hToNat : (wordAt base).toNat = listBitsToNat ((List.range 32).map (fun j => w[base + j]!)) := by
      dsimp only [wordAt]
      exact Nat.mod_eq_of_lt hLt32
    rw [hToNat, listBitsToNat_bit _ hListBits i (by simpa using hi)]
    simp
  refine (hC.2.2.2.2 D w stW blkW hPreD hAmb ?_ ?_).1
  · intro bit hbit
    have hk : bit / 32 < 8 := by omega
    have hi : bit % 32 < 32 := by omega
    unfold stateBits
    simp only [hk, dite_true]
    have hBitEq := hWordAtBit (d.size + 32 * (bit / 32))
      (fun j hj => by
        have hIdx : d.size + 32 * (bit / 32) + j = d.size + (32 * (bit / 32) + j) := by omega
        rw [hIdx]; exact h768Bit _ (by omega))
      (bit % 32) hi
    dsimp only [stW]
    rw [hBitEq]
    congr 1; omega
  · intro k i hi
    have hBitEq := hWordAtBit (d.size + 256 + 32 * k.val)
      (fun j hj => by
        have hIdx : d.size + 256 + 32 * k.val + j = d.size + (256 + 32 * k.val + j) := by omega
        rw [hIdx]; exact h768Bit _ (by omega))
      i hi
    dsimp only [blkW]
    exact hBitEq.symm

private theorem mulTile_sound_of_eq (d : Cone.Dag) (hdLt : d.size + 2192 ≤ 32767)
    {res : Cone.Word × Cone.Dag} (hEq : mulTileOp.run d = res) :
    IsPrefix d res.2 ∧ res.2.size = d.size + 2192 ∧ res.1.size = 80 ∧
    (∀ i < 80, RealWire res.2.size res.1[i]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      let xSlice := listBitsToNat ((List.range 16).map (fun i => w[d.size + i]!))
      let yVal := listBitsToNat ((List.range 64).map (fun i => w[d.size + 16 + i]!))
      let accVal := listBitsToNat ((List.range 64).map (fun i => w[d.size + 80 + i]!))
      xSlice < 2 ^ 16 ∧ yVal < 2 ^ 64 ∧ accVal < 2 ^ 64 ∧
      (∀ t < 2192, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ i < 80, IsBitInt (wireVal w V res.1[i]!)) ∧
      wordVal w V res.1 = accVal + xSlice * yVal) := by
  cases hEq
  exact mulTile_sound d hdLt

private theorem lookup_sound_of_eq (d : Cone.Dag) (hdLt : d.size + 1029 ≤ 32767)
    {res : Nat × Cone.Dag} (hEq : lookupOp.run d = res) :
    IsPrefix d res.2 ∧ res.2.size = d.size + 1029 ∧ RealWire res.2.size res.1 ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      let addrVal := listBitsToNat ((List.range 8).map (fun i => w[d.size + i]!))
      addrVal < 256 ∧
      (∀ j < 1029, IsBitInt w[d.size + j]! ∧ IsBitInt V[d.size + j]!) ∧
      IsBitInt (wireVal w V res.1) ∧
      wireVal w V res.1 = w[d.size + 8 + addrVal]!) := by
  cases hEq
  exact lookup_sound d hdLt

private theorem sumsLoopBuild_sound_of_eq (d : Cone.Dag) (hdLt : d.size + 1782 ≤ 32767)
    {res : Array Cone.Word × Cone.Dag} (hEq : sumsLoopBuild.run d = res) :
    IsPrefix d res.2 ∧ res.2.size = d.size + 1782 ∧ res.1.size = 9 ∧
    (∀ s < 9, res.1[s]!.size = 66 ∧ ∀ i < 66, RealWire res.2.size res.1[s]![i]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ r < 1782, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ s < 9,
        let xVal := listBitsToNat ((List.range 66).map (fun i => w[d.size + 198 * s + i]!))
        let yVal := listBitsToNat ((List.range 66).map (fun i => w[d.size + 198 * s + 66 + i]!))
        (∀ i < 66, IsBitInt (wireVal w V res.1[s]![i]!)) ∧
        wordVal w V res.1[s]! = (xVal + yVal) % 2 ^ 66 ∧
        (xVal < 2 ^ 64 → yVal < 2 ^ 64 → wordVal w V res.1[s]! = xVal + yVal))) := by
  cases hEq
  exact sumsLoopBuild_sound d hdLt

private theorem inputs_sound_of_eq (n : Nat) (d : Cone.Dag)
    {res : Cone.Word × Cone.Dag} (hEq : (Cone.inputs n).run d = res) :
    IsPrefix d res.2 ∧ res.2.size = d.size + n ∧ res.1.size = n ∧
    (∀ i < n, res.1[i]! = d.size + i ∧ RealWire res.2.size res.1[i]!) ∧
    (∀ D w, res.2.size ≤ SPLIFF_M → IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ i < n, wireVal w V res.1[i]! = w[d.size + i]! ∧
                V[d.size + i]! = w[d.size + i]! ∧
                IsBitInt w[d.size + i]! ∧ IsBitInt (wireVal w V res.1[i]!)) ∧
      wordVal w V res.1 = listBitsToNat ((List.range n).map (fun i => w[d.size + i]!))) := by
  cases hEq
  exact inputs_sound n d

def ConeTemplateSpec (tpl : Cone.Ports × Cone.Dag) : Prop :=
  tpl.2.size = SPLIFF_M ∧
  tpl.1.digest.size = 256 ∧
  tpl.1.product.size = 80 ∧
  tpl.1.sums.size = 9 ∧
  (∀ s < 9, tpl.1.sums[s]!.size = 66) ∧
  (∀ (w : Array Int),
    let V := Cone.evaluate tpl.2 w 1
    sqNorm V.toList = V.toList.sum →
    (∀ r < SPLIFF_M, IsBitInt w[r]! ∧ IsBitInt V[r]!) ∧
    (∀ (st : ShaState) (blk : ShaBlock),
      (∀ bit < 256, w[bit]! = stateBits st bit) →
      (∀ k : Fin 16, ∀ i < 32,
        w[256 + 32 * k.val + i]! = Int.ofNat (((blk k).toNat >>> i) % 2)) →
      ∀ bit < 256, IsBitInt (wireVal w V tpl.1.digest[bit]!) ∧
                   wireVal w V tpl.1.digest[bit]! = stateBits (sha256Compress st blk) bit) ∧
    (let xSlice := listBitsToNat ((List.range 16).map (fun i => w[27648 + i]!))
     let yVal := listBitsToNat ((List.range 64).map (fun i => w[27648 + 16 + i]!))
     let accVal := listBitsToNat ((List.range 64).map (fun i => w[27648 + 80 + i]!))
     xSlice < 2 ^ 16 ∧ yVal < 2 ^ 64 ∧ accVal < 2 ^ 64 ∧
     (∀ i < 80, IsBitInt (wireVal w V tpl.1.product[i]!)) ∧
     wordVal w V tpl.1.product = accVal + xSlice * yVal) ∧
    (let addrVal := listBitsToNat ((List.range 8).map (fun i => w[29840 + i]!))
     addrVal < 256 ∧
     IsBitInt (wireVal w V tpl.1.selected) ∧
     wireVal w V tpl.1.selected = w[29848 + addrVal]!) ∧
    (∀ s < 9,
      let xVal := listBitsToNat ((List.range 66).map (fun i => w[30869 + 198 * s + i]!))
      let yVal := listBitsToNat ((List.range 66).map (fun i => w[30869 + 198 * s + 66 + i]!))
      (∀ i < 66, IsBitInt (wireVal w V tpl.1.sums[s]![i]!)) ∧
      wordVal w V tpl.1.sums[s]! = (xVal + yVal) % 2 ^ 66 ∧
      (xVal < 2 ^ 64 → yVal < 2 ^ 64 → wordVal w V tpl.1.sums[s]! = xVal + yVal)))

set_option maxRecDepth 2048 in
theorem templateBuildMirror_sound (d : Cone.Dag) (hd0 : d.size = 0)
    {tpl : Cone.Ports × Cone.Dag} (hTplEq : templateBuildMirror.run d = tpl) :
    ConeTemplateSpec tpl := by
  unfold templateBuildMirror at hTplEq
  obtain ⟨cRes, hcEq⟩ : ∃ r : Cone.Word × Cone.Dag, Cone.compression.run d = r := ⟨_, rfl⟩
  rw [run_bind_step' _ _ _ hcEq] at hTplEq
  have hC := compression_sound_of_eq d (by rw [hd0]; decide) hcEq
  have hcSz : cRes.2.size = 27648 := by rw [hC.2.1, hd0, Nat.zero_add]
  obtain ⟨mRes, hmEq⟩ : ∃ r : Cone.Word × Cone.Dag, mulTileOp.run cRes.2 = r := ⟨_, rfl⟩
  rw [run_bind_step' _ _ _ hmEq] at hTplEq
  have hM := mulTile_sound_of_eq cRes.2 (by rw [hcSz]; decide) hmEq
  have hmSz : mRes.2.size = 29840 := by rw [hM.2.1, hcSz]
  obtain ⟨lRes, hlEq⟩ : ∃ r : Nat × Cone.Dag, lookupOp.run mRes.2 = r := ⟨_, rfl⟩
  rw [run_bind_step' _ _ _ hlEq] at hTplEq
  have hL := lookup_sound_of_eq mRes.2 (by rw [hmSz]; decide) hlEq
  have hlSz : lRes.2.size = 30869 := by rw [hL.2.1, hmSz]
  obtain ⟨sRes, hsEq⟩ : ∃ r : Array Cone.Word × Cone.Dag, sumsLoopBuild.run lRes.2 = r := ⟨_, rfl⟩
  rw [run_bind_step' _ _ _ hsEq] at hTplEq
  have hS := sumsLoopBuild_sound_of_eq lRes.2 (by rw [hlSz]; decide) hsEq
  have hsSz : sRes.2.size = 32651 := by rw [hS.2.1, hlSz]
  rw [templateTailBuild_run] at hTplEq
  obtain ⟨tRes, htEq⟩ : ∃ r : Cone.Word × Cone.Dag, (Cone.inputs (SPLIFF_M - sRes.2.size)).run sRes.2 = r := ⟨_, rfl⟩
  rw [htEq] at hTplEq
  have hT := inputs_sound_of_eq (SPLIFF_M - sRes.2.size) sRes.2 htEq
  have htSz : tRes.2.size = SPLIFF_M := by
    rw [hT.2.1, hsSz]; decide
  cases hTplEq
  have hPreST : IsPrefix sRes.2 tRes.2 := hT.1
  have hPreLT : IsPrefix lRes.2 tRes.2 := IsPrefix.trans hS.1 hPreST
  have hPreMT : IsPrefix mRes.2 tRes.2 := IsPrefix.trans hL.1 hPreLT
  have hPreCT : IsPrefix cRes.2 tRes.2 := IsPrefix.trans hM.1 hPreMT
  refine ⟨htSz, hC.2.2.1, hM.2.2.1, hS.2.2.1, fun s hs => (hS.2.2.2.1 s hs).1, ?_⟩
  intro w V hDiag
  have hAmb : AmbientBool tRes.2 w := ambientBool_of_diagonal (by rw [htSz]; exact Nat.le_refl _) hDiag
  have hCBool := compression_all_rows_bool d (by rw [hd0]; decide) hcEq tRes.2 w hPreCT hAmb
  have hMSem := hM.2.2.2.2 tRes.2 w hPreMT hAmb
  have hLSem := hL.2.2.2 tRes.2 w hPreLT hAmb
  have hSSem := hS.2.2.2.2 tRes.2 w hPreST hAmb
  have hTSem := hT.2.2.2.2 tRes.2 w (by rw [htSz]; exact Nat.le_refl _) (IsPrefix.refl _) hAmb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    by_cases hr1 : r < 27648
    · simpa [hd0] using hCBool r hr1
    · by_cases hr2 : r < 29840
      · have hSub := hMSem.2.2.2.1 (r - 27648) (by omega)
        rw [hcSz] at hSub
        have hIdx : 27648 + (r - 27648) = r := by omega
        rwa [hIdx] at hSub
      · by_cases hr3 : r < 30869
        · have hSub := hLSem.2.1 (r - 29840) (by omega)
          rw [hmSz] at hSub
          have hIdx : 29840 + (r - 29840) = r := by omega
          rwa [hIdx] at hSub
        · by_cases hr4 : r < 32651
          · have hSub := hSSem.1 (r - 30869) (by omega)
            rw [hlSz] at hSub
            have hIdx : 30869 + (r - 30869) = r := by omega
            rwa [hIdx] at hSub
          · have hLtTail : r - 32651 < SPLIFF_M - sRes.2.size := by
              rw [hsSz]; dsimp [SPLIFF_M] at hr ⊢; omega
            have hSub := (hTSem.1 (r - 32651) hLtTail)
            rw [hsSz] at hSub
            have hIdx : 32651 + (r - 32651) = r := by omega
            rw [hIdx] at hSub
            exact ⟨hSub.2.2.1, by rw [hSub.2.1]; exact hSub.2.2.1⟩
  · intro st blk hivLoad hblkLoad
    exact (hC.2.2.2.2 tRes.2 w st blk hPreCT hAmb
      (fun bit hbit => by simpa [hd0] using hivLoad bit hbit)
      (fun k i hi => by simpa [hd0] using hblkLoad k i hi)).2
  · dsimp only at hMSem ⊢
    rw [hcSz] at hMSem
    exact ⟨hMSem.1, hMSem.2.1, hMSem.2.2.1, hMSem.2.2.2.2.1, hMSem.2.2.2.2.2⟩
  · dsimp only at hLSem ⊢
    rw [hmSz] at hLSem
    exact ⟨hLSem.1, hLSem.2.2.1, hLSem.2.2.2⟩
  · intro s hs
    have hSub := hSSem.2 s hs
    dsimp only at hSub ⊢
    rw [hlSz] at hSub
    exact hSub

/-- End-to-end positive-cone circuit soundness for the complete `32,768`-row
    production `Cone.template` (`Cone.dag = Cone.template.2`, `SPLIFF_M = 32,768`). -/
theorem positive_cone_column_end_to_end_sound : ConeTemplateSpec Cone.template :=
  templateBuildMirror_sound #[] rfl cone_template_eq_mirror.symm

end
end Smashies.ConeSemantics
