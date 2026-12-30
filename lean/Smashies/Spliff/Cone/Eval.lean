-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.PublicWiringBridge

namespace Smashies.ConeSemantics
open Spliff SpliffAbi PositiveConeGram.Gates PublicWiringBridge

noncomputable section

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

/-! ## Exact Operational Semantics of `Cone.evaluate` & Wire Valuation -/

theorem array_push_getElem!_lt {α : Type} [Inhabited α] (a : Array α) (x : α)
    (i : Nat) (hi : i < a.size) : (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos (a.push x) i (by simp [Array.size_push]; omega),
      Array.getElem_push_lt hi, getElem!_pos a i hi]

theorem array_push_getElem!_eq {α : Type} [Inhabited α] (a : Array α) (x : α) :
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

theorem wireVal_committed_of_lt (w v : Array Int) {i : Nat} (hi : i < SPLIFF_M) :
    wireVal w v i = w[i]! := by
  have hi32768 : i < 32768 := by simpa [SPLIFF_M] using hi
  simp [wireVal, beq_unitWire_false_of_lt_32768 hi32768, beq_noWire_false_of_lt_32768 hi32768, hi]

theorem evalTerm_committed_of_lt (w v : Array Int) (one : Int) {i : Nat} (hi : i < SPLIFF_M) :
    evalTerm w v one i = w[i]! := by
  have hi32768 : i < 32768 := by simpa [SPLIFF_M] using hi
  simp [evalTerm, beq_unitWire_false_of_lt_32768 hi32768, hi]

theorem evalTerm_eq_wireVal (w v : Array Int) (j : Nat) (hne : j ≠ Cone.noWire) :
    evalTerm w v 1 j = wireVal w v j := by
  have hbf : (j == Cone.noWire) = false := beq_eq_false_iff_ne.mpr hne
  unfold evalTerm wireVal
  by_cases hu : j == Cone.unitWire
  · simp [hu]
  · simp [hu, hbf]

@[simp] theorem wireVal_unitWire (w v : Array Int) : wireVal w v Cone.unitWire = 1 := rfl
@[simp] theorem wireVal_noWire (w v : Array Int) : wireVal w v Cone.noWire = 0 := rfl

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

theorem forIn_array_eq_range' {m : Type → Type} [Monad m] {α β : Type} [Inhabited α]
    (arr : Array α) (init : β) (f : α → β → m (ForInStep β)) :
    forIn arr init f =
    forIn (List.range' 0 arr.size 1) init (fun i acc => f arr[i]! acc) := by
  rw [← Array.forIn_toList, array_toList_eq_map_range', forIn_list_map]

theorem forIn_id_append {α β : Type} (xs ys : List α) (init : β) (step : α → β → β) :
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

/-! ## Multi-Bit Word Value & Bitwise Extraction Lemmas -/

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

/-! ## Compositional `Cone.Build` Primitives & Loop Invariant Engine -/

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

@[simp] private theorem id_pure_eq {α : Type} (a : α) : (pure a : Id α) = a := rfl

@[simp] private theorem id_bind_eq {α β : Type} (x : Id α) (f : α → Id β) :
    (x >>= f) = f x := rfl

@[simp] private theorem id_map_eq {α β : Type} (f : α → β) (x : Id α) :
    (f <$> x) = f x := rfl

@[simp] theorem build_run_pure {α : Type} (a : α) (d : Cone.Dag) :
    (pure a : Cone.Build α).run d = (a, d) := rfl

@[simp] theorem build_run_bind {α β : Type} (m : Cone.Build α)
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

theorem build_bind_pure_assoc {α β γ : Type}
    (m : Cone.Build α) (f : α → β) (g : β → Cone.Build γ) :
    (do let b ← (do let a ← m; pure (f a)); g b) = (do let a ← m; g (f a)) := rfl

theorem bind_congr_eq {α β : Type} {m₁ m₂ : Cone.Build α} {f₁ f₂ : α → Cone.Build β}
    (hm : m₁ = m₂) (hf : ∀ a, f₁ a = f₂ a) :
    (m₁ >>= f₁) = (m₂ >>= f₂) := by
  subst hm
  exact congrArg (Bind.bind m₁) (funext hf)

theorem run_bind_step {α β : Type} (m : Cone.Build α) (f : α → Cone.Build β) (s : Cone.Dag)
    {r : α × Cone.Dag} (hr : m.run s = r) :
    (m >>= f).run s = (f r.1).run r.2 := by
  cases hr; rfl

theorem letFun_id_run {α β : Type} (x y : α) (f : α → β) (h : x = y) :
    (have b := x; (pure (f b) : Id β).run) = f y := by
  subst h; rfl

attribute [irreducible] wireVal evalTerm

end
end Smashies.ConeSemantics
