-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.Cone.Eval

namespace Smashies.ConeSemantics
open Spliff SpliffAbi PositiveConeGram.Gates PublicWiringBridge

noncomputable section

/-! ## Primitive Positive-Cone Gate Uniqueness over `ℤ` -/

theorem mux_mod2_eq (s x0 x1 : Int)
    (hs : IsBitInt s) (h0 : IsBitInt x0) (h1 : IsBitInt x1) :
    ((1 - s + x0) / 2 + (s + x1) / 2) % 2 = if s.toNat = 0 then x0 else x1 := by
  rcases hs with rfl | rfl <;> rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> decide

theorem and_div2_toNat (x y : Int) (hx : IsBitInt x) (hy : IsBitInt y) :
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

/-! ### `Cone` Tile Definitions (Matched Definitionally by `rfl` to `Cone.template`) -/

def plusOp (xs : List Nat) : Cone.Terms := (xs.filter (· != Cone.noWire)).map (·, 1)

def gateOp (ts : Cone.Terms) : Cone.Build (Nat × Nat) := fun d =>
  let i := d.size
  ((i, SPLIFF_M + i), d.push ((i, -2) :: ts))

def wideOp (xs : List Nat) : Cone.Build (Nat × Nat × Nat) := do
  let l ← Cone.input
  let h := l + 1
  modify (·.push ((h, -4) :: (l, -2) :: plusOp xs))
  return (l, h, SPLIFF_M + h)

/-! ### `plusOp`, `Cone.input`, `gateOp`, `wideOp`, and Generic Range Loops -/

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
      have hNoVal : wireVal w (Cone.evaluate D w 1) Cone.noWire = 0 := wireVal_noWire _ _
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
    have hUnit : wireVal w V Cone.unitWire = 1 := wireVal_unitWire _ _
    rw [hUnit]; omega
  have hsBnd : 0 ≤ wireVal w V s ∧ wireVal w V s ≤ 1 := isBitInt_bounds hsB
  have hxBnd : 0 ≤ wireVal w V x ∧ wireVal w V x ≤ 1 := isBitInt_bounds hxB
  have hG := hBase.2.2.2.2.2.2 D w hpreD hAmb hTsSc (by change 0 ≤ evalTerms w V 1 _ ∧ evalTerms w V 1 _ ≤ 3; rw [hEv]; omega)
  change _ ∧ _ ∧ IsBitInt w[d.size]! ∧ _ at hG
  rw [hEv] at hG
  exact ⟨hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2.1, hG.2.2.2.2.2.2.1⟩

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

theorem xor3_bool_mod2 (b1 b2 b3 : Bool) :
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

end
end Smashies.ConeSemantics
