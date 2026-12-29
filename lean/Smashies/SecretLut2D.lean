/-
  Smashies.SecretLut2D
  GNU AGPL-3.0-only

  A Boolean lookup uses R + 2C + 1 witness bits. The row selector u has
  R entries, the column selector v and fetched row s have C each, and y
  is one output bit. For R = C = 16 this is 49 bits for a byte index.
  A byte-valued S-box would need eight output bits.

  [Mechanized] One-hot characterization, lookup soundness and completeness
  over Nat, plus bounds for binary sums and index sums below the Goldilocks prime.
-/

import Smashies.Field

namespace Smashies.SecretLut2D

open Smashies.Field

def IsBit (b : Nat) : Prop := b = 0 ∨ b = 1

/-- Sum `f 0 + f 1 + ... + f (n - 1)`. -/
def finSum : (n : Nat) → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

/-- Weighted index sum `0 * f 0 + 1 * f 1 + ... + (n - 1) * f (n - 1)`. -/
def finIdxSum : (n : Nat) → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finIdxSum n f + n * f n

theorem finSum_eq_zero_iff (n : Nat) (f : Nat → Nat) :
    finSum n f = 0 ↔ ∀ i, i < n → f i = 0 := by
  induction n with
  | zero =>
    simp [finSum]
  | succ n ih =>
    simp only [finSum]
    constructor
    · intro h i hi
      have h1 : finSum n f = 0 := by omega
      have h2 : f n = 0 := by omega
      by_cases hin : i < n
      · exact (ih.mp h1) i hin
      · have heq : i = n := by omega
        subst heq; exact h2
    · intro h
      have h1 : finSum n f = 0 := ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have h2 : f n = 0 := h n (Nat.lt_succ_self n)
      omega

theorem finIdxSum_of_all_zero (n : Nat) (f : Nat → Nat) (hz : ∀ i, i < n → f i = 0) :
    finIdxSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finIdxSum]
    rw [ih (fun i hi => hz i (Nat.lt_succ_of_lt hi)), hz n (Nat.lt_succ_self n)]
    simp

/-- `[Mechanized]` If `u` is binary on `0..n-1` and `finSum n u = 1`, there exists a UNIQUE index
    `k < n` with `u k = 1` and `∀ i < n, i ≠ k → u i = 0`, and `finIdxSum n u = k`. -/
theorem binary_sum_one_characterization (n : Nat) (u : Nat → Nat)
    (hbit : ∀ i, i < n → IsBit (u i))
    (hsum : finSum n u = 1) :
    ∃ k, k < n ∧ u k = 1 ∧ (∀ i, i < n → i ≠ k → u i = 0) ∧ finIdxSum n u = k := by
  induction n with
  | zero =>
    simp [finSum] at hsum
  | succ n ih =>
    simp only [finSum] at hsum
    have hbit_n : u n = 0 ∨ u n = 1 := hbit n (Nat.lt_succ_self n)
    rcases hbit_n with hn0 | hn1
    · have hsum' : finSum n u = 1 := by omega
      rcases ih (fun i hi => hbit i (Nat.lt_succ_of_lt hi)) hsum' with ⟨k, hkn, huk, hzero, hidx⟩
      refine ⟨k, Nat.lt_succ_of_lt hkn, huk, ?_, ?_⟩
      · intro i hi hne
        by_cases hin : i < n
        · exact hzero i hin hne
        · have heq : i = n := by omega
          subst heq; exact hn0
      · simp only [finIdxSum, hidx, hn0, Nat.mul_zero, Nat.add_zero]
    · have hsum0 : finSum n u = 0 := by omega
      have hall0 : ∀ i, i < n → u i = 0 := (finSum_eq_zero_iff n u).mp hsum0
      refine ⟨n, Nat.lt_succ_self n, hn1, ?_, ?_⟩
      · intro i hi hne
        have hin : i < n := by omega
        exact hall0 i hin
      · simp only [finIdxSum, finIdxSum_of_all_zero n u hall0, hn1, Nat.mul_one, Nat.zero_add]

/-- `[Mechanized]` One-Hot Linear Characterization Theorem:
    For any binary vector `u`, `∑_{i<R} u_i = 1 ∧ ∑_{i<R} i * u_i = idx` holds IFF
    `idx < R` and `u_i = (if i = idx then 1 else 0)` for all `i < R`! -/
theorem one_hot_iff_linear (R idx : Nat) (u : Nat → Nat)
    (hbit : ∀ i, i < R → IsBit (u i)) :
    (finSum R u = 1 ∧ finIdxSum R u = idx) ↔
    (idx < R ∧ ∀ i, i < R → u i = (if i = idx then 1 else 0)) := by
  constructor
  · rintro ⟨hsum, hidx⟩
    rcases binary_sum_one_characterization R u hbit hsum with ⟨k, hkR, huk, hzero, hk_eq⟩
    have hkeq : k = idx := by omega
    subst hkeq
    refine ⟨hkR, ?_⟩
    intro i hi
    by_cases heq : i = k
    · subst heq; simp [huk]
    · simp [heq, hzero i hi heq]
  · rintro ⟨hidxR, hu_def⟩
    induction R with
    | zero => omega
    | succ R ih =>
      by_cases hlt : idx < R
      · have ⟨hs1, hs2⟩ := ih (fun i hi => hbit i (Nat.lt_succ_of_lt hi)) hlt
            (fun i hi => hu_def i (Nat.lt_succ_of_lt hi))
        have hR0 : u R = 0 := by
          rw [hu_def R (Nat.lt_succ_self R)]
          have hne : R ≠ idx := by omega
          simp [hne]
        simp [finSum, finIdxSum, hs1, hs2, hR0]
      · have heq : idx = R := by omega
        subst heq
        have hall0 : ∀ i, i < idx → u i = 0 := by
          intro i hi
          rw [hu_def i (Nat.lt_succ_of_lt hi)]
          have hne : i ≠ idx := by omega
          simp [hne]
        have h1 : u idx = 1 := by
          rw [hu_def idx (Nat.lt_succ_self idx)]
          simp
        simp [finSum, finIdxSum, (finSum_eq_zero_iff idx u).mpr hall0,
              finIdxSum_of_all_zero idx u hall0, h1]

/-- `[Mechanized]` Dot product against a one-hot vector extracts the exact coordinate `f idx`. -/
theorem dot_one_hot (R idx : Nat) (u f : Nat → Nat)
    (hidx : idx < R)
    (hu : ∀ i, i < R → u i = (if i = idx then 1 else 0)) :
    finSum R (fun i => u i * f i) = f idx := by
  induction R with
  | zero => omega
  | succ R ih =>
    simp only [finSum]
    by_cases hlt : idx < R
    · rw [ih hlt (fun i hi => hu i (Nat.lt_succ_of_lt hi))]
      have hR : u R = 0 := by
        rw [hu R (Nat.lt_succ_self R)]
        have hne : R ≠ idx := by omega
        simp [hne]
      simp [hR]
    · have heq : idx = R := by omega
      subst heq
      have hall0 : ∀ i, i < idx → u i * f i = 0 := by
        intro i hi
        have hu0 : u i = 0 := by
          rw [hu i (Nat.lt_succ_of_lt hi)]
          have hne : i ≠ idx := by omega
          simp [hne]
        simp [hu0]
      rw [(finSum_eq_zero_iff idx _).mpr hall0]
      have hu1 : u idx = 1 := by
        rw [hu idx (Nat.lt_succ_self idx)]
        simp
      simp [hu1]

/-- [Mechanized] Binary selectors and the index, row and selection equations
    force valid indices and the selected entry for any natural-valued table.
    For a Boolean lookup the witness (u, v, s, y) uses R + 2C + 1 bits. -/
theorem secret_2dlut_sound
    (R C x_hi x_lo y : Nat)
    (T : Nat → Nat → Nat)
    (u v s : Nat → Nat)
    (hu_bit : ∀ i, i < R → IsBit (u i))
    (hv_bit : ∀ j, j < C → IsBit (v j))
    (hu_lin : finSum R u = 1 ∧ finIdxSum R u = x_hi)
    (hv_lin : finSum C v = 1 ∧ finIdxSum C v = x_lo)
    (hfetch : ∀ j, j < C → s j = finSum R (fun i => u i * T i j))
    (hsel : y = finSum C (fun j => s j * v j)) :
    x_hi < R ∧ x_lo < C ∧ y = T x_hi x_lo := by
  have ⟨hhi, hu_oh⟩ := (one_hot_iff_linear R x_hi u hu_bit).mp hu_lin
  have ⟨hlo, hv_oh⟩ := (one_hot_iff_linear C x_lo v hv_bit).mp hv_lin
  have hs_row : ∀ j, j < C → s j = T x_hi j := by
    intro j hj
    rw [hfetch j hj, dot_one_hot R x_hi u (fun i => T i j) hhi hu_oh]
  have hy_eq : y = T x_hi x_lo := by
    rw [hsel]
    have hcomm : finSum C (fun j => s j * v j) = finSum C (fun j => v j * s j) := by
      have aux : ∀ m, finSum m (fun j => s j * v j) = finSum m (fun j => v j * s j) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => rw [finSum, finSum, ihm, Nat.mul_comm]
      exact aux C
    rw [hcomm, dot_one_hot C x_lo v s hlo hv_oh, hs_row x_lo hlo]
  exact ⟨hhi, hlo, hy_eq⟩

/-- `[Mechanized]` Completeness of the 2D Square-Root Secret LUT Witness Assignment:
    For every binary table `T` and valid coordinates `x_hi < R, x_lo < C`, the canonical
    `(R + 2C + 1)`-bit witness `(u, v, s, y)` is strictly binary and satisfies all linear + degree-2 equations! -/
theorem secret_2dlut_complete
    (R C x_hi x_lo : Nat)
    (T : Nat → Nat → Nat)
    (hT_bit : ∀ i j, i < R → j < C → IsBit (T i j))
    (hhi : x_hi < R)
    (hlo : x_lo < C) :
    let u := fun i => if i = x_hi then 1 else 0
    let v := fun j => if j = x_lo then 1 else 0
    let s := fun j => T x_hi j
    let y := T x_hi x_lo
    (∀ i, i < R → IsBit (u i)) ∧
    (∀ j, j < C → IsBit (v j)) ∧
    (∀ j, j < C → IsBit (s j)) ∧
    IsBit y ∧
    (finSum R u = 1 ∧ finIdxSum R u = x_hi) ∧
    (finSum C v = 1 ∧ finIdxSum C v = x_lo) ∧
    (∀ j, j < C → s j = finSum R (fun i => u i * T i j)) ∧
    (y = finSum C (fun j => s j * v j)) := by
  intro u v s y
  have hu_bit : ∀ i, i < R → IsBit (u i) := by
    intro i _; dsimp [u, IsBit]; split <;> simp
  have hv_bit : ∀ j, j < C → IsBit (v j) := by
    intro j _; dsimp [v, IsBit]; split <;> simp
  refine ⟨hu_bit, hv_bit, fun j hj => hT_bit x_hi j hhi hj, hT_bit x_hi x_lo hhi hlo, ?_, ?_, ?_, ?_⟩
  · exact (one_hot_iff_linear R x_hi u hu_bit).mpr ⟨hhi, fun _ _ => rfl⟩
  · exact (one_hot_iff_linear C x_lo v hv_bit).mpr ⟨hlo, fun _ _ => rfl⟩
  · intro j _
    symm
    exact dot_one_hot R x_hi u (fun i => T i j) hhi (fun _ _ => rfl)
  · symm
    have hcomm : finSum C (fun j => s j * v j) = finSum C (fun j => v j * s j) := by
      have aux : ∀ m, finSum m (fun j => s j * v j) = finSum m (fun j => v j * s j) := by
        intro m; induction m with | zero => rfl | succ m ihm => rw [finSum, finSum, ihm, Nat.mul_comm]
      exact aux C
    rw [hcomm, dot_one_hot C x_lo v s hlo (fun _ _ => rfl)]

/-- [Mechanized] The sum of at most 256 binary entries is below P. -/
theorem finSum_lt_p_of_le_one (R : Nat) (f : Nat → Nat)
    (hR : R ≤ 256) (hf : ∀ i, i < R → f i ≤ 1) :
    finSum R f < P := by
  have hle : finSum R f ≤ R := by
    induction R with
    | zero => simp [finSum]
    | succ R ih =>
      simp only [finSum]
      have ih' := ih (by omega) (fun i hi => hf i (Nat.lt_succ_of_lt hi))
      have hfn := hf R (Nat.lt_succ_self R)
      omega
  have hP : 256 < P := by decide
  omega

theorem finIdxSum_lt_p_of_le_one (R : Nat) (u : Nat → Nat)
    (hR : R ≤ 256) (hu : ∀ i, i < R → u i ≤ 1) :
    finIdxSum R u < P := by
  have hle : finIdxSum R u ≤ R * R := by
    induction R with
    | zero => simp [finIdxSum]
    | succ R ih =>
      simp only [finIdxSum]
      have ih' := ih (by omega) (fun i hi => hu i (Nat.lt_succ_of_lt hi))
      have hun := hu R (Nat.lt_succ_self R)
      have hmul : R * u R ≤ R := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hun with h0 | h1
        · simp [h0]
        · simp [h1]
      have hsq : R * R + R ≤ (R + 1) * (R + 1) := by
        have expand : (R + 1) * (R + 1) = R * R + 2 * R + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        omega
      omega
  have hP : 256 * 256 < P := by decide
  have hRR : R * R ≤ 256 * 256 := Nat.mul_le_mul hR hR
  omega

end Smashies.SecretLut2D
