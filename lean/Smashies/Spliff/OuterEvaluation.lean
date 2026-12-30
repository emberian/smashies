-- SPDX-License-Identifier: AGPL-3.0-only
import Spliff.LeafSumcheck
import Smashies.Spliff.SpliffAbi

/-! Counting statements use the pinned cubic field and a fixed pair of
tables. Binding the tables before the challenge is a separate obligation. -/
namespace Smashies.OuterEvaluation
open _root_.Spliff Lean.Grind Smashies.SpliffAbi

def matchesAt (S : List Fp3) (m : Nat) (f g : Nat → Fp3) :=
  ((tuples S m).filter fun rs => decide (mle f rs = mle g rs)).length

private theorem restrict_degree (f : Nat → Fp3) (j : Nat) :
    Degree 1 (fun t => restrictBit t f j) := by
  intro r
  refine ⟨_, degree_const 0 (f (2*j+1) - f (2*j)), fun x => ?_⟩
  unfold restrictBit
  grind only

/-- Keep track of a single differing entry as adjacent pairs collapse.
At each step at most one value erases that pair's difference. -/
theorem mle_agreement_count (S : List Fp3) (nd : S.Nodup) (m : Nat)
    (f g : Nat → Fp3) (i : Nat) (hi : i < 2^m) (diff : f i ≠ g i) :
    matchesAt S m f g ≤ m*S.length^(m-1) := by
  induction m generalizing f g i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    simp [matchesAt, tuples, mle, diff]
  | succ n ih =>
    let k := i/2
    have hk : k < 2^n := by rw [Nat.pow_succ] at hi; unfold k; omega
    let bad := fun t => decide (restrictBit t f k = restrictBit t g k)
    have roots : (S.filter bad).length ≤ 1 := by
      apply roots_le (degree_sub (restrict_degree f k) (restrict_degree g k)) _ (nd.filter _)
      · intro x hx
        have same := _root_.of_decide_eq_true (List.mem_filter.mp hx).2
        rw [same]
        grind only
      · rcases show i = 2*k ∨ i = 2*k+1 by unfold k; omega with e|e
        · refine ⟨0, ?_⟩
          rw [e] at diff
          unfold restrictBit
          grind only
        · refine ⟨1, ?_⟩
          rw [e] at diff
          unfold restrictBit
          grind only
    let cost := fun r => matchesAt S n (restrictBit r f) (restrictBit r g)
    have step : matchesAt S (n+1) f g = (S.map cost).sum := by
      simp only [matchesAt, tuples, List.filter_flatMap, List.length_flatMap, List.filter_map,
        List.length_map, cost, Function.comp_def, mle]
      rfl
    rw [step]
    have cap : ∀ r, cost r ≤ if bad r then S.length^n else n*S.length^(n-1) := by
      intro r
      split
      · rw [← tuples_size]
        exact List.length_filter_le ..
      · next hn => exact ih _ _ k hk (fun h => hn (decide_eq_true h))
    apply Nat.le_trans (sum_cap S cost bad _ _ cap)
    have power : S.length * (n*S.length^(n-1)) = n*S.length^n := by
      cases n with
      | zero => simp
      | succ j => rw [Nat.succ_sub_one, Nat.pow_succ]; ac_rfl
    rw [Nat.succ_sub_one, power, Nat.succ_mul]
    have := Nat.mul_le_mul_right (S.length^n) roots
    omega

theorem fixed_leaf_mle_bound (S : List Fp3) (nd : S.Nodup) (size : S.length = P61^3)
    (f g : Nat → Fp3) (i : Fin SPLIFF_LEAF_SCALARS) (diff : f i.val ≠ g i.val) :
    2^179 * matchesAt S SPLIFF_OUTER_ROUNDS f g < (tuples S SPLIFF_OUTER_ROUNDS).length := by
  have bound := mle_agreement_count S nd SPLIFF_OUTER_ROUNDS f g i.val i.isLt diff
  rw [tuples_size]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ bound)
  rw [size]
  decide +kernel

/-- Both congruences concern exactly the same integer representatives.
    This is the application modulus, independent of the library's Q36. -/
theorem pls_tight_limb_bridge (x p q : Int)
    (ls : x % (P_LS : Int) = p*q % (P_LS : Int))
    (field : x % (P61 : Int) = p*q % (P61 : Int))
    (bound : 2 * (x.natAbs + p.natAbs*q.natAbs) < P_LS * P61) :
    x = p*q := by
  obtain ⟨a,ha⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp ls)
  obtain ⟨b,hb⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp field)
  have both : (↑(P_LS * P61) : Int) ∣ x - p*q := by
    refine ⟨1783375097804963270*b + (-1660897179)*a, ?_⟩
    have bez : (P_LS : Int) * 1783375097804963270 + (P61 : Int) * (-1660897179) = 1 :=
      by decide +kernel
    rw [Int.natCast_mul,Int.mul_add]
    calc
      x - p*q = ((P_LS : Int) * 1783375097804963270 + (P61 : Int) * (-1660897179)) * (x - p*q) :=
        by rw [bez, Int.one_mul]
      _ = _ := by
        rw [Int.add_mul]
        congr 1
        · rw [hb]; ac_rfl
        · rw [ha]; ac_rfl
  apply Int.eq_of_sub_eq_zero
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs both
  have h := Int.natAbs_sub_le x (p*q)
  rw [Int.natAbs_mul] at h
  change _ < P_LS * P61
  omega

end Smashies.OuterEvaluation
