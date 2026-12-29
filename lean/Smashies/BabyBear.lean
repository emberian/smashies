/-
  Smashies.BabyBear
  GNU AGPL-3.0-only

  BabyBear arithmetic over the prime PB = 15 * 2^27 + 1.
  Proof dependencies — standard Lean axioms subset of [propext, Classical.choice, Quot.sound] (0 sorry, 0 custom axioms, 0 native_decide).

  [Mechanized] Primality, Fermat's theorem, Booleanity, a four-product bound and
  a conditional three-limb addition identity. For X^5 - 3, quintic_no_linear_root
  excludes roots in the base field and serret_deg2_order_collapse checks two
  numerical identities. SpliffField.lean uses the degree-256 negacyclic ring.
-/

import Smashies.Field

namespace Smashies.BabyBear

open Smashies.Field

/-- BabyBear prime `PB = 15 * 2^27 + 1 = 2,013,265,921`. -/
def PB : Nat := 2013265921

/-- Quintic non-residue `3` defining `F_{PB^5} = F_{PB}[X] / (X^5 - 3)`. -/
def EXT5_NONRESIDUE : Nat := 3

/-- Multiplicative generator `g = 31` of `F_{PB}^×`. -/
def BB_GENERATOR : Nat := 31

/-- Primitive `2^27`-th root of unity `31^15 mod PB`. -/
def BB_ROOT_2_27 : Nat := modPow BB_GENERATOR 15 PB

/-- Primitive `2^17`-th root of unity `BB_ROOT_2_27^(2^10) mod PB`. -/
def BB_ROOT_2_17 : Nat := modPow BB_ROOT_2_27 (1 <<< 10) PB

/-- Primitive `16`-th root of unity `BB_ROOT_2_27^(2^23) mod PB`. -/
def BB_ROOT_2_4 : Nat := modPow BB_ROOT_2_27 (1 <<< 23) PB

theorem pb_factored : PB - 1 = (1 <<< 27) * 3 * 5 := by decide

theorem ext5_gt_2_154 : (1 <<< 154) < PB ^ 5 := by decide

/-- `[Mechanized]` Four unreduced products of residues `< PB` plus one `< PB` accumulator fit strictly
    inside a single 64-bit `sBPFv3` register (`< 2^64`) before `mod64`! -/
theorem lazy4_no_u64_overflow (a0 b0 a1 b1 a2 b2 a3 b3 acc : Nat)
    (ha0 : a0 < PB) (hb0 : b0 < PB) (ha1 : a1 < PB) (hb1 : b1 < PB)
    (ha2 : a2 < PB) (hb2 : b2 < PB) (ha3 : a3 < PB) (hb3 : b3 < PB) (hacc : acc < PB) :
    acc + a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 < (1 <<< 64) := by
  have hp0 : a0 * b0 ≤ (PB - 1) * (PB - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hp1 : a1 * b1 ≤ (PB - 1) * (PB - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hp2 : a2 * b2 ≤ (PB - 1) * (PB - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hp3 : a3 * b3 ≤ (PB - 1) * (PB - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hceil : (PB - 1) + 4 * ((PB - 1) * (PB - 1)) < (1 <<< 64) := by decide
  omega

section BabyBearCerts
set_option maxRecDepth 4096

theorem bb_lucas_fermat : modPow 31 (PB - 1) PB = 1 := rfl
theorem bb_lucas_half   : (modPow 31 ((PB - 1) / 2) PB == 1) = false := rfl
theorem bb_lucas_third  : (modPow 31 ((PB - 1) / 3) PB == 1) = false := rfl
theorem bb_lucas_fifth  : (modPow 31 ((PB - 1) / 5) PB == 1) = false := rfl
theorem bb_nonres_3_fifth : (modPow 3 ((PB - 1) / 5) PB == 1) = false := rfl

theorem bb_root_17_half : modPow BB_ROOT_2_17 (1 <<< 16) PB = PB - 1 := rfl
theorem bb_root_17_full : modPow BB_ROOT_2_17 (1 <<< 17) PB = 1 := rfl
theorem bb_root_4_half  : modPow BB_ROOT_2_4 8 PB = PB - 1 := rfl
theorem bb_root_4_full  : modPow BB_ROOT_2_4 16 PB = 1 := rfl

end BabyBearCerts

/-! ### 1. Unconditional Lucas Primality & Fermat's Little Theorem for BabyBear `PB` -/

private theorem bb_coprime_2 : ∀ r : Fin 2, 0 < r.val → Nat.gcd 2 r.val = 1 := by decide
private theorem bb_coprime_3 : ∀ r : Fin 3, 0 < r.val → Nat.gcd 3 r.val = 1 := by decide
private theorem bb_coprime_5 : ∀ r : Fin 5, 0 < r.val → Nat.gcd 5 r.val = 1 := by decide

private theorem bb_prime_factor_or_coprime {q k : Nat} (hq0 : 0 < q)
    (hq : ∀ r : Fin q, 0 < r.val → Nat.gcd q r.val = 1) :
    Nat.gcd k q = 1 ∨ q ∣ k := by
  by_cases hrem : k % q = 0
  · exact Or.inr (Nat.dvd_of_mod_eq_zero hrem)
  · left
    have hpos : 0 < k % q := Nat.pos_of_ne_zero hrem
    have hlt : k % q < q := Nat.mod_lt k hq0
    rw [Nat.gcd_comm k q, Nat.gcd_rec q k, Nat.gcd_comm (k % q) q]
    exact hq ⟨k % q, hlt⟩ hpos

private theorem bb_coprime_pow_dvd {k q n R : Nat} (hcop : Nat.gcd k q = 1) :
    k ∣ (q ^ n) * R → k ∣ R := by
  induction n generalizing R with
  | zero => simp
  | succ n ih =>
    intro hdvd
    have hrew : q ^ (n + 1) * R = q * (q ^ n * R) := by
      rw [Nat.pow_succ, Nat.mul_comm (q ^ n) q, Nat.mul_assoc]
    rw [hrew] at hdvd
    exact ih (euclid_dvd hcop hdvd)

private theorem bb_proper_divisor {d : Nat}
    (_hd_pos : 0 < d) (hd_lt : d < PB - 1) (hdvd : d ∣ PB - 1) :
    d ∣ (PB - 1) / 2 ∨ d ∣ (PB - 1) / 3 ∨ d ∣ (PB - 1) / 5 := by
  rcases hdvd with ⟨k, hk⟩
  have hk_gt1 : 1 < k := by
    by_cases hle : k ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
      · simp at hk; revert hk; decide
      · omega
    · omega
  have mk_quot : ∀ q, 0 < q → q ∣ k → d ∣ (PB - 1) / q := by
    intro q hq_pos ⟨m, hm⟩
    subst hm
    have heq : PB - 1 = q * (d * m) := by
      rw [hk, ← Nat.mul_assoc, Nat.mul_comm d q, Nat.mul_assoc]
    rw [heq, Nat.mul_div_right _ hq_pos]
    exact ⟨m, rfl⟩
  rcases bb_prime_factor_or_coprime (by decide) bb_coprime_2 (k := k) with hc2 | hd2
  · rcases bb_prime_factor_or_coprime (by decide) bb_coprime_3 (k := k) with hc3 | hd3
    · rcases bb_prime_factor_or_coprime (by decide) bb_coprime_5 (k := k) with hc5 | hd5
      · exfalso
        have hk_dvd : k ∣ PB - 1 := ⟨d, by rw [Nat.mul_comm]; exact hk⟩
        have hfact : PB - 1 = (2 ^ 27) * (3 * (5 * 1)) := by decide
        rw [hfact] at hk_dvd
        have s1 := bb_coprime_pow_dvd hc2 hk_dvd
        have s2 := euclid_dvd hc3 s1
        have s3 := euclid_dvd hc5 s2
        have hk_le1 : k ≤ 1 := Nat.le_of_dvd (by decide) s3
        omega
      · exact Or.inr (Or.inr (mk_quot 5 (by decide) hd5))
    · exact Or.inr (Or.inl (mk_quot 3 (by decide) hd3))
  · exact Or.inl (mk_quot 2 (by decide) hd2)

theorem pow31_pb_minus_one : (31 ^ (PB - 1)) % PB = 1 := by
  rw [← modPow_eq_pow_mod 31 (PB - 1) PB (by decide) (by decide)]
  exact bb_lucas_fermat

theorem ord31_exact {m : Nat} (hm_pos : 0 < m) (hm_lt : m < PB - 1) :
    (31 ^ m) % PB ≠ 1 := by
  intro hm1
  have h1P : 1 < PB := by decide
  let d := Nat.gcd m (PB - 1)
  have hd1 : (31 ^ d) % PB = 1 := pow_gcd_mod_eq_one 31 m (PB - 1) PB h1P hm1 pow31_pb_minus_one
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (PB - 1) hm_pos
  have hd_le_m : d ≤ m := Nat.le_of_dvd hm_pos (Nat.gcd_dvd_left m (PB - 1))
  have hd_lt : d < PB - 1 := Nat.lt_of_le_of_lt hd_le_m hm_lt
  have hd_dvd : d ∣ PB - 1 := Nat.gcd_dvd_right m (PB - 1)
  have contradict_q : ∀ q, modPow 31 ((PB - 1) / q) PB ≠ 1 → d ∣ (PB - 1) / q → False := by
    intro q hneq hqd
    have hpow1 : (31 ^ ((PB - 1) / q)) % PB = 1 := pow_dvd_mod_eq_one h1P hd1 hqd
    have hexp : (PB - 1) / q < (1 <<< 66) :=
      Nat.lt_of_le_of_lt (Nat.div_le_self (PB - 1) q) (by decide)
    rw [← modPow_eq_pow_mod 31 ((PB - 1) / q) PB h1P hexp] at hpow1
    exact hneq hpow1
  rcases bb_proper_divisor hd_pos hd_lt hd_dvd with h2 | h3 | h5
  · exact contradict_q 2 (ne_of_beq_false bb_lucas_half) h2
  · exact contradict_q 3 (ne_of_beq_false bb_lucas_third) h3
  · exact contradict_q 5 (ne_of_beq_false bb_lucas_fifth) h5

theorem pow31_pos_lt (k : Nat) (hk : k < PB - 1) :
    0 < (31 ^ k) % PB ∧ (31 ^ k) % PB < PB := by
  refine ⟨?_, Nat.mod_lt _ (by decide)⟩
  by_cases hz : (31 ^ k) % PB = 0
  · exfalso
    have hprod : ((31 ^ k) * (31 ^ (PB - 1 - k))) % PB = 1 := by
      rw [← Nat.pow_add, show k + (PB - 1 - k) = PB - 1 by omega]
      exact pow31_pb_minus_one
    rw [Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod] at hprod
    omega
  · exact Nat.pos_of_ne_zero hz

theorem pow31_inj {i j : Nat} (hi : i < PB - 1) (hj : j < PB - 1)
    (heq : (31 ^ i) % PB = (31 ^ j) % PB) : i = j := by
  have cancel_lt : ∀ a b, a < b → b < PB - 1 → (31 ^ a) % PB = (31 ^ b) % PB → False := by
    intro a b hab hb heq_ab
    have hmul : ((31 ^ a % PB) * (31 ^ (PB - 1 - a) % PB)) % PB =
                ((31 ^ b % PB) * (31 ^ (PB - 1 - a) % PB)) % PB := by rw [heq_ab]
    rw [← Nat.mul_mod, ← Nat.mul_mod, ← Nat.pow_add, ← Nat.pow_add] at hmul
    have ha_sum : a + (PB - 1 - a) = PB - 1 := by omega
    have hb_sum : b + (PB - 1 - a) = (PB - 1) + (b - a) := by omega
    rw [ha_sum, hb_sum, pow31_pb_minus_one, Nat.pow_add, Nat.mul_mod, pow31_pb_minus_one,
        Nat.one_mul, Nat.mod_mod] at hmul
    exact ord31_exact (m := b - a) (by omega) (by omega) hmul.symm
  by_cases hij : i < j
  · exfalso; exact cancel_lt i j hij hj heq
  · by_cases hji : j < i
    · exfalso; exact cancel_lt j i hji hi heq.symm
    · omega

theorem babybear_generator_surj {x : Nat} (hpos : 0 < x) (hlt : x < PB) :
    ∃ k, k < PB - 1 ∧ (31 ^ k) % PB = x := by
  let f : Nat → Nat := fun k => (31 ^ k) % PB - 1
  have hf_lt : ∀ i, i < PB - 1 → f i < PB - 1 := by
    intro i hi; have ⟨hp, hl⟩ := pow31_pos_lt i hi; dsimp [f]; omega
  have hf_inj : ∀ i j, i < PB - 1 → j < PB - 1 → f i = f j → i = j := by
    intro i j hi hj hfeq
    have ⟨hpi, _⟩ := pow31_pos_lt i hi
    have ⟨hpj, _⟩ := pow31_pos_lt j hj
    dsimp [f] at hfeq
    exact pow31_inj hi hj (by omega)
  rcases nat_pigeonhole_surj (PB - 1) f hf_lt hf_inj (x - 1) (by omega) with ⟨k, hk, hfk⟩
  have ⟨hpk, _⟩ := pow31_pos_lt k hk
  dsimp [f] at hfk
  exact ⟨k, hk, by omega⟩

/-- `[Mechanized]` Unconditional Primality of BabyBear `PB = 15 * 2^27 + 1`! -/
theorem babybear_prime : ∀ x, 0 < x → x < PB → Nat.gcd PB x = 1 := by
  intro x hpos hlt
  rcases babybear_generator_surj hpos hlt with ⟨k, hk, hxk⟩
  let inv_x := (31 ^ (PB - 1 - k)) % PB
  have hinv : (x * inv_x) % PB = 1 := by
    dsimp [inv_x]
    rw [← hxk, ← Nat.mul_mod, ← Nat.pow_add, show k + (PB - 1 - k) = PB - 1 by omega]
    exact pow31_pb_minus_one
  let g := Nat.gcd PB x
  have hg_dvd_p : g ∣ PB := Nat.gcd_dvd_left PB x
  have hg_dvd_prod : g ∣ x * inv_x := Nat.dvd_trans (Nat.gcd_dvd_right PB x) ⟨inv_x, rfl⟩
  have hdiv : PB * ((x * inv_x) / PB) + (x * inv_x) % PB = x * inv_x := Nat.div_add_mod (x * inv_x) PB
  rw [hinv] at hdiv
  rcases hg_dvd_p with ⟨kp, hkp⟩
  rcases hg_dvd_prod with ⟨kx, hkx⟩
  have h1 : g * (kx - kp * ((x * inv_x) / PB)) = 1 := by
    rw [Nat.mul_sub_left_distrib, ← hkx, ← Nat.mul_assoc, ← hkp]; omega
  have hle : g ≤ 1 := Nat.le_of_dvd (by decide) ⟨kx - kp * ((x * inv_x) / PB), h1.symm⟩
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right PB hpos
  omega

/-- `[Mechanized]` Unconditional Fermat's Little Theorem for BabyBear `PB`! -/
theorem babybear_fermat : ∀ x, 0 < x → x < PB → (x ^ (PB - 1)) % PB = 1 := by
  intro x hpos hlt
  rcases babybear_generator_surj hpos hlt with ⟨k, _, hxk⟩
  rw [← hxk, pow_mod_eq, ← Nat.pow_mul, Nat.mul_comm k (PB - 1), Nat.pow_mul]
  exact pow_one_mod_pow 31 (PB - 1) k PB (by decide) pow31_pb_minus_one

/-- `[Mechanized]` Unconditional Booleanity Characterization in BabyBear `F_{PB}`! -/
theorem babybear_boolean_iff {x : Nat} (hx : x < PB) :
    (x * (x + PB - 1)) % PB = 0 ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro hmod
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · by_cases hx1 : x = 1
      · exact Or.inr hx1
      · exfalso
        have hcop : Nat.gcd PB x = 1 := babybear_prime x (Nat.pos_of_ne_zero hx0) hx
        have hdvd_right : PB ∣ (x + PB - 1) := euclid_dvd hcop (Nat.dvd_of_mod_eq_zero hmod)
        have hrem : (x + PB - 1) % PB = x - 1 := by
          have heq : x + PB - 1 = (x - 1) + PB := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hzero : (x + PB - 1) % PB = 0 := Nat.mod_eq_zero_of_dvd hdvd_right
        omega
  · intro hbool
    rcases hbool with rfl | rfl
    · simp
    · have h1 : 1 * (1 + PB - 1) = PB := by omega
      rw [h1, Nat.mod_self]

/-- `[Mechanized]` `X^5 - 3` has NO linear root in `F_{PB}`! -/
theorem quintic_no_linear_root : ∀ x, x < PB → (x ^ 5) % PB ≠ 3 := by
  intro x hx h5
  by_cases hx0 : x = 0
  · subst hx0; revert h5; decide
  · have hpos : 0 < x := Nat.pos_of_ne_zero hx0
    have h3 : (3 ^ ((PB - 1) / 5)) % PB = ((x ^ 5) % PB) ^ ((PB - 1) / 5) % PB := by rw [h5]
    have hmul5 : 5 * ((PB - 1) / 5) = PB - 1 := by decide
    have hferm : ((x ^ 5) ^ ((PB - 1) / 5)) % PB = 1 := by
      rw [← Nat.pow_mul, hmul5]
      exact babybear_fermat x hpos hx
    rw [pow_mod_eq, hferm] at h3
    have hmp : modPow 3 ((PB - 1) / 5) PB = (3 ^ ((PB - 1) / 5)) % PB :=
      modPow_eq_pow_mod 3 ((PB - 1) / 5) PB (by decide) (by decide)
    rw [← hmp] at h3
    exact ne_of_beq_false bb_nonres_3_fifth h3

/-- [Mechanized] PB + 1 is coprime to 5 and has remainder 2 modulo 5.
    [Derived] Excluding quadratic factors also requires the finite-field order argument. -/
theorem serret_deg2_order_collapse :
    Nat.gcd 5 (PB + 1) = 1 ∧ (PB + 1) % 5 = 2 := by decide

/-- [Mechanized] For 22-bit limbs and binary carries, the three modular equations
    imply exact addition of the reconstructed natural numbers. -/
theorem limb22_conservation
    {a0 a1 a2 b0 b1 b2 d0 d1 d2 c0 c1 : Nat}
    (ha0 : a0 < (1 <<< 22)) (ha1 : a1 < (1 <<< 22)) (ha2 : a2 < (1 <<< 22))
    (hb0 : b0 < (1 <<< 22)) (hb1 : b1 < (1 <<< 22)) (hb2 : b2 < (1 <<< 22))
    (hd0 : d0 < (1 <<< 22)) (hd1 : d1 < (1 <<< 22)) (hd2 : d2 < (1 <<< 22))
    (hc0 : c0 ≤ 1) (hc1 : c1 ≤ 1)
    (heq0 : (a0 + b0) % PB = (d0 + c0 * (1 <<< 22)) % PB)
    (heq1 : (a1 + b1 + c0) % PB = (d1 + c1 * (1 <<< 22)) % PB)
    (heq2 : (a2 + b2 + c1) % PB = d2 % PB) :
    (a0 + a1 * (1 <<< 22) + a2 * (1 <<< 44)) +
    (b0 + b1 * (1 <<< 22) + b2 * (1 <<< 44)) =
    (d0 + d1 * (1 <<< 22) + d2 * (1 <<< 44)) := by
  have hpb : 3 * (1 <<< 22) < PB := by decide
  have e0 : a0 + b0 = d0 + c0 * (1 <<< 22) := by
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq0
    exact heq0
  have e1 : a1 + b1 + c0 = d1 + c1 * (1 <<< 22) := by
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq1
    exact heq1
  have e2 : a2 + b2 + c1 = d2 := by
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq2
    exact heq2
  have s44 : (1 <<< 44) = (1 <<< 22) * (1 <<< 22) := by decide
  omega

end Smashies.BabyBear
