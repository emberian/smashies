/-
  Smashies.Field
  GNU AGPL-3.0-only

  Zero-Mathlib mechanized Goldilocks field `F_p` (`p = 2^64 - 2^32 + 1`) and cubic extension
  `F_{p^3} = F_p[X] / (X^3 - 7)` foundation (100% pure Lean 4 kernel reduction, zero `sorryAx`,
  zero `ofReduceBool` / `native_decide`):
    1. `[Mechanized]` Structural-fuel binary modular exponentiation `modPow` reducing natively
       inside Lean 4's kernel (`decide`) + equivalence theorem `modPow_eq_pow_mod`,
    2. `[Mechanized]` Lucas Primality witnesses & exact multiplicative order of `ROOT_2_32` and `ROOT_2_20`,
    3. `[Mechanized]` Extended-Euclidean Bezout identity (`extGcd_spec`) & Euclid's divisibility lemma (`euclid_dvd`),
    4. `[Mechanized]` Field Booleanity IFF (`fp_boolean_iff`: `(x * (x + P - 1)) % P = 0 ↔ x = 0 ∨ x = 1`),
    5. `[Mechanized]` Cubic Irreducibility of `X^3 - 7` over `F_p` (`cubic_irreducible_euler`).
-/

namespace Smashies.Field

/-- Goldilocks prime `p = 2^64 - 2^32 + 1`. -/
def P : Nat := 18446744069414584321

/-- Cubic non-residue `7` defining `F_{p^3} = F_p[X]/(X^3 - 7)`. -/
def NONRESIDUE : Nat := 7

/-- Generator `g = 7` of `F_p^×`. -/
def GENERATOR : Nat := 7

/-- Structurally recursive binary modular exponentiation (reduces directly in Lean's pure kernel!). -/
def modPowFuel : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc, _ => acc
  | fuel + 1, base, exp, acc, m =>
    if exp == 0 then
      acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      modPowFuel fuel ((base * base) % m) (exp / 2) acc' m

/-- `66` steps of binary halving suffice for any exponent `< 2^66`. -/
def modPow (base exp m : Nat) : Nat :=
  if m ≤ 1 then 0 else modPowFuel 66 (base % m) exp 1 m

/-- Primitive `2^32`-th root of unity `ω_{2^32} = 7^(2^32 - 1) mod P`. -/
def ROOT_2_32 : Nat := modPow GENERATOR ((P - 1) / (1 <<< 32)) P

/-- Primitive `2^20`-th root of unity `ω_{2^20} = ω_{2^32}^(2^12) mod P`. -/
def ROOT_2_20 : Nat := modPow ROOT_2_32 (1 <<< 12) P

/-! ### 1. Pure-Kernel (`decide`, zero `native_decide`) Order & Root Certificates -/

theorem p_eq_formula : P = (1 <<< 64) - (1 <<< 32) + 1 := by decide

theorem p_minus_one_factored :
    P - 1 = (1 <<< 32) * 3 * 5 * 17 * 257 * 65537 := by decide

section KernelOrderCerts
set_option maxRecDepth 4096

/-- `[Mechanized]` Lucas certificate obligations for `g = 7` modulo `P` verified in-kernel via `rfl`
    (uses Lean's GMP kernel `Nat` evaluator directly — zero `ofReduceBool`, zero recursion-depth blowup!): -/
theorem lucas_fermat_7 : modPow 7 (P - 1) P = 1 := rfl
theorem lucas_half_7   : (modPow 7 ((P - 1) / 2) P == 1) = false := rfl
theorem lucas_third_7  : (modPow 7 ((P - 1) / 3) P == 1) = false := rfl
theorem lucas_fifth_7  : (modPow 7 ((P - 1) / 5) P == 1) = false := rfl
theorem lucas_17_7     : (modPow 7 ((P - 1) / 17) P == 1) = false := rfl
theorem lucas_257_7    : (modPow 7 ((P - 1) / 257) P == 1) = false := rfl
theorem lucas_65537_7  : (modPow 7 ((P - 1) / 65537) P == 1) = false := rfl

theorem lucas_witness_goldilocks :
    modPow 7 (P - 1) P = 1 ∧
    modPow 7 ((P - 1) / 2) P ≠ 1 ∧
    modPow 7 ((P - 1) / 3) P ≠ 1 ∧
    modPow 7 ((P - 1) / 5) P ≠ 1 ∧
    modPow 7 ((P - 1) / 17) P ≠ 1 ∧
    modPow 7 ((P - 1) / 257) P ≠ 1 ∧
    modPow 7 ((P - 1) / 65537) P ≠ 1 :=
  ⟨lucas_fermat_7,
    ne_of_beq_false lucas_half_7,
    ne_of_beq_false lucas_third_7,
    ne_of_beq_false lucas_fifth_7,
    ne_of_beq_false lucas_17_7,
    ne_of_beq_false lucas_257_7,
    ne_of_beq_false lucas_65537_7⟩

/-- `[Mechanized]` `ROOT_2_32` has exact order `2^32` modulo `P`. -/
theorem root_2_32_half : modPow ROOT_2_32 (1 <<< 31) P = P - 1 := rfl
theorem root_2_32_full : modPow ROOT_2_32 (1 <<< 32) P = 1 := rfl
theorem root_2_32_exact_order :
    modPow ROOT_2_32 (1 <<< 31) P = P - 1 ∧
    modPow ROOT_2_32 (1 <<< 32) P = 1 := ⟨root_2_32_half, root_2_32_full⟩

theorem root_2_20_half : modPow ROOT_2_20 (1 <<< 19) P = P - 1 := rfl
theorem root_2_20_full : modPow ROOT_2_20 (1 <<< 20) P = 1 := rfl
theorem root_2_20_exact_order :
    modPow ROOT_2_20 (1 <<< 19) P = P - 1 ∧
    modPow ROOT_2_20 (1 <<< 20) P = 1 := ⟨root_2_20_half, root_2_20_full⟩

end KernelOrderCerts

/-! ### 2. Equivalence of `modPow` with Mathematical `(base ^ exp) % m` -/

theorem pow_mod_eq (a k m : Nat) : ((a % m) ^ k) % m = (a ^ k) % m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod]
    simp [Nat.mul_mod]

theorem modPowFuel_spec (fuel base exp acc m : Nat)
    (hm : 1 < m) (hacc : acc < m) (hfuel : exp < (1 <<< fuel)) :
    modPowFuel fuel base exp acc m = (acc * (base ^ exp)) % m := by
  induction fuel generalizing base exp acc with
  | zero =>
    have hexp0 : exp = 0 := by
      have h1 : (1 <<< 0) = 1 := rfl
      omega
    subst hexp0
    simp [modPowFuel, Nat.mod_eq_of_lt hacc]
  | succ fuel ih =>
    unfold modPowFuel
    by_cases he0 : exp = 0
    · subst he0
      simp [Nat.mod_eq_of_lt hacc]
    · have hbeq0 : (exp == 0) = false := beq_false_of_ne he0
      rw [hbeq0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hhalf : exp / 2 < (1 <<< fuel) := by
        have hsh : (1 <<< (fuel + 1)) = 2 * (1 <<< fuel) := by
          simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
        omega
      have hbb : ((base * base) % m) ^ (exp / 2) % m = (base ^ 2) ^ (exp / 2) % m := by
        have hb2 : base * base = base ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
        rw [hb2, pow_mod_eq]
      by_cases hodd : exp % 2 = 1
      · have hbo : (exp % 2 == 1) = true := beq_iff_eq.mpr hodd
        rw [hbo]
        simp only [↓reduceIte]
        have hacc' : (acc * base) % m < m := Nat.mod_lt _ (by omega)
        rw [ih ((base * base) % m) (exp / 2) ((acc * base) % m) hacc' hhalf]
        have he_eq : exp = 2 * (exp / 2) + 1 := by omega
        conv => rhs; rw [he_eq, Nat.pow_add, Nat.pow_one, Nat.pow_mul]
        calc
          (((acc * base) % m) * (((base * base) % m) ^ (exp / 2))) % m
            = (((acc * base) % m) * (((base ^ 2) ^ (exp / 2)) % m)) % m := by
                rw [Nat.mul_mod ((acc * base) % m), hbb]
                simp [Nat.mul_mod]
          _ = ((acc * base) * ((base ^ 2) ^ (exp / 2))) % m := by simp [Nat.mul_mod]
          _ = (acc * ((base ^ 2) ^ (exp / 2) * base)) % m := by
                have ha : (acc * base) * ((base ^ 2) ^ (exp / 2)) =
                          acc * ((base ^ 2) ^ (exp / 2) * base) := by
                  rw [Nat.mul_assoc, Nat.mul_comm base, ← Nat.mul_assoc]
                rw [ha]
      · have heven : exp % 2 = 0 := by omega
        have hbe : (exp % 2 == 1) = false := by
          apply beq_false_of_ne; omega
        rw [hbe]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih ((base * base) % m) (exp / 2) acc hacc hhalf]
        have he_eq : exp = 2 * (exp / 2) := by omega
        conv => rhs; rw [he_eq, Nat.pow_mul]
        rw [Nat.mul_mod, hbb, ← Nat.mul_mod]

theorem modPow_eq_pow_mod (base exp m : Nat) (hm : 1 < m) (hexp : exp < (1 <<< 66)) :
    modPow base exp m = (base ^ exp) % m := by
  unfold modPow
  have hnot : ¬ (m ≤ 1) := by omega
  simp only [hnot, ↓reduceIte]
  rw [modPowFuel_spec 66 (base % m) exp 1 m hm hm hexp, Nat.one_mul, pow_mod_eq]

/-! ### 3. Bezout / Euclid's Lemma & Exact Field Domain Properties -/

def extGcd (a b : Nat) : Int × Int :=
  if _h : b = 0 then
    (1, 0)
  else
    let r := extGcd b (a % b)
    (r.2, r.1 - ((a / b : Nat) : Int) * r.2)
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.pos_of_ne_zero _h)

theorem extGcd_spec (a b : Nat) :
    (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int) := by
  induction a, b using extGcd.induct with
  | case1 a =>
    unfold extGcd
    simp
  | case2 a b hb ih =>
    have hunfold : extGcd a b =
        ((extGcd b (a % b)).2, (extGcd b (a % b)).1 - ((a / b : Nat) : Int) * (extGcd b (a % b)).2) := by
      conv => lhs; unfold extGcd
      simp only [hb, ↓reduceDIte]
    rw [hunfold]
    dsimp only
    let u := (extGcd b (a % b)).1
    let v := (extGcd b (a % b)).2
    have hdiv : (b : Int) * ((a / b : Nat) : Int) + (a % b : Nat) = (a : Int) := by
      exact_mod_cast Nat.div_add_mod a b
    have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm (a % b) b]
    rw [hgcd, ← ih]
    change (a : Int) * v + (b : Int) * (u - ((a / b : Nat) : Int) * v) =
           (b : Int) * u + ((a % b : Nat) : Int) * v
    have hlin : (a : Int) * v + (b : Int) * (u - ((a / b : Nat) : Int) * v) =
                (b : Int) * u + ((a : Int) - (b : Int) * ((a / b : Nat) : Int)) * v := by
      rw [Int.mul_sub, Int.sub_mul, ← Int.mul_assoc]
      omega
    have hrem : (a : Int) - (b : Int) * ((a / b : Nat) : Int) = (a % b : Nat) := by omega
    rw [hlin, hrem]

/-- `[Mechanized]` Euclid's Divisibility Lemma:
    If `Nat.gcd m a = 1` and `m ∣ a * b`, then `m ∣ b`. -/
theorem euclid_dvd {m a b : Nat} (hcop : Nat.gcd m a = 1) (hdvd : m ∣ a * b) : m ∣ b := by
  rcases hdvd with ⟨k, hk⟩
  have hbez := extGcd_spec m a
  rw [hcop] at hbez
  let u := (extGcd m a).1
  let v := (extGcd m a).2
  have hmul : ((m : Int) * u + (a : Int) * v) * (b : Int) = (b : Int) := by
    change ((m : Int) * (extGcd m a).1 + (a : Int) * (extGcd m a).2) * (b : Int) = (b : Int)
    rw [hbez]
    simp
  have hab : (a : Int) * (b : Int) = (m : Int) * (k : Int) := by exact_mod_cast hk
  have hexp : (b : Int) = (m : Int) * (u * (b : Int) + (k : Int) * v) := by
    symm
    calc
      (m : Int) * (u * (b : Int) + (k : Int) * v)
        = (m : Int) * u * (b : Int) + (m : Int) * (k : Int) * v := by
            rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
      _ = (m : Int) * u * (b : Int) + (a : Int) * (b : Int) * v := by rw [← hab]
      _ = (m : Int) * u * (b : Int) + (a : Int) * v * (b : Int) := by
            rw [Int.mul_assoc (a : Int) (b : Int) v, Int.mul_comm (b : Int) v,
                ← Int.mul_assoc (a : Int) v (b : Int)]
      _ = ((m : Int) * u + (a : Int) * v) * (b : Int) := by rw [← Int.add_mul]
      _ = (b : Int) := hmul
  have hdvd_int : (m : Int) ∣ (b : Int) := ⟨u * (b : Int) + (k : Int) * v, hexp⟩
  exact Int.ofNat_dvd.mp hdvd_int

/-- `[Mechanized]` Unconditional Lucas Primality & Fermat's Little Theorem for Goldilocks `P`:
    From the kernel-checked Lucas certificate `lucas_witness_goldilocks`, we prove:
      1. `7` has exact multiplicative order `P - 1` modulo `P` (`pow7_inj_lt_pred`),
      2. By finite pigeonhole (`nat_pigeonhole_surj`), `k ↦ 7^k % P` surjects onto `{1, ..., P - 1}`,
      3. Every `0 < x < P` satisfies `Nat.gcd P x = 1` (`goldilocks_prime`, i.e. `P` is prime!) AND
         `x ^ (P - 1) % P = 1` (`goldilocks_fermat`), discharging all hypotheses unconditionally! -/

theorem pow_one_mod_pow (g e k m : Nat) (hm : 1 < m) (h1 : (g ^ e) % m = 1) :
    ((g ^ e) ^ k) % m = 1 := by
  rw [← pow_mod_eq (g ^ e) k m, h1, Nat.one_pow]
  exact Nat.mod_eq_of_lt hm

theorem pow_dvd_mod_eq_one {g d n m : Nat} (hm : 1 < m) (hd : (g ^ d) % m = 1) (hdvd : d ∣ n) :
    (g ^ n) % m = 1 := by
  rcases hdvd with ⟨k, rfl⟩
  rw [Nat.pow_mul]
  exact pow_one_mod_pow g d k m hm hd

theorem pow_gcd_mod_eq_one (g a b m : Nat) (hm : 1 < m)
    (ha : (g ^ a) % m = 1) (hb : (g ^ b) % m = 1) :
    (g ^ Nat.gcd a b) % m = 1 := by
  induction a, b using Nat.gcd.induction with
  | H0 b =>
    rw [Nat.gcd_zero_left]
    exact hb
  | H1 a b hpos ih =>
    rw [Nat.gcd_rec]
    apply ih _ ha
    have hdiv : (a * (b / a) + b % a) = b := Nat.div_add_mod b a
    have hpow : g ^ b = (g ^ a) ^ (b / a) * g ^ (b % a) := by
      conv => lhs; rw [← hdiv]
      rw [Nat.pow_add, Nat.pow_mul]
    have hqa : ((g ^ a) ^ (b / a)) % m = 1 := pow_one_mod_pow g a (b / a) m hm ha
    have hmod : (g ^ b) % m = (g ^ (b % a)) % m := by
      rw [hpow, Nat.mul_mod, hqa, Nat.one_mul, Nat.mod_mod]
    rw [← hmod]
    exact hb

private theorem prime_factor_coprime_or_dvd {q k : Nat} (hq0 : 0 < q)
    (hq : ∀ r : Fin q, 0 < r.val → Nat.gcd q r.val = 1) :
    Nat.gcd k q = 1 ∨ q ∣ k := by
  by_cases hrem : k % q = 0
  · exact Or.inr (Nat.dvd_of_mod_eq_zero hrem)
  · left
    have hpos : 0 < k % q := Nat.pos_of_ne_zero hrem
    have hlt : k % q < q := Nat.mod_lt k hq0
    rw [Nat.gcd_comm k q, Nat.gcd_rec q k, Nat.gcd_comm (k % q) q]
    exact hq ⟨k % q, hlt⟩ hpos

section SmallPrimeCerts
set_option maxRecDepth 2048

private theorem coprime_2   : ∀ r : Fin 2,   0 < r.val → Nat.gcd 2 r.val = 1   := by decide
private theorem coprime_3   : ∀ r : Fin 3,   0 < r.val → Nat.gcd 3 r.val = 1   := by decide
private theorem coprime_5   : ∀ r : Fin 5,   0 < r.val → Nat.gcd 5 r.val = 1   := by decide
private theorem coprime_17  : ∀ r : Fin 17,  0 < r.val → Nat.gcd 17 r.val = 1  := by decide
private theorem coprime_257 : ∀ r : Fin 257, 0 < r.val → Nat.gcd 257 r.val = 1 := by decide
private theorem no_div_65537_256 : ∀ d : Fin 257, 2 ≤ d.val → 65537 % d.val ≠ 0 := by decide

end SmallPrimeCerts

private theorem coprime_65537 : ∀ r : Fin 65537, 0 < r.val → Nat.gcd 65537 r.val = 1 := by
  intro r hr0
  let g := Nat.gcd 65537 r.val
  change g = 1
  by_cases hg1 : g = 1
  · exact hg1
  · exfalso
    have hg_dvd_q : g ∣ 65537 := Nat.gcd_dvd_left 65537 r.val
    have hg_dvd_r : g ∣ r.val := Nat.gcd_dvd_right 65537 r.val
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right 65537 hr0
    have hg_le_r : g ≤ r.val := Nat.le_of_dvd hr0 hg_dvd_r
    have hg_lt : g < 65537 := Nat.lt_of_le_of_lt hg_le_r r.isLt
    rcases hg_dvd_q with ⟨c, hc⟩
    have hc_pos : 0 < c := by
      by_cases hc0 : c = 0
      · subst hc0; omega
      · exact Nat.pos_of_ne_zero hc0
    have hsmall : g ≤ 256 ∨ c ≤ 256 := by
      by_cases h1 : g ≤ 256
      · exact Or.inl h1
      · right
        by_cases h2 : c ≤ 256
        · exact h2
        · have hprod : 257 * 257 ≤ g * c := Nat.mul_le_mul (by omega) (by omega)
          omega
    rcases hsmall with hs1 | hs2
    · have hge2 : 2 ≤ g := by omega
      have hmod0 : 65537 % g = 0 := Nat.mod_eq_zero_of_dvd ⟨c, hc⟩
      exact no_div_65537_256 ⟨g, by omega⟩ hge2 hmod0
    · have hc_ge2 : 2 ≤ c := by
        by_cases hc1 : c ≤ 1
        · have hc_eq1 : c = 1 := by omega
          subst hc_eq1; omega
        · omega
      have hmod0 : 65537 % c = 0 := by
        apply Nat.mod_eq_zero_of_dvd
        exact ⟨g, by rw [Nat.mul_comm]; exact hc⟩
      exact no_div_65537_256 ⟨c, by omega⟩ hc_ge2 hmod0

private theorem coprime_pow_dvd {k q n R : Nat} (hcop : Nat.gcd k q = 1) :
    k ∣ (q ^ n) * R → k ∣ R := by
  induction n generalizing R with
  | zero => simp
  | succ n ih =>
    intro hdvd
    have hrew : q ^ (n + 1) * R = q * (q ^ n * R) := by
      rw [Nat.pow_succ, Nat.mul_comm (q ^ n) q, Nat.mul_assoc]
    rw [hrew] at hdvd
    exact ih (euclid_dvd hcop hdvd)

private theorem proper_divisor_of_p_minus_one {d : Nat}
    (_hd_pos : 0 < d) (hd_lt : d < P - 1) (hdvd : d ∣ P - 1) :
    d ∣ (P - 1) / 2 ∨ d ∣ (P - 1) / 3 ∨ d ∣ (P - 1) / 5 ∨
    d ∣ (P - 1) / 17 ∨ d ∣ (P - 1) / 257 ∨ d ∣ (P - 1) / 65537 := by
  rcases hdvd with ⟨k, hk⟩
  have hk_gt1 : 1 < k := by
    by_cases hle : k ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
      · simp at hk; revert hk; decide
      · omega
    · omega
  have mk_quot : ∀ q, 0 < q → q ∣ k → d ∣ (P - 1) / q := by
    intro q hq_pos ⟨m, hm⟩
    subst hm
    have heq : P - 1 = q * (d * m) := by
      rw [hk, ← Nat.mul_assoc, Nat.mul_comm d q, Nat.mul_assoc]
    rw [heq, Nat.mul_div_right _ hq_pos]
    exact ⟨m, rfl⟩
  rcases prime_factor_coprime_or_dvd (by decide) coprime_2 (k := k) with hc2 | hd2
  · rcases prime_factor_coprime_or_dvd (by decide) coprime_3 (k := k) with hc3 | hd3
    · rcases prime_factor_coprime_or_dvd (by decide) coprime_5 (k := k) with hc5 | hd5
      · rcases prime_factor_coprime_or_dvd (by decide) coprime_17 (k := k) with hc17 | hd17
        · rcases prime_factor_coprime_or_dvd (by decide) coprime_257 (k := k) with hc257 | hd257
          · rcases prime_factor_coprime_or_dvd (by decide) coprime_65537 (k := k) with hc65537 | hd65537
            · exfalso
              have hk_dvd : k ∣ P - 1 := ⟨d, by rw [Nat.mul_comm]; exact hk⟩
              have hfact : P - 1 = (2 ^ 32) * (3 * (5 * (17 * (257 * (65537 * 1))))) := by decide
              rw [hfact] at hk_dvd
              have s1 := coprime_pow_dvd hc2 hk_dvd
              have s2 := euclid_dvd hc3 s1
              have s3 := euclid_dvd hc5 s2
              have s4 := euclid_dvd hc17 s3
              have s5 := euclid_dvd hc257 s4
              have s6 := euclid_dvd hc65537 s5
              have hk_le1 : k ≤ 1 := Nat.le_of_dvd (by decide) s6
              omega
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mk_quot 65537 (by decide) hd65537)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk_quot 257 (by decide) hd257)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (mk_quot 17 (by decide) hd17))))
      · exact Or.inr (Or.inr (Or.inl (mk_quot 5 (by decide) hd5)))
    · exact Or.inr (Or.inl (mk_quot 3 (by decide) hd3))
  · exact Or.inl (mk_quot 2 (by decide) hd2)

theorem pow7_p_minus_one : (7 ^ (P - 1)) % P = 1 := by
  rw [← modPow_eq_pow_mod 7 (P - 1) P (by decide) (by decide)]
  exact lucas_fermat_7

theorem ord7_exact {m : Nat} (hm_pos : 0 < m) (hm_lt : m < P - 1) :
    (7 ^ m) % P ≠ 1 := by
  intro hm1
  have h1P : 1 < P := by decide
  let d := Nat.gcd m (P - 1)
  have hd1 : (7 ^ d) % P = 1 := pow_gcd_mod_eq_one 7 m (P - 1) P h1P hm1 pow7_p_minus_one
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (P - 1) hm_pos
  have hd_le_m : d ≤ m := Nat.le_of_dvd hm_pos (Nat.gcd_dvd_left m (P - 1))
  have hd_lt : d < P - 1 := Nat.lt_of_le_of_lt hd_le_m hm_lt
  have hd_dvd : d ∣ P - 1 := Nat.gcd_dvd_right m (P - 1)
  have contradict_q : ∀ q, q < P → modPow 7 ((P - 1) / q) P ≠ 1 → d ∣ (P - 1) / q → False := by
    intro q _ hneq hqd
    have hpow1 : (7 ^ ((P - 1) / q)) % P = 1 := pow_dvd_mod_eq_one h1P hd1 hqd
    have hexp : (P - 1) / q < (1 <<< 66) := by
      have hp66 : P - 1 < (1 <<< 66) := by decide
      exact Nat.lt_of_le_of_lt (Nat.div_le_self (P - 1) q) hp66
    rw [← modPow_eq_pow_mod 7 ((P - 1) / q) P h1P hexp] at hpow1
    exact hneq hpow1
  have hw := lucas_witness_goldilocks
  rcases proper_divisor_of_p_minus_one hd_pos hd_lt hd_dvd with h2 | h3 | h5 | h17 | h257 | h65537
  · exact contradict_q 2 (by decide) hw.2.1 h2
  · exact contradict_q 3 (by decide) hw.2.2.1 h3
  · exact contradict_q 5 (by decide) hw.2.2.2.1 h5
  · exact contradict_q 17 (by decide) hw.2.2.2.2.1 h17
  · exact contradict_q 257 (by decide) hw.2.2.2.2.2.1 h257
  · exact contradict_q 65537 (by decide) hw.2.2.2.2.2.2 h65537

theorem pow7_pos_lt (k : Nat) (hk : k < P - 1) :
    0 < (7 ^ k) % P ∧ (7 ^ k) % P < P := by
  refine ⟨?_, Nat.mod_lt _ (by decide)⟩
  by_cases hz : (7 ^ k) % P = 0
  · exfalso
    have hprod : ((7 ^ k) * (7 ^ (P - 1 - k))) % P = 1 := by
      rw [← Nat.pow_add, show k + (P - 1 - k) = P - 1 by omega]
      exact pow7_p_minus_one
    rw [Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod] at hprod
    omega
  · exact Nat.pos_of_ne_zero hz

theorem pow7_inj {i j : Nat} (hi : i < P - 1) (hj : j < P - 1)
    (heq : (7 ^ i) % P = (7 ^ j) % P) : i = j := by
  have cancel_lt : ∀ a b, a < b → b < P - 1 → (7 ^ a) % P = (7 ^ b) % P → False := by
    intro a b hab hb heq_ab
    have hmul : ((7 ^ a % P) * (7 ^ (P - 1 - a) % P)) % P =
                ((7 ^ b % P) * (7 ^ (P - 1 - a) % P)) % P := by rw [heq_ab]
    rw [← Nat.mul_mod, ← Nat.mul_mod, ← Nat.pow_add, ← Nat.pow_add] at hmul
    have ha_sum : a + (P - 1 - a) = P - 1 := by omega
    have hb_sum : b + (P - 1 - a) = (P - 1) + (b - a) := by omega
    rw [ha_sum, hb_sum, pow7_p_minus_one, Nat.pow_add, Nat.mul_mod, pow7_p_minus_one,
        Nat.one_mul, Nat.mod_mod] at hmul
    exact ord7_exact (m := b - a) (by omega) (by omega) hmul.symm
  by_cases hij : i < j
  · exfalso; exact cancel_lt i j hij hj heq
  · by_cases hji : j < i
    · exfalso; exact cancel_lt j i hji hi heq.symm
    · omega

/-- Constructive Finite Pigeonhole Theorem on `{0, ..., N - 1}`:
    Every injective function `f : {0..N-1} → {0..N-1}` is surjective onto `{0..N-1}`. -/
theorem nat_pigeonhole_surj (N : Nat) :
    ∀ (f : Nat → Nat),
      (∀ i, i < N → f i < N) →
      (∀ i j, i < N → j < N → f i = f j → i = j) →
      ∀ y, y < N → ∃ i, i < N ∧ f i = y := by
  induction N with
  | zero =>
    intro _ _ _ y hy; omega
  | succ N ih =>
    intro f hf_lt hf_inj
    -- Check whether any `i < N` hits `N` (decidable by bounded search!):
    have hsearch : ∀ m, m ≤ N → (∃ i, i < m ∧ f i = N) ∨ (∀ i, i < m → f i ≠ N) := by
      intro m _
      induction m with
      | zero => right; intro i hi; omega
      | succ m ihm =>
        rcases ihm (by omega) with ⟨i, him, hfi⟩ | hall
        · exact Or.inl ⟨i, Nat.lt_succ_of_lt him, hfi⟩
        · by_cases hfm : f m = N
          · exact Or.inl ⟨m, Nat.lt_succ_self m, hfm⟩
          · right
            intro i hi
            by_cases him : i < m
            · exact hall i him
            · have heq : i = m := by omega
              subst heq; exact hfm
    rcases hsearch N (Nat.le_refl N) with ⟨i0, hi0, hfi0⟩ | hnone_lt
    · -- `i0 < N` has `f i0 = N`; swap `f i0` with `f N < N`!
      have hfN_ne : f N ≠ N := by
        intro hfN
        have heq := hf_inj i0 N (Nat.lt_succ_of_lt hi0) (Nat.lt_succ_self N) (by omega)
        omega
      have hfN_lt : f N < N := by
        have h1 := hf_lt N (Nat.lt_succ_self N); omega
      let g : Nat → Nat := fun i => if i = i0 then f N else f i
      have hg_lt : ∀ i, i < N → g i < N := by
        intro i hi
        dsimp [g]
        by_cases heq : i = i0
        · simp [heq, hfN_lt]
        · simp only [heq, ↓reduceIte]
          have h1 := hf_lt i (Nat.lt_succ_of_lt hi)
          have hneN : f i ≠ N := by
            intro hfiN
            have := hf_inj i i0 (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hi0) (by omega)
            omega
          omega
      have hg_inj : ∀ i j, i < N → j < N → g i = g j → i = j := by
        intro i j hi hj hge
        dsimp [g] at hge
        by_cases hi_eq : i = i0 <;> by_cases hj_eq : j = i0
        · omega
        · simp only [hi_eq, hj_eq, ↓reduceIte] at hge
          have := hf_inj N j (Nat.lt_succ_self N) (Nat.lt_succ_of_lt hj) hge
          omega
        · simp only [hi_eq, hj_eq, ↓reduceIte] at hge
          have := hf_inj i N (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self N) hge
          omega
        · simp only [hi_eq, hj_eq, ↓reduceIte] at hge
          exact hf_inj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) hge
      intro y hy
      by_cases hyN : y = N
      · subst hyN; exact ⟨i0, Nat.lt_succ_of_lt hi0, hfi0⟩
      · have hy_lt : y < N := by omega
        rcases ih g hg_lt hg_inj y hy_lt with ⟨i, hi, hgi⟩
        dsimp [g] at hgi
        by_cases hi_eq : i = i0
        · simp only [hi_eq, ↓reduceIte] at hgi
          exact ⟨N, Nat.lt_succ_self N, hgi⟩
        · simp only [hi_eq, ↓reduceIte] at hgi
          exact ⟨i, Nat.lt_succ_of_lt hi, hgi⟩
    · -- No `i < N` has `f i = N`, so `f` maps `{0..N-1}` injectively into `{0..N-1}`, forcing `f N = N`!
      have hf_sub_lt : ∀ i, i < N → f i < N := by
        intro i hi
        have h1 := hf_lt i (Nat.lt_succ_of_lt hi)
        have h2 := hnone_lt i hi
        omega
      have hf_sub_inj : ∀ i j, i < N → j < N → f i = f j → i = j :=
        fun i j hi hj h => hf_inj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) h
      have hfN_eq : f N = N := by
        by_cases hfN_lt : f N < N
        · rcases ih f hf_sub_lt hf_sub_inj (f N) hfN_lt with ⟨i, hi, hfi⟩
          have := hf_inj i N (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self N) hfi
          omega
        · have h1 := hf_lt N (Nat.lt_succ_self N); omega
      intro y hy
      by_cases hyN : y = N
      · exact ⟨N, hyN ▸ Nat.lt_succ_self N, hyN ▸ hfN_eq⟩
      · rcases ih f hf_sub_lt hf_sub_inj y (by omega) with ⟨i, hi, hfi⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩

/-- `[Mechanized]` Cyclic Generator Surjection: Every `0 < x < P` equals `(7 ^ k) % P` for some `k < P - 1`! -/
theorem goldilocks_generator_surj {x : Nat} (hpos : 0 < x) (hlt : x < P) :
    ∃ k, k < P - 1 ∧ (7 ^ k) % P = x := by
  let f : Nat → Nat := fun k => (7 ^ k) % P - 1
  have hf_lt : ∀ i, i < P - 1 → f i < P - 1 := by
    intro i hi
    have ⟨hp, hl⟩ := pow7_pos_lt i hi
    dsimp [f]; omega
  have hf_inj : ∀ i j, i < P - 1 → j < P - 1 → f i = f j → i = j := by
    intro i j hi hj hfeq
    have ⟨hpi, _⟩ := pow7_pos_lt i hi
    have ⟨hpj, _⟩ := pow7_pos_lt j hj
    dsimp [f] at hfeq
    exact pow7_inj hi hj (by omega)
  rcases nat_pigeonhole_surj (P - 1) f hf_lt hf_inj (x - 1) (by omega) with ⟨k, hk, hfk⟩
  have ⟨hpk, _⟩ := pow7_pos_lt k hk
  dsimp [f] at hfk
  exact ⟨k, hk, by omega⟩

/-- `[Mechanized]` Unconditional Primality of Goldilocks `P = 2^64 - 2^32 + 1`! -/
theorem goldilocks_prime : ∀ x, 0 < x → x < P → Nat.gcd P x = 1 := by
  intro x hpos hlt
  rcases goldilocks_generator_surj hpos hlt with ⟨k, hk, hxk⟩
  let inv_x := (7 ^ (P - 1 - k)) % P
  have hinv : (x * inv_x) % P = 1 := by
    dsimp [inv_x]
    rw [← hxk, ← Nat.mul_mod, ← Nat.pow_add, show k + (P - 1 - k) = P - 1 by omega]
    exact pow7_p_minus_one
  let g := Nat.gcd P x
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right P hpos
  have hg_dvd_p : g ∣ P := Nat.gcd_dvd_left P x
  have hg_dvd_x : g ∣ x := Nat.gcd_dvd_right P x
  have hg_dvd_prod : g ∣ x * inv_x := Nat.dvd_trans hg_dvd_x ⟨inv_x, rfl⟩
  have hdiv : P * ((x * inv_x) / P) + (x * inv_x) % P = x * inv_x := Nat.div_add_mod (x * inv_x) P
  rw [hinv] at hdiv
  rcases hg_dvd_p with ⟨kp, hkp⟩
  rcases hg_dvd_prod with ⟨kx, hkx⟩
  have h1 : g * (kx - kp * ((x * inv_x) / P)) = 1 := by
    rw [Nat.mul_sub_left_distrib, ← hkx, ← Nat.mul_assoc, ← hkp]
    omega
  have hle : g ≤ 1 := Nat.le_of_dvd (by decide) ⟨kx - kp * ((x * inv_x) / P), h1.symm⟩
  omega

/-- `[Mechanized]` Unconditional Fermat's Little Theorem for Goldilocks `P`! -/
theorem goldilocks_fermat : ∀ x, 0 < x → x < P → (x ^ (P - 1)) % P = 1 := by
  intro x hpos hlt
  rcases goldilocks_generator_surj hpos hlt with ⟨k, _, hxk⟩
  rw [← hxk, pow_mod_eq, ← Nat.pow_mul, Nat.mul_comm k (P - 1), Nat.pow_mul]
  exact pow_one_mod_pow 7 (P - 1) k P (by decide) pow7_p_minus_one

/-- `[Mechanized]` Unconditional Booleanity Characterization in `F_p` (ZERO unproved hypotheses!):
    `(x * (x + P - 1)) % P = 0 ↔ x = 0 ∨ x = 1`. -/
theorem fp_boolean_iff {x : Nat} (hx : x < P) :
    (x * (x + P - 1)) % P = 0 ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro hmod
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · by_cases hx1 : x = 1
      · exact Or.inr hx1
      · exfalso
        have hpos : 0 < x := Nat.pos_of_ne_zero hx0
        have hcop : Nat.gcd P x = 1 := goldilocks_prime x hpos hx
        have hdvd_prod : P ∣ x * (x + P - 1) := Nat.dvd_of_mod_eq_zero hmod
        have hdvd_right : P ∣ (x + P - 1) := euclid_dvd hcop hdvd_prod
        have hrem : (x + P - 1) % P = x - 1 := by
          have heq : x + P - 1 = (x - 1) + P := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hzero : (x + P - 1) % P = 0 := Nat.mod_eq_zero_of_dvd hdvd_right
        omega
  · intro hbool
    rcases hbool with rfl | rfl
    · simp
    · have h1 : 1 * (1 + P - 1) = P := by omega
      rw [h1, Nat.mod_self]

/-- `[Mechanized]` Unconditional Cubic Irreducibility of `X^3 - 7` over Goldilocks `F_p` (ZERO hypotheses!):
    NO element `x < P` satisfies `x^3 % P = 7`. -/
theorem cubic_irreducible_euler :
    ∀ x, x < P → (x ^ 3) % P ≠ 7 := by
  intro x hx hcube
  by_cases hx0 : x = 0
  · subst hx0
    revert hcube
    decide
  · have hpos : 0 < x := Nat.pos_of_ne_zero hx0
    have h7 : (7 ^ ((P - 1) / 3)) % P = ((x ^ 3) % P) ^ ((P - 1) / 3) % P := by
      rw [hcube]
    have h3 : 3 * ((P - 1) / 3) = P - 1 := by decide
    have hferm : ((x ^ 3) ^ ((P - 1) / 3)) % P = 1 := by
      rw [← Nat.pow_mul, h3]
      exact goldilocks_fermat x hpos hx
    rw [pow_mod_eq, hferm] at h7
    have hmp : modPow 7 ((P - 1) / 3) P = (7 ^ ((P - 1) / 3)) % P :=
      modPow_eq_pow_mod 7 ((P - 1) / 3) P (by decide) (by decide)
    rw [← hmp] at h7
    exact lucas_witness_goldilocks.2.2.1 h7

end Smashies.Field
