-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffAbi
import Smashies.Spliff.Sha256

namespace Smashies.Field

/-- Structurally recursive binary modular exponentiation (reduces directly in Lean's pure kernel). -/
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
      · have hbe : (exp % 2 == 1) = false := by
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

/-- Euclid's divisibility lemma: if `Nat.gcd m a = 1` and `m ∣ a * b`, then `m ∣ b`. -/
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
  | H1 a b _ ih =>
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

/-- Constructive finite pigeonhole theorem on `{0, ..., N - 1}`:
    every injective self-map on `{0..N-1}` is surjective onto `{0..N-1}`. -/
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
    · have hfN_lt : f N < N := by
        have h1 := hf_lt N (Nat.lt_succ_self N)
        have hfN_ne : f N ≠ N := fun hfN => by
          have := hf_inj i0 N (Nat.lt_succ_of_lt hi0) (Nat.lt_succ_self N) (by omega)
          omega
        omega
      let g : Nat → Nat := fun i => if i = i0 then f N else f i
      have hg_lt : ∀ i, i < N → g i < N := by
        intro i hi
        dsimp [g]
        by_cases heq : i = i0
        · simp [heq, hfN_lt]
        · simp only [heq, ↓reduceIte]
          have h1 := hf_lt i (Nat.lt_succ_of_lt hi)
          have hneN : f i ≠ N := fun hfiN => by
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
      · rcases ih g hg_lt hg_inj y (by omega) with ⟨i, hi, hgi⟩
        dsimp [g] at hgi
        by_cases hi_eq : i = i0
        · simp only [hi_eq, ↓reduceIte] at hgi
          exact ⟨N, Nat.lt_succ_self N, hgi⟩
        · simp only [hi_eq, ↓reduceIte] at hgi
          exact ⟨i, Nat.lt_succ_of_lt hi, hgi⟩
    · have hf_sub_lt : ∀ i, i < N → f i < N := fun i hi => by
        have := hf_lt i (Nat.lt_succ_of_lt hi)
        have := hnone_lt i hi
        omega
      have hf_sub_inj : ∀ i j, i < N → j < N → f i = f j → i = j :=
        fun i j hi hj h => hf_inj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) h
      have hfN_eq : f N = N := by
        by_cases hfN_lt : f N < N
        · rcases ih f hf_sub_lt hf_sub_inj (f N) hfN_lt with ⟨i, hi, hfi⟩
          have := hf_inj i N (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self N) hfi
          omega
        · have := hf_lt N (Nat.lt_succ_self N); omega
      intro y hy
      by_cases hyN : y = N
      · exact ⟨N, hyN ▸ Nat.lt_succ_self N, hyN ▸ hfN_eq⟩
      · rcases ih f hf_sub_lt hf_sub_inj y (by omega) with ⟨i, hi, hfi⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩

end Smashies.Field

namespace Smashies.Spliff
open SpliffAbi Field PositiveConeGram.Extraction

def tag (v : UInt8) : ByteArray := ByteArray.empty.push v

/-- Serialize a frame once, even when a transcript consists of many pieces. -/
def frame (parts : Array ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity ((parts.map ByteArray.size).sum)
  for part in parts do
    for byte in part do out := out.push byte
  return out

def putLE (out : ByteArray) (n width : Nat) : ByteArray := Id.run do
  let mut b := out
  for i in [:width] do b := b.push (n >>> (8*i)).toUInt8
  return b

def le (n width : Nat) := putLE (ByteArray.emptyWithCapacity width) n width

/-- Internal decoder. Callers check the size of the entire frame first. -/
def getLE (b : ByteArray) (pos width : Nat) : Nat := Id.run do
  let mut x := 0
  for i in [:width] do x := (x <<< 8) + b[pos+width-1-i]!.toNat
  return x

/-- Nonzero offsets, multi-byte order and truncation of high bytes. -/
theorem le_vector :
    getLE ⟨#[255,52,18,86,120,36]⟩ 1 4 = 0x78561234 ∧
    (putLE ⟨#[255]⟩ 0x9978561234 4).data = #[255,52,18,86,120] := by decide +kernel

def stream (seed : ByteArray) (bytes : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (bytes+31)
  for i in [:(bytes+31)/32] do
    for v in sha256 (putLE seed i 4) do out := out.push v
  return out.extract 0 bytes

structure Fp3 where
  a : Int
  b : Int
  c : Int
  deriving BEq, DecidableEq, Inhabited, Repr

namespace Fp3
private abbrev p : Int := P61

def reduce (x : Fp3) : Fp3 := ⟨x.a % p, x.b % p, x.c % p⟩
def scalar (n : Int) : Fp3 := ⟨n % p, 0, 0⟩
def zero := scalar 0
def one := scalar 1
def X : Fp3 := ⟨0,1,0⟩
def add (x y : Fp3) : Fp3 := reduce ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩
def sub (x y : Fp3) : Fp3 := reduce ⟨x.a-y.a,x.b-y.b,x.c-y.c⟩
def neg (x : Fp3) := zero.sub x
def scaleInt (x : Fp3) (n : Int) := reduce ⟨n*x.a,n*x.b,n*x.c⟩
private def prod (x y : Fp3) : Fp3 :=
  ⟨x.a*y.a + 5*(x.b*y.c+x.c*y.b), x.a*y.b+x.b*y.a+5*x.c*y.c,
   x.a*y.c+x.b*y.b+x.c*y.a⟩
def mul (x y : Fp3) := (prod x y).reduce
instance : Add Fp3 := ⟨add⟩
instance : Sub Fp3 := ⟨sub⟩
instance : Mul Fp3 := ⟨mul⟩
instance : Neg Fp3 := ⟨neg⟩

private def det (x : Fp3) : Int :=
  x.a^3 + 5*x.b^3 + 25*x.c^3 - 15*x.a*x.b*x.c
def norm (x : Fp3) := det x % p
private def adj (x : Fp3) : Fp3 :=
  ⟨x.a^2-5*x.b*x.c, 5*x.c^2-x.a*x.b, x.b^2-x.a*x.c⟩
def inv (x : Fp3) := (adj x).scaleInt (modInv x.norm P61)

theorem cubic_relation : X * X * X = scalar 5 := by decide
set_option maxRecDepth 4096 in
theorem euler_residue : modPow FP3_NONRESIDUE ((P61-1)/3) P61 = 1669582390241348315 := rfl

theorem add_neg (x : Fp3) : x + (-x) = zero := by
  change add x (neg x) = zero
  simp [add, neg, sub, reduce, zero, scalar, Int.add_right_neg]

theorem mul_comm (x y : Fp3) : x * y = y * x := by
  change reduce (prod x y) = reduce (prod y x)
  congr 1
  simp only [prod, mk.injEq]
  grind

private theorem dotReduce (a b c x y z : Int) :
    (a*(x%p) + b*(y%p) + c*(z%p)) % p = (a*x+b*y+c*z) % p := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  obtain ⟨u, hu⟩ := Int.dvd_emod_sub_self (m := p) (x := x)
  obtain ⟨v, hv⟩ := Int.dvd_emod_sub_self (m := p) (x := y)
  obtain ⟨w, hw⟩ := Int.dvd_emod_sub_self (m := p) (x := z)
  refine ⟨a*u+b*v+c*w, ?_⟩
  grind

private theorem mul_reduce (x y : Fp3) : mul x y.reduce = mul x y := by
  simp only [mul, prod, reduce, mk.injEq, Int.mul_add, ← Int.mul_assoc, ← Int.add_assoc]
  exact ⟨dotReduce _ _ _ _ _ _, dotReduce _ _ _ _ _ _, dotReduce _ _ _ _ _ _⟩

theorem add_assoc (x y z : Fp3) : (x+y)+z = x+(y+z) := by
  change add (add x y) z = add x (add y z)
  simp [add, reduce, Int.add_assoc]

theorem mul_one (x : Fp3) : x * one = x.reduce := by
  change mul x one = _
  simp [mul, prod, one, scalar, show 1 % p = 1 by decide]

theorem mul_assoc (x y z : Fp3) : x*y*z = x*(y*z) := by
  rw [mul_comm (x*y)]
  change mul z (prod x y).reduce = mul x (prod y z).reduce
  rw [mul_reduce, mul_reduce]
  unfold mul
  congr 1
  simp only [prod, mk.injEq]
  grind

theorem mul_add (x y z : Fp3) : x*(y+z) = x*y+x*z := by
  change mul x (add y z) = add (mul x y) (mul x z)
  rw [add, mul_reduce]
  simp only [mul, add, prod, reduce, mk.injEq, Int.emod_add_emod, Int.add_emod_emod]
  grind

private theorem scaled_adj (x : Fp3) (s : Int) :
    prod x ⟨s*(adj x).a, s*(adj x).b, s*(adj x).c⟩ = ⟨s*det x,0,0⟩ := by
  simp only [prod, adj, det, mk.injEq]
  grind

/-- The precise unit hypothesis used by the extended Euclidean inverse. -/
theorem inv_mul_cancel (x : Fp3) (h : Nat.gcd x.norm.natAbs P61 = 1) :
    x.inv * x = one := by
  rw [mul_comm]
  let s := modInv x.norm P61
  have hm : (s * det x) % p = 1 := by
    have hv := modInv_mul_dvd_sub_one x.norm P61 h
    have he : x.norm * s % p = 1 % p :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hv)
    rw [Int.mul_comm, Int.mul_emod]
    unfold norm at he
    rw [Int.mul_emod (det x % p), Int.emod_emod] at he
    exact he
  change mul x (reduce ⟨s*(adj x).a, s*(adj x).b, s*(adj x).c⟩) = one
  rw [mul_reduce, mul, scaled_adj]
  simp [reduce, hm, one, scalar]
  rfl

def encode (x : Fp3) := putLE (putLE (le x.a.toNat 8) x.b.toNat 8) x.c.toNat 8
def decode (b : ByteArray) (pos : Nat) : Option Fp3 := do
  guard (pos + 24 ≤ b.size)
  let x := getLE b pos 8
  let y := getLE b (pos+8) 8
  let z := getLE b (pos+16) 8
  guard (x < P61 && y < P61 && z < P61)
  return ⟨x,y,z⟩

end Fp3

/- Lucas certificate. The only large prime factor of P_LS-1 is checked
by trial division through its integer square root. -/
section Lucas
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem root_period : modPow 3 ((P_LS-1)/16) P_LS = ZETA16 ∧
    ZETA16^8 % P_LS = P_LS-1 ∧ ZETA16^16 % P_LS = 1 := by
  exact ⟨rfl, by decide, by decide⟩

private theorem no_div_large : ∀ d : Fin 2810, 2 ≤ d.val → 7895159 % d.val ≠ 0 := by decide

private theorem coprime_7895159 : ∀ r : Fin 7895159, 0 < r.val → Nat.gcd 7895159 r.val = 1 := by
  intro r hr0
  let g := Nat.gcd 7895159 r.val
  change g = 1
  by_cases hg1 : g = 1
  · exact hg1
  · exfalso
    have hg_dvd_q : g ∣ 7895159 := Nat.gcd_dvd_left 7895159 r.val
    have hg_dvd_r : g ∣ r.val := Nat.gcd_dvd_right 7895159 r.val
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right 7895159 hr0
    have hg_le_r : g ≤ r.val := Nat.le_of_dvd hr0 hg_dvd_r
    have hg_lt : g < 7895159 := Nat.lt_of_le_of_lt hg_le_r r.isLt
    rcases hg_dvd_q with ⟨c, hc⟩
    have hc_pos : 0 < c := by
      by_cases hc0 : c = 0
      · subst hc0; omega
      · exact Nat.pos_of_ne_zero hc0
    have hsmall : g ≤ 2809 ∨ c ≤ 2809 := by
      by_cases h1 : g ≤ 2809
      · exact Or.inl h1
      · right
        by_cases h2 : c ≤ 2809
        · exact h2
        · have hprod : 2810 * 2810 ≤ g * c := Nat.mul_le_mul (by omega) (by omega)
          omega
    rcases hsmall with hs1 | hs2
    · have hge2 : 2 ≤ g := by omega
      have hmod0 : 7895159 % g = 0 := Nat.mod_eq_zero_of_dvd ⟨c, hc⟩
      exact no_div_large ⟨g, by omega⟩ hge2 hmod0
    · have hc_ge2 : 2 ≤ c := by
        by_cases hc1 : c ≤ 1
        · have hc_eq1 : c = 1 := by omega
          subst hc_eq1; omega
        · omega
      have hmod0 : 7895159 % c = 0 := by
        apply Nat.mod_eq_zero_of_dvd
        exact ⟨g, by rw [Nat.mul_comm]; exact hc⟩
      exact no_div_large ⟨c, by omega⟩ hc_ge2 hmod0

private theorem ls_coprime_2 : ∀ r : Fin 2, 0 < r.val → Nat.gcd 2 r.val = 1 := by decide
private theorem coprime_17 : ∀ r : Fin 17, 0 < r.val → Nat.gcd 17 r.val = 1 := by decide

private theorem ls_prime_factor_or_coprime {q k : Nat} (hq0 : 0 < q)
    (hq : ∀ r : Fin q, 0 < r.val → Nat.gcd q r.val = 1) :
    Nat.gcd k q = 1 ∨ q ∣ k := by
  by_cases hrem : k % q = 0
  · exact Or.inr (Nat.dvd_of_mod_eq_zero hrem)
  · left
    have hpos : 0 < k % q := Nat.pos_of_ne_zero hrem
    have hlt : k % q < q := Nat.mod_lt k hq0
    rw [Nat.gcd_comm k q, Nat.gcd_rec q k, Nat.gcd_comm (k % q) q]
    exact hq ⟨k % q, hlt⟩ hpos

private theorem ls_coprime_pow_dvd {k q n R : Nat} (hcop : Nat.gcd k q = 1) :
    k ∣ (q ^ n) * R → k ∣ R := by
  induction n generalizing R with
  | zero => simp
  | succ n ih =>
    intro hdvd
    have hrew : q ^ (n + 1) * R = q * (q ^ n * R) := by
      rw [Nat.pow_succ, Nat.mul_comm (q ^ n) q, Nat.mul_assoc]
    rw [hrew] at hdvd
    exact ih (euclid_dvd hcop hdvd)

private theorem ls_proper_divisor {d : Nat}
    (hd_lt : d < P_LS - 1) (hdvd : d ∣ P_LS - 1) :
    d ∣ (P_LS - 1) / 2 ∨ d ∣ (P_LS - 1) / 17 ∨ d ∣ (P_LS - 1) / 7895159 := by
  rcases hdvd with ⟨k, hk⟩
  have hk_gt1 : 1 < k := by
    by_cases hle : k ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
      · simp at hk; revert hk; decide
      · omega
    · omega
  have mk_quot : ∀ q, 0 < q → q ∣ k → d ∣ (P_LS - 1) / q := by
    intro q hq_pos ⟨m, hm⟩
    subst hm
    have heq : P_LS - 1 = q * (d * m) := by
      rw [hk, ← Nat.mul_assoc, Nat.mul_comm d q, Nat.mul_assoc]
    rw [heq, Nat.mul_div_right _ hq_pos]
    exact ⟨m, rfl⟩
  rcases ls_prime_factor_or_coprime (by decide) ls_coprime_2 (k := k) with hc2 | hd2
  · rcases ls_prime_factor_or_coprime (by decide) coprime_17 (k := k) with hc17 | hd17
    · rcases ls_prime_factor_or_coprime (by decide) coprime_7895159 (k := k) with hcLarge | hdLarge
      · exfalso
        have hk_dvd : k ∣ P_LS - 1 := ⟨d, by rw [Nat.mul_comm]; exact hk⟩
        have hfact : P_LS - 1 = (2 ^ 4) * (17 * (7895159 * 1)) := by decide
        rw [hfact] at hk_dvd
        have s1 := ls_coprime_pow_dvd hc2 hk_dvd
        have s2 := euclid_dvd hc17 s1
        have s3 := euclid_dvd hcLarge s2
        have hk_le1 : k ≤ 1 := Nat.le_of_dvd (by decide) s3
        omega
      · exact Or.inr (Or.inr (mk_quot 7895159 (by decide) hdLarge))
    · exact Or.inr (Or.inl (mk_quot 17 (by decide) hd17))
  · exact Or.inl (mk_quot 2 (by decide) hd2)

theorem pow3_pls_minus_one : (3 ^ (P_LS - 1)) % P_LS = 1 := by
  rw [← modPow_eq_pow_mod 3 (P_LS - 1) P_LS (by decide) (by decide)]
  rfl

theorem ord3_exact {m : Nat} (hm_pos : 0 < m) (hm_lt : m < P_LS - 1) :
    (3 ^ m) % P_LS ≠ 1 := by
  intro hm1
  have h1P : 1 < P_LS := by decide
  let d := Nat.gcd m (P_LS - 1)
  have hd1 : (3 ^ d) % P_LS = 1 := pow_gcd_mod_eq_one 3 m (P_LS - 1) P_LS h1P hm1 pow3_pls_minus_one
  have hd_le_m : d ≤ m := Nat.le_of_dvd hm_pos (Nat.gcd_dvd_left m (P_LS - 1))
  have hd_lt : d < P_LS - 1 := Nat.lt_of_le_of_lt hd_le_m hm_lt
  have hd_dvd : d ∣ P_LS - 1 := Nat.gcd_dvd_right m (P_LS - 1)
  have contradict_q : ∀ q, modPow 3 ((P_LS - 1) / q) P_LS ≠ 1 → d ∣ (P_LS - 1) / q → False := by
    intro q hneq hqd
    have hpow1 : (3 ^ ((P_LS - 1) / q)) % P_LS = 1 := pow_dvd_mod_eq_one h1P hd1 hqd
    have hexp : (P_LS - 1) / q < (1 <<< 66) :=
      Nat.lt_of_le_of_lt (Nat.div_le_self (P_LS - 1) q) (by decide)
    rw [← modPow_eq_pow_mod 3 ((P_LS - 1) / q) P_LS h1P hexp] at hpow1
    exact hneq hpow1
  rcases ls_proper_divisor hd_lt hd_dvd with h2 | h17 | hLarge
  · exact contradict_q 2 (by decide) h2
  · exact contradict_q 17 (by decide) h17
  · exact contradict_q 7895159 (by decide) hLarge

theorem pow3_pos_lt (k : Nat) (hk : k < P_LS - 1) :
    0 < (3 ^ k) % P_LS ∧ (3 ^ k) % P_LS < P_LS := by
  refine ⟨?_, Nat.mod_lt _ (by decide)⟩
  by_cases hz : (3 ^ k) % P_LS = 0
  · exfalso
    have hprod : ((3 ^ k) * (3 ^ (P_LS - 1 - k))) % P_LS = 1 := by
      rw [← Nat.pow_add, show k + (P_LS - 1 - k) = P_LS - 1 by omega]
      exact pow3_pls_minus_one
    rw [Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod] at hprod
    omega
  · exact Nat.pos_of_ne_zero hz

theorem pow3_inj {i j : Nat} (hi : i < P_LS - 1) (hj : j < P_LS - 1)
    (heq : (3 ^ i) % P_LS = (3 ^ j) % P_LS) : i = j := by
  have cancel_lt : ∀ a b, a < b → b < P_LS - 1 → (3 ^ a) % P_LS = (3 ^ b) % P_LS → False := by
    intro a b hab hb heq_ab
    have hmul : ((3 ^ a % P_LS) * (3 ^ (P_LS - 1 - a) % P_LS)) % P_LS =
                ((3 ^ b % P_LS) * (3 ^ (P_LS - 1 - a) % P_LS)) % P_LS := by rw [heq_ab]
    rw [← Nat.mul_mod, ← Nat.mul_mod, ← Nat.pow_add, ← Nat.pow_add] at hmul
    have ha_sum : a + (P_LS - 1 - a) = P_LS - 1 := by omega
    have hb_sum : b + (P_LS - 1 - a) = (P_LS - 1) + (b - a) := by omega
    rw [ha_sum, hb_sum, pow3_pls_minus_one, Nat.pow_add, Nat.mul_mod, pow3_pls_minus_one,
        Nat.one_mul, Nat.mod_mod] at hmul
    exact ord3_exact (m := b - a) (by omega) (by omega) hmul.symm
  by_cases hij : i < j
  · exfalso; exact cancel_lt i j hij hj heq
  · by_cases hji : j < i
    · exfalso; exact cancel_lt j i hji hi heq.symm
    · omega

theorem pls_generator_surj {x : Nat} (hpos : 0 < x) (hlt : x < P_LS) :
    ∃ k, k < P_LS - 1 ∧ (3 ^ k) % P_LS = x := by
  let f : Nat → Nat := fun k => (3 ^ k) % P_LS - 1
  have hf_lt : ∀ i, i < P_LS - 1 → f i < P_LS - 1 := by
    intro i hi; have ⟨hp, hl⟩ := pow3_pos_lt i hi; dsimp [f]; omega
  have hf_inj : ∀ i j, i < P_LS - 1 → j < P_LS - 1 → f i = f j → i = j := by
    intro i j hi hj hfeq
    have ⟨hpi, _⟩ := pow3_pos_lt i hi
    have ⟨hpj, _⟩ := pow3_pos_lt j hj
    dsimp [f] at hfeq
    exact pow3_inj hi hj (by omega)
  rcases nat_pigeonhole_surj (P_LS - 1) f hf_lt hf_inj (x - 1) (by omega) with ⟨k, hk, hfk⟩
  have ⟨hpk, _⟩ := pow3_pos_lt k hk
  dsimp [f] at hfk
  exact ⟨k, hk, by omega⟩

/-- Every nonzero canonical residue is coprime to P_LS. -/
theorem pls_prime : ∀ x, 0 < x → x < P_LS → Nat.gcd P_LS x = 1 := by
  intro x hpos hlt
  rcases pls_generator_surj hpos hlt with ⟨k, hk, hxk⟩
  let inv_x := (3 ^ (P_LS - 1 - k)) % P_LS
  have hinv : (x * inv_x) % P_LS = 1 := by
    dsimp [inv_x]
    rw [← hxk, ← Nat.mul_mod, ← Nat.pow_add, show k + (P_LS - 1 - k) = P_LS - 1 by omega]
    exact pow3_pls_minus_one
  let g := Nat.gcd P_LS x
  have hg_dvd_p : g ∣ P_LS := Nat.gcd_dvd_left P_LS x
  have hg_dvd_prod : g ∣ x * inv_x := Nat.dvd_trans (Nat.gcd_dvd_right P_LS x) ⟨inv_x, rfl⟩
  have hdiv : P_LS * ((x * inv_x) / P_LS) + (x * inv_x) % P_LS = x * inv_x := Nat.div_add_mod (x * inv_x) P_LS
  rw [hinv] at hdiv
  rcases hg_dvd_p with ⟨kp, hkp⟩
  rcases hg_dvd_prod with ⟨kx, hkx⟩
  have h1 : g * (kx - kp * ((x * inv_x) / P_LS)) = 1 := by
    rw [Nat.mul_sub_left_distrib, ← hkx, ← Nat.mul_assoc, ← hkp]; omega
  have hle : g ≤ 1 := Nat.le_of_dvd (by decide) ⟨kx - kp * ((x * inv_x) / P_LS), h1.symm⟩
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right P_LS hpos
  omega

end Lucas

private def slotRoots := Array.ofFn fun i : Fin SPLIFF_SLOT_COUNT =>
  modPow ZETA16 (2*i.val+1) P_LS

def slotRoot (i : Nat) := slotRoots[i]!

private def twiddles (inverse : Bool) := Array.ofFn fun i : Fin 16 =>
  modPow ZETA16 (if inverse then 16-i.val else i.val) P_LS
private def forward := twiddles false
private def backward := twiddles true

def reverse3 (i : Nat) := i%2*4 + i/2%2*2 + i/4

theorem reverse3_order : (Array.range 8).map reverse3 = #[0,4,2,6,1,5,3,7] := by decide +kernel

/-- One DIT level with half-width h in units of degree-32 slots. -/
def butterflies (table : Array Nat) (h : Nat) (input : Array Nat) : Array Nat :=
  let half := 32*h
  let block := 2*half
  let stride := 8/h
  (Array.range SPLIFF_RING_DEG).map fun i =>
    let k := i%half
    let base := i/block*block+k
    let u := input[base]!
    let v := input[base+half]! * table[k/32*stride]! % P_LS
    if i%block < half then (u+v) % P_LS else (u+P_LS-v) % P_LS

/-- Each output combines two input coefficients at the same within-slot
    offset. The second half of each block subtracts the twiddled term. -/
theorem butterflies_get (t x : Array Nat) (h i : Nat) (hi : i < 256) :
    (butterflies t h x)[i]! =
      let k := i%(32*h)
      let j := i/(64*h)*(64*h)+k
      let v := x[j+32*h]! * t[k/32*(8/h)]! % P_LS
      if i%(64*h) < 32*h then (x[j]!+v)%P_LS else (x[j]!+P_LS-v)%P_LS := by
  rw [getElem!_pos _ _ (by simpa [butterflies,SPLIFF_RING_DEG] using hi)]
  simp only [butterflies,Array.getElem_map,Array.getElem_range, show 2*(32*h) = 64*h by omega]

/-- Three radix-2 levels in Y=X^32. Slot s is reduction modulo
    X^32 - ZETA16^(2s+1), with coefficients in increasing degree. -/
def ntt (xs : Array Nat) (inverse := false) : Array Nat :=
  if xs.size != SPLIFF_RING_DEG then #[] else
  let table := if inverse then backward else forward
  let a := (Array.range 256).map fun i =>
    let k := reverse3 (i/32)
    let tw := if inverse then 1 else table[k]!
    xs[32*k+i%32]! * tw % P_LS
  let b := butterflies table 4 (butterflies table 2 (butterflies table 1 a))
  if inverse then
    let scale := modPow 8 (P_LS-2) P_LS
    (Array.range 256).map fun i => b[i]! * table[i/32]! % P_LS * scale % P_LS
  else b

/-- The executable forward path twists by the original slot index
    before exactly the half-widths 1, 2, 4. -/
theorem ntt_forward (xs : Array Nat) (hx : xs.size = 256) :
    ntt xs = let twisted := (Array.range 256).map fun i =>
      let k := reverse3 (i/32)
      xs[k*32+i%32]! * forward[k]! % P_LS
    butterflies forward 4 (butterflies forward 2 (butterflies forward 1 twisted)) := by
  simp only [ntt, SPLIFF_RING_DEG, hx, bne_self_eq_false, Bool.false_eq_true, ite_false]
  simp only [Nat.mul_comm 32]

def intt (xs : Array Nat) := ntt xs true

theorem intt_normalized (xs : Array Nat) (hx : xs.size = 256) :
    intt xs = let perm := (Array.range 256).map fun i =>
      xs[32*reverse3 (i/32)+i%32]! % P_LS
    let b := butterflies backward 4 (butterflies backward 2 (butterflies backward 1 perm))
    (Array.range 256).map fun i => b[i]! * backward[i/32]! % P_LS * 1879047843 % P_LS := by
  simp only [intt,ntt, SPLIFF_RING_DEG,hx,bne_self_eq_false,Bool.false_eq_true,ite_false,
    ite_true,Nat.mul_one,show modPow 8 (P_LS-2) P_LS = 1879047843 by rfl]

theorem ntt_shape (xs : Array Nat) (inv : Bool) (hx : xs.size ≠ 256) : ntt xs inv = #[] := by
  simp [ntt,SPLIFF_RING_DEG,hx]

def digits15 (x : Int) : Nat → List Int
  | 0 => []
  | n+1 => ((x+7)%15-7) :: digits15 ((x+7)/15) n

def recombine : List Int → Int
  | [] => 0
  | d :: ds => d + 15 * recombine ds

theorem digits_bounded (x : Int) (n : Nat) : ∀ d ∈ digits15 x n, -7 ≤ d ∧ d ≤ 7 := by
  induction n generalizing x with
  | zero => simp [digits15]
  | succ n ih =>
    simp only [digits15, List.mem_cons]
    rintro d (rfl | h)
    · omega
    · exact ih _ _ h

theorem recombine_base15 (x : Int) (n : Nat) (h : 2*x < 15^n) (lo : -(15^n) < 2*x) :
    recombine (digits15 x n) = x := by
  induction n generalizing x with
  | zero => simp [digits15, recombine]; simp at h lo; omega
  | succ n ih =>
    have odd : (15 : Int)^n % 2 = 1 := by
      clear h lo ih
      induction n with
      | zero => decide
      | succ n hn => rw [Int.pow_succ, Int.mul_emod, hn]; decide
    rw [Int.pow_succ] at h lo
    rw [digits15, recombine, ih _ (by omega) (by omega)]
    omega

def sqSum (z : Array Int) := z.foldl (fun s x => s + x.natAbs ^ 2) 0

theorem sqSum_push (z : Array Int) (x : Int) :
    sqSum (z.push x) = sqSum z + x.natAbs^2 := by
  simp [sqSum]

def checkRespBounds (z : Array Int) :=
  z.all (fun x => x.natAbs ≤ SPLIFF_RESP_LINF_MAX) && sqSum z ≤ SPLIFF_RESP_L2_SQ_MAX

theorem checkRespBounds_iff (z : Array Int) : checkRespBounds z = true ↔
    (∀ i < z.size, z[i]!.natAbs ≤ SPLIFF_RESP_LINF_MAX) ∧ sqSum z ≤ SPLIFF_RESP_L2_SQ_MAX := by
  simp only [checkRespBounds, Bool.and_eq_true, Array.all_eq_true, decide_eq_true_eq]
  apply and_congr_left
  intro _
  constructor
  · intro h i hi
    rw [getElem!_pos z i hi]
    exact h i hi
  · intro h i hi
    simpa only [getElem!_pos z i hi] using h i hi

theorem cdt_variance : cdtVariance 9 = 27894275200 := by decide

private def q192 : Nat := 2^192

/-- Fixed-point exp(-num/den), for nonnegative arguments. Each division rounds
    down. Beyond 96 the probability is below one Q128 unit. -/
def expNeg192 (num den : Nat) : Nat := Id.run do
  if num ≥ 96*den then return 0
  let mut t := q192
  let mut s := q192
  for i in [1:49] do
    t := t*num / (den*256*i)
    s := if i%2 == 1 then s-t else s+t
  for _ in [:8] do s := s*s / q192
  return s

def cdt128 : Array Nat := Id.run do
  let weights := (Array.range 225).map fun i => expNeg192 ((Int.ofNat i-112).natAbs^2) 128
  let total := weights.foldl (· + ·) 0
  let mut partialSum := 0
  let mut out := Array.emptyWithCapacity 225
  for w in weights do
    partialSum := partialSum + w
    out := out.push ((partialSum <<< 128) / total)
  return out

def sampleBase (u : Nat) : Int := Id.run do
  let mut lo := 0
  let mut hi := cdt128.size
  for _ in [:8] do
    if lo == hi then break
    let i := (hi+lo)/2
    if u < cdt128[i]! then hi := i else lo := i+1
  return Int.ofNat lo - 112

/-- Ten independent signed draws per coordinate, lowest address most significant. -/
def sampleLevel9 (random : ByteArray) (count : Nat) : Option (Array Int) := do
  guard (random.size == 160 * count)
  let mut z := Array.emptyWithCapacity count
  for i in [:count] do
    let mut x := 0
    for j in [:10] do x := 3*x + sampleBase (getLE random (160*i+16*j) 16)
    z := z.push x
  return z

def acceptShift (y z : Array Int) (u : Nat) : Bool :=
  let d := 2*SPLIFF_CDT_VAR
  let num := d + sqSum z - sqSum y
  y.size == z.size && 144 * sqSum (z.zipWith (· - ·) y) ≤ SPLIFF_CDT_VAR * SPLIFF_LEAF_SCALARS &&
    u < (expNeg192 num d >>> 64) && checkRespBounds z

end Smashies.Spliff
