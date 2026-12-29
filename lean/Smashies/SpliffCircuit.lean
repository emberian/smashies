-- SPDX-License-Identifier: AGPL-3.0-only
import PositiveConeGram.Gates
import PositiveConeGram.TopLevel
import PositiveConeGram.Gadgets
import Smashies.SecretLut2D
import Smashies.Sha256
import Smashies.SpliffAbi
import Smashies.SpliffCone

namespace Smashies.Spliff
open SpliffAbi

def zero32 : ByteArray := ⟨Array.replicate 32 0⟩
def ownerPk (sk : ByteArray) := sha256 (frame #[tag TAG_OWNER_PK,sk])
def noteMessage (domain : ByteArray) (asset value : Nat) (pk salt : ByteArray) :=
  frame #[tag TAG_NOTE_COMMIT,domain,tag asset.toUInt8,le value 8,pk,salt]
def noteCommit (domain : ByteArray) (asset value : Nat) (pk salt : ByteArray) :=
  sha256 (noteMessage domain asset value pk salt)
def nfMessage (domain sk cm : ByteArray) (idx : Nat) (dummy : Bool) :=
  frame #[tag (if dummy then TAG_DUMMY_NF else TAG_NULLIFIER),domain,sk,cm,le idx 4]
def nullifier (domain sk cm : ByteArray) (idx : Nat) (dummy := false) :=
  sha256 (nfMessage domain sk cm idx dummy)
def merkleParent4 (a b c d : ByteArray) := sha256 (frame #[tag TAG_MERKLE_NODE,a,b,c,d])

namespace Tree

structure Quad where
  a : ByteArray
  b : ByteArray
  c : ByteArray
  d : ByteArray
  deriving Inhabited

def Quad.bytes (q : Quad) := frame #[tag TAG_MERKLE_NODE,q.a,q.b,q.c,q.d]
def Quad.hash (q : Quad) := merkleParent4 q.a q.b q.c q.d
def Quad.set (q : Quad) (k : Nat) (x : ByteArray) : Quad :=
  match k%4 with
  | 0 => { q with a := x }
  | 1 => { q with b := x }
  | 2 => { q with c := x }
  | _ => { q with d := x }

def emptyRoot : Nat → ByteArray
  | 0 => zero32
  | n+1 => let x := emptyRoot n; merkleParent4 x x x x

def blank (n : Nat) : Quad := let x := emptyRoot n; ⟨x,x,x,x⟩
def emptyFrontier := (List.range SPLIFF_TREE_DEPTH).map blank

def authenticate (leaf : ByteArray) (idx : Nat) : List Quad → ByteArray
  | [] => leaf
  | q :: qs => authenticate (q.set idx leaf).hash (idx/4) qs

/-- Erase stale siblings to the right of the insertion point. -/
def insert (q : Quad) (i : Nat) (x e : ByteArray) : Quad :=
  match i%4 with
  | 0 => ⟨x,e,e,e⟩
  | 1 => ⟨q.a,x,e,e⟩
  | 2 => ⟨q.a,q.b,x,e⟩
  | _ => ⟨q.a,q.b,q.c,x⟩

def ascend (level idx : Nat) (x : ByteArray) : List Quad → ByteArray × List Quad
  | [] => (x,[])
  | q :: qs =>
    let p := insert q idx x (emptyRoot level)
    let (root, tail) := ascend (level+1) (idx/4) p.hash qs
    (root,p::tail)

private theorem insert_self (q : Quad) (i : Nat) (x e : ByteArray) :
    (insert q i x e).set i x = insert q i x e := by
  unfold insert Quad.set
  rcases (show i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 by omega) with t|t|t|t <;> rw [t] <;> rfl

private theorem ascend_correct (n i : Nat) (x : ByteArray) (qs : List Quad) :
    authenticate x i (ascend n i x qs).2 = (ascend n i x qs).1 := by
  induction qs generalizing n i x with
  | nil => rfl
  | cons q qs ih =>
    simp only [ascend, authenticate, insert_self]
    apply ih

def pairLevel (q : Quad) (idx : Nat) (x y : ByteArray) : Quad :=
  if idx%4 == 0 then ⟨x,y,zero32,zero32⟩ else ⟨q.a,q.b,x,y⟩

def appendPairPure (frontier : List Quad) (idx : Nat) (x y : ByteArray) :
    Option (ByteArray × List Quad) := do
  guard (frontier.length == SPLIFF_TREE_DEPTH && idx%2 == 0 && idx+1 < SPLIFF_TREE_CAPACITY)
  guard (x.size == 32 && y.size == 32)
  let q :: qs := frontier | none
  let p := pairLevel q idx x y
  let (root,tail) := ascend 1 (idx/4) p.hash qs
  return (root,p::tail)

/-- Both sibling leaves authenticate to the returned root through the
    updated frontier, including the second pair of each four-leaf group. -/
theorem append_pair_correct (frontier : List Quad) (i : Nat) (x y root : ByteArray)
    (path : List Quad) (h : appendPairPure frontier i x y = some (root,path)) :
    authenticate x i path = root ∧ authenticate y (i+1) path = root := by
  cases frontier with
  | nil => simp [appendPairPure, SPLIFF_TREE_DEPTH] at h
  | cons q qs =>
    simp [appendPairPure, guard] at h
    split at h
    · split at h
      · simp at h
        obtain ⟨rfl,rfl⟩ := h
        have step : (i+1)/4 = i/4 := by omega
        have a : (pairLevel q i x y).set i x = pairLevel q i x y := by
          rcases (show i%4=0 ∨ i%4=2 by omega) with t|t <;> simp [Quad.set,pairLevel,t]
        have b : (pairLevel q i x y).set (i+1) y = pairLevel q i x y := by
          rcases (show i%4=0 ∨ i%4=2 by omega) with t|t
          · simp [Quad.set,pairLevel,t,show (i+1)%4=1 by omega]
          · simp [Quad.set,pairLevel,t,show (i+1)%4=3 by omega]
        simp only [authenticate,a,b,step,ascend_correct,and_self]
      · contradiction
    · contradiction

end Tree
export Tree (appendPairPure emptyRoot)

structure Note where
  asset : Nat
  value : Nat
  pk : ByteArray
  salt : ByteArray
  deriving Inhabited

def Note.valid (n : Note) : Bool :=
  n.asset < NUM_SHIELDED_ASSETS && n.value < 2^64 && n.pk.size == 32 && n.salt.size == 32

def Note.cm (n : Note) (d : ByteArray) := noteCommit d n.asset n.value n.pk n.salt
def Note.dummyOK (n : Note) (dummy : Bool) := !dummy || n.value == 0

theorem Note.dummy_zero_only (n : Note) (h : n.dummyOK true = true) : n.value = 0 := by
  simpa [dummyOK] using h

theorem Note.dummy_iff (n : Note) (d : Bool) :
    n.dummyOK d = true ↔ (d = true → n.value = 0) := by
  cases d <;> simp [dummyOK]

/-- The summands of one folded witness entry are the signed coefficients
    selected by its row of W. Unselected columns can be omitted. -/
theorem fold_bound (xs : List Int) (length : xs.length ≤ SPLIFF_K)
    (coeff : ∀ x ∈ xs, x.natAbs ≤ SPLIFF_ALPHA_MAX) :
    xs.sum.natAbs ≤ SPLIFF_Z_MAX := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right SPLIFF_ALPHA_MAX length)
  clear length
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add (coeff x (by simp)) (ih fun y h => coeff y (by simp [h])))

namespace Amounts

theorem add66_no_wrap {x y z : Nat} (a : x < 2^64) (b : y < 2^64) (c : z < 2^64) :
    (x+y+z)%2^66 = x+y+z := Nat.mod_eq_of_lt (by omega)

theorem mul64x64_no_wrap {x y : Nat} (a : x < 2^64) (b : y < 2^64) :
    (x*y)%2^128 = x*y := by
  apply Nat.mod_eq_of_lt
  have := Nat.mul_le_mul (show x ≤ 2^64-1 by omega) (show y ≤ 2^64-1 by omega)
  omega

def compare64 (x y : Nat) := decide (2^64 ≤ 2^64+x-y)

theorem compare64_iff (x y : Nat) : compare64 x y = true ↔ y ≤ x := by
  simp [compare64]; omega

def total (asset : Nat) (xs : List Note) :=
  (xs.map fun n => if n.asset == asset then n.value else 0).sum

theorem total_cons (asset : Nat) (n : Note) (xs : List Note) :
    total asset (n::xs) =
      if n.asset = asset then n.value + total asset xs else total asset xs := by
  by_cases h : n.asset = asset <;> simp [total, h]

def balanced (xs ys : List Note) :=
  (List.range NUM_SHIELDED_ASSETS).all fun k => total k xs == total k ys

theorem asset_conservation_sound {xs ys : List Note} (h : balanced xs ys = true)
    (k : Nat) (hk : k < NUM_SHIELDED_ASSETS) : total k xs = total k ys := by
  simp [balanced] at h
  exact h k hk
end Amounts

namespace Policy
open SecretLut2D

def band (p lo hi : Nat) := Amounts.compare64 p lo && Amounts.compare64 hi p

theorem limit_band_iff (p lo hi : Nat) : band p lo hi = true ↔ lo ≤ p ∧ p ≤ hi := by
  simp [band, Amounts.compare64_iff]

def oco (b : Nat) (first second : Bool) := (b == 0 && first) || (b == 1 && second)

theorem oco_disjunction_iff (b : Nat) (a c : Bool) :
    oco b a c = true ↔ (b = 0 ∧ a = true) ∨ (b = 1 ∧ c = true) := by simp [oco]

def dca (remaining slice next : Nat) := 0 < slice && slice ≤ remaining && next == remaining-slice

theorem dca_remaining_exact {r s n : Nat} (h : dca r s n = true) :
    0 < s ∧ n+s = r ∧ n < r := by simp [dca] at h; omega

def confidence (p c bps : Nat) := 0 < p && c*10000 ≤ p*bps

theorem confidence_bps_iff (p c bps : Nat) :
    confidence p c bps = true ↔ 0 < p ∧ c ≤ p*bps/10000 := by
  simp [confidence]; omega

def slippage (p sold received bps : Nat) :=
  bps ≤ 10000 && sold*p*(10000-bps) ≤ received*1000000*10000

theorem slippage_e6_iff (p sold received bps : Nat) :
    slippage p sold received bps = true ↔
    bps ≤ 10000 ∧ (sold*p*(10000-bps)+9999999999)/10000000000 ≤ received := by
  simp [slippage]; omega

def regimeIdx (slot price conf : Nat) :=
  ((slot/9000)%16)*16 + min 15 ((conf*10000+price-1)/price)

def bit (table : ByteArray) (i : Nat) := (table[i/8]!.toNat >>> (i%8)) % 2

theorem regime_2dlut_sound (hi lo y : Nat) (t : Nat → Nat → Nat) (u v s : Nat → Nat)
    (ub : ∀ i, i < 16 → IsBit (u i)) (vb : ∀ i, i < 16 → IsBit (v i))
    (ur : finSum 16 u = 1 ∧ finIdxSum 16 u = hi) (vr : finSum 16 v = 1 ∧ finIdxSum 16 v = lo)
    (fetch : ∀ j, j < 16 → s j = finSum 16 (fun i => u i * t i j))
    (sel : y = finSum 16 (fun j => s j * v j)) :
    hi < 16 ∧ lo < 16 ∧ y = t hi lo :=
  secret_2dlut_sound 16 16 hi lo y t u v s ub vb ur vr fetch sel

theorem regime_2dlut_complete (hi lo : Nat) (t : Nat → Nat → Nat)
    (bt : ∀ i j, i < 16 → j < 16 → IsBit (t i j)) (hu : hi < 16) (hv : lo < 16) :
    IsBit (t hi lo) ∧ t hi lo = finSum 16 (fun j => t hi j * (if j = lo then 1 else 0)) := by
  have h := secret_2dlut_complete 16 16 hi lo t bt hu hv
  exact ⟨h.2.2.2.1,h.2.2.2.2.2.2.2⟩
end Policy

end Smashies.Spliff
