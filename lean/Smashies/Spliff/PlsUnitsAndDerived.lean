-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffOpening
import Smashies.Spliff.PublicWiringBridge
import Smashies.Protocol.Paymaster
import Smashies.Protocol.EpochRollover
import Smashies.Protocol.EpochPir
import Smashies.Protocol.DiversifiedStealth

namespace Smashies.PlsUnitsAndDerived
open SpliffAbi Spliff PublicWiringBridge


def parentBytes := 1 + SPLIFF_TREE_ARITY * 32

/-- Each level appends a domain byte and four digests to the hash input. -/
def appendCost (base n : Nat) :=
  (List.range n).foldl (fun cost _ => cost + (85 + parentBytes / 2)) base

theorem append_pair_syscall_cu_budget_exact :
    parentBytes = 129 ∧ (∀ base n, appendCost base n = base + n * (85 + 129/2)) ∧
    appendCost 531 SPLIFF_TREE_DEPTH = 2915 ∧ appendCost 531 SPLIFF_TREE_DEPTH < 3500 := by
  refine ⟨rfl, ?_, by decide, by decide⟩
  intro base n
  induction n with
  | zero => simp [appendCost]
  | succ n ih =>
    unfold appendCost at *
    rw [List.range_succ, List.foldl_append, ih, Nat.succ_mul, ← Nat.add_assoc]
    rfl

structure Balance where
  reserve : Int
  notes : Int
  locked : Int

def Balance.surplus (b : Balance) := b.reserve - (b.notes + b.locked)

structure Flow where
  spent : Int
  deposit : Int
  issue : Int
  created : Int
  withdrawal : Int
  burn : Int
  lockDelta : Int

def Flow.matches (f : Flow) (a : Nat) (x y : Balance) : Prop :=
  f.spent + f.deposit + f.issue = f.created + f.withdrawal + f.burn + f.lockDelta ∧
  (a ≤ ASSET_MINT_B → f.issue = 0 ∧ f.burn = 0) ∧
  y.reserve - x.reserve = f.deposit - f.withdrawal ∧
  y.notes - x.notes = f.created - f.spent ∧ y.locked - x.locked = f.lockDelta

theorem external_mint_surplus_invariant_across_flow
    (state : Nat → Nat → Balance) (flow : Nat → Nat → Flow) (n a : Nat)
    (mint : a = ASSET_MINT_A ∨ a = ASSET_MINT_B)
    (steps : ∀ i < n, (flow i a).matches a (state i a) (state (i+1) a)) :
    (state n a).surplus = (state 0 a).surplus := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih (fun i hi => steps i (by omega))]
    obtain ⟨hf, he, hr, hn, hl⟩ := steps n (by omega)
    obtain ⟨hi, hb⟩ := he (by rcases mint with rfl | rfl <;> decide)
    unfold Balance.surplus
    omega

/-- The quote is in millionths of B per A. Selling B reverses the price factors. -/
theorem zero_rug_order_fill_guarantees (s : SpliffStatement) (w : Witness)
    (ok : checkWitness s w = true) (act : s.action = ACT_FILL_ORDER) :
    w.out0.pk = w.terms.inbox ∧ w.out0.asset = 1 - s.asset ∧
    w.out0.value = w.received ∧ w.received ≥ w.terms.minOut ∧
    w.sold ≤ w.terms.locked ∧
    w.terms.permits (s.branch%128) s.priceE6 s.confE6 s.slot = true ∧
    (if s.asset = 0 then Policy.slippage s.priceE6 (w.sold*w.scaleA) (w.received*w.scaleB) w.terms.slipBps = true
     else w.sold * w.scaleB * 1000000 * (10000 - w.terms.slipBps) ≤ w.received * w.scaleA * s.priceE6 * 10000) := by
  have h := (Bool.and_eq_true _ _ |>.mp ok).2
  simp +ground only [Witness.predicate, act, ACT_FILL_ORDER, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, pk⟩, asset⟩, value⟩, _⟩, _⟩, terms⟩, _⟩ := h.1
  refine ⟨pk, asset, value, ?_⟩
  split at terms
  · rename_i ha
    simp only [Terms.eligible, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at terms
    obtain ⟨⟨⟨⟨⟨perm, _⟩, minOut⟩, slip⟩, locked⟩, qty⟩ := terms
    rw [ite_eq_left ha]
    refine ⟨minOut, ?_, perm, slip⟩
    split at qty <;> omega
  · rename_i ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at terms
    obtain ⟨⟨⟨⟨⟨⟨perm, _⟩, minOut⟩, qty⟩, locked⟩, _⟩, slip⟩ := terms
    rw [ite_eq_right ha]
    exact ⟨minOut, by omega, perm, slip⟩

theorem epoch_pir_uncompressed_wire_bytes_exact :
    EpochPir.shardSize = 1568 ∧ EpochPir.shardSize * (SPLIFF_RING_DEG + 1) * 4 = 1611904 := by
  decide

/-- Registering an address adds a public entry and preserves the viewing key. -/
def register (acc : Stealth.ViewingKey × List Stealth.Address) (d : Stealth.Diversifier) :=
  (acc.1, Stealth.address acc.1 d :: acc.2)

/-- The receive path tests a single reconstructed address, irrespective of registry size. -/
theorem stealth_decaps_o1_diversifier_invariant (sk : Stealth.ViewingKey)
    (ct : Stealth.Ciphertext) (ds : List Stealth.Diversifier) (book : List Stealth.Address) :
    let after := ds.foldl register (sk, book)
    after.2.length = book.length + ds.length ∧
    Stealth.decapsulate after.1 ct = Stealth.decapsulate sk ct ∧
    ∀ m d, Stealth.decapsulate after.1 ct = some (m,d) →
      d = Stealth.mask (Stealth.decode sk ct) ct.masked ∧
      Stealth.encapsulate (Stealth.address sk d) m = ct := by
  have aux : ∀ b : List Stealth.Address, (ds.foldl register (sk, b)).1 = sk ∧
      (ds.foldl register (sk, b)).2.length = b.length + ds.length := by
    induction ds with
    | nil => intro b; exact ⟨rfl, rfl⟩
    | cons d ds ih =>
      intro b
      obtain ⟨hk, hl⟩ := ih (Stealth.address sk d :: b)
      exact ⟨hk, hl.trans (by simp only [List.length_cons]; omega)⟩
  dsimp only
  rw [(aux book).1]
  refine ⟨(aux book).2, rfl, ?_⟩
  intro m d h
  simp only [Stealth.decapsulate, Ring256.table_eq] at h
  split at h
  · rename_i test
    simp only [Bool.and_eq_true, decide_eq_true_eq] at test
    cases h
    exact ⟨rfl, test.2⟩
  · cases h

theorem splf_frame_kib_ratio_exact :
    Wire.size = 40520 ∧ 128 * Wire.size = 5065 * 1024 ∧ Wire.size < 40 * 1024 := by decide

theorem projection_subtract (z y c b : Nat)
    (h : z % P_LS = (y + c*b) % P_LS) :
    (z + P_LS - c*b % P_LS) % P_LS = y % P_LS := by
  unfold P_LS at *
  omega

theorem ring_projection_cancels_secret_exact (stmt p : ByteArray) (c z y : Array Nat)
    (h : ∀ j < SPLIFF_RING_DEG, bridgeEval z j % P_LS =
      (bridgeEval y j + c[j]! * target (bridgeHash stmt p) p (j/32)) % P_LS) :
    ∀ j < SPLIFF_RING_DEG, (recoverRing stmt p c z)[j]! = bridgeEval y j % P_LS := by
  intro j hj
  rw [recoverRing_get stmt p c z j hj]
  exact projection_subtract _ _ _ _ (h j hj)

/-- Fixed-width sections in the order used by the single-instruction serializer. -/
def v1Bytes (keys indices payload signatures : Nat) :=
  [4, 4, 32, 2, 32 * keys, 4, 4, 2, 2, indices, payload, 64 * signatures].sum

theorem v1_bytes_formula (n m b s : Nat) :
    v1Bytes n m b s = 42 + 32*n + 8 + 4 + m + b + 64*s := by
  simp only [v1Bytes, List.sum_cons, List.sum_nil]
  omega

def upload (n signatures : Nat) := v1Bytes 4 3 (2+4+4+n) signatures

def limitPlan : List (Nat × Nat) :=
  [(1, v1Bytes 3 2 (4+8+8+32) 2), (1, upload 3700 2), (9, upload 3700 1),
   (1, upload (Wire.size - 10*3700) 1), (1, v1Bytes 3 2 1 1),
   (1, v1Bytes 6 5 (1+SPLIFF_STATEMENT_BYTES) 1), (8, v1Bytes 5 4 1 1),
   (4, v1Bytes 5 4 1 1), (1, v1Bytes 11 10 (1+32) 1)]

def planTotals (xs : List (Nat × Nat)) := xs.map (fun (n,b) => n*b)

theorem staged_verification_scratch_and_v1_packet_plan_exact :
    limitPlan = [(1,332),(1,4023),(9,3959),(1,3779),(1,217),(1,604),(8,283),(4,283),(1,513)] ∧
    planTotals limitPlan = [332,4023,35631,3779,217,604,2264,1132,513] ∧
    (limitPlan.map Prod.fst).sum = 27 ∧ (planTotals limitPlan).sum = 48495 ∧
    (∀ row ∈ limitPlan, row.2 ≤ 4096) ∧
    (Wire.size + 3699) / 3700 = 11 ∧ 3700*10 + 3520 = Wire.size ∧
    SpliffPages.workOff = Layout.SCRATCH_HEADER_LEN + Wire.size ∧
    SpliffPages.scratchLen = 96 + Wire.size + 2048 ∧ SpliffPages.scratchLen = 42664 ∧
    SpliffPages.vkLen = 1949696 := by decide

abbrev Four := Fin 4 → Nat × Nat

def mac (x : Four) :=
  let p := fun i => (x i).1 * (x i).2
  p 0 + p 1 + p 2 + p 3

def Canonical (x : Four) := ∀ i, (x i).1 < P_LS ∧ (x i).2 < P_LS

theorem four_products_bound (x : Four) (hx : Canonical x) :
    mac x ≤ 4*(P_LS-1)^2 ∧ mac x < 2^64 := by
  have h (i : Fin 4) : (x i).1 * (x i).2 ≤ (P_LS-1)^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_sub_one_of_lt (hx i).1) (Nat.le_sub_one_of_lt (hx i).2)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have hb := slot_mac_bounds.2.1
  dsimp only [mac]
  omega

def limbSum (xs : List Four) (f : Nat → Nat) := (xs.map (fun x => f (mac x))).sum

theorem split_fold (lo hi : Nat) :
    (lo + 2^31 * hi) % P_LS = (lo + 399 * hi) % P_LS := by
  unfold P_LS
  omega

theorem simd_accumulation_exact (xs : List Four) (count : xs.length ≤ 2048)
    (hc : ∀ x ∈ xs, Canonical x) :
    let lo := limbSum xs (· % 2^31)
    let hi := limbSum xs (· / 2^31)
    lo < 2^42 ∧ hi < 2^44 ∧ lo + 399*hi < 2^53 ∧
    (xs.map mac).sum % P_LS = (lo + 399*hi) % P_LS := by
  have aux : limbSum xs (· % 2^31) ≤ xs.length * (2^31-1) ∧
      limbSum xs (· / 2^31) ≤ xs.length * (2^33-1) ∧
      (xs.map mac).sum = limbSum xs (· % 2^31) + 2^31 * limbSum xs (· / 2^31) := by
    clear count
    induction xs with
    | nil => exact ⟨by decide, by decide, by decide⟩
    | cons x xs ih =>
      have ih' := ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))
      have h := (four_products_bound x (hc x (by simp))).2
      simp only [limbSum, List.map_cons, List.sum_cons, List.length_cons] at ih' ⊢
      omega
  dsimp only
  rw [aux.2.2, split_fold]
  omega

/-- Reuse the generator certificate for 2^4 * 17 * 7895159. -/
theorem pls_prime_and_ord512_eq_32 :
    (∀ d, 2 ≤ d → d < P_LS → ¬ d ∣ P_LS) ∧
    P_LS - 1 = 2^4 * 17 * 7895159 ∧ P_LS^32 % 512 = 1 ∧
    (∀ e, 1 ≤ e → e < 32 → P_LS^e % 512 ≠ 1) := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro d hd hd' h
    have := (Nat.gcd_eq_right h).symm.trans (pls_prime d (by omega) hd')
    omega
  · intro e he he'
    exact (by decide : ∀ i : Fin 32, 1 ≤ i.val → P_LS^i.val % 512 ≠ 1) ⟨e,he'⟩ he

abbrev F := Fin P_LS
local instance : NeZero P_LS := ⟨by decide⟩
open Fin.NatCast Fin.IntCast
open Lean.Grind
/-! Each NTT coefficient sees just eight signed inputs. For each odd root the
rows below are integer multiples of that evaluation modulo P_LS. The dual
matrix times the row matrix is 2 P_LS I. For a short input, completing
squares bounds every pairwise sum and difference strictly between ±2 P_LS.
Thus at most one row can give a nonzero multiple of P_LS. An odd entry of
the dual matrix excludes a single ±P_LS, and the matrix identity finishes. -/

abbrev Oct (α : Type) := Fin 8 → α

def dot {α : Type} [Mul α] [Add α] (v x : Oct α) :=
  v 0*x 0 + v 1*x 1 + v 2*x 2 + v 3*x 3 + v 4*x 4 + v 5*x 5 + v 6*x 6 + v 7*x 7

def lin (v w : Oct Int) (a : Int) := fun i => v i + a * w i

private theorem lin_dot (v w x : Oct Int) (a : Int) :
    dot (lin v w a) x = dot v x + a * dot w x := by
  simp only [lin, dot]
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  ac_rfl

private theorem short_dot (v x : Oct Int)
    (hv : dot v v < 80000000000000000) (hx : dot x x ≤ 215) :
    -2*(P_LS : Int) < dot v x ∧ dot v x < 2*(P_LS : Int) := by
  have sq (a b : Int) : 40000000*(a*b) ≤ a*a + 400000000000000*(b*b) ∧
      -(40000000*(a*b)) ≤ a*a + 400000000000000*(b*b) := by
    have h (t : Int) : 0 ≤ t*t := by
      rcases Int.le_total 0 t with h | h
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    have h₁ := h (a - 20000000*b)
    have h₂ := h (a + 20000000*b)
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_assoc,
      Int.mul_left_comm a 20000000, Int.mul_comm b a, Int.mul_left_comm b 20000000] at h₁ h₂
    omega
  have h0 := sq (v 0) (x 0)
  have h1 := sq (v 1) (x 1)
  have h2 := sq (v 2) (x 2)
  have h3 := sq (v 3) (x 3)
  have h4 := sq (v 4) (x 4)
  have h5 := sq (v 5) (x 5)
  have h6 := sq (v 6) (x 6)
  have h7 := sq (v 7) (x 7)
  have H : 40000000 * dot v x ≤ dot v v + 400000000000000 * dot x x ∧
      -(40000000 * dot v x) ≤ dot v v + 400000000000000 * dot x x := by
    simp only [dot, Int.mul_add, Int.neg_add]
    omega
  unfold P_LS
  omega

/-- A signed permutation of the coefficients for each odd power of the root. -/
def twist (a : Array Int) (i : Nat) : Int :=
  if i % 16 < 8 then a[i%8]! else -a[i%8]!

def row (s i : Fin 8) : Oct Int := fun j =>
  twist #[24221051,-131148705,-30621088,14035790,-66166845,20921968,-33275159,-41738946]
    ((2*s.val+1)*j.val + 16 - i.val)

def dual (s k : Fin 8) : Oct Int := fun i =>
  twist #[5,3,11,-5,9,-1,7,21] (i.val + 128 - (2*s.val+1)*k.val)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem small_pairs : ∀ s i j : Fin 8, i ≠ j →
    dot (lin (row s i) (row s j) 1) (lin (row s i) (row s j) 1) < 80000000000000000 ∧
    dot (lin (row s i) (row s j) (-1)) (lin (row s i) (row s j) (-1)) < 80000000000000000 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem dual_rows : ∀ s k j : Fin 8,
    dot (dual s k) (fun i => row s i j) = if j = k then 2 * (P_LS : Int) else 0 := by
  decide +kernel

private theorem cases8 : ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by decide

private theorem dot_matrix (A : Fin 8 → Oct Int) (w x : Oct Int) :
    dot w (fun i => dot (A i) x) = dot (fun j => dot w (fun i => A i j)) x := by
  have add (v w : Oct Int) : dot (fun i => v i + w i) x = dot v x + dot w x := by
    have h := lin_dot v w x 1
    rw [show lin v w 1 = fun i => v i + w i by funext i; simp [lin], Int.one_mul] at h
    exact h
  have scale (c : Int) (v : Oct Int) : dot (fun i => c * v i) x = c * dot v x := by
    simp only [dot, Int.mul_add, Int.mul_assoc]
  conv => rhs; arg 1; ext j; unfold dot
  simp only [add, scale]
  rfl

private theorem dot_pick (k : Fin 8) (x : Oct Int) (c : Int) :
    dot (fun j => if j = k then c else 0) x = c*x k := by
  rcases cases8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp +decide [dot]

private theorem integer_certificate (s k : Fin 8) (x : Oct Int) :
    dot (dual s k) (fun i => dot (row s i) x) = 2 * (P_LS : Int) * x k := by
  rw [dot_matrix, show (fun j => dot (dual s k) (fun i => row s i j)) =
    (fun j => if j = k then 2 * (P_LS : Int) else 0) from funext (dual_rows s k), dot_pick]

private theorem odd_entry : ∀ s i : Fin 8, dual s 0 i % 2 = 1 := by decide

private theorem short_zero (s : Fin 8) (x : Oct Int) (hx : dot x x ≤ 215)
    (h : ∀ i, dot (row s i) x % (P_LS : Int) = 0) (k : Fin 8) : x k = 0 := by
  have vanish (i : Fin 8) : dot (row s i) x = 0 := by
    apply Classical.byContradiction
    intro hn
    have alone (j : Fin 8) (ne : i ≠ j) :
        dot (row s j) x = 0 ∧ (dot (row s i) x = P_LS ∨ dot (row s i) x = -(P_LS : Int)) := by
      have hp := short_dot _ x (small_pairs s i j ne).1 hx
      have hm := short_dot _ x (small_pairs s i j ne).2 hx
      rw [lin_dot] at hp hm
      have hi := h i
      have hj := h j
      unfold P_LS at *
      omega
    have eq : (fun j => dot (row s j) x) =
        (fun j => if j = i then dot (row s i) x else 0) := by
      funext j
      split
      · rw [‹j = i›]
      · exact (alone j (Ne.symm ‹j ≠ i›)).1
    have cert := integer_certificate s 0 x
    rw [eq, show ∀ a b : Oct Int, dot a b = dot b a from by
      intro a b; simp only [dot, Int.mul_comm], dot_pick] at cert
    have hv := odd_entry s i
    have hi := (alone (if i = 0 then 1 else 0) (by split <;> omega)).2
    rcases hi with hi | hi <;> rw [hi] at cert <;> unfold P_LS at cert <;> omega
  have cert := integer_certificate s k x
  rw [funext vanish] at cert
  simp only [dot, Int.mul_zero, Int.add_zero, P_LS] at cert
  omega

def roots := Array.ofFn fun i : Fin 16 => Field.modPow ZETA16 i.val P_LS

def start (a : Array Int) :=
  (Array.range 256).map fun i =>
    let k := reverse3 (i/32)
    (a.map residue)[k*32+i%32]! * roots[k]! % P_LS

def baseRow (n : Nat) : Oct F :=
  fun j => if j.val = reverse3 n then ↑(roots[reverse3 n]!) else 0

def combine (u v : Oct F) (t : F) : Oct F := fun j => u j + v j*t

def layer (h : Nat) (rows : Nat → Oct F) (n : Nat) : Oct F :=
  let j := n/(2*h)*(2*h) + n%h
  let t : F := ↑(roots[n%h*(8/h)]!)
  combine (rows j) (rows (j+h)) (if n%(2*h) < h then t else -t)

def coefficients := layer 4 (layer 2 (layer 1 baseRow))

def block (a : Array Int) (k : Nat) : Oct Int := fun j => a[32*j.val+k]!

def fp (x : Oct Int) : Oct F := fun i => ↑(x i)

private theorem combine_dot (u v x : Oct F) (t : F) :
    dot (combine u v t) x = dot u x + dot v x * t := by
  simp only [dot, combine]
  grind only

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem weight_check : ∀ s j : Fin 8,
    coefficients s.val j = (↑(slotRoot s.val) : F)^j.val := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem row_check : ∀ s i j : Fin 8,
    (↑(row s i j) : F) = (↑(slotRoot s.val) : F)^j.val * (↑(row s i 0) : F) := by decide +kernel

private theorem dot_mod (s : Fin 8) (x : Oct Int) (h : dot (coefficients s.val) (fp x) = 0)
    (i : Fin 8) : dot (row s i) x % (P_LS : Int) = 0 := by
  have eq : fp (row s i) = combine (fun _ => 0) (coefficients s.val) (↑(row s i 0)) := by
    funext j
    simp only [fp, combine, weight_check, row_check s i j, Semiring.add_comm (0 : F), Semiring.add_zero]
  have hz : (↑(dot (row s i) x) : F) = 0 := by
    have e : (↑(dot (row s i) x) : F) = dot (fp (row s i)) (fp x) := by
      simp only [dot, fp, Ring.intCast_mul, Ring.intCast_add]
    rw [e, eq, combine_dot, h]
    simp only [dot, Semiring.zero_mul, Semiring.add_zero]
  have hz' := congrArg Fin.val hz
  rw [Lean.Grind.Fin.val_intCast] at hz'
  change _ = 0 at hz'
  have := Int.emod_nonneg (dot (row s i) x) (show (P_LS : Int) ≠ 0 by decide)
  omega

def Represents (a : Array Int) (k : Nat) (v : Array Nat) (r : Nat → Oct F) : Prop :=
  ∀ n < 8, v[32*n+k]! = (dot (r n) (fp (block a k))).val

private theorem start_spec (a : Array Int) (sz : a.size = 256) (k : Nat) (hk : k < 32) :
    Represents a k (start a) baseRow := by
  intro n hn
  have h : reverse3 n < 8 := by unfold reverse3; omega
  have e : dot (baseRow n) (fp (block a k)) =
      (↑(roots[reverse3 n]!) : F) * ↑(a[32 * reverse3 n + k]!) := by
    unfold baseRow
    have u : ∀ m : Nat, m < 8 → m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by
      intro m hm; omega
    rcases u _ h with u|u|u|u|u|u|u|u <;> rw [u] <;>
      simp +decide [dot, fp, block, Semiring.zero_mul, Semiring.add_zero, Semiring.add_comm (0 : F)] <;> rfl
  rw [e, CommSemiring.mul_comm (α := F), Fin.val_mul, Lean.Grind.Fin.val_intCast,
    Lean.Grind.Fin.val_natCast, Nat.mul_mod_mod]
  have hk' : 32*n+k < 256 := by omega
  unfold start
  rw [getElem!_pos _ _ (by simpa using hk'), Array.getElem_map, Array.getElem_range]
  simp only [show (32*n+k)/32 = n by omega, show (32*n+k)%32 = k by omega]
  rw [Nat.mul_comm (reverse3 n), getElem!_pos (a.map residue) _ (by rw [Array.size_map, sz]; omega),
    Array.getElem_map, getElem!_pos a _ (by omega)]
  rfl

private theorem layer_spec {a : Array Int} {k : Nat} (hk : k < 32)
    (h : Nat) (hh : h = 1 ∨ h = 2 ∨ h = 4) {v : Array Nat} {r : Nat → Oct F}
    (hv : Represents a k v r) : Represents a k (butterflies roots h v) (layer h r) := by
  intro n hn
  let j := n/(2*h)*(2*h) + n%h
  have hj : j+h < 8 := by unfold j; rcases hh with rfl|rfl|rfl <;> omega
  have hj' : (32*n+k)/(64*h)*(64*h)+(32*n+k)%(32*h) = 32*j+k := by
    unfold j; rcases hh with rfl|rfl|rfl <;> omega
  have ht : (32*n+k)%(32*h)/32 = n%h := by rcases hh with rfl|rfl|rfl <;> omega
  have hi : (32*n+k)%(64*h) < 32*h ↔ n%(2*h) < h := by rcases hh with rfl|rfl|rfl <;> omega
  rw [butterflies_get _ _ _ _ (by omega)]
  dsimp only [layer]
  rw [hj', ht, show 32*j+k+32*h = 32*(j+h)+k by omega, hv j (by omega), hv (j+h) hj,
    combine_dot]
  simp only [hi, j]
  split
  · rw [Fin.val_add, Fin.val_mul, Lean.Grind.Fin.val_natCast, Nat.mul_mod_mod]
  · rw [Ring.mul_neg, ← Ring.sub_eq_add_neg, Fin.val_sub, Fin.val_mul, Lean.Grind.Fin.val_natCast,
        Nat.mul_mod_mod]
    have := Nat.mod_lt ((dot (r (j+h)) (fp (block a k))).val * roots[n%h*(8/h)]!) (by decide : 0 < P_LS)
    unfold j at this
    congr 1
    omega

theorem forward_slot (a : Array Int) (sz : a.size = 256) (s : Fin 8) (k : Fin 32) :
    toSlotRing (transform a) s k = (dot (coefficients s.val) (fp (block a k.val))).val := by
  have e : transform a = ntt (a.map residue) := by
    rw [transform, sz, show Array.range (256/256) = #[0] by decide +kernel]
    simp [Array.flatMap]
    rw [Array.extract_eq_self_of_le (by simp only [Array.size_map, sz, Nat.le_refl])]
    exact Array.empty_append
  rw [e, ntt_forward _ (by rw [Array.size_map, sz])]
  have hv := layer_spec k.isLt 4 (.inr (.inr rfl))
    (layer_spec k.isLt 2 (.inr (.inl rfl)) (layer_spec k.isLt 1 (.inl rfl) (start_spec a sz k k.isLt)))
  change (butterflies roots 4 (butterflies roots 2 (butterflies roots 1 (start a))))[32*s.val+k.val]! % P_LS = _
  rw [hv s s.isLt, Nat.mod_eq_of_lt (Fin.isLt _)]
  rfl

def energy (a : Array Int) (i : Nat) := sqSum (a.extract 0 i)

private theorem energy_step (a : Array Int) (i : Nat) (hi : i < a.size) :
    energy a (i+1) = energy a i + a[i]!.natAbs ^ 2 := by
  unfold energy
  rw [Array.extract_succ_right (by omega) hi, sqSum_push, getElem!_pos a i hi]

private theorem energy_mono (a : Array Int) {i j : Nat} (h : i ≤ j) (hj : j ≤ a.size) :
    energy a i ≤ energy a j := by
  induction j with
  | zero => have : i = 0 := by omega
            rw [this]; exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · exact he ▸ Nat.le_refl _
    · rw [energy_step a j (by omega)]
      exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_add_right _ _)

private theorem block_energy (a : Array Int) (sz : a.size = 256) (k : Fin 32) :
    dot (block a k) (block a k) ≤ (sqSum a : Int) := by
  have step (i : Nat) (hi : i < 8) :
      (energy a (32*i) : Int) + a[32*i+k.val]! * a[32*i+k.val]! ≤ (energy a (32*(i+1)) : Int) := by
    have l := energy_mono a (i := 32*i) (j := 32*i+k.val) (by omega) (by omega)
    have r := energy_mono a (i := 32*i+k.val+1) (j := 32*(i+1)) (by omega) (by omega)
    rw [energy_step a _ (by omega), Nat.pow_two] at r
    rw [← Int.natAbs_mul_self]
    omega
  have e0 := step 0 (by decide)
  have e1 := step 1 (by decide)
  have e2 := step 2 (by decide)
  have e3 := step 3 (by decide)
  have e4 := step 4 (by decide)
  have e5 := step 5 (by decide)
  have e6 := step 6 (by decide)
  have e7 := step 7 (by decide)
  have fin : energy a (32*(7+1)) = sqSum a := by
    unfold energy; rw [Array.extract_eq_self_of_le (by omega)]
  rw [fin] at e7
  simp only [Nat.reduceAdd] at e0 e1 e2 e3 e4 e5 e6
  change a[32*0+k.val]! * a[32*0+k.val]! +
    a[32*1+k.val]! * a[32*1+k.val]! +
    a[32*2+k.val]! * a[32*2+k.val]! +
    a[32*3+k.val]! * a[32*3+k.val]! +
    a[32*4+k.val]! * a[32*4+k.val]! +
    a[32*5+k.val]! * a[32*5+k.val]! +
    a[32*6+k.val]! * a[32*6+k.val]! +
    a[32*7+k.val]! * a[32*7+k.val]! ≤ _
  omega

private theorem nonzero_block (a : Array Int) (sz : a.size = 256)
    (nz : ∃ j < 256, a[j]! ≠ 0) (small : ∀ k : Fin 32, dot (block a k) (block a k) ≤ 215) (s : Fin 8) :
    ∃ k, toSlotRing (transform a) s k ≠ 0 := by
  obtain ⟨j, hj, hv⟩ := nz
  let k : Fin 32 := ⟨j%32, by omega⟩
  refine ⟨k, ?_⟩
  rw [forward_slot a sz]
  intro h
  have zero : dot (coefficients s.val) (fp (block a k)) = 0 := Fin.ext h
  have e := short_zero s (block a k) (small k)
    (dot_mod s _ zero) ⟨j/32, by omega⟩
  change a[32*(j/32)+j%32]! = 0 at e
  rw [Nat.div_add_mod] at e
  exact hv e

theorem nonzero_short_poly_in_all_pls_slots (a : Array Int) (sz : a.size = 256)
    (nz : ∃ j < 256, a[j]! ≠ 0) (small : sqSum a ≤ 215) (s : Fin 8) :
    ∃ k, toSlotRing (transform a) s k ≠ 0 := by
  apply nonzero_block a sz nz _ s
  intro k
  exact Int.le_trans (block_energy a sz k) (by omega)

def weight (a : Array Int) (n : Nat) :=
  (List.range n).foldl (fun total i => total + if a[i]! = 0 then 0 else 1) 0

theorem weight_succ (a : Array Int) (i : Nat) :
    weight a (i+1) = weight a i + if a[i]! = 0 then 0 else 1 := by
  unfold weight
  rw [List.range_succ, List.foldl_append]
  rfl

def Ternary (a : Array Int) :=
  a.size = SPLIFF_RING_DEG ∧ (∀ i < SPLIFF_RING_DEG, a[i]!.natAbs ≤ 1) ∧
    weight a SPLIFF_RING_DEG ≤ SPLIFF_CHAL_WEIGHT

theorem challenge_difference (a b : Array Int) (ha : Ternary a) (hb : Ternary b) (ne : a ≠ b) :
    (vecSubInt a b).size = 256 ∧ (∃ j < 256, (vecSubInt a b)[j]! ≠ 0) ∧
    0 < sqSum (vecSubInt a b) ∧ sqSum (vecSubInt a b) ≤ 92 := by
  obtain ⟨sa, ta, wa⟩ := ha
  obtain ⟨sb, tb, wb⟩ := hb
  unfold SPLIFF_RING_DEG SPLIFF_CHAL_WEIGHT at *
  let c := vecSubInt a b
  have sz : c.size = 256 := by simp [c, vecSubInt, sa]
  have get (i : Nat) (hi : i < 256) : c[i]! = a[i]! - b[i]! := by
    rw [getElem!_pos _ _ (by omega)]
    simp only [c, vecSubInt, Array.getElem_map, Array.getElem_range]
  have nz : ∃ j < 256, c[j]! ≠ 0 := by
    apply Classical.byContradiction
    intro h
    apply ne
    apply Array.ext (by omega)
    intro i hi hj
    have ce : c[i]! = 0 := Classical.byContradiction fun hn => h ⟨i, by omega, hn⟩
    rw [get i (by omega), getElem!_pos a i hi, getElem!_pos b i hj] at ce
    omega
  have step (i : Nat) (hi : i ≤ 256) : energy c i ≤ 2*(weight a i + weight b i) := by
    induction i with
    | zero => simp [energy, weight, sqSum]
    | succ i ih =>
      have h := ih (by omega)
      have unit : ∀ x y : Int, x.natAbs ≤ 1 → y.natAbs ≤ 1 →
          (x-y).natAbs^2 ≤ 2*((if x = 0 then 0 else 1) + (if y = 0 then 0 else 1)) := by
        intro x y hx hy
        rcases show x = -1 ∨ x = 0 ∨ x = 1 by omega with rfl|rfl|rfl <;>
          rcases show y = -1 ∨ y = 0 ∨ y = 1 by omega with rfl|rfl|rfl <;> decide
      have u := unit _ _ (ta i hi) (tb i hi)
      rw [energy_step c i (by omega), get i hi, weight_succ, weight_succ]
      omega
  refine ⟨sz, nz, ?_, ?_⟩
  · obtain ⟨i, hi, h⟩ := nz
    have hle := energy_mono c (i := i+1) (j := c.size) (by omega) (Nat.le_refl _)
    rw [energy_step c i (by omega), show energy c c.size = sqSum c by
      unfold energy; rw [Array.extract_size]] at hle
    have hp := Nat.pow_pos (n := 2) (show 0 < c[i]!.natAbs by omega)
    change 0 < sqSum c
    omega
  · have h := step 256 (Nat.le_refl _)
    unfold energy at h
    rw [Array.extract_eq_self_of_le (Nat.le_of_eq sz)] at h
    change sqSum c ≤ 92
    omega
/-! In the subring supported on exponents divisible by d, write a = u + t v
where t = X^d and u and v have stride 2d. At each step neither t nor -t
is a square. The norm u² - t² v² is therefore nonzero for nonzero a and
multiplying its inverse by u - t v gives the required inverse of a. -/

/-- Canonical representatives for the executable degree-32 product. -/
structure R (s : Fin 8) where
  atF : Fin 32 → F

namespace R
variable {s : Fin 8}

def out (a : R s) : SlotPoly := fun i => (a.atF i).val
def read (s : Fin 8) (a : SlotPoly) : R s := ⟨fun i => ↑(a i)⟩

theorem ext {a b : R s} (h : ∀ i, a.atF i = b.atF i) : a = b := by
  cases a; cases b; exact congrArg R.mk (funext h)

theorem out_inj {a b : R s} (h : a.out = b.out) : a = b :=
  ext fun i => Fin.ext (congrFun h i)

def constant (x : F) : R s := ⟨fun i => if i.val = 0 then x else 0⟩

instance : NatCast (R s) := ⟨fun n => constant ↑n⟩
instance : IntCast (R s) := ⟨fun n => constant ↑n⟩
instance (n : Nat) : OfNat (R s) n := ⟨constant (OfNat.ofNat n)⟩
instance : Add (R s) := ⟨fun a b => ⟨fun i => a.atF i + b.atF i⟩⟩
instance : Neg (R s) := ⟨fun a => ⟨fun i => -a.atF i⟩⟩
instance : Sub (R s) := ⟨fun a b => a + -b⟩
instance : Mul (R s) := ⟨fun a b =>
  ⟨fun i => ⟨slotMul s a.out b.out i, Nat.mod_lt _ (by decide)⟩⟩⟩

theorem at_zero (i : Fin 32) : (0 : R s).atF i = 0 := by
  change (if i.val = 0 then (0 : F) else 0) = 0
  simp

theorem out_one : (1 : R s).out = slotOne := by
  funext i
  change (if i.val = 0 then (1 : F) else 0).val = if i.val = 0 then 1 else 0
  split <;> rfl

theorem out_mul (a b : R s) : (a*b).out = slotMul s a.out b.out := rfl
theorem out_add (a b : R s) : (a+b).out = slotAdd a.out b.out := rfl
theorem at_add (a b : R s) (i : Fin 32) : (a+b).atF i = a.atF i + b.atF i := rfl
theorem at_neg (a : R s) (i : Fin 32) : (-a).atF i = -a.atF i := rfl

private theorem comm (a b : R s) : a*b = b*a := out_inj (slotMul_comm _ _ _)
private theorem dist (a b c : R s) : a*(b+c) = a*b+a*c := out_inj (slotMul_add_right _ _ _ _)
private theorem cancel (a b c : F) (h : a + c = b + c) : a = b := by
  have := congrArg (fun z => z + -c) h
  simp only [Semiring.add_assoc, Semiring.add_comm c (-c), Ring.neg_add_cancel, Semiring.add_zero] at this
  exact this

private theorem times_zero (a : R s) : a * 0 = 0 := by
  have e := dist a 0 0
  have h : (0 : R s)+0 = 0 := ext fun i => by rw [at_add, at_zero, Semiring.add_zero]
  rw [h] at e
  apply ext
  intro i
  have eq := congrArg (fun z => atF z i) e
  change (a*0).atF i = (a*0).atF i + (a*0).atF i at eq
  rw [at_zero]
  exact cancel _ _ ((a*0).atF i)
    (eq.symm.trans (by rw [Semiring.add_comm, Semiring.add_zero]))

private theorem neg_times (a b : R s) : -a * b = -(a*b) := by
  have e := dist b (-a) a
  have h : -a+a = 0 := ext fun i => by rw [at_add, at_neg, at_zero, Ring.neg_add_cancel]
  rw [h, times_zero, comm b (-a), comm b a] at e
  apply ext
  intro i
  have he : (0 : R s).atF i = (-a*b + a*b).atF i := congrArg (fun z => atF z i) e
  rw [at_zero, at_add] at he
  rw [at_neg]
  exact cancel _ _ ((a*b).atF i) (he.symm.trans (Ring.neg_add_cancel _).symm)

def power (a : R s) (n : Nat) : R s :=
  (List.range n).foldl (fun acc _ => acc * a) 1

private theorem power_succ (a : R s) (n : Nat) : power a (n+1) = power a n * a := by
  unfold power
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem one_times (a : R s) : 1*a = a := by
  apply out_inj
  rw [out_mul, out_one, slotMul_one_left]
  exact funext fun i => Nat.mod_eq_of_lt (a.atF i).isLt

instance : CommRing (R s) where
  nsmul := ⟨fun n a => (n : R s) * a⟩
  zsmul := ⟨fun n a => (n : R s) * a⟩
  npow := ⟨power⟩
  add_zero a := ext fun i => by rw [at_add, at_zero, Semiring.add_zero]
  add_comm a b := ext fun i => Semiring.add_comm (a.atF i) (b.atF i)
  add_assoc a b c := ext fun i => Semiring.add_assoc (a.atF i) (b.atF i) (c.atF i)
  neg_add_cancel a := ext fun i => by rw [at_add, at_neg, at_zero, Ring.neg_add_cancel]
  mul_assoc a b c := out_inj (slotMul_assoc _ _ _ _)
  mul_comm := comm
  mul_one a := (comm _ _).trans (one_times a)
  one_mul := one_times
  right_distrib a b c := out_inj (slotMul_add_left _ _ _ _)
  mul_zero := times_zero
  left_distrib := dist
  zero_mul a := by rw [comm, times_zero]
  pow_zero _ := rfl
  pow_succ := power_succ
  sub_eq_add_neg _ _ := rfl
  ofNat_succ n := by
    apply ext
    intro i
    change (constant (s:=s) (OfNat.ofNat (n+1))).atF i =
      (constant (s:=s) (OfNat.ofNat n)).atF i + (constant (s:=s) 1).atF i
    simp only [constant]; split
    · exact Semiring.ofNat_succ _
    · exact (Semiring.add_zero _).symm
  intCast_neg n := by
    apply ext
    intro i
    change (constant (s:=s) (↑(-n))).atF i = -(constant (s:=s) (↑n)).atF i
    simp only [constant]; split
    · exact Ring.intCast_neg _
    · decide
  neg_zsmul n a := by
    change (constant (↑(-n)) : R s) * a = -(constant ↑n * a)
    rw [Ring.intCast_neg, ← neg_times]
    congr 1
    apply ext; intro i
    rw [at_neg]; simp only [constant]; split <;> first | rfl | decide

private def down (f : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => down f n (a + f n)

private theorem isolate (f : Nat → Nat) (k : Nat)
    (hf : ∀ j < 32, j ≠ k → f j = 0) :
    sumRange 32 f = if k < 32 then f k else 0 := by
  have h (n : Nat) (hn : n ≤ 32) (a : Nat) : down f n a = a + if k < n then f k else 0 := by
    induction n generalizing a with
    | zero => simp [down]
    | succ n ih =>
      rw [down, ih (by omega)]
      by_cases he : n = k
      · subst n; simp
      · rw [hf n (by omega) he]
        split <;> split <;> omega
  exact (h 32 (Nat.le_refl _) 0).trans (Nat.zero_add _)

def monomial (d : Nat) (x : F) : R s := ⟨fun i => if i.val = d then x else 0⟩

theorem monomial_mul (d : Nat) (hd : d < 32) (x : F) (a : R s) (k : Fin 32) :
    (monomial d x * a).out k = (x.val * slotShift (slotRoot s.val) a.out d k.val) % P_LS := by
  rw [out_mul]
  unfold slotMul slotMulRaw
  rw [isolate _ d]
  · simp only [hd, ite_true, dite_true, out, monomial]
  · intro j hj hn
    simp only [hj, dite_true, out, monomial, hn, ite_false]
    exact Nat.zero_mul _

def Supported (d : Nat) (a : R s) := ∀ i, ¬ d ∣ i.val → a.atF i = 0

theorem supported_mul {d : Nat} (hd : d ∣ 32) {a b : R s}
    (ha : Supported d a) (hb : Supported d b) : Supported d (a*b) := by
  intro k hk
  apply Fin.ext
  change slotMul s a.out b.out k = 0
  unfold slotMul slotMulRaw
  rw [isolate _ 32]
  · simp
  · intro j hj _
    rw [dite_eq_left hj]
    by_cases h : d ∣ j
    · have aux (l : Nat) (he : l ≥ j) (hl : ¬ d ∣ l) (hlt : l-j < 32) :
          b.out ⟨l-j,hlt⟩ = 0 := by
        have no : ¬ d ∣ l-j := fun hh => hl (by
          simpa only [Nat.sub_add_cancel he] using Nat.dvd_add hh h)
        exact congrArg Fin.val (hb ⟨l-j,hlt⟩ no)
      unfold slotShift
      split
      · rename_i he
        have hl : k.val-j < 32 := by omega
        rw [dite_eq_left hl, aux _ he hk hl, Nat.mul_zero]
      · have hl : 32+k.val-j < 32 := by omega
        have hn : ¬ d ∣ 32+k.val := fun h => hk ((Nat.dvd_add_iff_right hd).mpr h)
        rw [dite_eq_left hl, aux _ (by omega) hn hl, Nat.mul_zero, Nat.mul_zero]
    · have hz : a.out ⟨j,hj⟩ = 0 := congrArg Fin.val (ha ⟨j,hj⟩ h)
      rw [hz, Nat.zero_mul]

theorem supported_sub {d : Nat} {a b : R s} (ha : Supported d a) (hb : Supported d b) :
    Supported d (a-b) := by
  intro i hi
  change a.atF i + -b.atF i = 0
  rw [ha i hi, hb i hi]
  decide

def gen (s : Fin 8) (d : Nat) : R s :=
  if d < 32 then monomial d 1 else constant ↑(slotRoot s.val)

theorem supported_gen (d : Nat) : Supported d (gen s d) := by
  intro i hi
  unfold gen
  split
  · exact ite_eq_right (show i.val ≠ d by intro e; exact hi (e ▸ Nat.dvd_refl _))
  · exact ite_eq_right (show i.val ≠ 0 by intro e; exact hi (by rw [e]; exact Nat.dvd_zero _))

theorem square_gen {d : Nat} (hd : 0 < d) (h : 2*d ≤ 32) :
    gen s d * gen s d = gen s (2*d) := by
  have lt : d < 32 := by omega
  apply out_inj
  funext k
  unfold gen
  rw [ite_eq_left lt, monomial_mul _ lt, show (1 : F).val = 1 from rfl, Nat.one_mul]
  unfold slotShift
  by_cases he : d ≤ k.val
  · rw [dite_eq_left he, dite_eq_left (by omega : k.val-d < 32)]
    simp only [out, monomial, constant]
    split <;> split <;> dsimp only <;> split <;>
      first | rfl | omega
  · rw [dite_eq_right he, dite_eq_left (by omega : 32+k.val-d < 32)]
    simp only [out, monomial, constant]
    split <;> split <;> dsimp only <;> split <;>
      first | rfl | omega | (rw [show (1 : F).val = 1 from rfl, Nat.mul_one]; rfl)

def odd (d : Nat) (a : R s) : R s := ⟨fun i =>
  if 2*d ∣ i.val then if h : i.val+d < 32 then a.atF ⟨i.val+d,h⟩ else 0 else 0⟩
def even (d : Nat) (a : R s) := a - gen s d * odd d a

theorem parts {d : Nat} (hd : 0 < d) (h : 2*d ∣ 32) {a : R s} (ha : Supported d a) :
    Supported (2*d) (even d a) ∧ Supported (2*d) (odd d a) ∧
    a = even d a + gen s d * odd d a := by
  have ho : Supported (2*d) (odd d a) := by
    intro i hi
    simp only [odd, hi, ite_false]
  refine ⟨?_, ho, ?_⟩
  · have hd' := Nat.dvd_trans (Nat.dvd_mul_left d 2) h
    have hg := supported_mul hd' (supported_gen d)
      (show Supported d (odd d a) from fun i hi => ho i (fun he =>
        hi (Nat.dvd_trans (Nat.dvd_mul_left _ _) he)))
    intro i hi
    by_cases hv : d ∣ i.val
    · have lim := Nat.le_of_dvd (by decide : 0 < 32) h
      have lt : d < 32 := by omega
      have le := Nat.le_of_dvd (show 0 < i.val by
        by_cases h0 : i.val = 0
        · exact False.elim (hi (by rw [h0]; exact Nat.dvd_zero _))
        · omega) hv
      have hv' : 2*d ∣ i.val-d := by
        obtain ⟨m, hm⟩ := hv
        have hm' : m%2 ≠ 0 := by
          intro hz
          apply hi
          exact ⟨m/2, by rw [hm, Nat.mul_comm 2 d, Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hz)]⟩
        refine ⟨m/2, ?_⟩
        rw [hm, Nat.mul_comm 2 d, Nat.mul_assoc, show 2*(m/2) = m-1 by omega,
            Nat.mul_sub_left_distrib, Nat.mul_one]
      have e : (gen s d * odd d a).atF i = a.atF i := by
        apply Fin.ext
        change (gen s d * odd d a).out i = _
        rw [gen, ite_eq_left lt, monomial_mul _ lt, show (1 : F).val = 1 from rfl, Nat.one_mul,
            slotShift, dite_eq_left le, dite_eq_left (by omega : i.val-d < 32)]
        have lim' : i.val-d+d < 32 := by omega
        simp only [out, odd, hv', ite_true, lim', dite_true]
        rw [Nat.mod_eq_of_lt (Fin.isLt _)]
        congr 2
        exact Fin.ext (Nat.sub_add_cancel le)
      change a.atF i + -(gen s d * odd d a).atF i = 0
      rw [e, Semiring.add_comm, Ring.neg_add_cancel]
    · exact supported_sub ha hg i hv
  · unfold even
    rw [Ring.sub_eq_add_neg, Semiring.add_assoc, Ring.neg_add_cancel, Semiring.add_zero]

theorem const_mul (a b : F) :
    constant a * constant b = (constant (a*b) : R s) := by
  apply out_inj
  funext k
  change (monomial 0 a * constant b : R s).out k = _
  rw [monomial_mul _ (by decide), slotShift, dite_eq_left (Nat.zero_le _),
    Nat.sub_zero, dite_eq_left k.isLt]
  simp only [out, constant]
  split
  · rfl
  · exact (by simp)

private theorem fermat (x : F) (hx : x ≠ 0) : x.val^(P_LS-1) % P_LS = 1 := by
  have pos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx (Fin.ext h)
  obtain ⟨k, _, hk⟩ := pls_generator_surj pos x.isLt
  rw [← hk, Smashies.Field.pow_mod_eq, ← Nat.pow_mul, Nat.mul_comm k, Nat.pow_mul,
      ← Smashies.Field.pow_mod_eq, pow3_pls_minus_one, Nat.one_pow]
  rfl

def invertF (x : F) : F := ↑(Smashies.Field.modPow x.val (P_LS-2) P_LS)

private theorem invertF_spec (x : F) (hx : x ≠ 0) : invertF x * x = 1 := by
  apply Fin.ext
  rw [Fin.val_mul, invertF, Lean.Grind.Fin.val_natCast, Nat.mod_mul_mod,
    Smashies.Field.modPow_eq_pow_mod _ _ _ (by decide) (by decide), Nat.mod_mul_mod, ← Nat.pow_succ]
  exact fermat x hx

set_option maxRecDepth 4096 in
private theorem signs : ∀ s : Fin 8,
    Smashies.Field.modPow ((↑(slotRoot s.val) : F).val) ((P_LS-1)/2) P_LS = P_LS-1 ∧
    Smashies.Field.modPow ((-(↑(slotRoot s.val) : F)).val) ((P_LS-1)/2) P_LS = P_LS-1 := by
  decide +kernel

private theorem euler (y x : F)
    (h : Smashies.Field.modPow y.val ((P_LS-1)/2) P_LS = P_LS-1) :
    x*x ≠ y := by
  intro he
  rw [← he, Fin.val_mul, Smashies.Field.modPow_eq_pow_mod _ _ _ (by decide) (by decide),
    Smashies.Field.pow_mod_eq, ← Nat.pow_two, ← Nat.pow_mul,
    show 2*((P_LS-1)/2) = P_LS-1 from rfl] at h
  by_cases hn : x = 0
  · rw [hn, show (0 : F).val = 0 from rfl, Nat.zero_pow (by decide : 0 < P_LS-1)] at h
    contradiction
  · rw [fermat x hn] at h; contradiction

def invBase (x : R s) : R s := constant (invertF (x.atF 0))

structure Level (s : Fin 8) (d : Nat) (inv : R s → R s) : Prop where
  unit : ∀ a, Supported d a → a ≠ 0 → Supported d (inv a) ∧ inv a * a = 1
  nonsquare : ∀ a, Supported d a → a*a ≠ gen s d ∧ a*a ≠ -gen s d

theorem base_level (s : Fin 8) : Level s 32 invBase := by
  have supp (x : F) : Supported 32 (constant x : R s) := by
    intro i hi
    exact ite_eq_right (show i.val ≠ 0 by intro he; exact hi (by rw [he]; exact Nat.dvd_zero _))
  have eq (a : R s) (ha : Supported 32 a) : a = constant (a.atF 0) := by
    apply ext
    intro i
    simp only [constant]
    split
    · rename_i h; rw [show i = 0 from Fin.ext h]
    · exact ha _ (by omega)
  constructor
  · intro a ha hn
    have nz : a.atF 0 ≠ 0 := by intro he; apply hn; rw [eq a ha, he]; rfl
    refine ⟨supp _, ?_⟩
    unfold invBase
    conv => lhs; rhs; rw [eq a ha]
    rw [const_mul, invertF_spec _ nz]
    rfl
  · intro a ha
    rw [eq a ha, const_mul]
    constructor
    · intro h; exact euler _ _ (signs s).1 (congrArg (fun a : R s => a.atF 0) h)
    · intro h; exact euler _ _ (signs s).2 (congrArg (fun a : R s => a.atF 0) h)

theorem supported_add {d : Nat} {a b : R s} (ha : Supported d a) (hb : Supported d b) :
    Supported d (a+b) := by
  intro i hi
  rw [at_add, ha i hi, hb i hi, Semiring.add_zero]

theorem supported_one (d : Nat) : Supported d (1 : R s) := by
  intro i hi
  exact ite_eq_right (show i.val ≠ 0 by intro e; apply hi; rw [e]; exact Nat.dvd_zero _)

private theorem ratio {α : Type} [CommRing α] {a b r u : α}
    (h : a*a = r*(b*b)) (hi : u*b = 1) : (a*u)*(a*u) = r := by
  calc
    _ = (a*a)*(u*u) := by grind only
    _ = r*((u*b)*(u*b)) := by rw [h]; grind only
    _ = r := by rw [hi, Semiring.mul_one, Semiring.mul_one]

private theorem no_pair {d : Nat} {inv : R s → R s} (L : Level s d inv)
    (hd : d ∣ 32) {a b r : R s} (ha : Supported d a) (hb : Supported d b)
    (nr : ∀ x, Supported d x → x*x ≠ r)
    (e : a*a = r*(b*b)) : a = 0 ∧ b = 0 := by
  by_cases hz : b = 0
  · refine ⟨?_, hz⟩
    rw [hz, Semiring.mul_zero, Semiring.mul_zero] at e
    apply Classical.byContradiction
    intro h
    have he := (L.unit a ha h).2
    have hh := congrArg (fun z => inv a * z) e
    rw [← Semiring.mul_assoc, he, Semiring.one_mul, Semiring.mul_zero] at hh
    exact h hh
  · obtain ⟨hs, hi⟩ := L.unit b hb hz
    exact False.elim (nr _ (supported_mul hd ha hs) (ratio e hi))

def conjPart (d : Nat) (a : R s) := even d a - gen s d * odd d a

/-- Materialize each intermediate once before the next 32-term convolution. -/
@[noinline] def freeze (a : R s) : R s := ⟨(Vector.ofFn a.atF).get⟩

theorem freeze_eq (a : R s) : freeze a = a := by
  apply ext
  intro i
  change (Vector.ofFn a.atF)[i.val] = _
  rw [Vector.getElem_ofFn]

def liftInv (d : Nat) (inv : R s → R s) (a : R s) : R s :=
  let b := freeze (conjPart d a)
  freeze (inv (freeze (b * a)) * b)

private theorem norm_id {α : Type} [CommRing α] (a b t : α) :
    (a-t*b)*(a+t*b) = a*a - (t*t)*(b*b) := by grind only

private theorem plus_zero {α : Type} [CommRing α] {a b : α} (h : a-b = 0) : a = b := by
  rw [← Semiring.add_zero b, ← h]
  grind only

private theorem split_sq {α : Type} [CommRing α] {a b t : α}
    (h : (a+t*b)*(a+t*b) = t ∨ (a+t*b)*(a+t*b) = -t) :
    (a*a + t*t*(b*b)) + t*(a*b+a*b-1) = 0 ∨
    (a*a + t*t*(b*b)) + t*(a*b+a*b+1) = 0 := by
  rcases h with h|h
  · left; grind only
  · right; grind only

private theorem double_neg {α : Type} [CommRing α] (x : α) : - -x = x := by grind only

theorem extend_level {d : Nat} {inv : R s → R s} (hd : 0 < d) (dv : 2*d ∣ 32)
    (L : Level s (2*d) inv) : Level s d (liftInv d inv) := by
  have ds : d ∣ 32 := Nat.dvd_trans (Nat.dvd_mul_left d 2) dv
  have lower {a : R s} (h : Supported (2*d) a) : Supported d a :=
    fun i hi => h i fun he => hi (Nat.dvd_trans (Nat.dvd_mul_left d 2) he)
  have sq := square_gen (s:=s) hd (Nat.le_of_dvd (by decide) dv)
  have independent {a b : R s} (ha : Supported (2*d) a) (hb : Supported (2*d) b)
      (eq : a + gen s d * b = 0) : a = 0 := by
    have e := norm_id a b (gen s d)
    rw [eq, Semiring.mul_zero, sq] at e
    exact (no_pair L dv ha hb (fun x hx => (L.nonsquare x hx).1) (plus_zero e.symm)).1
  constructor
  · intro a ha hn
    obtain ⟨he, ho, e⟩ := parts hd dv ha
    have hc := supported_sub (lower he) (supported_mul ds (supported_gen d) (lower ho))
    have norm : conjPart d a * a =
        even d a * even d a - gen s (2*d) * (odd d a * odd d a) := by
      conv => lhs; rhs; rw [e]
      rw [conjPart, norm_id, sq]
    have nSupp : Supported (2*d) (conjPart d a * a) := by
      rw [norm]
      exact supported_sub (supported_mul dv he he) (supported_mul dv (supported_gen _) (supported_mul dv ho ho))
    have nz : conjPart d a * a ≠ 0 := by
      rw [norm]
      intro hz
      obtain ⟨ze,zo⟩ := no_pair L dv he ho (fun x hx => (L.nonsquare x hx).1) (plus_zero hz)
      exact hn (e.trans (by rw [ze, zo, Semiring.mul_zero, Semiring.add_zero]))
    obtain ⟨supp, hi⟩ := L.unit _ nSupp nz
    simp only [liftInv, freeze_eq]
    refine ⟨supported_mul ds (lower supp) hc, ?_⟩
    rw [Semiring.mul_assoc, hi]
  · intro a ha
    obtain ⟨he, ho, e⟩ := parts hd dv ha
    have no : ¬(a*a = gen s d ∨ a*a = -gen s d) := by
      intro eq
      have eq' := eq
      rw [e] at eq'
      have h := split_sq eq'
      rw [sq] at h
      have hb := supported_add (supported_mul dv he ho) (supported_mul dv he ho)
      have hE := supported_add (supported_mul dv he he)
        (supported_mul dv (supported_gen _) (supported_mul dv ho ho))
      have h0 : even d a * even d a + gen s (2*d) * (odd d a * odd d a) = 0 := by
        rcases h with h|h
        · exact independent hE (supported_sub hb (supported_one _)) h
        · exact independent hE (supported_add hb (supported_one _)) h
      have hp : even d a * even d a = -gen s (2*d) * (odd d a * odd d a) := by
        rw [Ring.neg_mul]
        exact plus_zero (by rw [Ring.sub_eq_add_neg, double_neg]; exact h0)
      obtain ⟨ze,zo⟩ := no_pair L dv he ho (fun x hx => (L.nonsquare x hx).2) hp
      rw [ze, zo, Semiring.mul_zero, Semiring.add_zero] at e
      rw [e, Semiring.mul_zero] at eq
      have hg : gen s d = 0 := by
        rcases eq with h|h
        · exact h.symm
        · have hh := congrArg Neg.neg h
          rw [double_neg] at hh
          exact hh.symm.trans (by exact (show -(0 : R s) = 0 from by
            rw [← Semiring.add_zero (-(0 : R s)), Ring.neg_add_cancel]))
      rw [hg, Semiring.mul_zero] at sq
      exact (L.nonsquare 0 (by intro i _; exact at_zero i)).1
        ((Semiring.mul_zero _).trans sq)
    exact ⟨fun h => no (.inl h), fun h => no (.inr h)⟩

/-- Invert by five relative norms and one base-field exponentiation. -/
def inverse : R s → R s :=
  liftInv 1 (liftInv 2 (liftInv 4 (liftInv 8 (liftInv 16 invBase))))

theorem field_level (s : Fin 8) : Level s 1 inverse := by
  have l16 := extend_level (d:=16) (by decide) (by decide) (base_level s)
  have l8 := extend_level (d:=8) (by decide) (by decide) l16
  have l4 := extend_level (d:=4) (by decide) (by decide) l8
  have l2 := extend_level (d:=2) (by decide) (by decide) l4
  exact extend_level (d:=1) (by decide) (by decide) l2

theorem inverse_spec (a : R s) (ha : a ≠ 0) : inverse a * a = 1 :=
  ((field_level s).unit a (fun _ hn => False.elim (hn (Nat.one_dvd _))) ha).2

end R

private theorem raw_inverse {s : Fin 8} (u : R s) (a : SlotPoly)
    (hu : u * R.read s a = 1) :
    (∀ i, u.out i < P_LS) ∧ slotMul s u.out a = slotOne := by
  have eq : slotMul s u.out (slotReduce a) = slotOne :=
    (congrArg R.out hu).trans R.out_one
  have can : slotReduce u.out = u.out := funext fun i => Nat.mod_eq_of_lt (u.atF i).isLt
  rw [← slotMul_one_left s a, ← slotMul_assoc, slotMul_comm s _ slotOne,
    slotMul_one_left, can] at eq
  exact ⟨fun i => (u.atF i).isLt, eq⟩

@[noinline] def inverseTable (s : Fin 8) (a : SlotPoly) :=
  Vector.ofFn (R.inverse (R.read s a)).out

def slotInv (s : Fin 8) (a : SlotPoly) : SlotPoly := (inverseTable s a).get

theorem slot_inverse_exact (s : Fin 8) (a : SlotPoly) (ha : ∃ i, a i % P_LS ≠ 0) :
    (∀ i, slotInv s a i < P_LS) ∧ slotMul s (slotInv s a) a = slotOne := by
  have nz : R.read s a ≠ 0 := by
    obtain ⟨i, hi⟩ := ha
    intro e
    apply hi
    change (R.read s a).out i = 0
    rw [e, R.out, R.at_zero]; rfl
  have eq : slotInv s a = (R.inverse (R.read s a)).out := by
    funext i
    change (Vector.ofFn (R.inverse (R.read s a)).out)[i.val] = _
    rw [Vector.getElem_ofFn]
  rw [eq]
  exact raw_inverse _ _ (R.inverse_spec _ nz)

def slotArray (a : Array Nat) : SlotPoly := fun i => a[i.val]!
def inverseArray (s : Fin 8) (a : Array Nat) := Array.ofFn (slotInv s (slotArray a))

theorem inverse_array_product (s : Fin 8) (a : Array Nat)
    (ha : ∃ i < 32, a[i]! % P_LS ≠ 0) :
    (inverseArray s a).size = 32 ∧ (∀ i < 32, (inverseArray s a)[i]! < P_LS) ∧
    Array.ofFn (slotMul s (slotArray a) (slotArray (inverseArray s a))) =
      #[1] ++ Array.replicate 31 0 := by
  obtain ⟨j, hj, hz⟩ := ha
  have ⟨lt, eq⟩ := slot_inverse_exact s (slotArray a) ⟨⟨j,hj⟩, hz⟩
  have he : slotArray (inverseArray s a) = slotInv s (slotArray a) := by
    funext i
    simp only [inverseArray, slotArray]
    rw [getElem!_pos _ _ (by simp [i.isLt]), Array.getElem_ofFn]
  refine ⟨by simp [inverseArray], fun i hi => ?_, ?_⟩
  · change slotArray (inverseArray s a) ⟨i,hi⟩ < P_LS
    rw [he]; apply lt
  · rw [he, slotMul_comm, eq]
    decide +kernel

def transformInverse (a : Array Int) : SlotRing :=
  fun s => slotInv s (toSlotRing (transform a) s)

theorem nonzero_short_poly_unit_in_all_pls_slots (a : Array Int) (sz : a.size = 256)
    (nz : ∃ j < 256, a[j]! ≠ 0) (small : sqSum a ≤ 215) :
    ∀ s, slotMul s (transformInverse a s) (toSlotRing (transform a) s) = slotOne := by
  intro s
  obtain ⟨k,hk⟩ := nonzero_short_poly_in_all_pls_slots a sz nz small s
  apply (slot_inverse_exact s (toSlotRing (transform a) s) ?_).2
  exact ⟨k, by unfold toSlotRing at *; rw [Nat.mod_mod]; exact hk⟩

/-- Common reconstructed commitment and two distinct bounded challenges.
    The coordinate bound concerns the numerator of the extracted opening. -/
theorem pls_unconditional_two_transcript_opening_extraction
    (A : Fin SPLIFF_KAPPA → Fin SPLIFF_LEAF_RINGS → SlotRing)
    (leaf0 : Fin SPLIFF_KAPPA → SlotRing)
    (c₁ c₂ z₁ z₂ : Array Int) (B : Nat)
    (hc₁ : Ternary c₁) (hc₂ : Ternary c₂) (hne : c₁ ≠ c₂)
    (hz₁ : z₁.size = SPLIFF_LEAF_SCALARS) (hz₂ : z₂.size = SPLIFF_LEAF_SCALARS)
    (hb₁ : ∀ i < SPLIFF_LEAF_SCALARS, z₁[i]!.natAbs ≤ B)
    (hb₂ : ∀ i < SPLIFF_LEAF_SCALARS, z₂[i]!.natAbs ≤ B)
    (same : slotRecoverT A leaf0 (toSlotRing (transform c₁)) (toSlotVec (transform z₁)) =
            slotRecoverT A leaf0 (toSlotRing (transform c₂)) (toSlotVec (transform z₂))) :
    let diff := vecSubInt c₁ c₂
    let extracted := slotScaleVec (transformInverse diff) (toSlotVec (transform (vecSubInt z₁ z₂)))
    (∀ r s, slotMatVec A extracted r s = slotReduce (leaf0 r s)) ∧
    (∀ i < SPLIFF_LEAF_SCALARS, (vecSubInt z₁ z₂)[i]!.natAbs ≤ 2*B) ∧
    (∀ i < SPLIFF_RING_DEG, diff[i]!.natAbs ≤ 2) ∧
    0 < sqSum diff ∧ sqSum diff ≤ 92 := by
  obtain ⟨sz, nz, pos, bound⟩ := challenge_difference _ _ hc₁ hc₂ hne
  have unit := nonzero_short_poly_unit_in_all_pls_slots (vecSubInt c₁ c₂) sz nz (Nat.le_trans bound (by decide))
  obtain ⟨opening, hz, hc, _⟩ := special_sound_extract_opening A leaf0 c₁ c₂ z₁ z₂ B
    (transformInverse (vecSubInt c₁ c₂)) hc₁.1 hc₂.1 hne hc₁.2.1 hc₂.2.1 hz₁ hz₂ hb₁ hb₂ same unit
  exact ⟨opening,hz,hc,pos,bound⟩

private theorem word_size (b : ByteArray) (n : Nat) : (putLE b n 2).size = b.size + 2 := by
  simp [putLE, show List.range' 0 2 = [0,1] by decide]

private def terms (b : ByteArray) (ts : Cone.Terms) :=
  ts.foldl (fun acc t => (putLE acc t.1 2).push (t.2%256).toNat.toUInt8) b

private theorem terms_size (b : ByteArray) (ts : Cone.Terms) :
    (terms b ts).size = b.size + 3*ts.length := by
  induction ts generalizing b with
  | nil => simp [terms]
  | cons t ts ih =>
    change (terms ((putLE b t.1 2).push _) ts).size = _
    rw [ih, ByteArray.size_push, word_size, List.length_cons]
    omega

private def rowBytes (b : ByteArray) (ts : Cone.Terms) := terms (b.push ts.length.toUInt8) ts

private theorem rows_size (b : ByteArray) (ts : List Cone.Terms) (n : Nat) :
    (ts.foldl rowBytes b).size + 3*n =
    b.size + ts.length + 3*ts.foldl (fun t row => t+row.length) n := by
  induction ts generalizing b n with
  | nil => simp
  | cons t ts ih =>
    have h := ih (rowBytes b t) (n+t.length)
    simp only [List.foldl_cons, List.length_cons, rowBytes, terms_size, ByteArray.size_push] at h ⊢
    omega

private theorem offset_size (b : ByteArray) (n : Nat) : (putLE b n 4).size = b.size + 4 := by
  simp [putLE, show List.range' 0 4 = [0,1,2,3] by decide]

private theorem index_size (ts : List Cone.Terms) (s : ByteArray × Nat) :
    (ts.foldl Cone.indexStep s).1.size = s.1.size + 4*ts.length := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons, ih, List.length_cons]
    simp only [Cone.indexStep, offset_size]
    omega

theorem cone_encoded_size (d : Cone.Dag) :
    (Cone.encode d).size = Cone.tableEnd d.size+d.size+3*Cone.edgeCount d := by
  have header : (Cone.header d.size).size = 8 := by
    rw [Cone.header, ByteArray.size_append, ByteArray.size_append, le, le, word_size, word_size]
    rfl
  have index : (Cone.indexedHeader d).size = Cone.tableEnd d.size := by
    have h := index_size d.toList (Cone.header d.size, Cone.tableEnd d.size)
    rw [Array.length_toList, Array.foldl_toList] at h
    simp only [Cone.indexedHeader, offset_size, h, header]
    unfold Cone.tableEnd
    omega
  have h := rows_size (Cone.indexedHeader d) d.toList 0
  rw [index, Array.length_toList, Array.foldl_toList, Array.foldl_toList, Nat.add_zero] at h
  simp [Cone.encode, Cone.edgeCount]
  exact h

/-- Numeric specialization for a measured template. -/
theorem cone_binary_bytes_exact (d : Cone.Dag) (rows : d.size = SPLIFF_M)
    (edges : Cone.edgeCount d = 117310) : (Cone.encode d).size = 515782 := by
  rw [cone_encoded_size, rows, edges]
  rfl

#guard Cone.dag.size == SPLIFF_M && Cone.edgeCount Cone.dag == 117310 &&
  (Cone.dag.filter List.isEmpty).size == 8113 && (Cone.encode Cone.dag).size == 515782

/-- Ordinary, zero-extended convolution, before the binomial reduction. -/
def convolution (a b : SlotPoly) (k : Nat) := sumRange 32 fun j =>
  if hj : j < 32 then
    if j ≤ k then if h : k-j < 32 then a ⟨j,hj⟩ * b ⟨k-j,h⟩ else 0 else 0
  else 0

private theorem combine_sums (u v w : Nat → Nat) (r : Nat)
    (e : ∀ i < 32, u i = v i + r * w i) :
    sumRange 32 u = sumRange 32 v + r * sumRange 32 w := by
  have aux (n : Nat) (h : n ≤ 32) (a b c : Nat) (hab : a = b + r*c) :
      R.down u n a = R.down v n b + r * R.down w n c := by
    induction n generalizing a b c with
    | zero => exact hab
    | succ n ih =>
      rw [R.down, R.down, R.down]
      apply ih (by omega)
      rw [hab, e n (by omega), Nat.mul_add]
      omega
  exact aux 32 (Nat.le_refl _) 0 0 0 (by simp)

theorem reduce_binomial (s : Fin 8) (a b : SlotPoly) (k : Fin 32) :
    slotMul s a b k =
      (convolution a b k.val + slotRoot s.val * convolution a b (32+k.val)) % P_LS := by
  unfold slotMul slotMulRaw convolution
  congr 1
  apply combine_sums
  intro j hj
  simp only [hj, dite_true, show j ≤ 32+k.val by omega, ite_true, slotShift]
  by_cases he : j ≤ k.val
  · simp only [he, dite_true, ite_true, show ¬32+k.val-j < 32 by omega,
      dite_false, Nat.mul_zero, Nat.add_zero]
    split <;> first | rfl | omega
  · simp only [he, ite_false, dite_false, Nat.zero_add, show 32+k.val-j < 32 by omega,
      dite_true, Nat.mul_left_comm]

private theorem sum_dvd (f : Nat → Nat) (h : ∀ i < 32, P_LS ∣ f i) :
    P_LS ∣ sumRange 32 f := by
  have aux (n : Nat) (hn : n ≤ 32) (a : Nat) (ha : P_LS ∣ a) : P_LS ∣ R.down f n a := by
    induction n generalizing a with
    | zero => exact ha
    | succ n ih => exact ih (by omega) _ (Nat.dvd_add ha (h _ hn))
  exact aux 32 (Nat.le_refl _) 0 (Nat.dvd_zero _)

/-- The low and high halves of the product are the coefficients of
    X^32 - r, with zero padding up to degree 63. -/
def FactorsBinomial (s : Fin 8) (a b : SlotPoly) :=
  ∀ k : Fin 32, convolution a b k.val % P_LS =
      (if k.val = 0 then (-(↑(slotRoot s.val) : F)).val else 0) ∧
    convolution a b (32+k.val) % P_LS = slotOne k

private theorem factor_zero (s : Fin 8) (a b : SlotPoly) (h : FactorsBinomial s a b) :
    R.read s a * R.read s b = 0 := by
  have prod : slotMul s a b = slotZero := by
    funext k
    rw [reduce_binomial, Nat.add_mod, Nat.mul_mod (slotRoot s.val), (h k).1, (h k).2]
    unfold slotOne slotZero
    split
    · exact congrArg Fin.val (show -(↑(slotRoot s.val) : F) + ↑(slotRoot s.val) * 1 = 0 by
        rw [Semiring.mul_one, Ring.neg_add_cancel])
    · simp
  apply R.out_inj
  rw [R.out_mul]
  change slotMul s (slotReduce a) (slotReduce b) = _
  rw [← slotMul_one_left s a, ← slotMul_one_left s b, slotMul_assoc,
      slotMul_comm s a, slotMul_assoc, slotMul_comm s b a, prod]
  funext i
  rw [slotMul_one_left, slotMul_one_left, R.out, R.at_zero]
  rfl

/-- Both multipliers of the polynomial Bézout identity, represented
    by 32 coefficients. The upper half of u*a is the quotient by X^32-r. -/
def bezoutSecond (s : Fin 8) (a : SlotPoly) : Fin 32 → F := fun k =>
  -(↑(convolution (slotInv s a) a (32+k.val)) : F)

theorem slot_factor_irreducible_and_bezout_inv (s : Fin 8) (a : SlotPoly)
    (ha : ∃ i, a i % P_LS ≠ 0) :
    (∀ b, ¬ FactorsBinomial s a b) ∧ slotMul s (slotInv s a) a = slotOne ∧
    (∀ k : Fin 32,
      (↑(convolution (slotInv s a) a k.val) : F) - ↑(slotRoot s.val) * bezoutSecond s a k =
        ↑(slotOne k) ∧
      (↑(convolution (slotInv s a) a (32+k.val)) : F) + bezoutSecond s a k = 0) := by
  have hi := (slot_inverse_exact s a ha).2
  refine ⟨?_, hi, ?_⟩
  · intro b h
    have hzero := factor_zero s a b h
    have na : R.read s a ≠ 0 := by
      obtain ⟨k,hk⟩ := ha
      intro e
      apply hk
      exact congrArg Fin.val ((congrArg (fun z : R s => z.atF k) e).trans (R.at_zero k))
    have nb : R.read s b ≠ 0 := by
      intro e
      have bz (i : Fin 32) : b i % P_LS = 0 :=
        congrArg Fin.val ((congrArg (fun z : R s => z.atF i) e).trans (R.at_zero i))
      have z : P_LS ∣ convolution a b 32 := by
        unfold convolution
        apply sum_dvd
        intro i hi
        simp only [hi, dite_true, show i ≤ 32 by omega, ite_true]
        split
        · exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero (bz _)) _
        · exact Nat.dvd_zero _
      have hh : convolution a b 32 % P_LS = 1 := (h 0).2
      rw [Nat.mod_eq_zero_of_dvd z] at hh
      contradiction
    apply nb
    have hh := congrArg (fun z => R.inverse (R.read s a) * z) hzero
    rw [← Semiring.mul_assoc, R.inverse_spec _ na, Semiring.one_mul, Semiring.mul_zero] at hh
    exact hh
  · intro k
    unfold bezoutSecond
    constructor
    · rw [Ring.mul_neg, Ring.sub_eq_add_neg, R.double_neg]
      rw [← Semiring.natCast_mul, ← Semiring.natCast_add]
      apply Fin.ext
      rw [Lean.Grind.Fin.val_natCast, ← reduce_binomial, hi, Lean.Grind.Fin.val_natCast]
      exact (Nat.mod_eq_of_lt (by unfold slotOne; split <;> decide)).symm
    · rw [Semiring.add_comm, Ring.neg_add_cancel]

/-! The coefficient interface uses little-endian lists without trailing zeroes.
Division and Bézout here specialize to the eight fixed binomials.
A product of two representatives has fewer than 64 coefficients. -/

abbrev PolyFp := List Nat

def CanonicalPoly (a : PolyFp) : Prop :=
  (∀ x ∈ a, x < P_LS) ∧ a.getLast? ≠ some 0

def consCoeff (x : Nat) (xs : PolyFp) :=
  if x = 0 ∧ xs = [] then [] else x::xs

def trim (a : PolyFp) := a.foldr consCoeff []

private theorem trim_spec (a : PolyFp) (h : ∀ x ∈ a, x < P_LS) :
    CanonicalPoly (trim a) ∧ (trim a).length ≤ a.length ∧
    ∀ i : Nat, (trim a)[i]?.getD 0 = a[i]?.getD 0 := by
  induction a with
  | nil => simp [CanonicalPoly, trim]
  | cons x xs ih =>
    obtain ⟨⟨hxs, he⟩, hlen, hc⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    change CanonicalPoly (consCoeff x (trim xs)) ∧
      (consCoeff x (trim xs)).length ≤ (x::xs).length ∧
      ∀ i : Nat, (consCoeff x (trim xs))[i]?.getD 0 = (x::xs)[i]?.getD 0
    unfold consCoeff
    split
    · rename_i hz
      obtain ⟨rfl, ht⟩ := hz
      refine ⟨by simp [CanonicalPoly], by simp, ?_⟩
      intro i
      cases i with
      | zero => rfl
      | succ i => simpa [ht] using hc i
    · rename_i hn
      refine ⟨⟨?_, ?_⟩, by simpa, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|h'
        · exact hx
        · exact hxs _ h'
      · cases e : trim xs with
        | nil => simpa using (show x ≠ 0 from fun hx => hn ⟨hx,e⟩)
        | cons y ys => rw [e] at he; exact he
      · intro i
        cases i with
        | zero => rfl
        | succ i => exact hc i

def tabulate (n : Nat) (f : Nat → F) : PolyFp :=
  trim ((List.range n).map fun i => (f i).val)

theorem tabulate_spec (n : Nat) (f : Nat → F) :
    CanonicalPoly (tabulate n f) ∧ (tabulate n f).length ≤ n ∧
    ∀ i < n, (tabulate n f)[i]?.getD 0 = (f i).val := by
  have ⟨hc,hl,he⟩ := trim_spec ((List.range n).map fun i => (f i).val) (by
    intro x hx; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx; exact (f j).isLt)
  refine ⟨hc, by simpa [tabulate] using hl, ?_⟩
  intro i hi
  rw [tabulate, he, List.getElem?_eq_getElem (by simpa), List.getElem_map, List.getElem_range]
  rfl

def coeff (a : PolyFp) (i : Nat) : F := ↑(a[i]?.getD 0)

theorem coeff_tabulate (n : Nat) (f : Nat → F) {i : Nat} (hi : i < n) :
    coeff (tabulate n f) i = f i := by
  unfold coeff
  rw [(tabulate_spec n f).2.2 _ hi]
  exact Fin.ext (Nat.mod_eq_of_lt (f i).isLt)

def addPoly (a b : PolyFp) := tabulate (max a.length b.length) fun i => coeff a i + coeff b i
def subPoly (a b : PolyFp) := tabulate (max a.length b.length) fun i => coeff a i - coeff b i

def polySlot (a : PolyFp) : SlotPoly := fun i => (coeff a i.val).val

/-- Use the same zero-extended convolution as the slot proof on short inputs. -/
def mulPoly (a b : PolyFp) : PolyFp :=
  if a.length ≤ 32 ∧ b.length ≤ 32 then
    tabulate 64 fun i => ↑(convolution (polySlot a) (polySlot b) i)
  else
    tabulate (a.length + b.length) fun i =>
      (List.range (i+1)).foldl (fun z j => z + coeff a j * coeff b (i-j)) 0

/-- Divide a double-width polynomial by X^32 - slotRoot s. -/
def divModPoly (s : Fin 8) (a : PolyFp) :=
  (tabulate 32 (fun i => coeff a (32+i)),
   tabulate 32 (fun i => coeff a i + ↑(slotRoot s.val) * coeff a (32+i)))

theorem division_identity (s : Fin 8) (a : PolyFp) :
    let (q,r) := divModPoly s a
    CanonicalPoly q ∧ CanonicalPoly r ∧ q.length ≤ 32 ∧ r.length ≤ 32 ∧
    ∀ i < 32, coeff a (32+i) = coeff q i ∧
      coeff a i = coeff r i - ↑(slotRoot s.val)*coeff q i := by
  dsimp only [divModPoly]
  refine ⟨(tabulate_spec ..).1, (tabulate_spec ..).1, (tabulate_spec ..).2.1,
    (tabulate_spec ..).2.1, ?_⟩
  intro i hi
  simp only [coeff_tabulate _ _ hi]
  rw [Ring.sub_eq_add_neg, Semiring.add_assoc, Semiring.add_comm _ (-_),
    Ring.neg_add_cancel, Semiring.add_zero]
  exact ⟨True.intro,rfl⟩

def packSlot (a : Fin 32 → F) :=
  tabulate 32 (fun i => if hi : i < 32 then a ⟨i,hi⟩ else 0)

theorem pack_slot_at (a : Fin 32 → F) (i : Fin 32) :
    coeff (packSlot a) i.val = a i := by
  rw [packSlot, coeff_tabulate _ _ i.isLt, dite_eq_left i.isLt]

/-- The extended gcd for a nonzero slot input and its defining binomial.
    The two coefficients precede the monic gcd. -/
def extGcdPoly (s : Fin 8) (a : PolyFp) : PolyFp × PolyFp × PolyFp :=
  let u := slotInv s (polySlot a)
  (packSlot (fun i => ↑(u i)), packSlot (bezoutSecond s (polySlot a)), [1])

theorem poly_slot_nonzero (a : PolyFp) (ha : CanonicalPoly a) (hn : a ≠ []) (hl : a.length ≤ 32) :
    ∃ i, polySlot a i % P_LS ≠ 0 := by
  have hj : a.length-1 < a.length := by have := List.length_pos_iff.mpr hn; omega
  refine ⟨⟨a.length-1, by omega⟩, ?_⟩
  have hb := ha.1 _ (List.getElem_mem hj)
  change (coeff a (a.length-1)).val % P_LS ≠ 0
  rw [coeff, Lean.Grind.Fin.val_natCast, Nat.mod_mod, List.getElem?_eq_getElem hj]
  simp only [Option.getD_some, Nat.mod_eq_of_lt hb]
  intro hz
  exact ha.2 (by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hj, hz])

def binomial (s : Fin 8) : PolyFp :=
  tabulate 33 fun i => if i = 32 then 1 else if i = 0 then -(↑(slotRoot s.val) : F) else 0

theorem no_proper_binomial_factor (s : Fin 8) (a b : PolyFp) (ha : CanonicalPoly a)
    (da : 2 ≤ a.length) (la : a.length ≤ 32) (lb : b.length ≤ 32) :
    mulPoly a b ≠ binomial s := by
  intro he
  have nz := poly_slot_nonzero a ha (by intro h; rw [h] at da; contradiction) la
  apply (slot_factor_irreducible_and_bezout_inv s _ nz).1 (polySlot b)
  intro k
  have eq (i : Nat) (hi : i < 64) :
      convolution (polySlot a) (polySlot b) i % P_LS = (coeff (binomial s) i).val := by
    rw [← he, mulPoly, ite_eq_left (And.intro la lb), coeff_tabulate _ _ hi]
    rfl
  have high (i : Nat) (hi : 33 ≤ i) : coeff (binomial s) i = 0 := by
    have hw : (binomial s).length ≤ 33 := (tabulate_spec ..).2.1
    rw [coeff, List.getElem?_eq_none (Nat.le_trans hw hi)]
    rfl
  rw [eq k.val (by omega), eq (32+k.val) (by omega)]
  constructor
  · unfold binomial
    rw [coeff_tabulate _ _ (by omega), ite_eq_right (show k.val ≠ 32 by omega)]
    split <;> rfl
  · unfold slotOne
    split
    · rename_i hk
      rw [hk, binomial, coeff_tabulate _ _ (by decide)]
      rfl
    · rw [high _ (by omega)]; rfl

theorem extGcdPoly_spec (s : Fin 8) (a : PolyFp) (ha : CanonicalPoly a)
    (hn : a ≠ []) (hl : a.length ≤ 32) :
    let (u,v,g) := extGcdPoly s a
    CanonicalPoly u ∧ CanonicalPoly v ∧ u.length ≤ 32 ∧ v.length ≤ 32 ∧ g = [1] ∧
    ∀ k : Fin 32, coeff (mulPoly u a) k.val - ↑(slotRoot s.val) * coeff v k.val =
        coeff g k.val ∧ coeff (mulPoly u a) (32+k.val) + coeff v k.val = 0 := by
  have nz := poly_slot_nonzero a ha hn hl
  have h := (slot_factor_irreducible_and_bezout_inv s _ nz).2.2
  have eu : polySlot (packSlot (fun i => ↑(slotInv s (polySlot a) i))) = slotInv s (polySlot a) := by
    funext i
    rw [polySlot, pack_slot_at, Lean.Grind.Fin.val_natCast]
    exact Nat.mod_eq_of_lt ((slot_inverse_exact s _ nz).1 i)
  dsimp only [extGcdPoly]
  refine ⟨(tabulate_spec ..).1, (tabulate_spec ..).1, (tabulate_spec ..).2.1,
    (tabulate_spec ..).2.1, rfl, ?_⟩
  intro k
  have one : coeff [1] k.val = ↑(slotOne k) := by
    unfold coeff slotOne
    split
    · rename_i he; rw [he]; rfl
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  have len : (packSlot (fun i => ↑(slotInv s (polySlot a) i))).length ≤ 32 := (tabulate_spec ..).2.1
  rw [one, pack_slot_at, mulPoly, ite_eq_left (And.intro len hl), eu, coeff_tabulate _ _ (by omega),
    coeff_tabulate _ _ (by omega)]
  exact h k

theorem Nat.PrimePls : ∀ d, 2 ≤ d → d < P_LS → ¬ d ∣ P_LS :=
  pls_prime_and_ord512_eq_32.1

/-- In the two price directions the same numerical inequality would be incorrect. -/
theorem quote_direction_example :
    1*1000000*(10000-0) ≤ 1*2000000*10000 ∧
    Policy.slippage 2000000 1 1 0 = false := by decide

theorem fill_state_digests (s : SpliffStatement) (w : Witness)
    (ok : checkWitness s w = true) (act : s.action = ACT_FILL_ORDER)
    (pool : w.external = false) :
    let (x,y) := w.fillBefore
    let (a,b) := w.fillAfter s.asset
    let vault := w.pool.extract 32 64
    w.context.extract 112 144 = sha256 (frame #[tag TAG_AMM_STATE,le x 8,le y 8,vault]) ∧
    w.context.extract 144 176 = sha256 (frame #[tag TAG_AMM_STATE,le a 8,le b 8,vault]) := by
  have h := fill_debit s w ok act pool
  exact ⟨h.2.1, h.2.2.1⟩

theorem priced_transfer_schedule_exact (price : Nat) (hp : 0 < price) :
    (List.range 3).map (fun u => 112 + 3*u) = [112,115,118] ∧
    ∀ u ≤ 2, scheduledColumns price (112+3*u) (2-u) = 118 := by
  refine ⟨by decide, fun u hu => ?_⟩
  exact priced_schedule_independent price 112 2 u hp hu


/-- One marker byte and the eight-byte bit count precede rounding up. -/
def shaBlocks (bytes : Nat) := (bytes+9+63)/64

def ownerBytes := 1+32
def noteBytes := 1+32+1+8+32+32
def nullifierBytes := 1+32+32+32+4
def taggedOwnerBytes := 1+32+32
def ruleBytes := 1+96
def propStateBytes := 1+6*8+16+2*32
def propCurveBytes := 3*8+2*32

theorem compression_input_sizes :
    ownerBytes = 33 ∧ noteBytes = 106 ∧ nullifierBytes = 101 ∧
    taggedOwnerBytes = 65 ∧ ruleBytes = 97 ∧ propStateBytes = 129 ∧ propCurveBytes = 88 ∧
    shaBlocks 55 = 1 ∧ shaBlocks 56 = 2 ∧ shaBlocks 119 = 2 ∧ shaBlocks 120 = 3 := by decide

def noteColumns (paths : Nat) :=
  2*(shaBlocks ownerBytes + shaBlocks nullifierBytes) + 4*shaBlocks noteBytes +
    paths*SPLIFF_TREE_DEPTH*shaBlocks parentBytes

def domainColumns (action : Nat) := shaBlocks (64 + contextLength action)

def ruleColumns := shaBlocks taggedOwnerBytes + shaBlocks ruleBytes - shaBlocks ownerBytes
def propStateColumns := shaBlocks propStateBytes
def propCurveColumns := shaBlocks propCurveBytes

theorem column_counts :
    noteColumns 2 + domainColumns ACT_SHIELD_TRANSFER = 112 ∧ ruleColumns = 3 ∧
    noteColumns 1 + domainColumns ACT_FILL_ORDER + shaBlocks (1+32+185) +
      2*shaBlocks (1+16+32) = 72 ∧
    noteColumns 2 + domainColumns ACT_CROSS_PAIR + shaBlocks (1+32+185) +
      shaBlocks (1+16+32) = 118 ∧
    noteColumns 2 + domainColumns ACT_PROP_AMM + propStateColumns = 117 ∧
    noteColumns 2 + domainColumns ACT_PROP_AMM + 2*propStateColumns = 120 ∧ 120 ≤ SPLIFF_K ∧
    noteColumns 1 + domainColumns ACT_PROP_AMM + 2*propStateColumns = 72 ∧
    noteColumns 1 + domainColumns ACT_PROP_AMM + 2*propStateColumns + propCurveColumns +
      ruleColumns = 77 := by decide

theorem lease_refund_arithmetic (principal pool paid refund : Nat)
    (ledger : paid + refund = principal + pool)
    (hp : principal = 500) (hb : pool = 20) (hq : paid = 10) :
    refund = 510 ∧ refund - principal = 10 := by omega

/-- The coordinate criterion covers differences of ternary inputs even
    when their Hamming weights are unrestricted. -/
theorem bounded_coefficients_unit (a : Array Int) (sz : a.size = 256)
    (nz : ∃ j < 256, a[j]! ≠ 0) (bound : ∀ j < 256, a[j]!.natAbs ≤ 5) (s : Fin 8) :
    slotMul s (transformInverse a s) (toSlotRing (transform a) s) = slotOne := by
  have small (k : Fin 32) : dot (block a k) (block a k) ≤ 215 := by
    have each (j : Fin 8) : block a k j * block a k j ≤ 25 := by
      rw [← Int.natAbs_mul_self]
      have h : (block a k j).natAbs ≤ 5 := bound (32*j.val+k.val) (by omega)
      exact Int.ofNat_le.mpr (Nat.mul_le_mul h h)
    have h0 := each 0
    have h1 := each 1
    have h2 := each 2
    have h3 := each 3
    have h4 := each 4
    have h5 := each 5
    have h6 := each 6
    have h7 := each 7
    unfold dot
    omega
  obtain ⟨k,hk⟩ := nonzero_block a sz nz small s
  apply (slot_inverse_exact s (toSlotRing (transform a) s) ?_).2
  exact ⟨k, by unfold toSlotRing at *; rw [Nat.mod_mod]; exact hk⟩

end Smashies.PlsUnitsAndDerived
