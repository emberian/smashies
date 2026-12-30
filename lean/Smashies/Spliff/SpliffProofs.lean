-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffProver

/-! Kernel-checked implications at the local trace and witness interfaces.
    None of these lemmas assumes that an accepted transcript supplies a witness. -/
namespace Smashies.Spliff
open PositiveConeGram.Gates SpliffAbi

/-- Exact diagonal identity for every integer input to the executable
    affine evaluator. No well-formedness hypothesis is needed for this
    equivalence about the returned vector. -/
theorem Cone.diagonal_iff (d : Cone.Dag) (w : Array Int) :
    let v := Cone.evaluate d w
    sqNorm v.toList = v.toList.sum ↔ ∀ i (h : i < v.size), v[i] = 0 ∨ v[i] = 1 := by
  intro v
  rw [← Int.sub_eq_zero, ← sumBoolDefect_eq_sqNorm_sub_sum, sumBoolDefect_eq_zero_iff]
  constructor
  · intro hb i hi
    exact hb _ (by simp [Array.getElem_mem])
  · intro h x hx
    have hm : x ∈ v := by simpa using hx
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hm
    exact h i hi

/-- Choose in a SHA round, and the two-way selector in the regime mux.
    The two AND outputs are disjoint, so their sum is already binary. -/
theorem Cone.select_sound (s a b l r : Int) (hs : s = 0 ∨ s = 1)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : boolDefect (1-s+a-2*l) + boolDefect (s+b-2*r) = 0) :
    l+r = (if s = 0 then a else b) ∧ (l+r = 0 ∨ l+r = 1) := by
  have h₁ := boolDefect_nonneg (1-s+a-2*l)
  have h₂ := boolDefect_nonneg (s+b-2*r)
  have hl := ((topological_and_one_row_iff (1-s) a l (by omega) ha).mp (by omega)).1
  have hr := ((topological_and_one_row_iff s b r hs hb).mp (by omega)).1
  rcases hs with rfl|rfl <;> simp [hl,hr,ha,hb]

theorem Spend.membership_of_positive (sp : Spend) (d anchor : ByteArray)
    {spec : Option Covenant.Spec} (ok : sp.valid d anchor spec = true) (pos : 0 < sp.note.value) :
    sp.idx < SPLIFF_TREE_CAPACITY ∧ Covenant.ownerPk sp.sk spec = sp.note.pk ∧
    Tree.authenticate (sp.note.cm d) sp.idx sp.path = anchor := by
  simp only [Spend.valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at ok
  exact ⟨ok.1.1.1.2,ok.1.1.1.1.2,ok.2.resolve_left (by omega)⟩

theorem witness_authenticates (s : SpliffStatement) (w : Witness)
    (ok : checkWitness s w = true) :
    s.domain = sha256 (frame #[w.pool,w.context]) ∧
    (0 < w.left.note.value →
      Tree.authenticate (w.left.note.cm (w.leftDomain s)) w.left.idx w.left.path = s.anchor) ∧
    (0 < w.right.note.value →
      Tree.authenticate (w.right.note.cm w.domain) w.right.idx w.right.path = s.anchor) ∧
    w.left.nf (w.leftDomain s) = s.nf0 ∧ w.right.nf w.domain = s.nf1 ∧
    w.out0.cm (w.out0Domain s) = s.cm0 ∧ w.out1.cm w.domain = s.cm1 := by
  simp only [checkWitness, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨h,nl⟩,nr⟩,c0⟩,c1⟩,_⟩ := ok
  obtain ⟨⟨⟨⟨h,hl⟩,hr⟩,_⟩,_⟩ := h
  obtain ⟨⟨⟨_,hd⟩,_⟩,_⟩ := h
  exact ⟨hd,fun h => (w.left.membership_of_positive _ _ hl h).2.2,
    fun h => (w.right.membership_of_positive _ _ hr h).2.2,nl,nr,c0,c1⟩

theorem transfer_balances (s : SpliffStatement) (w : Witness)
    (ok : checkWitness s w = true) (act : s.action = ACT_SHIELD_TRANSFER)
    (asset : Nat) (h : asset < NUM_SHIELDED_ASSETS) :
    Amounts.total asset [w.left.note,w.right.note] = Amounts.total asset [w.out0,w.out1] := by
  simp only [checkWitness, Bool.and_eq_true] at ok
  have hp := ok.2
  simp +ground only [Witness.predicate,act,ACT_SHIELD_TRANSFER,Bool.and_eq_true] at hp
  exact Amounts.asset_conservation_sound hp.2 asset h

/-- A malformed public statement or failed sumcheck cannot be rescued by
    a valid terminal response. -/
theorem verify_requires_checks (stmt proof : ByteArray)
    (ok : verifySpliff stmt proof = true) :
    (∃ s, SpliffStatement.decode stmt = some s) ∧
    (∃ rounds, checkSumcheck stmt proof = some rounds) ∧ verifyLeaf stmt proof = true := by
  simpa [verifySpliff, Option.isSome_iff_exists, and_assoc] using ok

/-- Both transcripts must replay with the same first challenge vector. -/
theorem accepted_outer (stmt proof : ByteArray) (ok : verifySpliff stmt proof = true) :
    ∃ rs ts, checkFirst stmt proof = some rs ∧ checkOuter stmt proof rs = some ts := by
  obtain ⟨rs,h⟩ := (verify_requires_checks stmt proof ok).2.1
  unfold checkSumcheck at h
  cases first : checkFirst stmt proof with
  | none => simp [first] at h
  | some r =>
    cases second : checkOuter stmt proof r with
    | none => simp [first,second] at h
    | some ts => exact ⟨r,ts,rfl,second⟩

/-- Both private balance changes and both state hashes are required by
    the local predicate. This does not extract a witness from a receipt. -/
theorem fill_debit (s : SpliffStatement) (w : Witness)
    (ok : checkWitness s w = true) (act : s.action = ACT_FILL_ORDER)
    (pool : w.external = false) :
    let (x,y) := w.fillBefore
    let (a,b) := w.fillAfter s.asset
    let vault := w.pool.extract 32 64
    x*y ≤ a*b ∧
    w.context.extract 112 144 = sha256 (stateMessage vault x y) ∧
    w.context.extract 144 176 = sha256 (stateMessage vault a b) ∧
    (if s.asset == 0 then a = x+w.sold ∧ b+w.received = y
     else b = y+w.sold ∧ a+w.received = x) := by
  simp only [checkWitness, Bool.and_eq_true] at ok
  have hp := ok.2
  simp +ground only [Witness.predicate,act,ACT_FILL_ORDER,Bool.and_eq_true] at hp
  have hf := hp.2
  simp only [pool, Bool.false_eq_true, ite_false, Witness.fundedFill,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hf
  obtain ⟨_,⟨⟨⟨⟨⟨h,hd⟩,_⟩,_⟩,hk⟩,ho⟩,hn⟩ := hf
  simp only [Witness.fillAfter] at *
  refine And.intro hk (And.intro ho (And.intro hn ?_))
  by_cases side : s.asset = 0 <;> simp [side, Witness.fillBefore] at hd <;>
    simp [Witness.fillBefore,side] <;> omega

/-- Reconstruct the complete Fiat-Shamir input from the accepted bytes. -/
theorem accepted_opening (stmt proof : ByteArray) (ok : verifySpliff stmt proof = true) :
    let z := decodeZ proof
    let seed := proof.extract Wire.challenge Wire.response
    let c := transform (sparse seed 0)
    let v := transform z
    proof.size = Wire.size ∧ canonicalRoots proof = true ∧ c.size = SPLIFF_RING_DEG ∧
    (∀ i < z.size, z[i]!.natAbs ≤ SPLIFF_RESP_LINF_MAX) ∧ sqSum z ≤ SPLIFF_RESP_L2_SQ_MAX ∧
    seed = challengeSeed stmt (proof.extract 0 Wire.challenge)
      (recoverT proof c v) (recoverRing stmt proof c v) := by
  have hv := (verify_requires_checks stmt proof ok).2.2
  simp only [verifyLeaf, Bool.and_eq_true, beq_iff_eq, checkRespBounds_iff] at hv
  obtain ⟨⟨⟨_,hlen⟩,hr⟩,⟨hc,hi,hq⟩,hs⟩ := hv
  exact ⟨hlen,hr,hc,hi,hq,hs⟩

end Smashies.Spliff
