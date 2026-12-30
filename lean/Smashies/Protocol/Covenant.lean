-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffWitness

/-! Consequences of the executable spend rules for either checked input.
The observation, anchor and actual settlement must be authenticated separately. -/
namespace Smashies.Spliff

theorem witness_covenants {s : SpliffStatement} {w : Witness} (ok : checkWitness s w) :
    (∀ c, w.covenants.1 = some c →
      w.left.note.pk = Covenant.ownerPk w.left.sk (some c) ∧
      Covenant.permitsSpend c s.action w.left.note w.out0 w.out1 s.amountOut s.slot s.priceE6 s.confE6) ∧
    (∀ c, w.covenants.2 = some c →
      w.right.note.pk = Covenant.ownerPk w.right.sk (some c) ∧
      Covenant.permitsSpend c s.action w.right.note w.out0 w.out1 s.amountOut s.slot s.priceE6 s.confE6) := by
  simp only [checkWitness,Bool.and_eq_true,and_assoc] at ok
  obtain ⟨_,cov,_,_,_,_,_,_,_,_,l,r,_⟩ := ok
  simp only [Spend.valid,Bool.and_eq_true,and_assoc,beq_iff_eq] at l r
  simp only [Witness.covenantsOK,Bool.and_eq_true] at cov
  constructor
  · intro c hc
    rw [hc] at l cov
    exact ⟨l.2.2.1.symm,cov.1.1⟩
  · intro c hc
    rw [hc] at r cov
    exact ⟨r.2.2.1.symm,cov.1.2⟩

end Smashies.Spliff

namespace Smashies.Covenant
open Spliff SpliffAbi

theorem owner_domains (sk : ByteArray) (c : Spec) :
    ownerPk sk none = Spliff.ownerPk sk ∧
    ownerPk sk (some c) = sha256 (frame #[tag 0x24,sk,sha256 (frame #[tag 0x25,
      frame #[le c.maxSpendValue 8,le c.minSlot 8,le c.maxSlot 8,le c.allowedActionMask 4,
        le c.maxConfBps 4,c.regimeLut,c.covSalt]])]) := by
  exact ⟨rfl,rfl⟩

theorem permits_iff (c : Spec) (a v s p f : Nat) :
    permits c a v s p f = true ↔
      c.maxSpendValue < 2^64 ∧ c.minSlot ≤ c.maxSlot ∧ c.maxSlot < 2^64 ∧
      c.allowedActionMask < 2^32 ∧ c.maxConfBps ≤ 10000 ∧
      c.regimeLut.size = 32 ∧ c.covSalt.size = 32 ∧ c.covSalt ≠ zero32 ∧
      1 ≤ a ∧ a ≤ ACT_CROSS_MINI_PROP ∧ c.allowedActionMask.testBit a = true ∧
      v ≤ c.maxSpendValue ∧ c.minSlot ≤ s ∧ s ≤ c.maxSlot ∧
      0 < p ∧ f*10000 ≤ p*c.maxConfBps ∧
      Policy.bit c.regimeLut (Policy.regimeIdx s p f) = 1 := by
  simp [permits, Spec.valid, Policy.confidence, and_assoc]

theorem action_mask_enforced {c : Spec} {a v s p f : Nat} (h : permits c a v s p f = true) :
    1 ≤ a ∧ a ≤ ACT_CROSS_MINI_PROP ∧ c.allowedActionMask.testBit a = true := by
  simp only [permits,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.2,h.1.1.1.1.1.2⟩

theorem value_cap_and_window_sound {c : Spec} {a v s p f : Nat} (h : permits c a v s p f = true) :
    v ≤ c.maxSpendValue ∧ c.minSlot ≤ s ∧ s ≤ c.maxSlot := by
  simp only [permits,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.2,h.1.1.1.2,h.1.1.2⟩

theorem regime_lut_enforced {c : Spec} {a v s p f : Nat} (h : permits c a v s p f = true) :
    0 < p ∧ f ≤ p*c.maxConfBps/10000 ∧ Policy.regimeIdx s p f < 256 ∧
    Policy.bit c.regimeLut (Policy.regimeIdx s p f) = 1 := by
  simp only [permits,Bool.and_eq_true,Policy.confidence_bps_iff,beq_iff_eq] at h
  exact ⟨h.1.2.1,h.1.2.2,by unfold Policy.regimeIdx; omega,h.2⟩

private theorem flag_bit (mask bit : Nat) : (mask &&& (1 <<< bit) != 0) = mask.testBit bit := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  cases h : mask.testBit bit with
  | false =>
    have zero : mask &&& 2^bit = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases e : bit = i
      · subst i
        simp [Nat.testBit_and, h]
      · simp [Nat.testBit_and, e]
    simp [zero]
  | true =>
    apply bne_iff_ne.mpr
    intro eq
    have e := congrArg (fun n : Nat => n.testBit bit) eq
    simp [Nat.testBit_and, h] at e

theorem capability_bits (c : Spec) :
    c.recursiveChange = c.allowedActionMask.testBit 30 ∧
    c.assetPreserving = c.allowedActionMask.testBit 31 :=
  ⟨flag_bit _ _,flag_bit _ _⟩

theorem spend_checks {c : Spec} {a o s p f : Nat} {n x y : Note}
    (ok : permitsSpend c a n x y o s p f) :
    permits c a (chargedValue c n y) s p f ∧
    (c.recursiveChange → y.asset = n.asset ∧ y.pk = n.pk) ∧
    (c.assetPreserving → o = 0 ∧ x.asset < NUM_SHIELDED_ASSETS ∧ y.asset < NUM_SHIELDED_ASSETS) := by
  simp only [permitsSpend, Bool.and_eq_true] at ok
  refine ⟨ok.1.1, fun h => ?_, fun h => ?_⟩
  · simpa [h] using ok.1.2
  · simpa [h, and_assoc] using ok.2

theorem combined_change_bound {w : Witness} {s : SpliffStatement} {l r : Spec}
    (checked : checkWitness s w) (left : w.covenants.1 = some l) (right : w.covenants.2 = some r)
    (lc : l.recursiveChange) (rc : r.recursiveChange) :
    w.left.note.value + w.right.note.value ≤ w.out1.value + l.maxSpendValue + r.maxSpendValue := by
  simp only [checkWitness,Bool.and_eq_true,and_assoc] at checked
  have change := checked.2.1
  simp only [Witness.covenantsOK, Bool.and_eq_true, decide_eq_true_eq, left, right,
    requiredChange, lc, rc, ite_true] at change
  omega

/-- A checked witness can carry the treasury on either side. -/
def Uses (w : Witness) (sp : Spend) (c : Spec) : Prop :=
  (w.left = sp ∧ w.covenants.1 = some c) ∨ (w.right = sp ∧ w.covenants.2 = some c)

theorem recursive_treasury_single_step_conservation
    {s : SpliffStatement} {w : Witness} {sp : Spend} {c : Spec}
    (checked : checkWitness s w) (input : Uses w sp c)
    (recursive : c.recursiveChange) (deny : c.allowedActionMask.testBit ACT_SHIELD_WITHDRAW = false) :
    s.amountOut = 0 ∧ sp.note.pk = ownerPk sp.sk (some c) ∧
    w.out1.pk = sp.note.pk ∧ w.out1.asset = sp.note.asset ∧
    sp.note.value - c.maxSpendValue ≤ w.out1.value := by
  obtain ⟨l,r⟩ := witness_covenants checked
  have accepted : sp.note.pk = ownerPk sp.sk (some c) ∧
      permitsSpend c s.action sp.note w.out0 w.out1 s.amountOut s.slot s.priceE6 s.confE6 := by
    rcases input with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact l c h
    · exact r c h
  obtain ⟨ok,change,_⟩ := spend_checks accepted.2
  obtain ⟨asset,key⟩ := change recursive
  have mask := (action_mask_enforced ok).2.2
  have noWithdraw : s.action ≠ ACT_SHIELD_WITHDRAW := by
    intro eq
    rw [eq, deny] at mask
    contradiction
  have valid : s.valid := by
    simp only [checkWitness, Bool.and_eq_true, and_assoc] at checked
    exact checked.1
  simp only [SpliffStatement.valid_eq, Bool.and_eq_true, beq_iff_eq] at valid
  have out : decide (s.amountOut > 0) = (s.action == ACT_SHIELD_WITHDRAW) := valid.1.1.1.1.2
  have cap := (value_cap_and_window_sound ok).1
  simp [chargedValue,recursive] at cap
  refine ⟨?_,accepted.1,key,asset,by omega⟩
  rw [beq_eq_false_iff_ne.mpr noWithdraw] at out
  exact Nat.eq_zero_of_not_pos (of_decide_eq_false out)

/-- Each edge consumes the previous change note with the same secret and
rule in the same pool. The last index adds the actual public withdrawals. -/
inductive TreasuryChain (pool sk : ByteArray) (c : Spec) (initial : Note) :
    Nat → Note → Nat → Prop where
  | start (key : initial.pk = ownerPk sk (some c)) : TreasuryChain pool sk c initial 0 initial 0
  | step {k total : Nat} {s : SpliffStatement} {w : Witness} {sp : Spend}
      (prior : TreasuryChain pool sk c initial k sp.note total)
      (vault : w.pool = pool) (secret : sp.sk = sk)
      (checked : checkWitness s w) (input : Uses w sp c) :
      TreasuryChain pool sk c initial (k+1) w.out1 (total+s.amountOut)

theorem recursive_treasury_k_step_outflow_bounded
    {pool sk : ByteArray} {c : Spec} {initial last : Note} {k total : Nat}
    (history : TreasuryChain pool sk c initial k last total)
    (recursive : c.recursiveChange) (deny : c.allowedActionMask.testBit ACT_SHIELD_WITHDRAW = false) :
    total = 0 ∧ last.pk = ownerPk sk (some c) ∧ last.asset = initial.asset ∧
    initial.value - k * c.maxSpendValue ≤ last.value := by
  induction history with
  | start key => exact ⟨rfl,key,rfl,by simp⟩
  | step prior vault secret checked input ih =>
    obtain ⟨out,_,key,asset,cap⟩ :=
      recursive_treasury_single_step_conservation checked input recursive deny
    obtain ⟨zero,bound,same,amount⟩ := ih
    rw [Nat.succ_mul]
    exact ⟨by omega,key.trans bound,asset.trans same,by omega⟩

end Smashies.Covenant
