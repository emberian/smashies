-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffWitness

/-! From the executable witness predicate to the per-note and per-venue
guarantees. Extracting a witness from a receipt is a separate obligation. -/
namespace Smashies.Spliff
open SpliffAbi PropAmm

theorem witness_covenants {s : SpliffStatement} {w : Witness} (ok : checkWitness s w) :
    (∀ c, w.covenants.1 = some c →
      w.left.note.pk = Covenant.ownerPk w.left.sk (some c) ∧
      Covenant.permits c s.action w.left.note.value s.slot s.priceE6 s.confE6) ∧
    (∀ c, w.covenants.2 = some c →
      w.right.note.pk = Covenant.ownerPk w.right.sk (some c) ∧
      Covenant.permits c s.action w.right.note.value s.slot s.priceE6 s.confE6) := by
  simp only [checkWitness,Bool.and_eq_true,and_assoc] at ok
  obtain ⟨_,cov,_,_,_,_,_,_,_,_,l,r,_⟩ := ok
  simp only [Spend.valid,Bool.and_eq_true,and_assoc,beq_iff_eq] at l r
  simp only [Witness.covenantsOK,Bool.and_eq_true] at cov
  constructor
  · intro c hc
    rw [hc] at l cov
    exact ⟨l.2.2.1.symm,cov.1⟩
  · intro c hc
    rw [hc] at r cov
    exact ⟨r.2.2.1.symm,cov.2⟩

private theorem prop_valid {s : SpliffStatement} {w : Witness} (ok : checkWitness s w)
    (act : s.action = ACT_PROP_AMM) : w.prop s := by
  simp only [checkWitness,Bool.and_eq_true] at ok
  have hp := ok.2
  simp only [Witness.predicate,act,ACT_PROP_AMM] at hp
  exact hp

theorem prop_fill_witness {s : SpliffStatement} {w : Witness} (ok : checkWitness s w)
    (act : s.action = ACT_PROP_AMM) (fill : s.branch = 1) :
    let a := w.propState
    let b := w.propNext s
    let inVal := w.sold*(if s.asset = 0 then s.priceE6 else 1000000)
    let outVal := w.received*(if s.asset = 0 then 1000000 else s.priceE6)
    let fair := getLE w.context 96 8
    let dd := getLE w.context 104 8
    a.commit = w.context.extract 32 64 ∧ b.commit = w.context.extract 64 96 ∧
    a.stateSalt ≠ b.stateSalt ∧ a.curveCommit = sha256 w.propCurve.encode ∧
    s.policyCommit = w.context.extract 120 152 ∧
    b.highWaterNavE6 = max a.highWaterNavE6 (nav a.reserveA a.reserveB s.priceE6) ∧
    10000*max (outVal-inVal) (inVal-outVal) ≤ fair*outVal ∧
    (10000-dd)*b.highWaterNavE6 ≤ 10000*nav b.reserveA b.reserveB s.priceE6 ∧
    w.out0.value = w.received ∧ w.out1.value+w.sold = w.left.note.value ∧
    w.received < (if s.asset = 0 then a.reserveB else a.reserveA) := by
  intro a b i o fair dd
  have hp := prop_valid ok act
  have hn : s.branch ≠ 0 := by omega
  simp only [Witness.prop,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,hn,ite_false] at hp
  have prior := hp.2.1.2
  split at prior
  · simp [hn] at prior
  simp only [Bool.and_eq_true,beq_iff_eq] at prior
  obtain ⟨old,policy⟩ := prior
  obtain ⟨⟨⟨⟨⟨⟨_,salt⟩,_⟩,_⟩,_⟩,curve⟩,new⟩ := hp.2.1.1
  have hf := hp.2.2.2
  simp only [Witness.propFill,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hf
  obtain ⟨⟨⟨flow,_⟩,_⟩,risk⟩ := hf
  have guard := no_toxic_drain_sound risk
  have peak : b.highWaterNavE6 = max a.highWaterNavE6 (nav a.reserveA a.reserveB s.priceE6) := by
    simp [b,a,Witness.propNext,PropState.next,fill]
  refine ⟨old,new,salt,curve,policy,peak,guard.2.2.1,?_,flow.1.1.2,flow.2,flow.1.1.1.1.1.1.2⟩
  rw [peak]
  simp only [riskCheck,Bool.and_eq_true,decide_eq_true_eq] at risk
  exact risk.2

theorem prop_mint_witness {s : SpliffStatement} {w : Witness} (ok : checkWitness s w)
    (act : s.action = ACT_PROP_AMM) (lp : s.branch = 0) (deposit : s.asset = 0) :
    let a := w.propState
    w.left.note.value = w.sold ∧ w.right.note.value = w.received ∧
    w.out0.asset = ASSET_PROP_LP ∧ 0 < w.out0.value ∧
    w.out0.value = mint a.reserveA a.reserveB a.lpSupply w.sold w.received := by
  intro a
  have hp := prop_valid ok act
  simp only [Witness.prop,Bool.and_eq_true,beq_iff_eq,lp,ite_true] at hp
  have h := hp.2.2
  simp only [Witness.propLP,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,deposit,
    ASSET_PROP_LP,show (0 = 7) = False by decide,ite_false,and_assoc] at h
  obtain ⟨pos,_,_,_,_,x,_,y,amount,asset,value,_⟩ := h
  exact ⟨x,y,asset,value.symm ▸ pos,value.trans amount⟩

theorem prop_burn_witness {s : SpliffStatement} {w : Witness} (ok : checkWitness s w)
    (act : s.action = ACT_PROP_AMM) (lp : s.branch = 0) (burn : s.asset = ASSET_PROP_LP) :
    let a := w.propState
    let n := w.left.note.value
    0 < n ∧ n ≤ a.lpSupply ∧
    w.out0.value = n*a.reserveA/a.lpSupply ∧
    w.out1.value = n*a.reserveB/a.lpSupply := by
  intro a n
  have hp := prop_valid ok act
  simp only [Witness.prop,Bool.and_eq_true,beq_iff_eq,lp,ite_true] at hp
  have h := hp.2.2
  simp only [Witness.propLP,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,burn,ite_true] at h
  obtain ⟨pos,⟨⟨⟨⟨⟨⟨le,_,amount⟩,_⟩,dx⟩,dy⟩,_,x⟩,_,y⟩⟩ := h
  unfold n
  rw [amount]
  exact ⟨pos,le,x.trans dx,y.trans dy⟩

end Smashies.Spliff
