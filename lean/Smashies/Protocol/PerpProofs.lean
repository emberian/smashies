-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffWitness

/-! Consequences of the executable private check. A verifier receipt
does not by itself discharge the checkWitness premise. -/
namespace Smashies.Perp
open Spliff SpliffAbi

/-- A non-genesis opening binds both signed indices and the selected
    salt discipline. The all-zero market commitment is reserved for initialization. -/
theorem funded_market_step {v ctx : ByteArray} {act slot : Nat} {m n : PerpMarketState}
    (ok : marketOK v ctx act slot m n) (live : ctx.extract 32 64 ≠ zero32) :
    ctx.extract 32 64 = perpStateCommit v m ∧ ctx.extract 64 96 = perpStateCommit v n ∧
    ((m.stateSalt = zero32 ∧ n.stateSalt = zero32) ∨
     (m.stateSalt ≠ zero32 ∧ n.stateSalt ≠ zero32 ∧ n.stateSalt ≠ m.stateSalt)) ∧
    n.lastSlot = slot ∧ m.lastSlot ≤ slot ∧
    (n.cumFundLong - m.cumFundLong).natAbs ≤ PERP_MAX_FUND_STEP * (slot-m.lastSlot) ∧
    (n.cumFundShort - m.cumFundShort).natAbs ≤ PERP_MAX_FUND_STEP * (slot-m.lastSlot) := by
  simp only [marketOK,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,live,ite_false,
    funding_step_bounded] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨_,time⟩,salt⟩,fresh⟩,_⟩,_⟩,next⟩,⟨⟨⟨old,prior⟩,le,hl⟩,_,hs⟩⟩ := ok
  refine ⟨prior,next,?_,time,le,hl,hs⟩
  by_cases pub : publicPair (ctx.extract 32 64) m n
  · simp only [publicPair,Bool.and_eq_true,beq_iff_eq] at pub
    exact .inl ⟨pub.1.2,pub.2⟩
  · simp only [Bool.or_eq_true,pub,Bool.false_eq_true,false_or,bne_iff_ne] at old salt fresh
    exact .inr ⟨old,salt,fresh⟩

theorem mark_resets_basis {q : Position} {m : PerpMarketState} {price slot maturity : Nat}
    (ok : q.atMark m price slot maturity) :
    q.entryLongE6 = price ∧ q.entryShortE6 = price ∧
    q.fundSnapLong = m.cumFundLong ∧ q.fundSnapShort = m.cumFundShort ∧
    q.maturitySlot = slot + PERP_LEASE_SLOTS ∧ q.pnl m price = 0 := by
  simp only [Position.atMark,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨l,s⟩,fl⟩,fs⟩,mat⟩,next⟩ := ok
  exact ⟨l,s,fl,fs,mat.trans next,by
    simp [Position.pnl,rawPnl,pricePnl,fundingCost,l,s,fl,fs,Int.ofNat_eq_natCast]⟩

/-- Every accepted LP operation leaves at least the same gross cash per
    share, with the initial mint and final redemption included. -/
theorem lp_step_no_dilution {asset : Nat} {m n : PerpMarketState} {x y : Note}
    (ok : lpOK asset m n x y) (solvent : m.reservedCap ≤ m.lpTotal) :
    m.lpTotal * n.lpSupply ≤ n.lpTotal * m.lpSupply ∧
    n.reservedCap = m.reservedCap ∧ n.reservedCap ≤ n.lpTotal := by
  by_cases mint : asset = ASSET_MINT_A
  · simp only [lpOK,Bool.and_eq_true,beq_iff_eq,mint,ite_true,Bool.or_eq_true,bne_iff_ne] at ok
    obtain ⟨⟨⟨⟨⟨r,_⟩,_⟩,_⟩,_⟩,⟨⟨⟨⟨_,init⟩,shares⟩,t⟩,s⟩⟩ := ok
    refine ⟨?_,r.symm,by omega⟩
    rw [s,t,shares]
    by_cases empty : m.lpSupply = 0
    · rw [init.resolve_left (by omega),empty]
      simp
    · have h := Nat.div_mul_le_self (x.value*m.lpSupply) m.lpTotal
      rw [mintShares,ite_eq_right empty,Nat.mul_add,Nat.add_mul,
        Nat.mul_comm m.lpTotal (x.value*m.lpSupply/m.lpTotal)]
      omega
  · simp only [lpOK,Bool.and_eq_true,beq_iff_eq,mint,ite_false] at ok
    obtain ⟨⟨⟨⟨⟨r,_⟩,_⟩,_⟩,_⟩,⟨⟨⟨⟨_,accepted⟩,cash⟩,t⟩,s⟩⟩ := ok
    obtain ⟨_,fair,free⟩ := lp_mint_redeem_no_dilution_and_respects_reserved
      m.lpTotal m.reservedCap m.lpSupply 0 x.value accepted
    have supply : n.lpSupply = m.lpSupply - x.value := by omega
    have total : n.lpTotal = m.lpTotal - redeemCash m.lpTotal m.lpSupply x.value := by omega
    rw [supply,total,← r]
    exact ⟨fair,rfl,free⟩

theorem witness_open {s : SpliffStatement} {w : Witness}
    (ok : checkWitness s w) (a : s.action = ACT_PERP_OPEN) :
    let old := PerpMarketState.read w.reserves 0
    let new := PerpMarketState.read w.reserves 80
    let q := Position.read w.reserves 264
    w.left.note.asset = ASSET_MINT_A ∧ w.left.note.value = q.collateral ∧
    w.out0.asset = ASSET_PERP_POS ∧ w.out0.value = q.claim ∧
    new.lpTotal = old.lpTotal + q.collateral ∧
    new.reservedCap = old.reservedCap + q.claim ∧
    old.reservedCap + q.maxGain ≤ old.lpTotal := by
  intro old new q
  simp only [checkWitness,Bool.and_eq_true] at ok
  have h := ok.2
  simp +ground only [Witness.predicate,a,ACT_PERP_OPEN,Bool.and_eq_true] at h
  have hp := h.2
  simp only [check,ACT_PERP_LP,marketOK,positionOK,ACT_PERP_OPEN,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq,show (12:Nat) ≠ 11 by decide,ite_false,ite_true] at hp
  have safe := hp.1.2.1.1.1.1.1.1.1.2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,asset⟩,_⟩,c⟩,_⟩,_⟩,_⟩,_⟩,write⟩,total⟩,reserved⟩ := hp.2.2.2
  have note := write.1.2
  simp only [Position.matches,Bool.and_eq_true,beq_iff_eq] at note
  refine ⟨asset,c,note.1.1.1.1.1,note.1.1.1.1.2,total,reserved,?_⟩
  change new.reservedCap ≤ new.lpTotal at safe
  change new.lpTotal = old.lpTotal + q.collateral at total
  change new.reservedCap = old.reservedCap + (q.collateral + q.maxGain) at reserved
  omega

private theorem position_witness {s : SpliffStatement} {w : Witness}
    (ok : checkWitness s w) (a : s.action = ACT_PERP_SETTLE ∨ s.action = ACT_PERP_EXPIRE) :
    let old := PerpMarketState.read w.reserves 0
    let new := PerpMarketState.read w.reserves 80
    let p := Position.read w.reserves 160
    let q := Position.read w.reserves 264
    old.reservedCap ≤ old.lpTotal ∧
    w.context.extract 64 96 = perpStateCommit (w.pool.extract 32 64) new ∧
    positionOK w.context w.domain s.action s.branch s.priceE6 s.slot old new p q
      w.left.note w.right.note w.out0 := by
  simp only [checkWitness,Bool.and_eq_true] at ok
  have h := ok.2
  have hp : check (w.pool.extract 32 64) w.domain w.context w.reserves s.action s.asset
      s.branch s.priceE6 s.confE6 s.slot w.left.note w.right.note w.out0 w.out1 := by
    rcases a with a|a <;> rw [a] <;>
      simp +ground only [Witness.predicate,a,ACT_PERP_SETTLE,ACT_PERP_EXPIRE,Bool.and_eq_true] at h <;>
      exact h.2
  have other : s.action ≠ ACT_PERP_LP := by
    unfold ACT_PERP_LP; unfold ACT_PERP_SETTLE ACT_PERP_EXPIRE at a; omega
  simp only [check,other,marketOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,ite_false] at hp
  have market := hp.1.2
  exact ⟨market.1.1.1.1.1.1.1.1.2,market.1.2,hp.2.2⟩

theorem witness_cash_payout {s : SpliffStatement} {w : Witness}
    (ok : checkWitness s w) (a : s.action = ACT_PERP_SETTLE ∨ s.action = ACT_PERP_EXPIRE)
    (cash : s.branch = 0) :
    let old := PerpMarketState.read w.reserves 0
    let new := PerpMarketState.read w.reserves 80
    let p := Position.read w.reserves 160
    w.context.extract 64 96 = perpStateCommit (w.pool.extract 32 64) new ∧
    w.out0.asset = ASSET_MINT_A ∧ w.out0.pk = w.context.extract 160 192 ∧
    w.out0.value = traderEquity p.collateral p.maxGain (p.pnl new s.priceE6) ∧
    new.lpTotal + w.out0.value = old.lpTotal ∧ new.reservedCap + p.claim = old.reservedCap ∧
    new.reservedCap ≤ new.lpTotal := by
  intro old new p
  obtain ⟨backed,commit,h⟩ := position_witness ok a
  have other : s.action ≠ ACT_PERP_OPEN := by
    unfold ACT_PERP_OPEN; unfold ACT_PERP_SETTLE ACT_PERP_EXPIRE at a; omega
  simp only [positionOK,beq_iff_eq,other,ite_false,cash,show (0:Nat) ≠ 1 by decide,
    recenter,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨_,asset⟩,pk⟩,paid⟩,gross⟩,reserve⟩ := h.2.2
  refine ⟨commit,asset,pk,paid,by rw [paid]; exact gross,reserve,?_⟩
  have cap := (equity_clamp p.collateral p.maxGain (p.pnl new s.priceE6)).2
  change new.lpTotal + traderEquity p.collateral p.maxGain (p.pnl new s.priceE6) = old.lpTotal at gross
  change new.reservedCap + (p.collateral + p.maxGain) = old.reservedCap at reserve
  change old.reservedCap ≤ old.lpTotal at backed
  omega

theorem witness_rollover {s : SpliffStatement} {w : Witness}
    (ok : checkWitness s w) (a : s.action = ACT_PERP_SETTLE) (roll : s.branch = 1) :
    let old := PerpMarketState.read w.reserves 0
    let new := PerpMarketState.read w.reserves 80
    let p := Position.read w.reserves 160
    let q := Position.read w.reserves 264
    q.claim = p.claim ∧ new.lpTotal = old.lpTotal ∧ new.reservedCap = old.reservedCap ∧
    s.slot ≤ p.maturitySlot ∧
    grossNotional p.longSize p.shortSize s.priceE6 * PERP_MM_BPS ≤ q.collateral * 10000 := by
  intro old new p q
  obtain ⟨_,_,h⟩ := position_witness ok (.inl a)
  simp only [positionOK,beq_iff_eq,a,ACT_PERP_SETTLE,ACT_PERP_OPEN,ite_false,roll,
    show (13:Nat) ≠ 12 by decide,ite_true,recenter,Bool.and_eq_true,decide_eq_true_eq] at h
  have mat := h.2.1.1.1.2
  obtain ⟨⟨⟨⟨⟨⟨⟨health,_⟩,_⟩,_⟩,c⟩,g⟩,t⟩,r⟩ := h.2.2
  have margin := (heartbeat_requires_maintenance_margin _ _ _ _ _ _ _).mp health
  rw [mat] at margin
  refine ⟨?_,t,r,margin.1,?_⟩
  · change q.collateral = _ at c
    change q.maxGain = _ at g
    rw [Position.claim,c,g]
    exact clamped_conservation_exact _ _ _
  · change q.collateral = _ at c
    rw [c]
    exact margin.2

end Smashies.Perp
