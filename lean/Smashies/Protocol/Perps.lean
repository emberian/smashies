-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffAbi

/-! Perpetuals accounting, with unbounded intermediates. The reserved part
of gross pool cash includes trader collateral. Only the excess over that
reservation is available for redemption. Funding indices are signed
millionths of a cash unit per unit of exposure. -/
namespace Smashies.Perp

def traderEquity (C G : Nat) (pnl : Int) : Nat :=
  min (C + G) (Int.ofNat C + pnl).toNat

def lpReturn (C G : Nat) (pnl : Int) := C + G - traderEquity C G pnl

theorem equity_clamp (C G : Nat) (pnl : Int) :
    traderEquity C G pnl = min (C + G) (Int.ofNat C + pnl).toNat ∧
    traderEquity C G pnl ≤ C + G := ⟨rfl, Nat.min_le_left _ _⟩

theorem clamped_conservation_exact (C G : Nat) (pnl : Int) :
    traderEquity C G pnl + lpReturn C G pnl = C + G :=
  Nat.add_sub_of_le (equity_clamp C G pnl).2

theorem open_reserves_claim (total reserved C G : Nat)
    (free : reserved + G ≤ total) :
    reserved + (C + G) ≤ total + C ∧
    total + C - (reserved + (C + G)) = total - reserved - G := by omega

/-- G-only reservation would require 9 ≤ 8 in this example. -/
theorem gain_only_counterexample :
    10 - 1 > 10 - (1 + 1) + lpReturn 1 1 1 := by decide

/-- This also proves there is no truncation in the gross debit. The
released amount is the full invariant claim, even after a heartbeat. -/
theorem zero_bad_debt_all_prices {total reserved C G : Nat} (pnl : Int)
    (backed : reserved ≤ total) (locked : C + G ≤ reserved) :
    traderEquity C G pnl ≤ total ∧
    reserved - (C + G) ≤ total - traderEquity C G pnl ∧
    total - traderEquity C G pnl = total - (C + G) + lpReturn C G pnl ∧
    total - traderEquity C G pnl - (reserved - (C + G)) =
      total - reserved + lpReturn C G pnl := by
  have h := clamped_conservation_exact C G pnl
  omega

def pricePnl (long short entryLong entryShort price : Nat) : Int :=
  (Int.ofNat long * (Int.ofNat price - entryLong)) / 1000000 +
  (Int.ofNat short * (Int.ofNat entryShort - price)) / 1000000

def fundingCost (long short : Nat) (snapL snapS fundL fundS : Int) : Int :=
  (Int.ofNat long * (fundL - snapL) + Int.ofNat short * (fundS - snapS)) / 1000000

def rawPnl (long short entryLong entryShort price : Nat) (snapL snapS fundL fundS : Int) :=
  pricePnl long short entryLong entryShort price - fundingCost long short snapL snapS fundL fundS

theorem portfolio_formula (l s el es p : Nat) (a b x y : Int) :
    rawPnl l s el es p a b x y =
      (Int.ofNat l * (Int.ofNat p - el)) / 1000000 +
      (Int.ofNat s * (Int.ofNat es - p)) / 1000000 -
      (Int.ofNat l * (x-a) + Int.ofNat s * (y-b)) / 1000000 := rfl

/-- The linear terms cancel exactly. Separate floors have one unit of
dust unless the long leg's numerator is divisible by the scale. -/
theorem hedged_delta_neutral_pnl_cancels (size entry price : Nat) :
    let d := Int.ofNat size * (Int.ofNat price - entry)
    d + Int.ofNat size * (Int.ofNat entry - price) = 0 ∧
    pricePnl size size entry entry price =
      if d % 1000000 = 0 then 0 else -1 := by
  intro d
  have flip : Int.ofNat size * (Int.ofNat entry - price) = -d := by
    unfold d
    rw [← Int.mul_neg, Int.neg_sub]
    rfl
  unfold pricePnl
  rw [flip]
  unfold d
  split <;> omega

def fundingOK (old next : Int) (last slot rate : Nat) : Bool :=
  last ≤ slot && (next-old).natAbs ≤ rate * (slot-last)

theorem funding_step_bounded (old next : Int) (last slot rate : Nat) :
    fundingOK old next last slot rate = true ↔
      last ≤ slot ∧ (next-old).natAbs ≤ rate * (slot-last) := by
  simp [fundingOK]

/-- Round gross exposure up for the maintenance test. -/
def grossNotional (long short price : Nat) :=
  ((long + short) * price + 999999) / 1000000

def heartbeatOK (slot maturity equity long short price mmBps : Nat) : Bool :=
  slot ≤ maturity && equity * 10000 ≥ grossNotional long short price * mmBps

theorem heartbeat_requires_maintenance_margin (t m e l s p b : Nat) :
    heartbeatOK t m e l s p b = true ↔
      t ≤ m ∧ (((l+s)*p+999999)/1000000)*b ≤ e*10000 := by
  simp [heartbeatOK,grossNotional]

def recenter (C G : Nat) (pnl : Int) := (traderEquity C G pnl, lpReturn C G pnl)

theorem heartbeat_preserves_total_claim (C G : Nat) (pnl : Int) :
    (recenter C G pnl).1 + (recenter C G pnl).2 = C + G :=
  clamped_conservation_exact C G pnl

def mintShares (total supply cash : Nat) :=
  if supply = 0 then cash else cash * supply / total

def redeemCash (total supply shares : Nat) := shares * total / supply

def redeemOK (total reserved supply shares : Nat) : Bool :=
  0 < shares && shares ≤ supply && 0 < redeemCash total supply shares &&
    reserved + redeemCash total supply shares ≤ total

theorem lp_mint_redeem_no_dilution_and_respects_reserved (total reserved supply cash shares : Nat)
    (accepted : redeemOK total reserved supply shares) :
    (total + cash) * supply ≥ total * (supply + mintShares total supply cash) ∧
    (total - redeemCash total supply shares) * supply ≥ total * (supply - shares) ∧
    reserved ≤ total - redeemCash total supply shares := by
  simp only [redeemOK,Bool.and_eq_true,decide_eq_true_eq] at accepted
  have pos : supply ≠ 0 := by omega
  have mint := Nat.div_mul_le_self (cash*supply) total
  have burn := Nat.div_mul_le_self (shares*total) supply
  rw [Nat.mul_comm shares total] at burn
  simp only [mintShares,ite_eq_right pos,redeemCash,Nat.add_mul,Nat.mul_add,Nat.sub_mul,Nat.mul_sub]
  rw [Nat.mul_comm total (cash*supply/total),Nat.mul_comm shares total]
  unfold redeemCash at accepted
  rw [Nat.mul_comm shares total] at accepted
  omega

theorem lp_rounding (t r s a q : Nat) :
    mintShares t s a = (if s = 0 then a else a*s/t) ∧
    redeemCash t s q = q*t/s ∧
    (redeemOK t r s q = true ↔ 0 < q ∧ q ≤ s ∧ 0 < q*t/s ∧ r+q*t/s ≤ t) := by
  simp only [mintShares,redeemCash,redeemOK,and_assoc,Bool.and_eq_true,decide_eq_true_eq,eq_self, true_and]
  constructor
  · rintro ⟨a₁,a₂,h,k⟩
    exact ⟨a₁,a₂,of_decide_eq_true h,of_decide_eq_true k⟩
  · rintro ⟨a₁,a₂,h,k⟩
    exact ⟨a₁,a₂,decide_eq_true h,decide_eq_true k⟩

def expired (slot maturity : Nat) := decide (slot > maturity)

theorem expired_lease_unlocks_lp_reserve {slot maturity total reserved C G : Nat}
    (pnl : Int) (late : expired slot maturity) (backed : reserved ≤ total)
    (locked : C + G ≤ reserved) (positive : 0 < C + G) :
    maturity < slot ∧ reserved - (C + G) < reserved ∧
    total - traderEquity C G pnl - (reserved - (C + G)) =
      total - reserved + lpReturn C G pnl := by
  exact ⟨of_decide_eq_true late, by omega, (zero_bad_debt_all_prices pnl backed locked).2.2.2⟩

end Smashies.Perp
