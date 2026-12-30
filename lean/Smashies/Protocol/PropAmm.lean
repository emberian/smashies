-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffCircuit

/-! Private inventory, public risk limits. All products are in naturals.
Flow is denominated in the asset withdrawn from the pool. NAV uses
equal-decimal A/B atoms, with each B atom marked at one million. -/
namespace Smashies.PropAmm
open Spliff SpliffAbi

structure PropState where
  reserveA : Nat
  reserveB : Nat
  lpSupply : Nat
  highWaterNavE6 : Nat
  windowSlot : Nat
  cumBuyFlow : Nat
  cumSellFlow : Nat
  curveCommit : ByteArray
  stateSalt : ByteArray
  deriving Inhabited

structure Curve where
  anchorBps : Nat
  impactBps : Nat
  skewBps : Nat
  secretLut : ByteArray
  curveSalt : ByteArray
  deriving Inhabited

def Curve.encode (c : Curve) :=
  frame #[le c.anchorBps 8,le c.impactBps 8,le c.skewBps 8,c.secretLut,c.curveSalt]

def PropState.encode (s : PropState) :=
  frame #[le s.reserveA 8,le s.reserveB 8,le s.lpSupply 8,le s.highWaterNavE6 16,
    le s.windowSlot 8,le s.cumBuyFlow 8,le s.cumSellFlow 8,s.curveCommit,s.stateSalt]

def PropState.message (s : PropState) := frame #[tag TAG_PROP_STATE,s.encode]
def PropState.commit (s : PropState) := sha256 s.message

theorem state_preimage (s : PropState) (c : Curve) (h : s.curveCommit = sha256 c.encode) :
    s.commit = sha256 (frame #[tag 0x38,frame #[le s.reserveA 8,le s.reserveB 8,
      le s.lpSupply 8,le s.highWaterNavE6 16,le s.windowSlot 8,le s.cumBuyFlow 8,
      le s.cumSellFlow 8,sha256 (frame #[le c.anchorBps 8,le c.impactBps 8,le c.skewBps 8,
        c.secretLut,c.curveSalt]),s.stateSalt]]) := by
  unfold PropState.commit PropState.message PropState.encode
  rw [h]
  rfl

def impact (flow qty : Nat) := (2*flow+qty)*qty

/-- Equality of exact impact numerators before token rounding. -/
theorem split_order_exact_impact_invariance (f q₁ q₂ : Nat) :
    impact f q₁ + impact (f+q₁) q₂ = (2*f+q₁+q₂)*(q₁+q₂) := by
  unfold impact
  grind

def mint (x y supply dx dy : Nat) :=
  if supply == 0 then min dx dy else min (dx*supply/x) (dy*supply/y)

def redeem (x supply shares : Nat) := shares*x/supply

/-- The original LP's claim on either reserve cannot shrink on entry.
An immediate exit of the new shares cannot take more than was deposited. -/
theorem lp_mint_redeem_no_dilution (x y supply dx dy : Nat) (hs : 0 < supply) :
    let m := mint x y supply dx dy
    x*(supply+m) ≤ (x+dx)*supply ∧ y*(supply+m) ≤ (y+dy)*supply ∧
    redeem (x+dx) (supply+m) m ≤ dx ∧ redeem (y+dy) (supply+m) m ≤ dy := by
  intro m
  have bound (r d : Nat) (h : m ≤ d*supply/r) :
      r*(supply+m) ≤ (r+d)*supply ∧ redeem (r+d) (supply+m) m ≤ d := by
    have hm := Nat.le_trans (Nat.mul_le_mul_right r h) (Nat.div_mul_le_self (d*supply) r)
    constructor
    · rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm r m]
      exact Nat.add_le_add_left hm _
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.mul_comm (supply + m) d, Nat.mul_comm m d, Nat.mul_add d]
      exact Nat.add_le_add_right hm _
  have he : m = min (dx*supply/x) (dy*supply/y) := by simp [m,mint,Nat.ne_of_gt hs]
  have hx := bound x dx (by rw [he]; exact Nat.min_le_left _ _)
  have hy := bound y dy (by rw [he]; exact Nat.min_le_right _ _)
  exact ⟨hx.1,hy.1,hx.2,hy.2⟩

theorem redemption_floor (x supply shares : Nat) (hs : 0 < supply) :
    redeem x supply shares * supply ≤ shares*x ∧
    shares*x < (redeem x supply shares + 1)*supply := by
  exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _)⟩

def spreadCenti (baseBps confBps staleCentiBps age : Nat) :=
  100*(baseBps+confBps) + staleCentiBps*age

theorem staleness_widens_maker_protection (base conf stale age extra : Nat) :
    spreadCenti base conf stale (age+extra) =
      100*(base+conf) + stale*age + stale*extra ∧
    spreadCenti base conf stale age ≤ spreadCenti base conf stale (age+extra) := by
  simp [spreadCenti,Nat.mul_add,← Nat.add_assoc]

def nav (a b price : Nat) := a*price + b*1000000

def riskCheck (fair drawdown hw before after inVal outVal : Nat) : Bool :=
  fair < 10000 && drawdown < 10000 &&
  10000*((outVal-inVal)+(inVal-outVal)) ≤ fair*outVal &&
  (10000-drawdown)*max hw before ≤ 10000*after

/-- At a checked mark the manager cannot exceed either public risk
budget. The gap is unsigned in both trade directions. -/
theorem no_toxic_drain_sound {fair dd hw before after i o : Nat}
    (h : riskCheck fair dd hw before after i o = true) :
    fair < 10000 ∧ dd < 10000 ∧
    10000*max (o-i) (i-o) ≤ fair*o ∧
    (10000-dd)*hw ≤ 10000*after ∧ (10000-dd)*before ≤ 10000*after := by
  simp only [riskCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,by omega,
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)) h.2,
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)) h.2⟩

/-- Peak over any number of successive observations at unchanged supply.
A deposit or burn rebases the absolute NAV benchmark per share. -/
theorem high_water_forever (hw : Nat) (marks : List Nat) :
    hw ≤ marks.foldl max hw ∧ ∀ v ∈ marks, v ≤ marks.foldl max hw := by
  induction marks generalizing hw with
  | nil => simp
  | cons v tail ih =>
    have step := ih (max hw v)
    simp only [List.foldl_cons,List.mem_cons]
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) step.1,fun x h =>
      h.elim (fun hx => Nat.le_trans (Nat.le_of_eq hx) (Nat.le_trans (Nat.le_max_right _ _) step.1)) (step.2 x)⟩

def rebase (hw before after supply next : Nat) :=
  if supply == 0 then after else max after ((max hw before*next+supply-1)/supply)

theorem rebase_preserves_peak (hw before after supply next : Nat) (hs : 0 < supply) :
    max hw before * next ≤ rebase hw before after supply next * supply ∧
    after ≤ rebase hw before after supply next := by
  simp only [rebase,beq_iff_eq,Nat.ne_of_gt hs,ite_false]
  refine ⟨?_,Nat.le_max_left _ _⟩
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
  have h := (Nat.div_lt_iff_lt_mul hs).mp
    (Nat.lt_succ_self ((max hw before*next+supply-1)/supply))
  rw [Nat.succ_mul] at h
  omega

def PropState.buy (s : PropState) (slot : Nat) :=
  if s.windowSlot == slot then s.cumBuyFlow else 0

def PropState.sell (s : PropState) (slot : Nat) :=
  if s.windowSlot == slot then s.cumSellFlow else 0

def PropState.next (s : PropState) (branch asset sold received shares slot price : Nat)
    (curve : Curve) (salt : ByteArray) : PropState :=
  let fill := branch == 1
  let burn := asset == ASSET_PROP_LP
  let x := s.reserveA
  let y := s.reserveB
  let a := if fill then (if asset == 0 then x+sold else x-received)
           else if burn then x-sold else x+sold
  let b := if fill then (if asset == 0 then y-received else y+sold)
           else if burn then y-received else y+received
  let n := if fill then s.lpSupply else if burn then s.lpSupply-shares else s.lpSupply+shares
  let before := nav x y price
  let hw := if fill then max s.highWaterNavE6 before
            else rebase s.highWaterNavE6 before (nav a b price) s.lpSupply n
  ⟨a,b,n,hw,slot,s.buy slot + (if fill && asset == 1 then received else 0),
    s.sell slot + (if fill && asset == 0 then received else 0),sha256 curve.encode,salt⟩

/-- A deposit between two trades cannot zero the running impact counter. -/
theorem window_flows (s : PropState) (branch asset sold received shares slot price : Nat)
    (curve : Curve) (salt : ByteArray) :
    let t := s.next branch asset sold received shares slot price curve salt
    t.windowSlot = slot ∧
    t.cumBuyFlow = (if s.windowSlot = slot then s.cumBuyFlow else 0) +
      (if branch = 1 ∧ asset = 1 then received else 0) ∧
    t.cumSellFlow = (if s.windowSlot = slot then s.cumSellFlow else 0) +
      (if branch = 1 ∧ asset = 0 then received else 0) ∧
    t.curveCommit = sha256 curve.encode ∧ t.stateSalt = salt := by
  simp [PropState.next,PropState.buy,PropState.sell]

theorem fill_balances (s : PropState) (asset sold received slot price : Nat) (curve : Curve) (salt : ByteArray) :
    let t := s.next 1 asset sold received 0 slot price curve salt
    t.reserveA = (if asset = 0 then s.reserveA+sold else s.reserveA-received) ∧
    t.reserveB = (if asset = 0 then s.reserveB-received else s.reserveB+sold) ∧
    t.lpSupply = s.lpSupply ∧
    t.highWaterNavE6 = max s.highWaterNavE6 (s.reserveA*price+s.reserveB*1000000) := by
  simp [PropState.next,nav]

theorem lp_balances (s : PropState) (asset dx dy m slot price : Nat) (curve : Curve) (salt : ByteArray) :
    let t := s.next 0 asset dx dy m slot price curve salt
    t.reserveA = (if asset = 7 then s.reserveA-dx else s.reserveA+dx) ∧
    t.reserveB = (if asset = 7 then s.reserveB-dy else s.reserveB+dy) ∧
    t.lpSupply = (if asset = 7 then s.lpSupply-m else s.lpSupply+m) ∧
    t.highWaterNavE6 = rebase s.highWaterNavE6 (nav s.reserveA s.reserveB price)
      (nav t.reserveA t.reserveB price) s.lpSupply t.lpSupply := by
  simp [PropState.next,ASSET_PROP_LP]

/-- Exact cross multiplication. There is no per-fill flooring of impact.
Inventory pressure widens the quote when the incoming side is already heavy. -/
def quote (c : Curve) (flow qty unitOut inVal price conf stale age : Nat) (heavy : Bool) : Bool :=
  let spread := spreadCenti (c.anchorBps + if heavy then c.skewBps else 0)
    ((conf*10000+price-1)/price) stale age
  unitOut*(qty*(1000000+spread)+100*c.impactBps*impact flow qty) ≤ inVal*1000000

theorem quote_floor (c : Curve) (f q u v p b r t : Nat) (heavy : Bool) :
    quote c f q u v p b r t heavy = true ↔
    u*(q*(1000000+(100*((c.anchorBps + if heavy then c.skewBps else 0) +
      (b*10000+p-1)/p)+r*t))+100*c.impactBps*((2*f+q)*q)) ≤ v*1000000 := by
  exact decide_eq_true_iff

end Smashies.PropAmm
