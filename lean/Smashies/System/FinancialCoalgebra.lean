-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.System.CheckTurn
import Smashies.Protocol.PropProofs
import Smashies.Spliff.SpliffProofs

/-! Open financial specifications. Observations and actions are inputs.
    Safety quantifies over every accepted successor, without a fairness assumption. -/
namespace Smashies.Coalgebra
open SpliffAbi

structure OpenSystem (Obs Act Out State : Type) where
  step : Obs → State → Act → Out → State → Prop

section Calculus
variable {O A Y S B T C U : Type} {sys : OpenSystem O A Y S}
  {P Q X : S → Prop} {s : S}

def PostFixpoint (sys : OpenSystem O A Y S) (P X : S → Prop) : Prop :=
  ∀ s, X s → P s ∧ ∀ o a y t, sys.step o s a y t → X t

/-- Greatest fixpoint ν X. P ∩ □X over open adversarial transitions. -/
def Always (sys : OpenSystem O A Y S) (P : S → Prop) (s : S) : Prop :=
  ∃ X, PostFixpoint sys P X ∧ X s

theorem always_coinduct (closed : PostFixpoint sys P X) (start : X s) :
    Always sys P s := ⟨X,closed,start⟩

theorem always_unfold_iff :
    Always sys P s ↔ P s ∧ ∀ o a y t, sys.step o s a y t → Always sys P t := by
  constructor
  · rintro ⟨X,h,x⟩
    exact ⟨(h s x).1,fun o a y t e => ⟨X,h,(h s x).2 o a y t e⟩⟩
  · intro h
    refine ⟨fun t => t = s ∨ Always sys P t,?_,.inl rfl⟩
    rintro t (rfl | ⟨X,hx,x⟩)
    · exact ⟨h.1,fun o a y u e => .inr (h.2 o a y u e)⟩
    · exact ⟨(hx t x).1,fun o a y u e => .inr ⟨X,hx,(hx t x).2 o a y u e⟩⟩

theorem always_mono (implies : ∀ t, P t → Q t) (safe : Always sys P s) : Always sys Q s := by
  obtain ⟨X,h,x⟩ := safe
  exact ⟨X,fun t p => ⟨implies t (h t p).1,(h t p).2⟩,x⟩

theorem always_infinite_stream (obs : Nat → O) (acts : Nat → A) (outs : Nat → Y)
    (states : Nat → S) (start : Always sys P (states 0))
    (run : ∀ i, sys.step (obs i) (states i) (acts i) (outs i) (states (i+1))) :
    ∀ i, P (states i) := by
  obtain ⟨X,h,x⟩ := start
  intro i
  apply (h _ _).1
  induction i with
  | zero => exact x
  | succ i ih => exact (h _ ih).2 _ _ _ _ (run i)

def Simulates (impl : OpenSystem O A Y S) (spec : OpenSystem O B Y T)
    (R : S → T → Prop) : Prop :=
  ∀ s t, R s t → ∀ o a y u, impl.step o s a y u →
    ∃ b v, spec.step o t b y v ∧ R u v

def Refines (impl : OpenSystem O A Y S) (spec : OpenSystem O B Y T) (s : S) (t : T) : Prop :=
  ∃ R, Simulates impl spec R ∧ R s t

theorem refines_refl (sys : OpenSystem O A Y S) (s : S) : Refines sys sys s s :=
  ⟨Eq,by rintro _ _ rfl o a y u e; exact ⟨a,u,e,rfl⟩,rfl⟩

variable {mid : OpenSystem O B Y T} {spec : OpenSystem O C Y U} {t : T} {u : U}

theorem refines_trans (left : Refines sys mid s t) (right : Refines mid spec t u) :
    Refines sys spec s u := by
  obtain ⟨R,r,x⟩ := left
  obtain ⟨D,d,z⟩ := right
  refine ⟨fun i k => ∃ j, R i j ∧ D j k,?_,t,x,z⟩
  rintro i k ⟨j,ij,jk⟩ o a y i' e
  obtain ⟨b,j',f,h⟩ := r i j ij o a y i' e
  obtain ⟨c,k',g,l⟩ := d j k jk o b y j' f
  exact ⟨c,k',g,j',h,l⟩

theorem always_pullback_of_refines {R : S → U → Prop} {Ps : U → Prop}
    (sim : Simulates sys spec R) (rel : R s u) (safe : Always spec Ps u)
    (lift : ∀ i j, R i j → Ps j → P i) : Always sys P s := by
  obtain ⟨X,h,x⟩ := safe
  refine ⟨fun i => ∃ j, R i j ∧ X j,?_,u,rel,x⟩
  rintro i ⟨j,r,p⟩
  refine ⟨lift i j r (h _ p).1,?_⟩
  intro o a y i' e
  obtain ⟨b,j',f,l⟩ := sim i j r o a y i' e
  exact ⟨j',l,(h _ p).2 _ _ _ _ f⟩
end Calculus

/-! A book holds the gross cash once. Each live lease reserves its entire claim. -/
open Perp

structure MarketObs where
  priceE6 : Nat
  confE6 : Nat
  slot : Nat
  nextFundLong : Int := 0
  nextFundShort : Int := 0

abbrev Leases := List (Nat × Position)

structure PerpBook where
  market : PerpMarketState
  leases : Leases

def genesisPerpBook : PerpBook := ⟨genesis,[]⟩

def totalLeaseClaims (xs : Leases) := (xs.map fun x => x.2.claim).sum

def PerpBookInv (b : PerpBook) : Prop :=
  (b.leases.map Prod.fst).Nodup ∧ totalLeaseClaims b.leases = b.market.reservedCap ∧
    b.market.reservedCap ≤ b.market.lpTotal

def MarketObs.admitted (o : MarketObs) (m : PerpMarketState) : Prop :=
  o.confE6 < o.priceE6 ∧
  fundingOK m.cumFundLong o.nextFundLong m.lastSlot o.slot PERP_MAX_FUND_STEP ∧
  fundingOK m.cumFundShort o.nextFundShort m.lastSlot o.slot PERP_MAX_FUND_STEP

def MarketObs.mark (o : MarketObs) (m : PerpMarketState) : PerpMarketState :=
  {m with lastSlot := o.slot, cumFundLong := o.nextFundLong, cumFundShort := o.nextFundShort}

def payout (m : PerpMarketState) (price : Nat) (p : Position) :=
  traderEquity p.collateral p.maxGain (p.pnl m price)

def massPayout (m : PerpMarketState) (marks : Nat → Nat) (xs : Leases) :=
  (xs.map fun x => payout m (marks x.1) x.2).sum

theorem perp_simultaneous_crash_spike_mass_payout_solvent (b : PerpBook)
    (inv : PerpBookInv b) (marks : Nat → Nat) :
    massPayout b.market marks b.leases ≤ b.market.reservedCap ∧
    massPayout b.market marks b.leases ≤ b.market.lpTotal ∧
    b.market.lpTotal - b.market.reservedCap ≤ b.market.lpTotal - massPayout b.market marks b.leases := by
  have bound (xs : Leases) : massPayout b.market marks xs ≤ totalLeaseClaims xs := by
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      simp only [massPayout,totalLeaseClaims,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (equity_clamp _ _ _).2 ih
  have cover := inv.2
  have paid := bound b.leases
  omega

inductive PerpAct where
  | lpMint (cash : Nat)
  | lpRedeem (shares : Nat)
  | openLease (id : Nat) (pos : Position)
  | heartbeatLease (id : Nat)
  | closeLease (id : Nat)
  | expireLease (id : Nat)

/-- This economic model omits the fresh credential salt. Only the funding
    indices enter PnL, so the reference balances in the mark are immaterial. -/
def atObservation (o : MarketObs) (long short : Nat) (claim : Nat × Nat) : Position :=
  ⟨long,short,claim.1,claim.2,o.priceE6,o.priceE6,o.nextFundLong,o.nextFundShort,
    o.slot + PERP_LEASE_SLOTS,.empty⟩

def roll (o : MarketObs) (p : Position) : Position :=
  atObservation o p.longSize p.shortSize
    (recenter p.collateral p.maxGain (p.pnl (o.mark genesis) o.priceE6))

def refresh (o : MarketObs) (i : Nat) (xs : Leases) : Leases :=
  xs.map fun x => (x.1,if x.1 = i then roll o x.2 else x.2)

def removeLease (i : Nat) (xs : Leases) : Leases := xs.filter (fun x => x.1 != i)

def closeBook (o : MarketObs) (b : PerpBook) (i : Nat) (p : Position) : PerpBook :=
  let m := o.mark b.market
  ⟨{m with
    lpTotal := m.lpTotal - payout m o.priceE6 p,
    reservedCap := m.reservedCap - p.claim},removeLease i b.leases⟩

/-- Output is cash paid by the market. Inflows are determined by the action. -/
inductive PerpMove (o : MarketObs) (b : PerpBook) : PerpAct → Nat → PerpBook → Prop where
  | mint (cash : Nat) (positive : 0 < cash)
      (init : b.market.lpSupply = 0 → b.market.lpTotal = 0)
      (shares : 0 < mintShares b.market.lpTotal b.market.lpSupply cash) :
      PerpMove o b (.lpMint cash) 0
        ⟨{o.mark b.market with
          lpTotal := b.market.lpTotal + cash,
          lpSupply := b.market.lpSupply + mintShares b.market.lpTotal b.market.lpSupply cash},b.leases⟩
  | redeem (q : Nat) (ok : redeemOK b.market.lpTotal b.market.reservedCap b.market.lpSupply q) :
      PerpMove o b (.lpRedeem q) (redeemCash b.market.lpTotal b.market.lpSupply q)
        ⟨{o.mark b.market with
          lpTotal := b.market.lpTotal - redeemCash b.market.lpTotal b.market.lpSupply q,
          lpSupply := b.market.lpSupply - q},b.leases⟩
  | enter (i : Nat) (p : Position) (fresh : i ∉ b.leases.map Prod.fst)
      (funded : 0 < b.market.lpSupply) (cash : 0 < p.collateral) (gain : 0 < p.maxGain)
      (lo : p.collateral*1000000 ≤ (p.longSize+p.shortSize)*o.priceE6)
      (hi : (p.longSize+p.shortSize)*o.priceE6 ≤ p.collateral*20000000)
      (basis : p.atMark (o.mark b.market) o.priceE6 o.slot p.maturitySlot)
      (cap : b.market.reservedCap + p.claim ≤ b.market.lpTotal + p.collateral) :
      PerpMove o b (.openLease i p) 0
        ⟨{o.mark b.market with
          lpTotal := b.market.lpTotal + p.collateral,
          reservedCap := b.market.reservedCap + p.claim},(i,p)::b.leases⟩
  | heartbeat (i : Nat) (p : Position) (live : (i,p) ∈ b.leases)
      (ok : heartbeatOK o.slot p.maturitySlot (payout (o.mark b.market) o.priceE6 p)
        p.longSize p.shortSize o.priceE6 PERP_MM_BPS) :
      PerpMove o b (.heartbeatLease i) 0 ⟨o.mark b.market,refresh o i b.leases⟩
  | settle (i : Nat) (p : Position) (live : (i,p) ∈ b.leases) :
      PerpMove o b (if o.slot ≤ p.maturitySlot then .closeLease i else .expireLease i)
        (payout (o.mark b.market) o.priceE6 p) (closeBook o b i p)

def PerpBookSys : OpenSystem MarketObs PerpAct Nat PerpBook :=
  ⟨fun o b a y t => o.admitted b.market ∧ PerpMove o b a y t⟩

private theorem remove_claim {xs : Leases} {i : Nat} {p : Position}
    (ids : (xs.map Prod.fst).Nodup) (mem : (i,p) ∈ xs) :
    ((removeLease i xs).map Prod.fst).Nodup ∧
    totalLeaseClaims (removeLease i xs) + p.claim = totalLeaseClaims xs := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp ids
    rcases List.mem_cons.mp mem with rfl | mem
    · have keep : removeLease i xs = xs := by
        apply List.filter_eq_self.mpr
        intro a ha
        exact bne_iff_ne.mpr fun h => fresh (List.mem_map.mpr ⟨a,ha,h⟩)
      unfold removeLease at keep
      simp [removeLease,keep,totalLeaseClaims,tail,Nat.add_comm]
    · have ne : x.1 ≠ i := fun h => fresh (List.mem_map.mpr ⟨(i,p),mem,h.symm⟩)
      obtain ⟨nd,sum⟩ := ih tail mem
      have skip : removeLease i (x::xs) = x :: removeLease i xs := by simp [removeLease,ne]
      rw [skip]
      refine ⟨List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
      · intro bad
        obtain ⟨a,ha,eq⟩ := List.mem_map.mp bad
        exact fresh (List.mem_map.mpr ⟨a,(List.mem_filter.mp ha).1,eq⟩)
      · simp only [totalLeaseClaims,List.map_cons,List.sum_cons] at sum ⊢
        omega

private theorem perp_step {b t : PerpBook} {a : PerpAct} {o : MarketObs} {y : Nat}
    (inv : PerpBookInv b) (e : PerpBookSys.step o b a y t) : PerpBookInv t := by
  obtain ⟨nd,sum,cap⟩ := inv
  cases e.2 with
  | mint => exact ⟨nd,sum,Nat.le_trans cap (Nat.le_add_right _ _)⟩
  | redeem q ok =>
    exact ⟨nd,sum,(lp_mint_redeem_no_dilution_and_respects_reserved _ _ _ 0 q ok).2.2⟩
  | enter i p fresh _ _ _ _ _ _ bound =>
    refine ⟨List.nodup_cons.mpr ⟨fresh,nd⟩,?_,bound⟩
    simp [totalLeaseClaims] at sum ⊢
    omega
  | heartbeat i p live ok =>
    have same (x : Nat × Position) :
        (if x.1 = i then roll o x.2 else x.2).claim = x.2.claim := by
      split
      · exact heartbeat_preserves_total_claim _ _ _
      · rfl
    refine ⟨by simpa [refresh,List.map_map,Function.comp_def] using nd,?_,cap⟩
    simpa [totalLeaseClaims,refresh,List.map_map,Function.comp_def,same,MarketObs.mark] using sum
  | settle i p mem =>
    obtain ⟨nd',rem⟩ := remove_claim nd mem
    have bound := (equity_clamp p.collateral p.maxGain (p.pnl (o.mark b.market) o.priceE6)).2
    refine ⟨nd',?_,?_⟩ <;>
      simp only [closeBook,MarketObs.mark,payout,Position.claim] at * <;> omega

theorem perp_book_always_solvent : Always PerpBookSys PerpBookInv genesisPerpBook :=
  always_coinduct (X := PerpBookInv) (fun _ h => ⟨h,fun _ _ _ _ e => perp_step h e⟩)
    ⟨.nil,rfl,Nat.le_refl _⟩

/-- Both orders have matching payments indexed by trader and literally equal final books. -/
theorem perp_concurrent_closes_commute {b : PerpBook} {i j : Nat} {p q : Position}
    {o : MarketObs} (mark : o.admitted b.market) (distinct : i ≠ j)
    (left : (i,p) ∈ b.leases) (right : (j,q) ∈ b.leases)
    (ep : o.slot ≤ p.maturitySlot) (eq : o.slot ≤ q.maturitySlot) :
    let x := payout (o.mark b.market) o.priceE6 p
    let y := payout (o.mark b.market) o.priceE6 q
    let l := closeBook o b i p
    let r := closeBook o b j q
    ∃ final, PerpBookSys.step o b (.closeLease i) x l ∧
      PerpBookSys.step o l (.closeLease j) y final ∧
      PerpBookSys.step o b (.closeLease j) y r ∧
      PerpBookSys.step o r (.closeLease i) x final := by
  intro x y l r
  have close (s : PerpBook) (k : Nat) (z : Position) (m : o.admitted s.market)
      (mem : (k,z) ∈ s.leases) (early : o.slot ≤ z.maturitySlot) :
      PerpBookSys.step o s (.closeLease k) (payout (o.mark s.market) o.priceE6 z) (closeBook o s k z) :=
    ⟨m,by simpa only [ite_eq_left early] using PerpMove.settle (o := o) (b := s) k z mem⟩
  have comm : closeBook o l j q = closeBook o r i p := by
    simp only [l,r,closeBook,MarketObs.mark,payout,Position.pnl,removeLease,
      List.filter_filter,Nat.sub_sub]
    simp only [Bool.and_comm,Nat.add_comm]
  have again (k : Nat) (z : Position) : o.admitted (closeBook o b k z).market := by
    simp [MarketObs.admitted,closeBook,MarketObs.mark,fundingOK,mark.1]
  refine ⟨closeBook o l j q,close b i p mark left ep,?_,close b j q mark right eq,?_⟩
  · exact close l j q (again i p) (by simp [l,closeBook,removeLease,right,Ne.symm distinct]) eq
  · rw [comm]
    exact close r i p (again j q) (by simp [r,closeBook,removeLease,left,distinct]) ep


/-! The pool specification retains both sides of a price observation.
    The executable fill updates its stored peak only through the pre-trade mark.
    Retaining post-trade peaks is a stronger specification. -/
open PropAmm

structure VaultObs where
  price : Nat
  slot : Nat
  curve : Curve
  fair : Nat
  maxDrawdownBps : Nat
  conf : Nat := 0
  stale : Nat := 0
  age : Nat := 0

inductive VaultAct where
  | lpMint (a b : Nat)
  | lpBurn (shares : Nat)
  | fillTrade (sellA : Bool) (sold received : Nat)

structure PropVault where
  pool : PropState
  history : List (Nat × Nat)
  lastFill : Option (Nat × Nat)

def genesisVault : PropVault := ⟨⟨0,0,0,0,0,0,0,.empty,.empty⟩,[],none⟩

def PropVaultInv (v : PropVault) : Prop :=
  (v.pool.lpSupply = 0 → v.history = []) ∧
  ∀ h ∈ v.history, 0 < h.2 ∧
    h.1 * v.pool.lpSupply ≤ v.pool.highWaterNavE6 * h.2 ∧
    ∀ dd after, v.lastFill = some (dd,after) →
      (10000-dd) * h.1 * v.pool.lpSupply ≤ 10000 * after * h.2

def markedNav (p : PropState) (o : VaultObs) := nav p.reserveA p.reserveB o.price

def recordMarks (v : PropVault) (o : VaultObs) (p : PropState) (fill : Bool) : PropVault :=
  let s := v.pool
  let prev := if s.lpSupply = 0 then [] else (markedNav s o,s.lpSupply)::v.history
  let after := markedNav p o
  ⟨{p with highWaterNavE6 := max p.highWaterNavE6 after},
    if p.lpSupply = 0 then [] else (after,p.lpSupply)::prev,
    if fill then some (o.maxDrawdownBps,after) else none⟩

def tradePool (o : VaultObs) (s : PropState) (sellA : Bool) (x y : Nat) :=
  s.next 1 (if sellA then 0 else 1) x y 0 o.slot o.price o.curve .empty

def heavySide (s : PropState) (price : Nat) (sellA : Bool) : Bool :=
  if sellA then s.reserveB*1000000 ≤ s.reserveA*price else s.reserveA*price ≤ s.reserveB*1000000

def tradeAllowed (o : VaultObs) (s : PropState) (sellA : Bool) (x y : Nat) : Prop :=
  let u := if sellA then 1000000 else o.price
  let i := x * (if sellA then o.price else 1000000)
  let f := if sellA then s.sell o.slot else s.buy o.slot
  0 < s.lpSupply ∧ 0 < x ∧ 0 < y ∧ y < (if sellA then s.reserveB else s.reserveA) ∧
  quote o.curve f y u i o.price o.conf o.stale o.age (heavySide s o.price sellA) ∧
  riskCheck o.fair o.maxDrawdownBps s.highWaterNavE6 (markedNav s o)
    (markedNav (tradePool o s sellA x y) o) i (y*u)

inductive VaultMove (o : VaultObs) (v : PropVault) : VaultAct → Unit → PropVault → Prop where
  | deposit (x y : Nat) (positive : 0 < mint v.pool.reserveA v.pool.reserveB v.pool.lpSupply x y) :
      VaultMove o v (.lpMint x y) ()
        (recordMarks v o (v.pool.next 0 0 x y (mint v.pool.reserveA v.pool.reserveB v.pool.lpSupply x y)
          o.slot o.price o.curve .empty) false)
  | burn (q : Nat) (pos : 0 < q) (le : q ≤ v.pool.lpSupply) :
      VaultMove o v (.lpBurn q) ()
        (recordMarks v o (v.pool.next 0 ASSET_PROP_LP (redeem v.pool.reserveA v.pool.lpSupply q)
          (redeem v.pool.reserveB v.pool.lpSupply q) q o.slot o.price o.curve .empty) false)
  | fill (dir : Bool) (x y : Nat) (ok : tradeAllowed o v.pool dir x y) :
      VaultMove o v (.fillTrade dir x y) () (recordMarks v o (tradePool o v.pool dir x y) true)

def PropVaultSys : OpenSystem VaultObs VaultAct Unit PropVault :=
  ⟨fun o v a y t => o.conf < o.price ∧ v.pool.windowSlot ≤ o.slot ∧ VaultMove o v a y t⟩

private theorem peak_chain {a b c x y z : Nat} (pos : 0 < y)
    (ab : a*y ≤ b*x) (bc : b*z ≤ c*y) : a*z ≤ c*x := by
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_right_comm a, Nat.mul_right_comm c]
  exact Nat.le_trans (Nat.mul_le_mul_right _ ab) (by
    rw [Nat.mul_right_comm b]
    exact Nat.mul_le_mul_right _ bc)

private theorem record_safe {v : PropVault} {o : VaultObs} {p : PropState} {fill : Bool}
    (inv : PropVaultInv v)
    (peak : 0 < v.pool.lpSupply →
      max v.pool.highWaterNavE6 (markedNav v.pool o) * p.lpSupply ≤
        p.highWaterNavE6 * v.pool.lpSupply)
    (floor : fill = true → (10000-o.maxDrawdownBps) * p.highWaterNavE6 ≤ 10000 * markedNav p o) :
    PropVaultInv (recordMarks v o p fill) := by
  simp only [PropVaultInv,recordMarks]
  constructor
  · intro h; rw [ite_eq_left h]
  intro h mem
  split at mem
  · cases mem
  rename_i live
  have bound : 0 < h.2 ∧ h.1 * p.lpSupply ≤ max p.highWaterNavE6 (markedNav p o) * h.2 := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨by simpa using Nat.pos_of_ne_zero live,
        Nat.mul_le_mul_right _ (Nat.le_max_right _ _)⟩
    split at mem
    · cases mem
    rename_i old
    have pos := Nat.pos_of_ne_zero old
    have base : 0 < h.2 ∧ h.1 * v.pool.lpSupply ≤
        max v.pool.highWaterNavE6 (markedNav v.pool o) * h.2 := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨pos,Nat.mul_le_mul_right _ (Nat.le_max_right _ _)⟩
      obtain ⟨n,le,_⟩ := inv.2 h mem
      exact ⟨n,Nat.le_trans le (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))⟩
    exact ⟨base.1,Nat.le_trans (peak_chain pos base.2 (peak pos))
      (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))⟩
  refine ⟨bound.1,bound.2,?_⟩
  intro dd after last
  split at last
  · rename_i yes
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last)
    have guard : (10000-o.maxDrawdownBps) * max p.highWaterNavE6 (markedNav p o)
        ≤ 10000 * markedNav p o := by
      rcases Nat.le_total p.highWaterNavE6 (markedNav p o) with h|h
      · rw [Nat.max_eq_right h]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      · rw [Nat.max_eq_left h]; exact floor yes
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ bound.2)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ guard)
  · cases last

private theorem vault_step {v t : PropVault} {a : VaultAct} {o : VaultObs} {y : Unit}
    (inv : PropVaultInv v) (e : PropVaultSys.step o v a y t) : PropVaultInv t := by
  cases e.2.2 with
  | deposit | burn =>
    refine record_safe inv ?_ ?_
    · intro pos
      rw [(lp_balances _ _ _ _ _ _ _ _ _).2.2.2]
      exact (rebase_preserves_peak v.pool.highWaterNavE6 (markedNav v.pool o) _ _ _ pos).1
    · intro bad; cases bad
  | fill dir x y h =>
    refine record_safe inv ?_ ?_
    · intro _; simp only [tradePool, PropState.next, markedNav, beq_self_eq_true, ite_true, Nat.le_refl]
    · intro _
      have safe := no_toxic_drain_sound h.2.2.2.2.2
      change (10000-o.maxDrawdownBps) * max v.pool.highWaterNavE6 (markedNav v.pool o) ≤ _
      rcases Nat.le_total v.pool.highWaterNavE6 (markedNav v.pool o) with le|le
      · rw [Nat.max_eq_right le]; exact safe.2.2.2.2
      · rw [Nat.max_eq_left le]; exact safe.2.2.2.1

theorem prop_vault_always_per_share_drawdown_safe :
    Always PropVaultSys PropVaultInv genesisVault :=
  always_coinduct (X := PropVaultInv) (fun _ h => ⟨h,fun _ _ _ _ e => vault_step h e⟩)
    ⟨fun _ => rfl,fun _ h => nomatch h⟩

/-- A same-direction trade cannot make an already heavy incoming side light at this price. -/
theorem heavy_persists (s : PropState) (o : VaultObs) (dir : Bool) (x y : Nat)
    (h : heavySide s o.price dir) : heavySide (tradePool o s dir x y) o.price dir := by
  cases dir <;> simp only [heavySide,tradePool,PropState.next,decide_eq_true_eq,
    Bool.false_eq_true,ite_false,ite_true,beq_iff_eq,show (1:Nat) ≠ 0 by decide] at h ⊢
  all_goals
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))

def piecesQuoted (c : Curve) (u price conf stale age : Nat) (heavy₀ : Bool) :
    Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | f, (q,v)::rest => ∃ heavy : Bool, (heavy₀ = true → heavy = true) ∧
      quote c f q u v price conf stale age heavy ∧
      piecesQuoted c u price conf stale age heavy₀ (f+q) rest

theorem prop_multi_split_payment_dominance (c : Curve) (f u price conf stale age : Nat)
    (heavy₀ : Bool) (fills : List (Nat × Nat))
    (ok : piecesQuoted c u price conf stale age heavy₀ f fills) :
    quote c f (fills.map Prod.fst).sum u (fills.map Prod.snd).sum price conf stale age heavy₀ := by
  induction fills generalizing f with
  | nil => simp [quote,impact]
  | cons piece rest ih =>
    obtain ⟨q,v⟩ := piece
    obtain ⟨heavy,raised,paid,tail⟩ := ok
    have part : quote c f q u v price conf stale age heavy₀ := by
      simp only [quote,decide_eq_true_eq] at paid ⊢
      refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _)) _)) paid
      cases heavy₀ <;> cases heavy <;> simp [spreadCenti] at raised ⊢ <;> omega
    have more := ih (f+q) tail
    simp only [quote,decide_eq_true_eq,List.map_cons,List.sum_cons] at part more ⊢
    have impactEq : impact f (q + (rest.map Prod.fst).sum) =
        impact f q + impact (f+q) (rest.map Prod.fst).sum := by
      rw [split_order_exact_impact_invariance,impact, Nat.add_assoc]
    rw [impactEq,Nat.add_mul q,Nat.mul_add (100*c.impactBps),Nat.add_mul v]
    simp only [Nat.mul_add u] at part more ⊢
    omega


/-! A per-mint ledger for the private action predicate. LP shares, positions
    and contingent tokens are never added to either cash total. -/
open Spliff ProgramProofs

def cash (m a v : Nat) := if a = m then v else 0

def noteCash (m : Nat) (n : Note) := cash m n.asset n.value

def inputs (m : Nat) (w : Witness) := noteCash m w.left.note + noteCash m w.right.note
def outputs (m : Nat) (w : Witness) := noteCash m w.out0 + noteCash m w.out1

/-- Cash released and cash locked, in that order. A crossing includes the
    opposing escrow payment and its proceeds, subject to matching at settlement. -/
def venueIO (s : SpliffStatement) (w : Witness) (m : Nat) : Nat × Nat :=
  let swap := (cash m (1-s.asset) w.received,cash m s.asset w.sold)
  match s.action with
  | 5 | 7 | 16 => swap
  | 8 => if w.context.extract 32 64 == zero32 then
      (0,cash m 0 w.sold + cash m 1 w.received) else swap
  | 9 => (0,cash m s.asset w.sold)
  | 10 => (cash m s.asset w.sold,0)
  | 11 | 12 | 13 | 14 => (noteCash m w.out0,noteCash m w.left.note)
  | 15 => if s.branch == 1 then swap else
      let pair := cash m 0 w.sold + cash m 1 w.received
      if s.asset == ASSET_PROP_LP then (pair,0) else (0,pair)
  | _ => (0,0)

def cashBucket (act qty : Nat) : ShieldedBook :=
  if act = 7 then ⟨0,qty,0,0,0,0⟩
  else if act = 5 ∨ act = 8 then ⟨0,0,qty,0,0,0⟩
  else if act = 9 ∨ act = 10 then ⟨0,0,0,qty,0,0⟩
  else if act = 15 ∨ act = 16 then ⟨0,0,0,0,0,qty⟩
  else ⟨0,0,0,0,qty,0⟩

def bookSide (n escrow qty act : Nat) : ShieldedBook :=
  let t := cashBucket act qty
  {t with notes := n-escrow, escrow := t.escrow+escrow}

def consumed (s : SpliffStatement) (w : Witness) (m : Nat) : ShieldedBook :=
  bookSide (inputs m w)
    (if (5 ≤ s.action ∧ s.action ≤ 7) ∨ s.action = 16 then noteCash m w.left.note else 0)
    (venueIO s w m).1 s.action

def produced (s : SpliffStatement) (w : Witness) (m : Nat) : ShieldedBook :=
  let (_,got) := venueIO s w m
  bookSide (outputs m w + if s.action = 7 then got else 0)
    (if s.action = 4 ∨ ((s.action = 5 ∨ s.action = 16) ∧ s.branch = 128) then noteCash m w.out1 else 0)
    (if s.action = 7 then 0 else got) s.action

def Covers (x d : ShieldedBook) : Prop :=
  d.notes ≤ x.notes ∧ d.escrow ≤ x.escrow ∧ d.amm ≤ x.amm ∧ d.partition ≤ x.partition ∧
    d.perps ≤ x.perps ∧ d.prop ≤ x.prop

def postBook (x d c : ShieldedBook) : ShieldedBook :=
  ⟨x.notes-d.notes+c.notes,x.escrow-d.escrow+c.escrow,x.amm-d.amm+c.amm,
   x.partition-d.partition+c.partition,x.perps-d.perps+c.perps,x.prop-d.prop+c.prop⟩

private theorem side_total (n e q a : Nat) (h : e ≤ n) : (bookSide n e q a).total = n+q := by
  unfold bookSide cashBucket
  dsimp only
  repeat' first | split | (simp only [ShieldedBook.total]; omega)

private theorem prop_io {s : SpliffStatement} {w : Witness} (m : Nat)
    (hm : m < 2) (ok : w.prop s) (act : s.action = 15) :
    inputs m w + (venueIO s w m).1 = outputs m w + (venueIO s w m).2 := by
  simp only [Witness.prop,Bool.and_eq_true] at ok
  have h := ok.2.2
  simp only [inputs,outputs,noteCash,venueIO,act]
  split at h
  · rename_i lp
    have branch : s.branch = 0 := by simpa using lp
    have other : 7 ≠ m := by omega
    as_aux_lemma =>
      simp only [Witness.propLP,Bool.and_eq_true,beq_iff_eq] at h
      have op := h.2
      split at op
      · rename_i burn
        simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at op
        obtain ⟨_,a,_,d,x,y,b,r,c,t⟩ := op
        simp [branch,burn,a,b,c,d,r,t,cash,ASSET_PROP_LP,other]
      · rename_i dep
        simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at op
        obtain ⟨z,_,_,a,b,c,d,_,e,_,g⟩ := op
        simp [branch,z,a,b,c,d,e,g,cash,ASSET_PROP_LP,other]
  · simp only [Witness.propFill,Bool.and_eq_true,beq_iff_eq,and_assoc] at h
    obtain ⟨fill,_,_,_,_,_,a,d,b,r,c,t,_⟩ := h
    simp only [fill,a,d,b,r,c,cash,beq_self_eq_true,ite_true]
    repeat' first | split | omega

private theorem external_amounts {s : SpliffStatement} (valid : s.valid) :
    (s.action ≠ 1 → s.amountIn = 0) ∧ (s.action ≠ 3 → s.amountOut = 0) := by
  simp only [SpliffStatement.valid_eq,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at valid
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hin,hout,_⟩ := valid
  have hi : s.action ≠ 1 → s.amountIn = 0 := by
    intro no
    by_cases pos : 0 < s.amountIn
    · simp only [ACT_SHIELD_DEPOSIT,beq_iff_eq,decide_eq_true pos] at hin
      exact False.elim (no (beq_iff_eq.mp hin.symm))
    · omega
  have ho : s.action ≠ 3 → s.amountOut = 0 := by
    intro no
    by_cases pos : 0 < s.amountOut
    · simp only [ACT_SHIELD_WITHDRAW,beq_iff_eq,decide_eq_true pos] at hout
      exact False.elim (no (beq_iff_eq.mp hout.symm))
    · omega
  exact ⟨hi,ho⟩

private theorem action_io {s : SpliffStatement} {w : Witness} (m : Nat) (hm : m < 2)
    (valid : s.valid) (ok : w.predicate s) :
    inputs m w + (venueIO s w m).1 + cash m s.asset s.amountIn =
    outputs m w + (venueIO s w m).2 + cash m s.asset s.amountOut := by
  obtain ⟨hi,ho⟩ := external_amounts valid
  have small : m < NUM_SHIELDED_ASSETS := Nat.lt_trans hm (by decide)
  have empty : ∀ a, cash m a 0 = 0 := by simp [cash]
  have bounds := valid
  simp only [SpliffStatement.valid_eq, Bool.and_eq_true, and_assoc, decide_eq_true_eq] at bounds
  have id := Lang.actionKind_id s.action bounds.1 bounds.2.1
  simp only [Witness.predicate] at ok
  split at ok
  all_goals
    rename_i hk
    rw [hk] at id
    have h := id.symm
    dsimp [Lang.ActionKind.ctorIdx] at h
  case h_15 =>
    rw [hi (by omega),ho (by omega),empty]
    exact congrArg (· + 0) (prop_io m hm ok h)
  case h_11 | h_12 | h_13 | h_14 =>
    as_aux_lemma =>
      simp only [Bool.and_eq_true,Perp.check,beq_iff_eq,and_assoc] at ok
      obtain ⟨_,_,_,_,zeroR,zeroZ,_⟩ := ok
      rw [hi (by omega),ho (by omega),empty]
      simp only [inputs,outputs,venueIO,h,noteCash,zeroR,zeroZ,empty]
      omega
  case h_17 => cases ok
  all_goals
    try rw [hi (by rw [h]; decide),empty]
    try rw [ho (by rw [h]; decide),empty]
  case h_8 =>
    as_aux_lemma =>
      simp only [Bool.and_eq_true] at ok
      have bal := ok.2
      split at bal
      · rename_i init
        have eq := Amounts.asset_conservation_sound bal m small
        simp [Amounts.total,inputs,outputs,venueIO,h,init,noteCash,cash] at eq ⊢
        omega
      · rename_i swap
        simp only [Bool.and_eq_true] at bal
        have eq := Amounts.asset_conservation_sound bal.2 m small
        simp [Amounts.total,inputs,outputs,venueIO,h,swap,noteCash,cash] at eq ⊢
        omega
  case h_10 =>
    as_aux_lemma =>
      simp only [Bool.and_eq_true] at ok
      have eq := Amounts.asset_conservation_sound ok.2 m small
      have leg := ok.1.1.2
      simp only [Bool.or_eq_true,beq_iff_eq] at leg
      have ne : w.left.note.asset ≠ m := by omega
      simp [Amounts.total,inputs,outputs,venueIO,h,noteCash,cash,ne] at eq ⊢
      omega
  case h_5 =>
    as_aux_lemma =>
      simp only [Bool.and_eq_true] at ok
      have eq := Amounts.asset_conservation_sound ok.1.2 m small
      simp [Amounts.total,inputs,outputs,venueIO,h,noteCash,cash] at eq ⊢
      omega
  case h_7 =>
    as_aux_lemma =>
      simp only [Bool.and_eq_true] at ok
      have eq := Amounts.asset_conservation_sound ok.1.1.2 m small
      simp [Amounts.total,inputs,outputs,venueIO,h,noteCash,cash] at eq ⊢
      omega
  all_goals
    as_aux_lemma =>
      simp only [Bool.and_eq_true] at ok
      have eq := Amounts.asset_conservation_sound ok.2 m small
      have n2 : 2 ≠ m := by omega
      have n3 : 3 ≠ m := by omega
      simp [Amounts.total,inputs,outputs,venueIO,h,noteCash,cash,n2,n3] at eq ⊢
      omega


def OrderPaid (s : SpliffStatement) (w : Witness) : Prop :=
  s.action = 5 ∨ s.action = 7 ∨ s.action = 16 → w.out0.pk = w.terms.inbox ∧ w.terms.minOut ≤ w.out0.value

private theorem paid_order {s : SpliffStatement} {w : Witness} (ok : w.predicate s) :
    OrderPaid s w := by
  intro act
  rcases act with h|h|h <;> simp +ground only [Witness.predicate,h,Bool.and_eq_true,beq_iff_eq] at ok
  · have h := ok.1
    obtain ⟨⟨⟨⟨⟨⟨⟨_,pk⟩,_⟩,value⟩,_⟩,_⟩,elig⟩,_⟩ := h
    rw [value]
    refine ⟨pk,?_⟩
    split at elig
    · simp only [Terms.eligible,Bool.and_eq_true,decide_eq_true_eq] at elig
      exact elig.1.1.1.2
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at elig
      exact elig.1.1.1.1.2
  · have h := ok.1.1
    obtain ⟨⟨⟨⟨⟨⟨⟨_,pk⟩,_⟩,value⟩,_⟩,_⟩,elig⟩,_⟩ := h
    rw [value]
    refine ⟨pk,?_⟩
    split at elig
    · simp only [Terms.eligible,Bool.and_eq_true,decide_eq_true_eq] at elig
      exact elig.1.1.1.2
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at elig
      exact elig.1.1.1.1.2

  · have cross := ok.1
    simp only [Witness.crossMiniProp,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at cross
    exact ⟨cross.1.1.1.2,cross.1.1.2⟩

def Tagged (s : SpliffStatement) (w : Witness) (sp : Spend) (cov : Option Covenant.Spec) : Prop :=
  ∀ c, cov = some c → sp.note.pk = Covenant.ownerPk sp.sk (some c) ∧
    Covenant.permitsSpend c s.action sp.note w.out0 w.out1 s.amountOut s.slot s.priceE6 s.confE6

def FinancialValidity (s : SpliffStatement) (w : Witness) : Prop :=
  1 ≤ s.action ∧ s.action ≤ 16 ∧ Tagged s w w.left w.covenants.1 ∧ Tagged s w w.right w.covenants.2 ∧
  OrderPaid s w ∧ ∀ (m : Nat), m < 2 → ∀ x, Covers x (consumed s w m) →
    ∃ y, y = postBook x (consumed s w m) (produced s w m) ∧
      y.total + (if s.asset = m then s.amountOut else 0) =
      x.total + (if s.asset = m then s.amountIn else 0)

theorem witness_all_actions_balance_book {s : SpliffStatement} {w : Witness}
    (ok : checkWitness s w) : FinancialValidity s w := by
  obtain ⟨l,r⟩ := witness_covenants ok
  simp only [checkWitness,Bool.and_eq_true] at ok
  have pred := ok.2
  simp only [and_assoc] at ok
  have valid := ok.1
  have bounds := valid
  simp only [SpliffStatement.valid_eq,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at bounds
  refine ⟨bounds.1,bounds.2.1,l,r,paid_order pred,?_⟩
  intro m hm x cover
  have io := action_io m hm valid pred
  have old : (consumed s w m).total = inputs m w + (venueIO s w m).1 := by
    apply side_total
    unfold inputs; split <;> omega
  have new : (produced s w m).total = outputs m w + (venueIO s w m).2 := by
    unfold produced
    rw [side_total]
    · split <;> omega
    · unfold outputs; split <;> omega
  refine ⟨_,rfl,?_⟩
  unfold Covers at cover
  simp only [cash] at io
  simp only [postBook,ShieldedBook.total] at old new ⊢
  omega


/-! Frozen deployment obligations. Neither target is populated here. -/
open World Sbpf Layout

/-- Proposed squared bound for the difference of two bounded response vectors.
    This interface makes no claim that an extractor attains it. -/
def SPLIFF_SIS_BETA_SQ := 4 * SPLIFF_RESP_L2_SQ_MAX

def ShortKernel (z : Array Int) : Prop :=
  0 < sqSum z ∧ sqSum z ≤ SPLIFF_SIS_BETA_SQ ∧
  ((z.size = SPLIFF_LEAF_SCALARS ∧ matVec leafKey (transform z) = Array.replicate SPLIFF_NSIS 0) ∨
   (z.size = SPLIFF_BLK_RINGS*SPLIFF_RING_DEG ∧
    matVec blockKey (transform z) = Array.replicate SPLIFF_NSIS 0))

def hashSites (stmt proof : ByteArray) : List ByteArray :=
  [stmt,proof,Spliff.tag TAG_FS_U1 ++ stmt ++ proof.extract 0 Wire.u2,
    Spliff.tag TAG_FS_U2 ++ preJ stmt proof ++ proof.extract Wire.u2 Wire.rounds]

/-- Nonzero quadratic round discrepancy annihilated at one of the transcript's
    15 Fiat–Shamir sumcheck challenges over `Fp3` (Schwartz–Zippel root hit). -/
def SumcheckRootHit (stmt proof : ByteArray) : Prop :=
  ∃ (rs : Array Fp3) (i : Nat) (d₀ d₁ d₂ : Fp3),
    checkSumcheck stmt proof = some rs ∧ i < rs.size ∧
    (d₀ ≠ Fp3.zero ∨ d₁ ≠ Fp3.zero ∨ d₂ ≠ Fp3.zero) ∧
    d₀ + rs[i]! * (d₁ + rs[i]! * d₂) = Fp3.zero

inductive HardProblemBreak (stmt proof : ByteArray) : Prop where
  | moduleSIS (z : Array Int) (short : ShortKernel z)
  | collision (a b : ByteArray) (first : a ∈ hashSites stmt proof) (second : b ∈ hashSites stmt proof)
      (distinct : a ≠ b) (same : sha256 a = sha256 b)
  | sumcheckRootHit (hit : SumcheckRootHit stmt proof)

theorem break_scope {stmt proof : ByteArray} (bad : HardProblemBreak stmt proof) :
    (∃ z, ShortKernel z) ∨
    (∃ a ∈ hashSites stmt proof, ∃ b ∈ hashSites stmt proof, a ≠ b ∧ sha256 a = sha256 b) ∨
    SumcheckRootHit stmt proof := by
  cases bad with
  | moduleSIS z h => exact .inl ⟨z,h⟩
  | collision a b ha hb ne eq => exact .inr (.inl ⟨a,ha,b,hb,ne,eq⟩)
  | sumcheckRootHit hit => exact .inr (.inr hit)

structure SpliffExtractorTarget : Prop where
  extract : ∀ stmt proof, verifySpliff stmt proof →
    HardProblemBreak stmt proof ∨ ∃ s w, SpliffStatement.decode stmt = some s ∧ checkWitness s w

/-- A ready receipt is consumed by closing its account. The pre-state supplies
    the statement and the hash of the sealed proof page. -/
def Settled (id : Pubkey) (e : World × World) (k : Pubkey) : Prop :=
  let r := record id (e.1 k)
  ProgramProofs.tag r = MAGIC_RECEIPT ∧ r.size = RECEIPT_LEN ∧ readU64LE r RC_STATUS = 2 ∧
    record id (e.2 k) = ByteArray.empty

def receiptStmt (id : Pubkey) (e : World × World) (k : Pubkey) :=
  (record id (e.1 k)).extract RC_STATEMENT RC_TRANSCRIPT

def BoundReceipt (id : Pubkey) (e : World × World) (k : Pubkey) (proof : ByteArray) : Prop :=
  let r := record id (e.1 k)
  sha256 (receiptStmt id e k) = r.extract RC_DIGEST RC_STATEMENT ∧
  sha256 proof = r.extract RC_PROOF_HASH RC_CURSOR ∧ verifySpliff (receiptStmt id e k) proof

def GuestPost (id : Pubkey) (d : Derive) (e : World × World) : Prop :=
  CheckTurn.Checked id d [e] ∧ ∀ k, Settled id e k → ∃ proof, BoundReceipt id e k proof

structure GuestStepRefinementTarget (elf : ByteArray) : Prop where
  accepted : ∀ (img : LoadedElf) (code : Slots), parseSbpfV3Elf elf = .ok img →
    decodeSlots img.text = .ok code → ∀ {id : Pubkey} {d : Derive} {hist t u W U},
      Life id code img.rodata d (protectedToken id d) hist t W → t ≤ u →
      Turn id code img.rodata d u W U → GuestPost id d (W,U)

theorem guest_history {elf : ByteArray} (guest : GuestStepRefinementTarget elf)
    {img : LoadedElf} {code : Slots} (parse : parseSbpfV3Elf elf = .ok img)
    (decode : decodeSlots img.text = .ok code) {id : Pubkey} {d : Derive} {hist t W}
    (life : Life id code img.rodata d (protectedToken id d) hist t W) :
    ∀ e ∈ hist, GuestPost id d e := by
  induction life with
  | deployed => simp
  | ran prev mono turn ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact guest.accepted img code parse decode prev mono turn
    · exact ih e tail
  | other _ _ _ ih => exact ih

theorem frozen_north_star_deployment_safety {elf : ByteArray}
    (built : Smashies.Program.build = .ok elf)
    (guestOk : GuestStepRefinementTarget elf) (zkOk : SpliffExtractorTarget) :
    ∃ img : LoadedElf, parseSbpfV3Elf elf = .ok img ∧ img.entryPc = 0 ∧
    decodeSlots img.text = .ok (assembleSlots Smashies.Program.functions) ∧
    ∀ {id : Pubkey} {d : Derive} {hist t W},
      Life id (assembleSlots Smashies.Program.functions) img.rodata d (protectedToken id d) hist t W →
      (∃ e ∈ hist, ∃ k proof, Settled id e k ∧ BoundReceipt id e k proof ∧
        HardProblemBreak (receiptStmt id e k) proof) ∨
      ((∀ ks, Census id W ks → ∀ a, readBook id W a ks ≤ vault_spl_reserve id d a W) ∧
       (∀ k, ∀ e ∈ hist, Spent id e.2 k → Spent id W k) ∧
       (∀ k, hist.Pairwise (fun later earlier => Burns id k earlier → ¬ Burns id k later)) ∧
       ∀ e ∈ hist, ∀ k, Settled id e k → ∃ proof s w, BoundReceipt id e k proof ∧
         SpliffStatement.decode (receiptStmt id e k) = some s ∧ checkWitness s w ∧ FinancialValidity s w) := by
  obtain ⟨img,parse,entry,_,decode,safety⟩ := CheckTurn.checked_program_life built
  refine ⟨img,parse,entry,decode,?_⟩
  intro id d hist t W life
  have posts := guest_history guestOk parse decode life
  obtain ⟨solvent,final,once⟩ := safety life (fun e mem => (posts e mem).1 e (.head _))
  apply Classical.or_iff_not_imp_left.mpr
  intro clean
  refine ⟨solvent,final,once,?_⟩
  intro e mem k used
  obtain ⟨proof,bind⟩ := (posts e mem).2 k used
  rcases zkOk.extract _ _ bind.2.2 with bad | ⟨s,w,decoded,ok⟩
  · exact False.elim (clean ⟨e,mem,k,proof,used,bind,bad⟩)
  · exact ⟨proof,s,w,bind,decoded,ok,witness_all_actions_balance_book ok⟩


/-! Atomic routing. A credit leaves a venue, a debit enters it. An absent
    action stutters, so either venue may also run independently. -/
abbrev AmountVector := Fin 8 → Nat
def mintIdx (m : Fin 2) : Fin 8 := ⟨m.val,Nat.lt_trans m.isLt (by decide)⟩

structure AssetFlow where
  credit : AmountVector
  debit : AmountVector

structure VenuePort (O A S : Type) where
  sys : OpenSystem O A AssetFlow S
  Inv : S → Prop
  cashOf : S → Fin 2 → Nat
  cash_conserved : ∀ o s a flow t, sys.step o s a flow t → Inv s →
    Inv t ∧ ∀ m, cashOf t m + flow.credit (mintIdx m) = cashOf s m + flow.debit (mintIdx m)

structure Routing where
  left : AssetFlow
  right : AssetFlow
  notesIn : AmountVector
  notesOut : AmountVector
  extIn : AmountVector
  extOut : AmountVector

def Routing.balanced (r : Routing) : Prop :=
  ∀ a, r.notesIn a + r.extIn a + r.left.credit a + r.right.credit a =
       r.notesOut a + r.extOut a + r.left.debit a + r.right.debit a

structure Joint (S T : Type) where
  left : S
  right : T
  notesCash : AmountVector
  deposits : AmountVector := fun _ => 0
  withdrawals : AmountVector := fun _ => 0

section Composition
variable {O A S B T : Type} (p : VenuePort O A S) (q : VenuePort O B T)

def leg (o : O) (s : S) (a : Option A) (f : AssetFlow) (t : S) : Prop :=
  match a with
  | none => s = t ∧ ∀ i, f.credit i = 0 ∧ f.debit i = 0
  | some act => p.sys.step o s act f t

def ProductVenueSys : OpenSystem O (Option A × Option B) Routing (Joint S T) :=
  ⟨fun o x a r y =>
    leg p o x.left a.1 r.left y.left ∧ leg q o x.right a.2 r.right y.right ∧ r.balanced ∧
    ∀ i, r.notesIn i ≤ x.notesCash i ∧ y.notesCash i + r.notesIn i = x.notesCash i + r.notesOut i ∧
      y.deposits i = x.deposits i + r.extIn i ∧ y.withdrawals i = x.withdrawals i + r.extOut i⟩

def jointCash (x : Joint S T) (m : Fin 2) :=
  x.notesCash (mintIdx m) + p.cashOf x.left m + q.cashOf x.right m

def JointInv (start x : Joint S T) : Prop :=
  p.Inv x.left ∧ q.Inv x.right ∧ ∀ m,
    jointCash p q x m + x.withdrawals (mintIdx m) + start.deposits (mintIdx m) =
    jointCash p q start m + x.deposits (mintIdx m) + start.withdrawals (mintIdx m)

theorem leg_sound {o : O} {s t : S} {a : Option A} {f : AssetFlow}
    (e : leg p o s a f t) (h : p.Inv s) :
    p.Inv t ∧ ∀ m, p.cashOf t m + f.credit (mintIdx m) = p.cashOf s m + f.debit (mintIdx m) := by
  cases a with
  | none =>
    obtain ⟨rfl,zero⟩ := e
    exact ⟨h,fun m => by rw [(zero _).1,(zero _).2]⟩
  | some act => exact p.cash_conserved _ _ act _ _ e h

theorem multi_port_atomic_routing_conserves {o : O} {x y : Joint S T} {a r}
    (e : (ProductVenueSys p q).step o x a r y) (l : p.Inv x.left) (h : q.Inv x.right) :
    p.Inv y.left ∧ q.Inv y.right ∧ ∀ m, jointCash p q y m + r.extOut (mintIdx m) =
      jointCash p q x m + r.extIn (mintIdx m) := by
  obtain ⟨l',flow⟩ := leg_sound p e.1 l
  obtain ⟨h',flow'⟩ := leg_sound q e.2.1 h
  refine ⟨l',h',fun m => ?_⟩
  have f := flow m
  have g := flow' m
  have route := e.2.2.1 (mintIdx m)
  have notes := (e.2.2.2 (mintIdx m)).2.1
  unfold jointCash
  omega

theorem compose_two_venue_ports_always_safe (x : Joint S T) (l : p.Inv x.left) (h : q.Inv x.right) :
    Always (ProductVenueSys p q) (JointInv p q x) x := by
  refine always_coinduct (X := JointInv p q x) (fun s hs => ⟨hs,?_⟩)
    ⟨l,h,fun _ => by omega⟩
  intro o a r t e
  obtain ⟨l',h',flow⟩ := multi_port_atomic_routing_conserves p q e hs.1 hs.2.1
  refine ⟨l',h',fun m => ?_⟩
  have localFlow := flow m
  have old := hs.2.2 m
  have update := e.2.2.2 (mintIdx m)
  omega

theorem composed_venues_always_safe (obs : Nat → O) (acts : Nat → Option A × Option B)
    (routes : Nat → Routing) (xs : Nat → Joint S T) (l : p.Inv (xs 0).left) (h : q.Inv (xs 0).right)
    (run : ∀ t, (ProductVenueSys p q).step (obs t) (xs t) (acts t) (routes t) (xs (t+1))) :
    ∀ t, JointInv p q (xs 0) (xs t) :=
  always_infinite_stream obs acts routes xs (compose_two_venue_ports_always_safe p q _ l h) run
end Composition

/-! Concrete adapters for the two books and an escrow selling B for A. -/
def amounts (a b : Nat) : AmountVector := fun i => if i.val = 0 then a else if i.val = 1 then b else 0

def perpIn : PerpAct → Nat
  | .lpMint cash => cash
  | .openLease _ p => p.collateral
  | _ => 0

private theorem perp_cash {o : MarketObs} {b t : PerpBook} {a y}
    (e : PerpBookSys.step o b a y t) (inv : PerpBookInv b) :
    t.market.lpTotal + y = b.market.lpTotal + perpIn a := by
  cases e.2 with
  | mint | enter | heartbeat => rfl
  | redeem q ok =>
    have h := (lp_rounding _ _ _ 0 _).2.2.mp ok
    change b.market.lpTotal - _ + _ = b.market.lpTotal + 0
    unfold redeemCash
    omega
  | settle i p live =>
    have le := (remove_claim inv.1 live).2
    have cap := (equity_clamp p.collateral p.maxGain (p.pnl (o.mark b.market) o.priceE6)).2
    obtain ⟨_,sum,safe⟩ := inv
    simp only [closeBook,MarketObs.mark,Position.claim,payout] at *
    split <;> simp only [perpIn] <;> omega

def marketObs (o : VaultObs) : MarketObs := ⟨o.price,o.conf,o.slot,0,0⟩

def perpPort : VenuePort VaultObs PerpAct PerpBook where
  sys := ⟨fun o s a f t => ∃ y, PerpBookSys.step (marketObs o) s a y t ∧
    f = ⟨amounts y 0,amounts (perpIn a) 0⟩⟩
  Inv := PerpBookInv
  cashOf := fun s m => if m.val = 0 then s.market.lpTotal else 0
  cash_conserved := by
    rintro o s a f t ⟨y,e,rfl⟩ inv
    refine ⟨perp_step inv e,fun m => ?_⟩
    by_cases h : m.val = 0
    · simpa [amounts,mintIdx,h] using perp_cash e inv
    · simp [amounts,mintIdx,h]

def propFlow (s : PropState) : VaultAct → AssetFlow
  | .lpMint x y => ⟨amounts 0 0,amounts x y⟩
  | .lpBurn q => ⟨amounts (redeem s.reserveA s.lpSupply q) (redeem s.reserveB s.lpSupply q),amounts 0 0⟩
  | .fillTrade true x y => ⟨amounts 0 y,amounts x 0⟩
  | .fillTrade false x y => ⟨amounts y 0,amounts 0 x⟩

def propPort : VenuePort VaultObs VaultAct PropVault where
  sys := ⟨fun o s a f t => PropVaultSys.step o s a () t ∧ f = propFlow s.pool a⟩
  Inv := PropVaultInv
  cashOf := fun s m => if m.val = 0 then s.pool.reserveA else s.pool.reserveB
  cash_conserved := by
    rintro o s a f t ⟨e,rfl⟩ inv
    refine ⟨vault_step inv e,fun m => ?_⟩
    have side : m.val = 0 ∨ m.val = 1 := by omega
    cases e.2.2 with
    | deposit => rcases side with h|h <;> simp [h,propFlow,amounts,mintIdx,recordMarks,PropState.next,ASSET_PROP_LP]
    | burn q pos le =>
      have paid (r : Nat) : redeem r s.pool.lpSupply q ≤ r := by
        apply Nat.div_le_of_le_mul
        exact Nat.mul_le_mul_right _ le
      rcases side with h|h <;>
        simp [h,propFlow,amounts,mintIdx,recordMarks,PropState.next,ASSET_PROP_LP,Nat.sub_add_cancel (paid _)]
    | fill dir x y ok =>
      have liquid := ok.2.2.2.1
      cases dir <;> rcases side with h|h <;>
        simp [h,propFlow,amounts,mintIdx,recordMarks,tradePool,PropState.next] at liquid ⊢ <;> omega

def miniPort : VenuePort VaultObs Note (Option Terms) where
  sys := ⟨fun o s note f t => ∃ cap : Terms, s = some cap ∧ t = none ∧
    cap.eligible 0 o.price o.conf o.slot 0 cap.locked cap.locked note.value = true ∧
    note.valid = true ∧ note.asset = 0 ∧ note.pk = cap.inbox ∧
    f = ⟨amounts 0 cap.locked,amounts 0 0⟩⟩
  Inv := fun s => ∀ c, s = some c → c.valid = true ∧ 0 < c.locked ∧ 0 < c.minOut
  cashOf := fun s m => if m.val = 1 then (s.map Terms.locked).getD 0 else 0
  cash_conserved := by
    rintro o s a f t ⟨c,rfl,rfl,_,_,_,_,rfl⟩ _
    refine ⟨by simp,fun m => ?_⟩
    rcases show m.val = 0 ∨ m.val = 1 by omega with h|h <;> simp [h,mintIdx,amounts]


/-- Inversion of the public action recovers the private admission tests. -/
def PerpAdmitted (o : MarketObs) (b : PerpBook) (a : PerpAct) : Prop :=
  let m := b.market
  match a with
  | .lpMint x => 0 < x ∧ (m.lpSupply = 0 → m.lpTotal = 0) ∧ 0 < mintShares m.lpTotal m.lpSupply x
  | .lpRedeem q => redeemOK m.lpTotal m.reservedCap m.lpSupply q
  | .openLease i p =>
    i ∉ b.leases.map Prod.fst ∧ 0 < m.lpSupply ∧ 0 < p.collateral ∧ 0 < p.maxGain ∧
    p.collateral*1000000 ≤ (p.longSize+p.shortSize)*o.priceE6 ∧
    (p.longSize+p.shortSize)*o.priceE6 ≤ p.collateral*20000000 ∧
    p.atMark (o.mark m) o.priceE6 o.slot p.maturitySlot ∧ m.reservedCap+p.claim ≤ m.lpTotal+p.collateral
  | .heartbeatLease i => ∃ p, (i,p) ∈ b.leases ∧
      heartbeatOK o.slot p.maturitySlot (payout (o.mark m) o.priceE6 p)
        p.longSize p.shortSize o.priceE6 PERP_MM_BPS
  | .closeLease i => ∃ p, (i,p) ∈ b.leases ∧ o.slot ≤ p.maturitySlot
  | .expireLease i => ∃ p, (i,p) ∈ b.leases ∧ p.maturitySlot < o.slot

theorem perp_admission {o b a y t} (step : PerpBookSys.step o b a y t) :
    PerpAdmitted o b a := by
  cases step.2 with
  | mint x positive init shares => exact ⟨positive,init,shares⟩
  | redeem q ok => exact ok
  | enter i p fresh funded cash gain lo hi basis cap => exact ⟨fresh,funded,cash,gain,lo,hi,basis,cap⟩
  | heartbeat i p live ok => exact ⟨p,live,ok⟩
  | settle i p live =>
    split
    · rename_i early; exact ⟨p,live,early⟩
    · rename_i late; exact ⟨p,live,Nat.lt_of_not_le late⟩

def VaultAdmitted (o : VaultObs) (s : PropState) (a : VaultAct) : Prop :=
  match a with
  | .lpMint x y => 0 < mint s.reserveA s.reserveB s.lpSupply x y
  | .lpBurn q => 0 < q ∧ q ≤ s.lpSupply
  | .fillTrade dir x y => tradeAllowed o s dir x y

theorem vault_admission {o v a y t} (step : PropVaultSys.step o v a y t) :
    VaultAdmitted o v.pool a := by
  cases step.2.2 with
  | deposit x y pos => exact pos
  | burn q pos le => exact ⟨pos,le⟩
  | fill dir x y ok => exact ok


/-- Sufficient subgoals for extraction. Separate the decoder, sumcheck and
    leaf checks from the still open task of recovering a private assignment. -/
theorem extractor_of_opening {recover : ByteArray → ByteArray → Option Witness}
    (sound : ∀ stmt proof s rounds, SpliffStatement.decode stmt = some s →
      checkSumcheck stmt proof = some rounds → verifyLeaf stmt proof →
      ¬ HardProblemBreak stmt proof → ∃ w, recover stmt proof = some w ∧ checkWitness s w) :
    SpliffExtractorTarget := by
  constructor
  intro stmt proof ok
  obtain ⟨⟨s,decode⟩,⟨rounds,checks⟩,leaf⟩ := verify_requires_checks stmt proof ok
  apply Classical.or_iff_not_imp_left.mpr
  intro clean
  obtain ⟨w,_,valid⟩ := sound stmt proof s rounds decode checks leaf clean
  exact ⟨s,w,decode,valid⟩

/-- Equivalent history obligations allow separate proofs for snapshot
    accounting and the sealed receipt bytes. Both are still premises. -/
theorem guest_of_histories {elf : ByteArray}
    (histories : ∀ (img : LoadedElf) (code : Slots), parseSbpfV3Elf elf = .ok img →
      decodeSlots img.text = .ok code → ∀ {id : Pubkey} {d : Derive} {hist t W},
      Life id code img.rodata d (protectedToken id d) hist t W →
      CheckTurn.Checked id d hist ∧ ∀ e ∈ hist, ∀ k, Settled id e k → ∃ p, BoundReceipt id e k p) :
    GuestStepRefinementTarget elf := by
  constructor
  intro img code parse decode id d hist t u W U prev mono turn
  obtain ⟨checked,bound⟩ := histories img code parse decode (Life.ran prev mono turn)
  exact ⟨fun e mem => checked e (by rw [List.mem_singleton.mp mem]; exact .head _),bound _ (.head _)⟩


/-! A policy emits an optional proposal on every observed tick. The acceptance
    filter is independent of the private state and of who produced the proposal. -/
structure MealyAutomaton (Obs PrivateState Proposal : Type) where
  react : Obs → PrivateState → Option Proposal × PrivateState

section Keeper
variable {O S A : Type}

def acceptedProposal (accept : O → A → Bool) (o : O) (a : Option A) :=
  a.filter (accept o)

def CoupledKeeperSys (policy : MealyAutomaton O S A) (accept : O → A → Bool) :
    OpenSystem O (Option A) (Option A) (S × Option A) :=
  ⟨fun o s a y t => policy.react o s.1 = (a,t.1) ∧ y = acceptedProposal accept o a ∧
    t.2 = y.or s.2⟩

def offlineState (policy : MealyAutomaton O S A) (obs : Nat → O) (start : S) (n : Nat) : S :=
  n.fold (fun i _ s => (policy.react (obs i) s).2) start

/-- For a live tick stream there is a run. Every run with this private
    initialization emits exactly the scheduled proposals, including silence.
    Settlement can still refuse a scheduled proposal. -/
theorem honest_keeper_executes_reactive_policy (policy : MealyAutomaton O S A)
    (accept : O → A → Bool) (obs : Nat → O) (start : S) :
    let run := fun (states : Nat → S × Option A) (acts outs : Nat → Option A) =>
      states 0 = (start,none) ∧ ∀ n, (CoupledKeeperSys policy accept).step
        (obs n) (states n) (acts n) (outs n) (states (n+1))
    (∃ states acts outs, run states acts outs) ∧
    ∀ states acts outs, run states acts outs → ∀ n,
      (states n).1 = offlineState policy obs start n ∧
      acts n = (policy.react (obs n) (offlineState policy obs start n)).1 ∧
      outs n = acceptedProposal accept (obs n) (acts n) := by
  intro run
  constructor
  · let acts := fun n => (policy.react (obs n) (offlineState policy obs start n)).1
    let outs := fun n => acceptedProposal accept (obs n) (acts n)
    let last := Nat.rec (motive := fun _ => Option A) none (fun n old => (outs n).or old)
    exact ⟨fun n => (offlineState policy obs start n,last n),acts,outs,rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩
  · rintro states acts outs ⟨init,steps⟩ n
    have state : (states n).1 = offlineState policy obs start n := by
      induction n with
      | zero => rw [init]; rfl
      | succ n ih =>
        change (states (n+1)).1 = (policy.react (obs n) (offlineState policy obs start n)).2
        rw [← ih,(steps n).1]
    exact ⟨state,by rw [← state,(steps n).1],(steps n).2.1⟩
end Keeper

abbrev WitnessProposal := SpliffStatement × Witness

/-- The delegation boundary excludes a positive untagged spend except
    the primary escrow on a fill. No hardware fact enters this predicate. -/
def delegatedAccept (o : MarketObs) (p : WitnessProposal) : Bool :=
  let (s,w) := p
  s.slot == o.slot && s.priceE6 == o.priceE6 && s.confE6 == o.confE6 &&
  (w.left.note.value == 0 || w.covenants.1.isSome || s.action == 5 || s.action == 7) &&
  (w.right.note.value == 0 || w.covenants.2.isSome) && checkWitness s w

def SpendLimits (s : SpliffStatement) (w : Witness) (sp : Spend) (cov : Option Covenant.Spec) : Prop :=
  ∀ c, cov = some c →
    sp.note.pk = Covenant.ownerPk sp.sk (some c) ∧ c.allowedActionMask.testBit s.action = true ∧
    (¬ c.allowedActionMask.testBit ACT_SHIELD_WITHDRAW → s.action ≠ ACT_SHIELD_WITHDRAW) ∧
    Covenant.chargedValue c sp.note w.out1 ≤ c.maxSpendValue ∧
    (c.recursiveChange → w.out1.asset = sp.note.asset ∧ w.out1.pk = sp.note.pk) ∧
    (c.assetPreserving → s.amountOut = 0) ∧ c.minSlot ≤ s.slot ∧ s.slot ≤ c.maxSlot ∧
    0 < s.priceE6 ∧ s.confE6 ≤ s.priceE6*c.maxConfBps/10000 ∧
    Policy.regimeIdx s.slot s.priceE6 s.confE6 < 256 ∧
    Policy.bit c.regimeLut (Policy.regimeIdx s.slot s.priceE6 s.confE6) = 1

def CustodySafe (p : WitnessProposal) : Prop :=
  let (s,w) := p
  SpendLimits s w w.left w.covenants.1 ∧ SpendLimits s w w.right w.covenants.2 ∧ OrderPaid s w ∧
  (0 < w.left.note.value → w.covenants.1 = none → s.action = 5 ∨ s.action = 7) ∧
  (0 < w.right.note.value → w.covenants.2.isSome)

private theorem limits_of_tag {s : SpliffStatement} {w : Witness} {sp : Spend} {cov : Option Covenant.Spec}
    (h : Tagged s w sp cov) : SpendLimits s w sp cov := by
  intro c hc
  obtain ⟨pk,ok⟩ := h c hc
  obtain ⟨ok,change,assets⟩ := Covenant.spend_checks ok
  have mask := (Covenant.action_mask_enforced ok).2.2
  obtain ⟨cap,lo,hi⟩ := Covenant.value_cap_and_window_sound ok
  exact ⟨pk,mask,fun deny eq => deny (eq ▸ mask),cap,change,fun flag => (assets flag).1,lo,hi,Covenant.regime_lut_enforced ok⟩

theorem compromised_tee_cannot_break_covenant_or_zero_rug {o : MarketObs} {p : WitnessProposal}
    (accepted : delegatedAccept o p) : CustodySafe p := by
  obtain ⟨s,w⟩ := p
  simp only [delegatedAccept,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at accepted
  obtain ⟨⟨⟨_,left⟩,right⟩,ok⟩ := accepted
  obtain ⟨_,_,l,r,paid,_⟩ := witness_all_actions_balance_book ok
  refine ⟨limits_of_tag l,limits_of_tag r,paid,?_,fun pos => right.resolve_left (Nat.ne_of_gt pos)⟩
  intro pos none
  simpa [Nat.ne_of_gt pos,none] using left

def ByzantineKeeperSys :
    OpenSystem MarketObs (Option WitnessProposal) (Option WitnessProposal) (Option WitnessProposal) :=
  ⟨fun o old proposal result next =>
    result = acceptedProposal delegatedAccept o proposal ∧ next = result.or old⟩

def KeeperInv (last : Option WitnessProposal) := ∀ p, last = some p → CustodySafe p

theorem compromised_tee_custody_backstop_always_safe :
    Always ByzantineKeeperSys KeeperInv none := by
  refine always_coinduct (X := KeeperInv) (fun old safe => ⟨safe,?_⟩) (by simp [KeeperInv])
  rintro o a y t ⟨rfl,rfl⟩
  cases a with
  | none => exact safe
  | some p =>
    by_cases ok : delegatedAccept o p
    · simp [acceptedProposal,ok,KeeperInv,compromised_tee_cannot_break_covenant_or_zero_rug ok]
    · simpa [acceptedProposal,Option.filter,ok] using safe

theorem keeper_refines_arbitrary {S : Type} (policy : MealyAutomaton MarketObs S WitnessProposal) :
    Simulates (CoupledKeeperSys policy delegatedAccept) ByzantineKeeperSys (fun s last => s.2 = last) := by
  rintro s _ rfl o a y t ⟨_,out,next⟩
  exact ⟨a,t.2,⟨out,next⟩,rfl⟩


/-! Concrete runs. The first pool mark is one B per A. The long rolls
    at 1.1 and closes at 2, while the short loses its entire collateral. -/
namespace Example

def tick : MarketObs := ⟨1000000,0,0,0,0⟩
def beat : MarketObs := ⟨1100000,0,1,0,0⟩
def spike : MarketObs := ⟨2000000,0,2,0,0⟩
def long := atObservation tick 10 0 (10,5)
def short := atObservation tick 0 10 (10,5)
def funded : PerpBook := ⟨{genesis with lpSupply := 1000, lpTotal := 1000},[]⟩
def first : PerpBook :=
  ⟨{funded.market with lpTotal := 1010,reservedCap := 15},[(1,long)]⟩
def both : PerpBook :=
  ⟨{first.market with lpTotal := 1020,reservedCap := 30},[(2,short),(1,long)]⟩
def renewed : PerpBook := ⟨beat.mark both.market,[(2,short),(1,roll beat long)]⟩
def soldLong := closeBook spike renewed 1 (roll beat long)
def soldShort := closeBook spike renewed 2 short
def closed := closeBook spike soldLong 2 short
def exited : PerpBook := ⟨spike.mark genesis,[]⟩

def spot : VaultObs := ⟨1000000,0,⟨0,0,0,zero32,.empty⟩,100,1000,0,0,0⟩
def deposit := recordMarks genesisVault spot
  (genesisVault.pool.next 0 0 100 100 100 0 1000000 spot.curve .empty) false
def buy (v : PropVault) := recordMarks v spot (tradePool spot v.pool false 10 10) true
def bought := buy deposit
def half := recordMarks bought spot (bought.pool.next 0 7 45 55 50 0 1000000 spot.curve .empty) false
def sold := recordMarks half spot (tradePool spot half.pool true 5 5) true

theorem fund : PerpBookSys.step tick genesisPerpBook (.lpMint 1000) 0 funded := by
  refine ⟨?_,.mint 1000 (by decide) (fun _ => rfl) (by decide)⟩
  unfold MarketObs.admitted; decide

theorem seed : PropVaultSys.step spot genesisVault (.lpMint 100 100) () deposit :=
  ⟨by decide,by decide,.deposit 100 100 (by decide)⟩

theorem fill : PropVaultSys.step spot deposit (.fillTrade false 10 10) () bought :=
  ⟨by decide,by decide,.fill false 10 10 (by unfold tradeAllowed; decide)⟩

end Example

open Example in
theorem financial_coalgebras_inhabited :
    Always PerpBookSys PerpBookInv genesisPerpBook ∧
    PerpBookSys.step tick genesisPerpBook (.lpMint 1000) 0 funded ∧
    PerpBookSys.step tick funded (.openLease 1 long) 0 first ∧
    PerpBookSys.step tick first (.openLease 2 short) 0 both ∧
    PerpBookSys.step beat both (.heartbeatLease 1) 0 renewed ∧
    PerpBookSys.step spike renewed (.closeLease 1) 15 soldLong ∧
    PerpBookSys.step spike soldLong (.closeLease 2) 0 closed ∧
    PerpBookSys.step spike renewed (.closeLease 2) 0 soldShort ∧
    PerpBookSys.step spike soldShort (.closeLease 1) 15 closed ∧
    PerpBookSys.step spike closed (.lpRedeem 1000) 1005 exited ∧
    Always PropVaultSys PropVaultInv genesisVault ∧
    PropVaultSys.step spot genesisVault (.lpMint 100 100) () deposit ∧
    PropVaultSys.step spot deposit (.fillTrade false 10 10) () bought ∧
    PropVaultSys.step spot bought (.lpBurn 50) () half ∧
    PropVaultSys.step spot half (.fillTrade true 5 5) () sold ∧
    (200000000,100) ∈ sold.history ∧ sold.pool.lpSupply = 50 := by
  refine ⟨perp_book_always_solvent,fund,?_,?_,?_,?_,?_,?_,?_,?_,
    prop_vault_always_per_share_drawdown_safe,seed,fill,?_,?_,?_,rfl⟩
  · exact ⟨by unfold MarketObs.admitted; decide,
      .enter 1 long (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)⟩
  · exact ⟨by unfold MarketObs.admitted; decide,
      .enter 2 short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)⟩
  · exact ⟨by unfold MarketObs.admitted; decide,
      .heartbeat 1 long (.tail _ (.head _)) (by decide)⟩
  · exact ⟨by unfold MarketObs.admitted; decide,.settle 1 (roll beat long) (.tail _ (.head _))⟩
  · exact ⟨by unfold MarketObs.admitted; decide,.settle 2 short (.head _)⟩
  · exact ⟨by unfold MarketObs.admitted; decide,.settle 2 short (.head _)⟩
  · exact ⟨by unfold MarketObs.admitted; decide,.settle 1 (roll beat long) (.head _)⟩
  · exact ⟨by unfold MarketObs.admitted; decide,.redeem 1000 (by decide)⟩
  · exact ⟨by decide,by decide,.burn 50 (by decide) (by decide)⟩
  · exact ⟨by decide,by decide,.fill true 5 5 (by unfold tradeAllowed; decide)⟩
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

namespace Example
def cap : Terms :=
  ⟨0,500000,2000000,0,0,500,100,10,10,30,0,0,
   ByteArray.mk (Array.replicate 32 9),ByteArray.mk (Array.replicate 32 255),zero32⟩
def inbox : Note := ⟨0,10,cap.inbox,ByteArray.mk (Array.replicate 32 7)⟩
def escrowed : Joint (Option Terms) PropVault :=
  ⟨some cap,deposit,amounts 0 10,amounts 0 0,amounts 0 0⟩
def delivered : Joint (Option Terms) PropVault :=
  ⟨none,bought,amounts 10 10,amounts 0 0,amounts 0 0⟩
def orderRoute : Routing :=
  ⟨⟨amounts 0 10,amounts 0 0⟩,propFlow deposit.pool (.fillTrade false 10 10),
    amounts 0 0,amounts 10 0,amounts 0 0,amounts 0 0⟩

def hedge : PerpBook := ⟨{funded.market with lpTotal := 1010,reservedCap := 15},[(2,short)]⟩
def basisStart : Joint PropVault PerpBook :=
  ⟨delivered.right,funded,delivered.notesCash,amounts 0 0,amounts 0 0⟩
def basisEnd : Joint PropVault PerpBook :=
  ⟨buy bought,hedge,amounts 10 0,amounts 0 0,amounts 0 0⟩
def basisRoute : Routing :=
  ⟨propFlow bought.pool (.fillTrade false 10 10),⟨amounts 0 0,amounts 10 0⟩,
    amounts 10 10,amounts 10 0,amounts 0 0,amounts 0 0⟩
end Example

open Example in
theorem cross_venue_basis_and_prop_fill_example :
    Always (ProductVenueSys miniPort propPort) (JointInv miniPort propPort escrowed) escrowed ∧
    (ProductVenueSys miniPort propPort).step spot escrowed
      (some inbox,some (.fillTrade false 10 10)) orderRoute delivered ∧
    Always (ProductVenueSys propPort perpPort) (JointInv propPort perpPort basisStart) basisStart ∧
    (ProductVenueSys propPort perpPort).step spot basisStart
      (some (.fillTrade false 10 10),some (.openLease 2 short)) basisRoute basisEnd ∧
    short.shortSize = basisRoute.left.credit 0 ∧ short.collateral * 1000000 = short.shortSize * spot.price := by
  have v := vault_step (always_unfold_iff.mp prop_vault_always_per_share_drawdown_safe).1 seed
  have b := vault_step v fill
  have p := perp_step (always_unfold_iff.mp perp_book_always_solvent).1 fund
  refine ⟨compose_two_venue_ports_always_safe _ _ _ ?_ v,?_,
    compose_two_venue_ports_always_safe _ _ _ b p,?_,rfl,rfl⟩
  · intro c h
    obtain rfl := Option.some.inj (show some cap = some c from h)
    exact ⟨by decide,by decide,by decide⟩
  · refine ⟨?_,⟨fill,rfl⟩,by unfold Routing.balanced; decide,by decide⟩
    exact ⟨cap,rfl,rfl,by decide,by decide,rfl,rfl,rfl⟩
  · refine ⟨?_,?_,by unfold Routing.balanced; decide,by decide⟩
    · exact ⟨⟨by decide,by decide,.fill false 10 10 (by unfold tradeAllowed; decide)⟩,rfl⟩
    · exact ⟨0,⟨by unfold MarketObs.admitted; decide,
        .enter 2 short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)⟩,rfl⟩

end Smashies.Coalgebra

