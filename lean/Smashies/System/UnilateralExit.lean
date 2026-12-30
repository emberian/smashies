-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Protocol.PerpWire
import Smashies.Protocol.PropAmm

/-!
  Two-phase grief-repellent unilateral escape hatch and public-unwind
  solvency/fairness proofs for salted `PerpMarketState` and `PropAmm.PropState`
  venues when a private-salt operator or keeper becomes permanently unavailable.
-/

namespace Smashies.UnilateralExit
open Spliff SpliffAbi Perp PropAmm

/-! ## 1. Two-Phase Unilateral Escape Hatch State Machine -/

/-- Grace window (in slots) allowing a live keeper to serve a force-exit ticket
    privately before the venue can be frozen for public unwind. -/
def ESCAPE_GRACE_SLOTS : Nat := 150

/-- On-chain Phase-1 force-exit ticket posted without knowledge of `stateSalt`. -/
structure ForceExitTicket where
  ticketId : Nat
  requesterCommit : ByteArray
  requestedSlot : Nat
  deadlineSlot : Nat
  deriving BEq, DecidableEq, Inhabited

/-- Construct a well-formed force-exit ticket at `requestedSlot`. -/
def mkTicket (ticketId : Nat) (requesterCommit : ByteArray) (requestedSlot : Nat) :
    ForceExitTicket :=
  { ticketId := ticketId
    requesterCommit := requesterCommit
    requestedSlot := requestedSlot
    deadlineSlot := requestedSlot + ESCAPE_GRACE_SLOTS }

/-- Two-phase venue escape mode parameterized by the revealed state snapshot type `α`. -/
inductive EscapeMode (α : Type) where
  | normal
  | ticketed (ticket : ForceExitTicket)
  | frozen (expiredAt : Nat)
  | publicUnwind (state : α)
  deriving BEq, DecidableEq

/-- Public disclosure predicate: private venue inventory/salt is revealed if and
    only if the venue has entered `publicUnwind`. -/
def EscapeMode.isDisclosed {α : Type} : EscapeMode α → Bool
  | .publicUnwind _ => true
  | _ => false

/-- Minimal on-chain escape-hatch shell wrapping a venue's salted `stateCommit`
    and a strictly monotonic `nextTicketId` nonce preventing ticket replay. -/
structure VenueEscapeShell (α : Type) where
  stateCommit : ByteArray
  nextTicketId : Nat
  mode : EscapeMode α
  deriving BEq, DecidableEq

/-- Actions on the escape-hatch state machine. -/
inductive EscapeAction (α : Type) where
  | postTicket (ticket : ForceExitTicket) (slot : Nat)
  | keeperServe (newCommit : ByteArray) (slot : Nat) (proofAccepted : Bool)
  | triggerFreeze (slot : Nat)
  | revealAnchor (opened : α)
  deriving BEq, DecidableEq

/-- Single-step state transition of the two-phase unilateral escape hatch. -/
def stepEscape {α : Type} (commitFn : α → ByteArray) (v : VenueEscapeShell α)
    (act : EscapeAction α) : Option (VenueEscapeShell α) :=
  match v.mode, act with
  | .normal, .postTicket t slot =>
      if t.ticketId == v.nextTicketId &&
         t.requestedSlot == slot &&
         t.deadlineSlot == t.requestedSlot + ESCAPE_GRACE_SLOTS &&
         t.requesterCommit.size == 32 &&
         t.requesterCommit != zero32 then
        some { v with nextTicketId := v.nextTicketId + 1, mode := .ticketed t }
      else none
  | .ticketed t, .keeperServe newCommit slot proofAccepted =>
      if proofAccepted &&
         slot ≤ t.deadlineSlot &&
         newCommit.size == 32 &&
         newCommit != zero32 &&
         newCommit != v.stateCommit then
        some { v with stateCommit := newCommit, mode := .normal }
      else none
  | .ticketed t, .triggerFreeze slot =>
      if t.deadlineSlot < slot then
        some { v with mode := .frozen slot }
      else none
  | .frozen _, .revealAnchor opened =>
      if commitFn opened == v.stateCommit then
        some { v with mode := .publicUnwind opened }
      else none
  | _, _ => none

/-- One adversarial grief cycle against a live keeper:
    an attacker posts a ticket, probes `triggerFreeze` and `revealAnchor` before
    the deadline expires, and the live keeper serves the transition privately
    within `ESCAPE_GRACE_SLOTS`. -/
structure GriefCycle (α : Type) where
  ticketId : Nat
  requesterCommit : ByteArray
  requestSlot : Nat
  probeSlot : Nat
  guessedState : α
  keeperLatency : Nat
  nextCommit : ByteArray

/-- Validity conditions for a grief cycle against a live keeper:
    - monotonic `ticketId` matching the venue's `nextTicketId` nonce,
    - well-formed requester commitment and refreshed state commitment,
    - keeper latency `≤ ESCAPE_GRACE_SLOTS`,
    - adversarial freeze probe arrives before the deadline (`probeSlot ≤ requestSlot + ESCAPE_GRACE_SLOTS`). -/
def GriefCycle.liveValid {α : Type} (curCommit : ByteArray) (curTicketId : Nat)
    (c : GriefCycle α) : Prop :=
  c.ticketId = curTicketId ∧
  c.requesterCommit.size = 32 ∧
  c.requesterCommit ≠ zero32 ∧
  c.probeSlot ≤ c.requestSlot + ESCAPE_GRACE_SLOTS ∧
  c.keeperLatency ≤ ESCAPE_GRACE_SLOTS ∧
  c.nextCommit.size = 32 ∧
  c.nextCommit ≠ zero32 ∧
  c.nextCommit ≠ curCommit

/-- Single grief cycle: every premature freeze and anchor-reveal attempt fails,
    the live keeper clears the ticket back to `.normal` while advancing
    `nextTicketId` (preventing ticket replay), and private state is never
    disclosed at any intermediate or final step. -/
theorem live_keeper_cycle_no_disclosure {α : Type} (commitFn : α → ByteArray)
    (v : VenueEscapeShell α) (c : GriefCycle α)
    (hNorm : v.mode = .normal)
    (hValid : c.liveValid v.stateCommit v.nextTicketId) :
    let t := mkTicket c.ticketId c.requesterCommit c.requestSlot
    ∃ v1 v2,
      stepEscape commitFn v (.postTicket t c.requestSlot) = some v1 ∧
      v1.mode = .ticketed t ∧
      v1.nextTicketId = v.nextTicketId + 1 ∧
      v1.mode.isDisclosed = false ∧
      stepEscape commitFn v1 (.triggerFreeze c.probeSlot) = none ∧
      stepEscape commitFn v1 (.revealAnchor c.guessedState) = none ∧
      stepEscape commitFn v1 (.keeperServe c.nextCommit (c.requestSlot + c.keeperLatency) true) = some v2 ∧
      v2.mode = .normal ∧
      v2.stateCommit = c.nextCommit ∧
      v2.nextTicketId = v.nextTicketId + 1 ∧
      v2.mode.isDisclosed = false ∧
      stepEscape commitFn v2 (.postTicket t c.requestSlot) = none := by
  intro t
  obtain ⟨hTid, hReqSz, hReqNe, hProbe, hLat, hNextSz, hNextNe, hNextDiff⟩ := hValid
  let v1 : VenueEscapeShell α := { v with nextTicketId := v.nextTicketId + 1, mode := .ticketed t }
  let v2 : VenueEscapeShell α := { stateCommit := c.nextCommit, nextTicketId := v.nextTicketId + 1, mode := .normal }
  refine ⟨v1, v2, ?_, rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · simp [stepEscape, hNorm, t, mkTicket, hTid, hReqSz, hReqNe, v1]
  · have hNotLt : ¬ (t.deadlineSlot < c.probeSlot) := by
      simp only [t, mkTicket]; omega
    simp [stepEscape, v1, hNotLt]
  · simp [stepEscape, v1]
  · have hLe : c.requestSlot + c.keeperLatency ≤ t.deadlineSlot := by
      simp only [t, mkTicket]; omega
    simp [stepEscape, v1, v2, hLe, hNextSz, hNextNe, hNextDiff]
  · have hNeTid : t.ticketId ≠ v2.nextTicketId := by
      simp only [t, mkTicket, v2]; omega
    simp [stepEscape, v2, hNeTid]

/-- Execute a multi-round trace of live-keeper responses to arbitrary force-exit tickets. -/
def runLiveGriefTrace {α : Type} (commitFn : α → ByteArray) (v : VenueEscapeShell α) :
    List (GriefCycle α) → Option (VenueEscapeShell α)
  | [] => some v
  | c :: rest => do
      let t := mkTicket c.ticketId c.requesterCommit c.requestSlot
      let v1 ← stepEscape commitFn v (.postTicket t c.requestSlot)
      let v2 ← stepEscape commitFn v1 (.keeperServe c.nextCommit (c.requestSlot + c.keeperLatency) true)
      runLiveGriefTrace commitFn v2 rest

/-- Inductive trace predicate stating every cycle in a multi-round trace carries
    the next monotonic ticket nonce and is served by a live keeper within
    `ESCAPE_GRACE_SLOTS`. -/
def AllCyclesLive {α : Type} : ByteArray → Nat → List (GriefCycle α) → Prop
  | _, _, [] => True
  | curCommit, curTicketId, c :: rest =>
      c.liveValid curCommit curTicketId ∧ AllCyclesLive c.nextCommit (curTicketId + 1) rest

/-- Grief-repellence theorem over arbitrary-length adversarial ticket traces:
    a live keeper serving tickets within `ESCAPE_GRACE_SLOTS` clears every ticket
    back to `.normal`, advances `nextTicketId` monotonically by `cycles.length`,
    and NEVER discloses the venue's private inventory or salt. -/
theorem live_keeper_immune_to_disclosure_grief {α : Type} (commitFn : α → ByteArray)
    (v₀ : VenueEscapeShell α) (cycles : List (GriefCycle α))
    (hNorm : v₀.mode = .normal)
    (hLive : AllCyclesLive v₀.stateCommit v₀.nextTicketId cycles) :
    ∃ vEnd,
      runLiveGriefTrace commitFn v₀ cycles = some vEnd ∧
      vEnd.mode = .normal ∧
      vEnd.nextTicketId = v₀.nextTicketId + cycles.length ∧
      vEnd.mode.isDisclosed = false := by
  induction cycles generalizing v₀ with
  | nil =>
    refine ⟨v₀, rfl, hNorm, by simp, ?_⟩
    rw [hNorm]; rfl
  | cons c rest ih =>
    obtain ⟨hC, hRest⟩ := hLive
    obtain ⟨v1, v2, hPost, _, _, _, _, _, hServe, hV2Norm, hV2Commit, hV2Tid, _, _⟩ :=
      live_keeper_cycle_no_disclosure commitFn v₀ c hNorm hC
    have hRest' : AllCyclesLive v2.stateCommit v2.nextTicketId rest := by
      rw [hV2Commit, hV2Tid]; exact hRest
    obtain ⟨vEnd, hRun, hEndNorm, hEndTid, hEndPriv⟩ := ih v2 hV2Norm hRest'
    refine ⟨vEnd, ?_, hEndNorm, ?_, hEndPriv⟩
    · dsimp [runLiveGriefTrace]
      rw [hPost]
      dsimp only [Bind.bind, Option.bind]
      rw [hServe]
      exact hRun
    · simp only [List.length_cons]; omega

/-- Dead-keeper liveness theorem:
    if a ticket is posted at `reqSlot` with `ticketId = v₀.nextTicketId` and the
    keeper fails to serve it before `timeoutSlot > reqSlot + ESCAPE_GRACE_SLOTS`:
    1. `triggerFreeze timeoutSlot` succeeds unconditionally (zero salt needed!),
    2. any valid anchor snapshot `opened` with `commitFn opened = stateCommit`
       transitions the venue into `publicUnwind opened`,
    3. once frozen or in `publicUnwind`, no `keeperServe` can ever overwrite or
       re-capture the venue. -/
theorem dead_keeper_allows_unilateral_unwind {α : Type} (commitFn : α → ByteArray)
    (v₀ : VenueEscapeShell α) (ticketId reqSlot timeoutSlot : Nat)
    (requesterCommit : ByteArray) (opened : α)
    (hNorm : v₀.mode = .normal)
    (hTid : ticketId = v₀.nextTicketId)
    (hReqSz : requesterCommit.size = 32) (hReqNe : requesterCommit ≠ zero32)
    (hExpired : reqSlot + ESCAPE_GRACE_SLOTS < timeoutSlot)
    (hCommit : commitFn opened = v₀.stateCommit) :
    let t := mkTicket ticketId requesterCommit reqSlot
    ∃ vTicket vFrozen vUnwind,
      stepEscape commitFn v₀ (.postTicket t reqSlot) = some vTicket ∧
      vTicket.nextTicketId = v₀.nextTicketId + 1 ∧
      stepEscape commitFn vTicket (.triggerFreeze timeoutSlot) = some vFrozen ∧
      vFrozen.mode = .frozen timeoutSlot ∧
      stepEscape commitFn vFrozen (.revealAnchor opened) = some vUnwind ∧
      vUnwind.mode = .publicUnwind opened ∧
      vUnwind.mode.isDisclosed = true ∧
      (∀ newCommit slot ok, stepEscape commitFn vFrozen (.keeperServe newCommit slot ok) = none) ∧
      (∀ newCommit slot ok, stepEscape commitFn vUnwind (.keeperServe newCommit slot ok) = none) := by
  intro t
  let vTicket : VenueEscapeShell α := { v₀ with nextTicketId := v₀.nextTicketId + 1, mode := .ticketed t }
  let vFrozen : VenueEscapeShell α := { vTicket with mode := .frozen timeoutSlot }
  let vUnwind : VenueEscapeShell α := { vFrozen with mode := .publicUnwind opened }
  refine ⟨vTicket, vFrozen, vUnwind, ?_, rfl, ?_, rfl, ?_, rfl, rfl, ?_, ?_⟩
  · simp [stepEscape, hNorm, t, mkTicket, hTid, hReqSz, hReqNe, vTicket]
  · simp [stepEscape, vTicket, vFrozen, t, mkTicket, hExpired]
  · simp [stepEscape, vFrozen, vUnwind, vTicket, hCommit]
  · intro newCommit slot ok; simp [stepEscape, vFrozen]
  · intro newCommit slot ok; simp [stepEscape, vUnwind]

/-- Commitment binding of `revealAnchor`: two distinct snapshots cannot both
    open the same frozen venue unless they collide under `commitFn`. -/
theorem reveal_anchor_binds_snapshot {α : Type} (commitFn : α → ByteArray)
    (v : VenueEscapeShell α) (s₁ s₂ : α) (v₁ v₂ : VenueEscapeShell α)
    (h1 : stepEscape commitFn v (.revealAnchor s₁) = some v₁)
    (h2 : stepEscape commitFn v (.revealAnchor s₂) = some v₂) :
    commitFn s₁ = commitFn s₂ ∧
    v₁.mode = .publicUnwind s₁ ∧
    v₂.mode = .publicUnwind s₂ := by
  cases hmode : v.mode with
  | normal => simp [stepEscape, hmode] at h1
  | ticketed _ => simp [stepEscape, hmode] at h1
  | publicUnwind _ => simp [stepEscape, hmode] at h1
  | frozen exp =>
    simp only [stepEscape, hmode] at h1 h2
    cases hc1 : (commitFn s₁ == v.stateCommit) <;> simp [hc1] at h1
    cases hc2 : (commitFn s₂ == v.stateCommit) <;> simp [hc2] at h2
    rw [beq_iff_eq] at hc1 hc2
    exact ⟨hc1.trans hc2.symm, by rw [← h1], by rw [← h2]⟩

/-! ## 2. `PerpMarket` Unilateral Lease Unwind Solvency -/

/-- A maturing or force-unwound perp lease claim with collateral `C`,
    capped gain `G`, and mark-to-market `pnl`. -/
structure LeaseClaim where
  collateral : Nat
  maxGain : Nat
  pnl : Int
  deriving BEq, DecidableEq, Inhabited

/-- Total reserved claim `C + G` of a lease. -/
def LeaseClaim.claim (l : LeaseClaim) : Nat := l.collateral + l.maxGain

/-- Clamped unilateral trader payout `traderEquity C G pnl`. -/
def LeaseClaim.payout (l : LeaseClaim) : Nat := traderEquity l.collateral l.maxGain l.pnl

/-- Unclaimed portion returned to the LP free pool `lpReturn C G pnl`. -/
def LeaseClaim.returned (l : LeaseClaim) : Nat := lpReturn l.collateral l.maxGain l.pnl

/-- Derive a `LeaseClaim` directly from a `Perp.Position`, anchored `PerpMarketState`,
    and public settlement mark price. -/
def LeaseClaim.ofPosition (p : Perp.Position) (m : Perp.PerpMarketState) (price : Nat) :
    LeaseClaim :=
  { collateral := p.collateral
    maxGain := p.maxGain
    pnl := p.pnl m price }

theorem LeaseClaim.ofPosition_claim (p : Perp.Position) (m : Perp.PerpMarketState) (price : Nat) :
    (LeaseClaim.ofPosition p m price).claim = p.claim := rfl

/-- Public-unwind accounting state for a frozen `PerpMarketState`. -/
structure PerpUnwindState where
  lpTotal : Nat
  reservedCap : Nat
  lpSupply : Nat
  totalPaid : Nat
  totalReleased : Nat
  deriving BEq, DecidableEq, Inhabited

/-- Initialize `PerpUnwindState` from an anchored `PerpMarketState`. -/
def PerpUnwindState.ofMarket (m : Perp.PerpMarketState) : PerpUnwindState :=
  { lpTotal := m.lpTotal
    reservedCap := m.reservedCap
    lpSupply := m.lpSupply
    totalPaid := 0
    totalReleased := 0 }

/-- Single unilateral lease settlement during `PublicUnwind` (zero keeper involvement). -/
def settleLeaseUnilateral (st : PerpUnwindState) (l : LeaseClaim) : Option PerpUnwindState :=
  if l.claim ≤ st.reservedCap then
    let paid := l.payout
    some
      { lpTotal := st.lpTotal - paid
        reservedCap := st.reservedCap - l.claim
        lpSupply := st.lpSupply
        totalPaid := st.totalPaid + paid
        totalReleased := st.totalReleased + l.claim }
  else none

/-- Fold unilateral lease settlements over an arbitrary-order batch of leases. -/
def settleLeaseBatch (st : PerpUnwindState) : List LeaseClaim → Option PerpUnwindState
  | [] => some st
  | l :: rest => do
      let st' ← settleLeaseUnilateral st l
      settleLeaseBatch st' rest

private theorem settleLeaseBatch_aux (st : PerpUnwindState) (ls : List LeaseClaim)
    (hSolvent : st.reservedCap ≤ st.lpTotal)
    (hCap : (ls.map LeaseClaim.claim).sum ≤ st.reservedCap) :
    ∃ fin,
      settleLeaseBatch st ls = some fin ∧
      fin.lpSupply = st.lpSupply ∧
      fin.totalPaid = st.totalPaid + (ls.map LeaseClaim.payout).sum ∧
      fin.totalReleased = st.totalReleased + (ls.map LeaseClaim.claim).sum ∧
      (ls.map LeaseClaim.payout).sum + (ls.map LeaseClaim.returned).sum =
        (ls.map LeaseClaim.claim).sum ∧
      fin.lpTotal = st.lpTotal - (ls.map LeaseClaim.payout).sum ∧
      fin.reservedCap = st.reservedCap - (ls.map LeaseClaim.claim).sum ∧
      fin.reservedCap ≤ fin.lpTotal := by
  induction ls generalizing st with
  | nil =>
    refine ⟨st, rfl, rfl, by simp, by simp, by simp, by simp, by simp, hSolvent⟩
  | cons l rest ih =>
    simp only [List.map_cons, List.sum_cons] at hCap ⊢
    have hlCap : l.claim ≤ st.reservedCap := by omega
    have hCons : l.payout + l.returned = l.claim :=
      clamped_conservation_exact l.collateral l.maxGain l.pnl
    have hStep : settleLeaseUnilateral st l =
        some { lpTotal := st.lpTotal - l.payout
               reservedCap := st.reservedCap - l.claim
               lpSupply := st.lpSupply
               totalPaid := st.totalPaid + l.payout
               totalReleased := st.totalReleased + l.claim } := by
      simp [settleLeaseUnilateral, hlCap]
    let st' : PerpUnwindState :=
      { lpTotal := st.lpTotal - l.payout
        reservedCap := st.reservedCap - l.claim
        lpSupply := st.lpSupply
        totalPaid := st.totalPaid + l.payout
        totalReleased := st.totalReleased + l.claim }
    have hSolv' : st'.reservedCap ≤ st'.lpTotal := by
      dsimp [st']; omega
    have hCap' : (rest.map LeaseClaim.claim).sum ≤ st'.reservedCap := by
      dsimp [st']; omega
    obtain ⟨fin, hBatch, hSup, hPaid, hRel, hSum, hTot, hRes, hFinSolv⟩ :=
      ih st' hSolv' hCap'
    refine ⟨fin, ?_, hSup, ?_, ?_, ?_, ?_, ?_, hFinSolv⟩
    · simp only [settleLeaseBatch, hStep]; exact hBatch
    · dsimp [st'] at hPaid; omega
    · dsimp [st'] at hRel; omega
    · omega
    · dsimp [st'] at hTot; omega
    · dsimp [st'] at hRes; omega

/-- Arbitrary-order unilateral `PerpMarket` lease unwind solvency:
    for any solvent anchored `PerpMarketState` (`m.reservedCap ≤ m.lpTotal`) and
    any list of active leases whose locked claims fit in `m.reservedCap`, settling
    all leases in arbitrary order unconditionally succeeds, never exceeds
    `m.reservedCap`, leaves exact `m.lpTotal - totalPaid ≥ m.lpTotal - m.reservedCap`
    for LPs, and credits every unused unit of `lpReturn` back to the LP free pool. -/
theorem unilateral_perp_unwind_solvent (m : Perp.PerpMarketState) (ls : List LeaseClaim)
    (hSolvent : m.reservedCap ≤ m.lpTotal)
    (hCap : (ls.map LeaseClaim.claim).sum ≤ m.reservedCap) :
    ∃ fin,
      settleLeaseBatch (PerpUnwindState.ofMarket m) ls = some fin ∧
      fin.lpSupply = m.lpSupply ∧
      fin.totalPaid = (ls.map LeaseClaim.payout).sum ∧
      fin.totalReleased = (ls.map LeaseClaim.claim).sum ∧
      fin.totalPaid ≤ m.reservedCap ∧
      fin.totalPaid ≤ m.lpTotal ∧
      fin.lpTotal = m.lpTotal - fin.totalPaid ∧
      fin.reservedCap = m.reservedCap - fin.totalReleased ∧
      fin.reservedCap ≤ fin.lpTotal ∧
      m.lpTotal - m.reservedCap ≤ fin.lpTotal ∧
      fin.lpTotal - fin.reservedCap =
        (m.lpTotal - m.reservedCap) + (ls.map LeaseClaim.returned).sum := by
  obtain ⟨fin, hBatch, hSup, hPaid, hRel, hCons, hTot, hRes, hFinSolv⟩ :=
    settleLeaseBatch_aux (PerpUnwindState.ofMarket m) ls hSolvent hCap
  simp only [PerpUnwindState.ofMarket, Nat.zero_add] at hSup hPaid hRel hTot hRes
  refine ⟨fin, hBatch, hSup, hPaid, hRel, ?_, ?_, ?_, ?_, hFinSolv, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

/-- Specialization of `unilateral_perp_unwind_solvent` to concrete `Perp.Position`
    records settled at a single public oracle mark price `price`. -/
theorem unilateral_perp_positions_solvent (m : Perp.PerpMarketState)
    (positions : List Perp.Position) (price : Nat)
    (hSolvent : m.reservedCap ≤ m.lpTotal)
    (hCap : (positions.map Perp.Position.claim).sum ≤ m.reservedCap) :
    let claims := positions.map fun p => LeaseClaim.ofPosition p m price
    ∃ fin,
      settleLeaseBatch (PerpUnwindState.ofMarket m) claims = some fin ∧
      fin.totalPaid ≤ m.reservedCap ∧
      fin.lpTotal = m.lpTotal - fin.totalPaid ∧
      m.lpTotal - m.reservedCap ≤ fin.lpTotal := by
  intro claims
  have hClaimsEq : claims.map LeaseClaim.claim = positions.map Perp.Position.claim := by
    simp only [claims, List.map_map]
    rfl
  have hCap' : (claims.map LeaseClaim.claim).sum ≤ m.reservedCap := by
    rw [hClaimsEq]; exact hCap
  obtain ⟨fin, hBatch, _, _, _, hPaidCap, _, hTot, _, _, hFree, _⟩ :=
    unilateral_perp_unwind_solvent m claims hSolvent hCap'
  exact ⟨fin, hBatch, hPaidCap, hTot, hFree⟩

/-- Proposed zero-salt fallback. Suppose each lease exposes a public
    `lockedClaim = C + G` and the vault backs the sum of all claims. Then
    clamped payouts leave at least the unreserved cash, even without an anchor
    opening or recourse to the liveness bond. The current 184-byte `SPLFLSE1`
    layout keeps C + G in the private position committed by `L_POSITION`.
    `Program.lean` has no public-unwind guest instruction. -/
theorem zero_salt_perp_vault_fallback_solvent (vaultCash livenessBond : Nat)
    (ls : List LeaseClaim)
    (hBacked : (ls.map LeaseClaim.claim).sum ≤ vaultCash) :
    let totalLocked := (ls.map LeaseClaim.claim).sum
    let totalPaid := (ls.map LeaseClaim.payout).sum
    let totalReturned := (ls.map LeaseClaim.returned).sum
    totalPaid + totalReturned = totalLocked ∧
    totalPaid ≤ totalLocked ∧
    totalPaid ≤ vaultCash ∧
    vaultCash - totalLocked ≤ vaultCash - totalPaid ∧
    vaultCash + livenessBond - totalPaid = (vaultCash - totalLocked) + totalReturned + livenessBond := by
  intro totalLocked totalPaid totalReturned
  have hCons : totalPaid + totalReturned = totalLocked := by
    dsimp [totalPaid, totalReturned, totalLocked]
    clear hBacked
    induction ls with
    | nil => simp
    | cons l rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hl := clamped_conservation_exact l.collateral l.maxGain l.pnl
      change l.payout + l.returned = l.claim at hl
      omega
  omega

/-! ## 3. `PropVault` & `PerpLP` Unilateral Pro-Rata LP Unwind (Exhaustive & Fair) -/

/-- Record of a single unilateral LP share burn during `PublicUnwind`. -/
structure LpBurnReceipt where
  sharesBurned : Nat
  remABefore : Nat
  remBBefore : Nat
  remSupplyBefore : Nat
  outA : Nat
  outB : Nat
  deriving BEq, DecidableEq, Inhabited

/-- Public-unwind state for a dual-reserve `PropVault` (`PropAmm.PropState`). -/
structure PropUnwindState where
  remA : Nat
  remB : Nat
  remSupply : Nat
  totalPaidA : Nat
  totalPaidB : Nat
  totalBurned : Nat
  receipts : List LpBurnReceipt
  deriving BEq, DecidableEq, Inhabited

/-- Initialize `PropUnwindState` from an anchored `PropAmm.PropState`. -/
def PropUnwindState.ofPropState (st : PropAmm.PropState) : PropUnwindState :=
  { remA := st.reserveA
    remB := st.reserveB
    remSupply := st.lpSupply
    totalPaidA := 0
    totalPaidB := 0
    totalBurned := 0
    receipts := [] }

/-- Single unilateral pro-rata LP burn step during `PublicUnwind`. -/
def burnPropSharesStep (st : PropUnwindState) (shares : Nat) : Option PropUnwindState :=
  if 0 < shares && shares ≤ st.remSupply then
    let outA := PropAmm.redeem st.remA st.remSupply shares
    let outB := PropAmm.redeem st.remB st.remSupply shares
    let rcpt : LpBurnReceipt :=
      { sharesBurned := shares
        remABefore := st.remA
        remBBefore := st.remB
        remSupplyBefore := st.remSupply
        outA := outA
        outB := outB }
    some
      { remA := st.remA - outA
        remB := st.remB - outB
        remSupply := st.remSupply - shares
        totalPaidA := st.totalPaidA + outA
        totalPaidB := st.totalPaidB + outB
        totalBurned := st.totalBurned + shares
        receipts := rcpt :: st.receipts }
  else none

/-- Sequential unilateral pro-rata LP burns across an arbitrary list of share amounts. -/
def burnPropSharesBatch (st : PropUnwindState) : List Nat → Option PropUnwindState
  | [] => some st
  | s :: rest => do
      let st' ← burnPropSharesStep st s
      burnPropSharesBatch st' rest

/-- Floor division monotonicity across non-decreasing per-share ratios:
    if `r0 * sCur ≤ rCur * s0` (`0 < s0`, `0 < sCur`), then for any burn `q`,
    `⌊q * r0 / s0⌋ ≤ ⌊q * rCur / sCur⌋`. -/
private theorem redeem_monotone_of_ratio (r0 s0 rCur sCur q : Nat)
    (hs0 : 0 < s0) (hsCur : 0 < sCur) (hratio : r0 * sCur ≤ rCur * s0) :
    PropAmm.redeem r0 s0 q ≤ PropAmm.redeem rCur sCur q := by
  unfold PropAmm.redeem
  rw [Nat.le_div_iff_mul_le hsCur]
  have h1 : (q * r0 / s0) * s0 ≤ q * r0 := Nat.div_mul_le_self (q * r0) s0
  have h2 : (q * r0 / s0) * s0 * sCur ≤ q * r0 * sCur := Nat.mul_le_mul_right sCur h1
  have h3 : q * r0 * sCur ≤ q * rCur * s0 := by
    rw [Nat.mul_assoc q r0 sCur, Nat.mul_assoc q rCur s0]
    exact Nat.mul_le_mul_left q hratio
  have h4 : (q * r0 / s0) * sCur * s0 ≤ (q * rCur) * s0 := by
    have hcomm : (q * r0 / s0) * sCur * s0 = (q * r0 / s0) * s0 * sCur := by
      rw [Nat.mul_assoc, Nat.mul_comm sCur s0, ← Nat.mul_assoc]
    rw [hcomm]
    exact Nat.le_trans h2 h3
  exact Nat.le_of_mul_le_mul_right h4 hs0

/-- Single-asset pro-rata burn safety, non-dilution, and full-exit zero-dust drainage. -/
theorem prop_burn_single_reserve (rem supply shares : Nat)
    (hPos : 0 < shares) (hLe : shares ≤ supply) :
    let out := PropAmm.redeem rem supply shares
    out ≤ rem ∧
    rem * (supply - shares) ≤ (rem - out) * supply ∧
    (shares = supply → out = rem ∧ rem - out = 0) := by
  intro out
  have hSupPos : 0 < supply := by omega
  have hOutLe : out ≤ rem := by
    unfold out PropAmm.redeem
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right rem hLe)
  have hFloor : out * supply ≤ shares * rem := Nat.div_mul_le_self (shares * rem) supply
  refine ⟨hOutLe, ?_, ?_⟩
  · rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib, Nat.mul_comm rem shares]
    omega
  · intro hFull
    subst hFull
    have heq : out = rem := by
      unfold out PropAmm.redeem
      exact Nat.mul_div_cancel_left rem hSupPos
    exact ⟨heq, by omega⟩

private theorem burnPropSharesBatch_aux (initA initB initSupply : Nat)
    (hInitSupPos : 0 < initSupply)
    (st : PropUnwindState) (burns : List Nat)
    (hAllPos : ∀ s ∈ burns, 0 < s)
    (hSumLe : burns.sum ≤ st.remSupply)
    (hConsA : st.remA + st.totalPaidA = initA)
    (hConsB : st.remB + st.totalPaidB = initB)
    (hConsS : st.remSupply + st.totalBurned = initSupply)
    (hRatioA : initA * st.remSupply ≤ st.remA * initSupply)
    (hRatioB : initB * st.remSupply ≤ st.remB * initSupply)
    (hZeroA : st.remSupply = 0 → st.remA = 0)
    (hZeroB : st.remSupply = 0 → st.remB = 0)
    (hPriorRcpt : ∀ r ∈ st.receipts,
      r.outA = PropAmm.redeem r.remABefore r.remSupplyBefore r.sharesBurned ∧
      r.outB = PropAmm.redeem r.remBBefore r.remSupplyBefore r.sharesBurned ∧
      PropAmm.redeem initA initSupply r.sharesBurned ≤ r.outA ∧
      PropAmm.redeem initB initSupply r.sharesBurned ≤ r.outB) :
    ∃ fin,
      burnPropSharesBatch st burns = some fin ∧
      fin.receipts.length = st.receipts.length + burns.length ∧
      fin.remA + fin.totalPaidA = initA ∧
      fin.remB + fin.totalPaidB = initB ∧
      fin.remSupply = st.remSupply - burns.sum ∧
      fin.remSupply + fin.totalBurned = initSupply ∧
      (∀ r ∈ fin.receipts,
        r.outA = PropAmm.redeem r.remABefore r.remSupplyBefore r.sharesBurned ∧
        r.outB = PropAmm.redeem r.remBBefore r.remSupplyBefore r.sharesBurned ∧
        PropAmm.redeem initA initSupply r.sharesBurned ≤ r.outA ∧
        PropAmm.redeem initB initSupply r.sharesBurned ≤ r.outB) ∧
      (burns.sum = st.remSupply → fin.remSupply = 0 ∧ fin.remA = 0 ∧ fin.remB = 0) := by
  induction burns generalizing st with
  | nil =>
    refine ⟨st, rfl, by simp, hConsA, hConsB, by simp, hConsS, hPriorRcpt, ?_⟩
    intro h0
    simp only [List.sum_nil] at h0
    exact ⟨h0.symm, hZeroA h0.symm, hZeroB h0.symm⟩
  | cons s rest ih =>
    simp only [List.sum_cons] at hSumLe
    have hsPos : 0 < s := hAllPos s (List.mem_cons_self ..)
    have hsLe : s ≤ st.remSupply := by omega
    have hSupPos : 0 < st.remSupply := by omega
    obtain ⟨hOutALe, hMonA, hFullA⟩ := prop_burn_single_reserve st.remA st.remSupply s hsPos hsLe
    obtain ⟨hOutBLe, hMonB, hFullB⟩ := prop_burn_single_reserve st.remB st.remSupply s hsPos hsLe
    let outA := PropAmm.redeem st.remA st.remSupply s
    let outB := PropAmm.redeem st.remB st.remSupply s
    let rcpt : LpBurnReceipt :=
      { sharesBurned := s
        remABefore := st.remA
        remBBefore := st.remB
        remSupplyBefore := st.remSupply
        outA := outA
        outB := outB }
    let st' : PropUnwindState :=
      { remA := st.remA - outA
        remB := st.remB - outB
        remSupply := st.remSupply - s
        totalPaidA := st.totalPaidA + outA
        totalPaidB := st.totalPaidB + outB
        totalBurned := st.totalBurned + s
        receipts := rcpt :: st.receipts }
    have hStep : burnPropSharesStep st s = some st' := by
      simp [burnPropSharesStep, hsPos, hsLe, st', rcpt, outA, outB]
    have hRatioA' : initA * st'.remSupply ≤ st'.remA * initSupply := by
      -- Chain `initA * (remSupply - s) * remSupply ≤ remA * (remSupply - s) * initSupply ≤ (remA - outA) * remSupply * initSupply`
      have h1 : initA * (st.remSupply - s) * st.remSupply =
                (initA * st.remSupply) * (st.remSupply - s) := by
        rw [Nat.mul_assoc, Nat.mul_comm (st.remSupply - s) st.remSupply, ← Nat.mul_assoc]
      have h2 : (initA * st.remSupply) * (st.remSupply - s) ≤
                (st.remA * initSupply) * (st.remSupply - s) :=
        Nat.mul_le_mul_right (st.remSupply - s) hRatioA
      have h3 : (st.remA * initSupply) * (st.remSupply - s) =
                (st.remA * (st.remSupply - s)) * initSupply := by
        rw [Nat.mul_assoc, Nat.mul_comm initSupply (st.remSupply - s), ← Nat.mul_assoc]
      have h4 : (st.remA * (st.remSupply - s)) * initSupply ≤
                ((st.remA - outA) * st.remSupply) * initSupply :=
        Nat.mul_le_mul_right initSupply hMonA
      have h5 : ((st.remA - outA) * st.remSupply) * initSupply =
                ((st.remA - outA) * initSupply) * st.remSupply := by
        rw [Nat.mul_assoc, Nat.mul_comm st.remSupply initSupply, ← Nat.mul_assoc]
      exact Nat.le_of_mul_le_mul_right (h1 ▸ h5 ▸ Nat.le_trans h2 (h3 ▸ h4)) hSupPos
    have hRatioB' : initB * st'.remSupply ≤ st'.remB * initSupply := by
      have h1 : initB * (st.remSupply - s) * st.remSupply =
                (initB * st.remSupply) * (st.remSupply - s) := by
        rw [Nat.mul_assoc, Nat.mul_comm (st.remSupply - s) st.remSupply, ← Nat.mul_assoc]
      have h2 : (initB * st.remSupply) * (st.remSupply - s) ≤
                (st.remB * initSupply) * (st.remSupply - s) :=
        Nat.mul_le_mul_right (st.remSupply - s) hRatioB
      have h3 : (st.remB * initSupply) * (st.remSupply - s) =
                (st.remB * (st.remSupply - s)) * initSupply := by
        rw [Nat.mul_assoc, Nat.mul_comm initSupply (st.remSupply - s), ← Nat.mul_assoc]
      have h4 : (st.remB * (st.remSupply - s)) * initSupply ≤
                ((st.remB - outB) * st.remSupply) * initSupply :=
        Nat.mul_le_mul_right initSupply hMonB
      have h5 : ((st.remB - outB) * st.remSupply) * initSupply =
                ((st.remB - outB) * initSupply) * st.remSupply := by
        rw [Nat.mul_assoc, Nat.mul_comm st.remSupply initSupply, ← Nat.mul_assoc]
      exact Nat.le_of_mul_le_mul_right (h1 ▸ h5 ▸ Nat.le_trans h2 (h3 ▸ h4)) hSupPos
    have hFairA : PropAmm.redeem initA initSupply s ≤ outA :=
      redeem_monotone_of_ratio initA initSupply st.remA st.remSupply s hInitSupPos hSupPos hRatioA
    have hFairB : PropAmm.redeem initB initSupply s ≤ outB :=
      redeem_monotone_of_ratio initB initSupply st.remB st.remSupply s hInitSupPos hSupPos hRatioB
    have hPrior' : ∀ r ∈ st'.receipts,
        r.outA = PropAmm.redeem r.remABefore r.remSupplyBefore r.sharesBurned ∧
        r.outB = PropAmm.redeem r.remBBefore r.remSupplyBefore r.sharesBurned ∧
        PropAmm.redeem initA initSupply r.sharesBurned ≤ r.outA ∧
        PropAmm.redeem initB initSupply r.sharesBurned ≤ r.outB := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hOld
      · exact ⟨rfl, rfl, hFairA, hFairB⟩
      · exact hPriorRcpt r hOld
    have hZeroA' : st'.remSupply = 0 → st'.remA = 0 := by
      intro hz
      have hEq : s = st.remSupply := by dsimp [st'] at hz; omega
      exact (hFullA hEq).2
    have hZeroB' : st'.remSupply = 0 → st'.remB = 0 := by
      intro hz
      have hEq : s = st.remSupply := by dsimp [st'] at hz; omega
      exact (hFullB hEq).2
    obtain ⟨fin, hBatch, hLen, hCA, hCB, hRemS, hCS, hRcpts, hFull⟩ :=
      ih st'
        (fun x hx => hAllPos x (List.mem_cons_of_mem _ hx))
        (by dsimp [st']; omega)
        (by dsimp [st']; omega)
        (by dsimp [st']; omega)
        (by dsimp [st']; omega)
        hRatioA' hRatioB' hZeroA' hZeroB' hPrior'
    refine ⟨fin, ?_, ?_, hCA, hCB, ?_, hCS, hRcpts, ?_⟩
    · simp only [burnPropSharesBatch, hStep]; exact hBatch
    · simp only [st', List.length_cons] at hLen ⊢
      omega
    · simp only [List.sum_cons]; dsimp [st'] at hRemS; omega
    · intro hAll
      simp only [List.sum_cons] at hAll
      exact hFull (by dsimp [st']; omega)

/-- Exhaustive and fair unilateral pro-rata LP unwind for `PropVault`:
    across any sequence of positive unilateral LP burns `(s₁, …, sₖ)` with
    `∑ sᵢ ≤ init.lpSupply` (`0 < init.lpSupply`):
    1. every burn succeeds with zero underflow and exact floor payout
       `⌊sᵢ * remA / remSupply⌋` and `⌊sᵢ * remB / remSupply⌋`,
    2. every LP receives AT LEAST their initial pro-rata floor
       `⌊sᵢ * reserveA₀ / lpSupply₀⌋` and `⌊sᵢ * reserveB₀ / lpSupply₀⌋`
       (zero early-exiter dilution / no race to the exit!),
    3. reserves + cumulative payouts conserve `init.reserveA` and `init.reserveB` exactly,
    4. on exhaustive exit (`∑ sᵢ = init.lpSupply`), the final burn drains `100%`
       of remaining rounding dust (`remA' = 0 ∧ remB' = 0`, zero trapped dust!). -/
theorem unilateral_prop_lp_unwind_exhaustive_and_fair (init : PropAmm.PropState)
    (burns : List Nat) (hSupPos : 0 < init.lpSupply)
    (hAllPos : ∀ s ∈ burns, 0 < s) (hSumLe : burns.sum ≤ init.lpSupply) :
    ∃ fin,
      burnPropSharesBatch (PropUnwindState.ofPropState init) burns = some fin ∧
      fin.receipts.length = burns.length ∧
      fin.remA + fin.totalPaidA = init.reserveA ∧
      fin.remB + fin.totalPaidB = init.reserveB ∧
      fin.remSupply = init.lpSupply - burns.sum ∧
      (∀ r ∈ fin.receipts,
        r.outA = PropAmm.redeem r.remABefore r.remSupplyBefore r.sharesBurned ∧
        r.outB = PropAmm.redeem r.remBBefore r.remSupplyBefore r.sharesBurned ∧
        PropAmm.redeem init.reserveA init.lpSupply r.sharesBurned ≤ r.outA ∧
        PropAmm.redeem init.reserveB init.lpSupply r.sharesBurned ≤ r.outB) ∧
      (burns.sum = init.lpSupply →
        fin.remSupply = 0 ∧ fin.remA = 0 ∧ fin.remB = 0 ∧
        fin.totalPaidA = init.reserveA ∧ fin.totalPaidB = init.reserveB) := by
  obtain ⟨fin, hBatch, hLen, hCA, hCB, hRemS, _, hRcpts, hFull⟩ :=
    burnPropSharesBatch_aux init.reserveA init.reserveB init.lpSupply hSupPos
      (PropUnwindState.ofPropState init) burns hAllPos hSumLe
      (by simp [PropUnwindState.ofPropState])
      (by simp [PropUnwindState.ofPropState])
      (by simp [PropUnwindState.ofPropState])
      (Nat.le_refl _)
      (Nat.le_refl _)
      (fun hz => absurd hz (Nat.ne_of_gt hSupPos))
      (fun hz => absurd hz (Nat.ne_of_gt hSupPos))
      (by simp [PropUnwindState.ofPropState])
  simp only [PropUnwindState.ofPropState, List.length_nil, Nat.zero_add] at hLen hRemS hFull
  refine ⟨fin, hBatch, hLen, hCA, hCB, hRemS, hRcpts, ?_⟩
  intro hAll
  obtain ⟨hS0, hA0, hB0⟩ := hFull hAll
  exact ⟨hS0, hA0, hB0, by omega, by omega⟩

/-- End-to-end `PerpMarket` full unilateral unwind:
    first settle all active leases unilaterally (`settleLeaseBatch`), then unwind
    the remaining free LP pool (`finLeases.lpTotal ≥ m.lpTotal - m.reservedCap`)
    across all Perp LP share holders (`burns.sum = m.lpSupply`). Every LP receives
    at least their pro-rata floor via `Perp.redeemCash` and 100% of remaining pool
    cash (zero trapped dust) is paid out. -/
theorem perp_full_unwind_leases_then_lps (m : Perp.PerpMarketState)
    (ls : List LeaseClaim) (burns : List Nat)
    (hSolvent : m.reservedCap ≤ m.lpTotal)
    (hAllLeases : (ls.map LeaseClaim.claim).sum = m.reservedCap)
    (hSupPos : 0 < m.lpSupply)
    (hAllPos : ∀ s ∈ burns, 0 < s)
    (hExhaustive : burns.sum = m.lpSupply) :
    ∃ finLeases finLp,
      settleLeaseBatch (PerpUnwindState.ofMarket m) ls = some finLeases ∧
      finLeases.reservedCap = 0 ∧
      m.lpTotal - m.reservedCap ≤ finLeases.lpTotal ∧
      let lpPool : PropAmm.PropState :=
        { reserveA := finLeases.lpTotal, reserveB := 0, lpSupply := finLeases.lpSupply,
          highWaterNavE6 := 0, windowSlot := 0, cumBuyFlow := 0, cumSellFlow := 0,
          curveCommit := zero32, stateSalt := zero32 }
      burnPropSharesBatch (PropUnwindState.ofPropState lpPool) burns = some finLp ∧
      (∀ r ∈ finLp.receipts,
        r.outA = Perp.redeemCash r.remABefore r.remSupplyBefore r.sharesBurned ∧
        Perp.redeemCash finLeases.lpTotal m.lpSupply r.sharesBurned ≤ r.outA) ∧
      finLp.remA = 0 ∧
      finLp.totalPaidA = finLeases.lpTotal ∧
      finLeases.totalPaid + finLp.totalPaidA = m.lpTotal := by
  obtain ⟨finLeases, hBatch, hSup, _, hRel, _, hPaidLeTot, hTot, hRes, _, hFree, _⟩ :=
    unilateral_perp_unwind_solvent m ls hSolvent (Nat.le_of_eq hAllLeases)
  have hRes0 : finLeases.reservedCap = 0 := by omega
  let lpPool : PropAmm.PropState :=
    { reserveA := finLeases.lpTotal, reserveB := 0, lpSupply := finLeases.lpSupply,
      highWaterNavE6 := 0, windowSlot := 0, cumBuyFlow := 0, cumSellFlow := 0,
      curveCommit := zero32, stateSalt := zero32 }
  have hSupPos' : 0 < lpPool.lpSupply := by dsimp [lpPool]; omega
  have hSumLe : burns.sum ≤ lpPool.lpSupply := by dsimp [lpPool]; omega
  obtain ⟨finLp, hLpBatch, _, _, _, _, hRcpts, hDrain⟩ :=
    unilateral_prop_lp_unwind_exhaustive_and_fair lpPool burns hSupPos' hAllPos hSumLe
  obtain ⟨_, hRemA0, _, hPaidA, _⟩ := hDrain (by dsimp [lpPool]; omega)
  dsimp [lpPool] at hPaidA
  refine ⟨finLeases, finLp, hBatch, hRes0, hFree, hLpBatch, ?_, hRemA0, hPaidA, by omega⟩
  intro r hr
  have h := hRcpts r hr
  refine ⟨h.1, ?_⟩
  have hfair := h.2.2.1
  dsimp [lpPool] at hfair
  rw [hSup] at hfair
  exact hfair

/-! ## 4. Kernel-Checked Non-Vacuity Examples (Discharging Every Premise) -/

/-- Concrete 32-byte non-zero fixtures for non-vacuity checks. -/
private def sampleBytes (tagByte : UInt8) : ByteArray :=
  ByteArray.mk ((Array.replicate 32 (0 : UInt8)).set! 0 tagByte)

private def samplePropState : PropAmm.PropState :=
  { reserveA := 100
    reserveB := 250
    lpSupply := 3
    highWaterNavE6 := 350_000000
    windowSlot := 1000
    cumBuyFlow := 0
    cumSellFlow := 0
    curveCommit := sampleBytes 0x11
    stateSalt := sampleBytes 0x22 }

private def samplePerpMarket : Perp.PerpMarketState :=
  { lpTotal := 1000
    reservedCap := 400
    lpSupply := 3
    cumFundLong := 0
    cumFundShort := 0
    lastSlot := 1000
    stateSalt := sampleBytes 0x33 }

/-- Concrete inhabited witness discharging `live_keeper_immune_to_disclosure_grief`
    and `dead_keeper_allows_unilateral_unwind` on a real `PropAmm.PropState` venue. -/
theorem escape_hatch_nonvacuity_example :
    let vLive : VenueEscapeShell PropAmm.PropState :=
      { stateCommit := sampleBytes 0x99, nextTicketId := 1, mode := .normal }
    let vDead : VenueEscapeShell PropAmm.PropState :=
      { stateCommit := samplePropState.commit, nextTicketId := 1, mode := .normal }
    let c1 : GriefCycle PropAmm.PropState :=
      { ticketId := 1, requesterCommit := sampleBytes 0xAA,
        requestSlot := 1000, probeSlot := 1150, guessedState := samplePropState,
        keeperLatency := 120, nextCommit := sampleBytes 0xBB }
    (∃ vEnd, runLiveGriefTrace PropAmm.PropState.commit vLive [c1] = some vEnd ∧
      vEnd.mode = .normal ∧ vEnd.nextTicketId = 2 ∧ vEnd.mode.isDisclosed = false) ∧
    (∃ vT vF vU,
      stepEscape PropAmm.PropState.commit vDead (.postTicket (mkTicket 1 (sampleBytes 0xCC) 2000) 2000) = some vT ∧
      stepEscape PropAmm.PropState.commit vT (.triggerFreeze 2151) = some vF ∧
      stepEscape PropAmm.PropState.commit vF (.revealAnchor samplePropState) = some vU ∧
      vU.mode = .publicUnwind samplePropState ∧ vU.mode.isDisclosed = true) := by
  intro vLive vDead c1
  constructor
  · apply live_keeper_immune_to_disclosure_grief PropAmm.PropState.commit vLive [c1] rfl
    refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, trivial⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · obtain ⟨vT, vF, vU, h1, _, h2, _, h3, h4, h5, _, _⟩ :=
      dead_keeper_allows_unilateral_unwind PropAmm.PropState.commit vDead 1 2000 2151
        (sampleBytes 0xCC) samplePropState rfl rfl (by decide +kernel) (by decide +kernel)
        (by decide +kernel) rfl
    exact ⟨vT, vF, vU, h1, h2, h3, h4, h5⟩

/-- Concrete inhabited witness discharging `unilateral_prop_lp_unwind_exhaustive_and_fair`
    and `perp_full_unwind_leases_then_lps` on non-divisible dust (`100 / 3` → `[33, 33, 34]`,
    zero trapped dust!). -/
theorem unwind_nonvacuity_example :
    let leases : List LeaseClaim :=
      [⟨100, 150, 200⟩, ⟨50, 100, -100⟩]
    (∃ fin,
      burnPropSharesBatch (PropUnwindState.ofPropState samplePropState) [1, 1, 1] = some fin ∧
      fin.remA = 0 ∧ fin.remB = 0 ∧
      fin.totalPaidA = 100 ∧ fin.totalPaidB = 250) ∧
    (∃ (finL : PerpUnwindState) (finLp : PropUnwindState),
      settleLeaseBatch (PerpUnwindState.ofMarket samplePerpMarket) leases = some finL ∧
      finL.reservedCap = 0 ∧
      finL.totalPaid = 250 ∧
      finLp.remA = 0 ∧
      finL.totalPaid + finLp.totalPaidA = 1000) := by
  intro leases
  constructor
  · obtain ⟨fin, hBatch, _, _, _, _, _, hDrain⟩ :=
      unilateral_prop_lp_unwind_exhaustive_and_fair samplePropState [1, 1, 1]
        (by decide) (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl <;> decide)
        (by decide)
    obtain ⟨_, hA0, hB0, hPA, hPB⟩ := hDrain (by decide)
    exact ⟨fin, hBatch, hA0, hB0, hPA, hPB⟩
  · obtain ⟨finL, finLp, hBatch, hRes0, _, _, _, hRemA0, _, hSum⟩ :=
      perp_full_unwind_leases_then_lps samplePerpMarket leases [1, 1, 1]
        (by decide) (by decide) (by decide)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl <;> decide)
        (by decide)
    have hPaid : finL.totalPaid = 250 := by
      have hEval : settleLeaseBatch (PerpUnwindState.ofMarket samplePerpMarket) leases =
          some { lpTotal := 750, reservedCap := 0, lpSupply := 3,
                 totalPaid := 250, totalReleased := 400 } := by decide +kernel
      rw [hEval] at hBatch
      cases hBatch
      rfl
    exact ⟨finL, finLp, hBatch, hRes0, hPaid, hRemA0, hSum⟩

end Smashies.UnilateralExit
