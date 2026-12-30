-- SPDX-License-Identifier: AGPL-3.0-only
import Std

/-! A venue may propose any new commitment and any natural reserve pair.
The kernel owns the account selection, charter, note debits and conservation
checks. This is an accounting model over openings, independent of proof
extraction or the guest's opaque state commitments. -/
namespace Smashies.VenuePorts

abbrev Bytes32 := Vector UInt8 32
abbrev Bytes56 := Vector UInt8 56
abbrev VenueId := Bytes32

structure VenueCompartment where
  venueId : VenueId
  smshDigest : Bytes32
  stateCommit : Bytes32
  reserveA : Nat
  reserveB : Nat
  charter : Bytes56

structure MultiVenueWorld where
  vaultReserveA : Nat
  vaultReserveB : Nat
  shieldedLiabilitiesA : Nat
  shieldedLiabilitiesB : Nat
  venues : VenueId → VenueCompartment

/-- Inputs are user notes paid to the venue. Outputs are paid to users.
Both sides may be nonzero, e.g. an input with same-asset change. -/
structure PortFlow where
  userDeltaIn : Nat
  userDeltaOut : Nat

structure Proposal where
  stateCommit : Bytes32
  reserveA : Nat
  reserveB : Nat
  a : PortFlow
  b : PortFlow

abbrev Relation := VenueCompartment → Proposal → Prop

def PortFlow.guard (f : PortFlow) (old next : Nat) : Bool :=
  old + f.userDeltaIn == next + f.userDeltaOut

def Proposal.guard (p : Proposal) (v : VenueCompartment) : Bool :=
  p.a.guard v.reserveA p.reserveA && p.b.guard v.reserveB p.reserveB

def Proposal.install (p : Proposal) (v : VenueCompartment) : VenueCompartment :=
  {v with stateCommit := p.stateCommit, reserveA := p.reserveA, reserveB := p.reserveB}

def post (w : MultiVenueWorld) (i : VenueId) (p : Proposal) : MultiVenueWorld :=
  {w with
    shieldedLiabilitiesA := w.shieldedLiabilitiesA - p.a.userDeltaIn + p.a.userDeltaOut
    shieldedLiabilitiesB := w.shieldedLiabilitiesB - p.b.userDeltaIn + p.b.userDeltaOut
    venues := fun j => if i = j then p.install (w.venues i) else w.venues j}

/-- The kernel checks that the notes being consumed exist in the user book.
No condition on the venue's pricing or state transition is needed. -/
def Turn (matcher : Relation) (w : MultiVenueWorld) (i : VenueId) (p : Proposal)
    (next : MultiVenueWorld) : Prop :=
  matcher (w.venues i) p ∧ p.guard (w.venues i) ∧
  p.a.userDeltaIn ≤ w.shieldedLiabilitiesA ∧ p.b.userDeltaIn ≤ w.shieldedLiabilitiesB ∧
  next = post w i p

def total (w : MultiVenueWorld) (ids : List VenueId) (reserve : VenueCompartment → Nat) :=
  (ids.map fun j => reserve (w.venues j)).sum

/-- A finite, duplicate-free census covers every nonempty compartment. -/
def Conserved (w : MultiVenueWorld) (ids : List VenueId) : Prop :=
  ids.Nodup ∧ (∀ j ∈ ids, (w.venues j).venueId = j) ∧
  (∀ j, j ∉ ids → (w.venues j).reserveA = 0 ∧ (w.venues j).reserveB = 0) ∧
  w.vaultReserveA = w.shieldedLiabilitiesA + total w ids VenueCompartment.reserveA ∧
  w.vaultReserveB = w.shieldedLiabilitiesB + total w ids VenueCompartment.reserveB

private theorem total_post (w : MultiVenueWorld) (i : VenueId) (p : Proposal)
    (reserve : VenueCompartment → Nat) (ids : List VenueId)
    (unique : ids.Nodup) (registered : i ∈ ids) :
    total (post w i p) ids reserve + reserve (w.venues i) =
      total w ids reserve + reserve (p.install (w.venues i)) := by
  unfold total
  induction ids with
  | nil => cases registered
  | cons j js ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp unique
    simp only [List.map_cons, List.sum_cons]
    by_cases h : i = j
    · subst j
      have same : js.map (fun k => reserve ((post w i p).venues k)) =
          js.map (fun k => reserve (w.venues k)) := by
        apply List.map_congr_left
        intro k mem
        simp [post, show i ≠ k from fun eq => absent (eq ▸ mem)]
      rw [same]
      simp only [post, ite_true]
      omega
    · have tail := ih distinct ((List.mem_cons.mp registered).resolve_left h)
      rw [show (post w i p).venues j = w.venues j by simp [post,h]]
      omega

/-- The extraction bound concerns net credits. With no incoming funds it
also bounds gross output. Both vault balances and the entire other records
are unchanged, even for a relation accepting every proposal. -/
theorem custom_venue_isolation_and_conservation
    {matcher : Relation} {w next : MultiVenueWorld} {ids : List VenueId}
    {i : VenueId} {p : Proposal}
    (initial : Conserved w ids) (registered : i ∈ ids) (turn : Turn matcher w i p next) :
    (∀ j, j ≠ i → next.venues j = w.venues j) ∧
    (next.venues i).venueId = i ∧
    (next.venues i).smshDigest = (w.venues i).smshDigest ∧
    (next.venues i).charter = (w.venues i).charter ∧
    (next.venues i).stateCommit = p.stateCommit ∧
    (next.venues i).reserveA = p.reserveA ∧ (next.venues i).reserveB = p.reserveB ∧
    p.a.userDeltaOut - p.a.userDeltaIn ≤ (w.venues i).reserveA ∧
    p.b.userDeltaOut - p.b.userDeltaIn ≤ (w.venues i).reserveB ∧
    next.vaultReserveA = w.vaultReserveA ∧ next.vaultReserveB = w.vaultReserveB ∧
    Conserved next ids := by
  obtain ⟨unique,keys,complete,eqA,eqB⟩ := initial
  obtain ⟨_,guarded,paidA,paidB,rfl⟩ := turn
  simp only [Proposal.guard, PortFlow.guard, Bool.and_eq_true, beq_iff_eq] at guarded
  have other : ∀ j, j ≠ i → (post w i p).venues j = w.venues j := by
    intro j ne
    simp [post,Ne.symm ne]
  have target : (post w i p).venues i = p.install (w.venues i) := by simp [post]
  have keyed : ∀ j ∈ ids, ((post w i p).venues j).venueId = j := by
    intro j mem
    by_cases eq : j = i
    · subst j
      rw [target]
      exact keys i mem
    · rw [other j eq]
      exact keys j mem
  refine ⟨other,keyed i registered,?_,?_,?_,?_,?_,by omega,by omega,rfl,rfl,unique,keyed,?_,?_,?_⟩
  · rw [target]; rfl
  · rw [target]; rfl
  · rw [target]; rfl
  · rw [target]; rfl
  · rw [target]; rfl
  · intro j missing
    rw [other j (fun eq => missing (eq ▸ registered))]
    exact complete j missing
  · have sum := total_post w i p VenueCompartment.reserveA ids unique registered
    simp only [Proposal.install] at sum
    change w.vaultReserveA = w.shieldedLiabilitiesA - p.a.userDeltaIn + p.a.userDeltaOut + _
    omega
  · have sum := total_post w i p VenueCompartment.reserveB ids unique registered
    simp only [Proposal.install] at sum
    change w.vaultReserveB = w.shieldedLiabilitiesB - p.b.userDeltaIn + p.b.userDeltaOut + _
    omega

end Smashies.VenuePorts
