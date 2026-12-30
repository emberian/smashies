-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffWitness

namespace Smashies.Spliff
open SpliffAbi

structure Trace where
  /-- Actual SHA columns, including private covenant preimages. -/
  active : Nat
  /-- Work bound for commitments and linear algebra. -/
  scheduled : Nat
  w : Array (Array Int)
  v : Array (Array Int)

/-- A priced witness reserves three columns for each unused covenant slot.
    The tagged owner takes one extra block and the 97-byte rule takes two. -/
def scheduledColumns (price active remaining : Nat) : Nat :=
  active + if price > 0 then 3 * remaining else 0

theorem unpriced_covenants_absent {w : Witness} {s : SpliffStatement}
    (valid : w.covenantsOK s = true) (unpriced : s.priceE6 = 0) :
    w.covenants = (none, none) := by
  rcases h : w.covenants with ⟨_ | a, _ | b⟩ <;>
    simp [Witness.covenantsOK, h, Option.all, Covenant.permitsSpend, Covenant.permits, Policy.confidence, unpriced] at valid ⊢

/-- Reserving the unused slots cancels the cost of every included rule. -/
theorem priced_schedule_independent (price base budget used : Nat)
    (priced : 0 < price) (fits : used ≤ budget) :
    scheduledColumns price (base + 3 * used) (budget - used) = base + 3 * budget := by
  simp only [scheduledColumns, ite_eq_left priced]
  omega

def finishTrace (price remaining : Nat) (ws vs : Array (Array Int)) : Except String Trace := do
  let scheduled := scheduledColumns price ws.size remaining
  if ws.size != vs.size || scheduled > SPLIFF_K then throw "witness exceeds compression grid"
  -- The zero vector has no affine unit. Padding contributes zero to
  -- commitments, projections, Gram products and folds.
  let pad := Array.replicate (SPLIFF_K - ws.size) (Array.replicate SPLIFF_M (0 : Int))
  return ⟨ws.size,scheduled,ws ++ pad,vs ++ pad⟩

theorem finished_trace_schedule {price remaining : Nat} {ws vs : Array (Array Int)} {tr : Trace}
    (ok : finishTrace price remaining ws vs = .ok tr) :
    tr.active = ws.size ∧ tr.active ≤ tr.scheduled ∧ tr.scheduled ≤ SPLIFF_K ∧
    tr.scheduled = scheduledColumns price tr.active remaining ∧
    tr.w.size = SPLIFF_K ∧ tr.v.size = SPLIFF_K := by
  unfold finishTrace at ok
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at ok
  split at ok
  · contradiction
  · rename_i h
    change Except.ok _ = Except.ok tr at ok
    cases ok
    simp only [scheduledColumns, Array.size_append, Array.size_replicate, true_and] at *
    omega

end Smashies.Spliff
