-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.ConeSemantics
import Smashies.Spliff.SpliffKeys

/-! Typed, straight-line circuits. Words are little endian. Every signal is
a committed bit or its complement. A majority gate stores its carry in W
and leaves the parity in V. Sharing a signal never duplicates its producer. -/
namespace Smashies.SmashLang
open Spliff SpliffAbi ConeSemantics

structure Bit where
  source : Option (Fin SPLIFF_M)
  neg : Bool := false
  deriving Inhabited

def one : Bit := ⟨none, false⟩
def Bit.inv (x : Bit) : Bit := { x with neg := !x.neg }
def zero := one.inv

-- A successful compilation checks the total size before returning a DAG.
private def ref (i : Nat) : Bit := ⟨some (⟨i % SPLIFF_M, Nat.mod_lt _ (by decide)⟩), false⟩

def Bit.val (w : Array Int) (x : Bit) : Int :=
  let v := match x.source with
    | some i => w[i.val]!
    | none => 1
  if x.neg then 1-v else v

private def Bit.terms (x : Bit) : Cone.Terms :=
  let j := match x.source with
    | some i => i.val
    | none => Cone.unitWire
  if x.neg then [(Cone.unitWire,1),(j,-1)] else [(j,1)]

abbrev Word64 := Fin 64 → Bit
abbrev Bytes32 := Fin 256 → Bit
abbrev Pairs := List (Bit × Bit)

inductive Gate where
  | input
  | maj (x y z : Bit)
  | require (x : Bit)

def Gate.row (i : Nat) : Gate → Cone.Terms
  | .input => []
  | .maj x y z => (i,-2) :: (x.terms ++ y.terms ++ z.terms)
  | .require x => (Cone.unitWire,1) :: x.inv.terms

/-- Boolean netlist semantics, independent of the virtual coordinates. -/
def Gate.holds (w : Array Int) (i : Nat) : Gate → Prop
  | .input => IsBitInt w[i]!
  | .maj x y z => w[i]! = (x.val w + y.val w + z.val w) / 2
  | .require x => x.val w = 1

def Models (w : Array Int) (i : Nat) : List Gate → Prop
  | [] => True
  | g :: gs => g.holds w i ∧ Models w (i+1) gs

inductive Assertion where
  | le (x y : Word64)
  | eq (x y : Word64)

structure Spec where
  logic : Array Gate := #[]
  checks : Array Assertion := #[]

abbrev Transition := StateM Spec

private def signal (g : Gate) : Transition Bit := fun s =>
  (ref s.logic.size, {s with logic := s.logic.push g})

def input : Transition Bit := signal .input
def majority (x y z : Bit) := signal (.maj x y z)
def andBit (x y : Bit) := majority x y zero
def orBit (x y : Bit) := majority x y one
def xorBit (x y : Bit) : Transition Bit := do
  let both ← andBit x y
  andBit (← orBit x y) both.inv

def mux (s x y : Bit) : Transition Bit := do
  orBit (← andBit s x) (← andBit s.inv y)

private def buildBits (n : Nat) (f : Fin n → Transition Bit) : Transition (Fin n → Bit) := do
  let xs ← (List.finRange n).mapM f
  let a := xs.toArray
  return fun i => a[i.val]!

def input64 := buildBits 64 fun _ => input
def inputBytes32 := buildBits 256 fun _ => input
def lit (x : UInt64) : Word64 := fun i => if x.toNat.testBit i then one else zero
def xor64 (x y : Word64) := buildBits 64 fun i => xorBit (x i) (y i)
def and64 (x y : Word64) := buildBits 64 fun i => andBit (x i) (y i)
def mux64 (s : Bit) (x y : Word64) := buildBits 64 fun i => mux s (x i) (y i)

private def ripple (x y : Word64) (carry : Bit) : Transition (Word64 × Bit) := do
  let mut c := carry
  let mut out := #[]
  for i in List.finRange 64 do
    let a := x i
    let b := y i
    let p ← majority a b c.inv
    let q ← majority a b.inv c
    let r ← majority a.inv b c
    out := out.push (← majority p q r)
    c ← majority a b c
  return (fun i => out[i.val]!, c)

def add64 (x y : Word64) : Transition Word64 := do return (← ripple x y zero).1
def sub64 (x y : Word64) : Transition Word64 := do return (← ripple x (fun i => (y i).inv) one).1

def ule64 (x y : Word64) : Transition Bit := do
  let mut c := one
  for i in List.finRange 64 do c ← majority (x i).inv (y i) c
  return c

/-- Schoolbook multiplication modulo 2^64, with no discarded high product rows. -/
def mul64Lo (x y : Word64) : Transition Word64 := do
  let mut acc := lit 0
  for j in List.finRange 64 do
    let part ← buildBits 64 fun i =>
      if h : j.val ≤ i.val then andBit (x ⟨i.val-j.val, by omega⟩) (y j) else pure zero
    acc ← add64 acc part
  return acc

def lut256 (table : Bytes32) (addr : Fin 8 → Bit) : Transition Bit := do
  let mut bits := Array.ofFn table
  for k in List.finRange 8 do
    let mut next := #[]
    for j in [:bits.size/2] do
      next := next.push (← mux (addr k) bits[2*j+1]! bits[2*j]!)
    bits := next
  return bits[0]!

def assertEq (x y : Word64) : Transition Unit :=
  modify fun s => {s with checks := s.checks.push (.eq x y)}
def assertLe (x y : Word64) : Transition Unit :=
  modify fun s => {s with checks := s.checks.push (.le x y)}

private def pairs (x y : Word64) : Pairs := (List.finRange 64).map fun i => (x i,y i)
def value (w : Array Int) (x : Word64) : Nat :=
  listBitsToNat ((List.finRange 64).map fun i => (x i).val w)

def Assertion.holds (w : Array Int) : Assertion → Prop
  | .le x y => value w x ≤ value w y
  | .eq x y => value w x = value w y

-- Carry into bit i means x[0..i) ≤ y[0..i). Enforce the final carry
-- with a row whose value is 2-c, which is Boolean only for c = 1.
private def compareBits (i : Nat) (c : Bit) : Pairs → List Gate
  | [] => [.require c]
  | (x,y) :: ps => .maj x.inv y c :: compareBits (i+1) (ref i) ps

private def lowerCheck (i : Nat) : Assertion → List Gate
  | .le x y => compareBits i one (pairs x y)
  | .eq x y =>
    let fwd := compareBits i one (pairs x y)
    fwd ++ compareBits (i+fwd.length) one (pairs y x)

private def lowerChecks (i : Nat) : List Assertion → List Gate
  | [] => []
  | a :: as =>
    let gs := lowerCheck i a
    gs ++ lowerChecks (i+gs.length) as

def gates (p : Spec) := p.logic.toList ++ lowerChecks p.logic.size p.checks.toList
private def emit (d : Cone.Dag) (gs : List Gate) : Cone.Dag :=
  gs.foldl (fun acc g => acc.push (g.row acc.size)) d

def paddedRows (p : Spec) : Cone.Dag :=
  let gs := gates p
  emit #[] (gs ++ List.replicate (SPLIFF_M-gs.length) .input)

def compile (p : Spec) : Option Cone.Dag :=
  if (gates p).length ≤ SPLIFF_M then
    let d := paddedRows p
    if Cone.wellScoped d then some d else none
  else none

/-- Compilation is total on in-budget programs with a well-scoped image,
and the image is uniquely determined by the assignments and checks. -/
theorem compile_iff (p : Spec) (d : Cone.Dag) :
    compile p = some d ↔ (gates p).length ≤ SPLIFF_M ∧
      Cone.wellScoped (paddedRows p) = true ∧ paddedRows p = d := by
  by_cases h : (gates p).length ≤ SPLIFF_M <;> simp [compile, h]

/-- The bit selected by a complemented reference has the opposite polarity. -/
theorem Bit.read_one_iff (x : Bit) (i : Fin SPLIFF_M) (h : x.source = some i)
    (w : Array Int) : x.val w = 1 ↔ w[i.val]! = if x.neg then 0 else 1 := by
  unfold Bit.val
  rw [h]
  cases x.neg <;> simp <;> omega

private theorem Bit.inv_val (x : Bit) (w : Array Int) :
    x.inv.val w = 1-x.val w := by
  cases x with
  | mk s b => cases b <;> simp [Bit.inv, Bit.val] <;> omega

private theorem Bit.terms_val (x : Bit) (w v : Array Int) (ts : Cone.Terms) :
    evalTerms w v 1 (x.terms ++ ts) = x.val w + evalTerms w v 1 ts := by
  have unit : evalTerm w v 1 Cone.unitWire = 1 := by simp [evalTerm]
  cases x with
  | mk s b =>
    cases s with
    | none => cases b <;> simp [Bit.terms, Bit.val, evalTerms_cons, unit] <;> omega
    | some i =>
      have h := evalTerm_committed_of_lt w v 1 i.isLt
      cases b <;> simp [Bit.terms, Bit.val, evalTerms_cons, unit, h] <;> omega

def Boolean (w : Array Int) := ∀ i < SPLIFF_M, IsBitInt w[i]!

private theorem Bit.bound (x : Bit) {w : Array Int} (hw : Boolean w) :
    0 ≤ x.val w ∧ x.val w ≤ 1 := by
  cases x with
  | mk s b =>
    cases s with
    | none => cases b <;> simp [Bit.val]
    | some i =>
      have h := isBitInt_bounds (hw i.val i.isLt)
      cases b <;> simp [Bit.val] <;> omega

private theorem gate_sound (g : Gate) (w v : Array Int) (i : Nat)
    (hi : i < SPLIFF_M) (hw : Boolean w)
    (hv : IsBitInt (evalRow w v 1 i (g.row i))) : g.holds w i := by
  have unit : evalTerm w v 1 Cone.unitWire = 1 := by simp [evalTerm]
  have last (x : Bit) : evalTerms w v 1 x.terms = x.val w := by
    simpa [show evalTerms w v 1 [] = 0 from rfl] using x.terms_val w v []
  cases g with
  | input => exact hw i hi
  | maj x y z =>
    simp only [Gate.row, evalRow, List.isEmpty_cons, Bool.false_eq_true, ite_false,
      evalTerms_cons, List.append_assoc, Bit.terms_val, last,
      evalTerm_committed_of_lt w v 1 hi, IsBitInt] at hv
    simp only [Gate.holds]
    omega
  | require x =>
    simp only [Gate.row, evalRow, List.isEmpty_cons, Bool.false_eq_true, ite_false,
      evalTerms_cons, unit, last, Bit.inv_val, IsBitInt] at hv
    have := x.bound hw
    simp only [Gate.holds]
    omega

private theorem emit_prefix (d : Cone.Dag) (gs : List Gate) : IsPrefix d (emit d gs) := by
  induction gs generalizing d with
  | nil => exact IsPrefix.refl d
  | cons g gs ih => exact (IsPrefix.push d (g.row d.size)).trans (ih _)

private theorem emit_sound {D : Cone.Dag} {w : Array Int} (hw : Boolean w) (hv : AmbientBool D w)
    (gs : List Gate) (d : Cone.Dag) (hp : IsPrefix (emit d gs) D) : Models w d.size gs := by
  induction gs generalizing d with
  | nil => trivial
  | cons g gs ih =>
    let row := g.row d.size
    change IsPrefix (emit (d.push row) gs) D at hp
    have h := (emit_prefix (d.push row) gs).trans hp
    have hi : d.size < D.size := Nat.lt_of_lt_of_le (by simp) h.1
    have he := evaluate_prefix_getElem! h w 1 d.size (by simp)
    rw [evaluate_push, ← evaluate_size d w 1, array_push_getElem!_eq, evaluate_size] at he
    have hb := hv.2 d.size hi
    rw [he] at hb
    exact ⟨gate_sound g w _ _ (Nat.lt_of_lt_of_le hi hv.1) hw hb,
      by simpa using ih (d.push row) hp⟩

private theorem split_models {w : Array Int} {i : Nat} (xs ys : List Gate)
    (h : Models w i (xs ++ ys)) : Models w i xs ∧ Models w (i+xs.length) ys := by
  induction xs generalizing i with
  | nil => exact ⟨trivial, by simpa using h⟩
  | cons g xs ih =>
    obtain ⟨a,b⟩ := ih (i := i+1) h.2
    exact ⟨⟨h.1,a⟩, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b⟩

private def left (w : Array Int) (ps : Pairs) :=
  listBitsToNat (ps.map fun p => p.1.val w)
private def right (w : Array Int) (ps : Pairs) :=
  listBitsToNat (ps.map fun p => p.2.val w)

private theorem compare_sound {w : Array Int} (hw : Boolean w) (ps : Pairs) (i : Nat) (c : Bit)
    (fit : i + (compareBits i c ps).length ≤ SPLIFF_M)
    (h : Models w i (compareBits i c ps)) :
    left w ps + 1 ≤ right w ps + (c.val w).toNat := by
  induction ps generalizing i c with
  | nil =>
    have hc : c.val w = 1 := h.1
    simp [left, right, listBitsToNat, hc]
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    simp only [compareBits, List.length_cons] at fit
    have hi : i < SPLIFF_M := by omega
    have hc : (ref i).val w = w[i]! := by simp [ref, Bit.val, Nat.mod_eq_of_lt hi]
    have carry : w[i]! = (1-x.val w+y.val w+c.val w)/2 := by
      simpa only [Gate.holds, Bit.inv_val] using
        (show (Gate.maj x.inv y c).holds w i from h.1)
    have t := ih (i+1) (ref i) (by omega) h.2
    rw [hc] at t
    have bx := x.bound hw
    have by' := y.bound hw
    have bc := c.bound hw
    change (x.val w).toNat + 2 * left w ps + 1 ≤
      (y.val w).toNat + 2 * right w ps + (c.val w).toNat
    omega

private theorem le_sound {w : Array Int} (hw : Boolean w) (i : Nat) (x y : Word64)
    (fit : i + (compareBits i one (pairs x y)).length ≤ SPLIFF_M)
    (h : Models w i (compareBits i one (pairs x y))) :
    value w x ≤ value w y := by
  have t := compare_sound hw _ i _ fit h
  have u : one.val w = 1 := rfl
  rw [u] at t
  simpa [left, right, pairs, Function.comp_def, value] using t

private theorem checks_sound {w : Array Int} (hw : Boolean w) (as : List Assertion) (i : Nat)
    (fit : i + (lowerChecks i as).length ≤ SPLIFF_M)
    (h : Models w i (lowerChecks i as)) : ∀ a ∈ as, a.holds w := by
  induction as generalizing i with
  | nil => simp
  | cons a as ih =>
    simp only [lowerChecks, List.length_append] at fit
    obtain ⟨ha,hs⟩ := split_models (lowerCheck i a) _ h
    have f : i + (lowerCheck i a).length ≤ SPLIFF_M := by omega
    have rest := ih (i + (lowerCheck i a).length) (by omega) hs
    simp only [List.forall_mem_cons]
    refine ⟨?_,rest⟩
    cases a with
    | le x y => exact le_sound hw i x y f ha
    | eq x y =>
      simp only [lowerCheck, List.length_append] at f
      obtain ⟨a,b⟩ := split_models (compareBits i one (pairs x y)) _ ha
      exact Nat.le_antisymm (le_sound hw i x y (by omega) a) (le_sound hw _ y x (by omega) b)

/-- Every Boolean solution of the emitted rows obeys the source assignments
and every asserted equality and unsigned inequality on the 64-bit words. -/
theorem compile_eval_sound (p : Spec) (d : Cone.Dag) (w : Array Int)
    (ok : compile p = some d) (hw : Boolean w) (hv : AmbientBool d w) :
    Models w 0 p.logic.toList ∧ ∀ a ∈ p.checks.toList, a.holds w := by
  obtain ⟨fit, _, rfl⟩ := (compile_iff p d).mp ok
  have h := emit_sound hw hv (gates p ++ List.replicate (SPLIFF_M-(gates p).length) .input)
    #[] (IsPrefix.refl _)
  have hg := (split_models (gates p) _ h).1
  obtain ⟨assignments, checks⟩ := split_models p.logic.toList _ hg
  simp only [Array.size_empty, Array.length_toList, Nat.zero_add] at checks
  simp only [gates, List.length_append, Array.length_toList] at fit
  exact ⟨assignments,checks_sound hw _ _ fit checks⟩

/-- A checked unsigned sum. The low word may wrap in add64, but a wrap
would put the result strictly below the first operand. -/
def checkedAdd (x y : Word64) : Transition Word64 := do
  let z ← add64 x y
  assertLe x z
  return z

def kernel := Cone.dag

/-- The private table addresses two four-bit regimes. Quote slope is one,
with a second unit of slope up to the knot when the selected bit is set. -/
def propCurve : Transition Unit := do
  let qty ← input64
  let knot ← input64
  let quote ← input64
  let floor ← input64
  let ceiling ← input64
  let peak ← input64
  let nav ← input64
  let drawdown ← input64
  let regimeX ← input64
  let regimeY ← input64
  let table ← inputBytes32
  assertLe regimeX (lit 15)
  assertLe regimeY (lit 15)
  let enabled ← lut256 table fun i =>
    if h : i.val < 4 then regimeX ⟨i.val,by omega⟩ else regimeY ⟨i.val-4,by omega⟩
  let capped ← mux64 (← ule64 qty knot) qty knot
  assertEq quote (← checkedAdd qty (← mux64 enabled capped (lit 0)))
  assertLe floor quote
  assertLe quote ceiling
  assertLe drawdown peak
  assertLe (← sub64 peak drawdown) nav

/-- Two offers and two bids at a single clearing price. Only orders whose
limits cross the price contribute to the executable volumes. -/
def darkBatchAuction : Transition Unit := do
  let price ← input64
  let mark ← input64
  let radius ← input64
  let askA ← input64
  let sellA ← input64
  let askB ← input64
  let sellB ← input64
  let bidA ← input64
  let buyA ← input64
  let bidB ← input64
  let buyB ← input64
  assertLe (lit 1) price
  assertLe radius mark
  assertLe (← sub64 mark radius) price
  assertLe price (← checkedAdd mark radius)
  let eligible (a b qty : Word64) : Transition Word64 := do
    mux64 (← ule64 a b) qty (lit 0)
  let supply ← checkedAdd (← eligible askA price sellA) (← eligible askB price sellB)
  let demand ← checkedAdd (← eligible price bidA buyA) (← eligible price bidB buyB)
  assertLe (lit 1) demand
  assertLe demand supply

/-- Four joint stress vertices. Loss on each side is offset by the gain
on the opposing leg. Evaluate both sides with checked arithmetic. -/
def riskConeMargin : Transition Unit := do
  let equity ← input64
  let maintenance ← input64
  let xLong ← input64
  let xShort ← input64
  let yLong ← input64
  let yShort ← input64
  for (xLoss,xGain) in [(xLong,xShort),(xShort,xLong)] do
    for (yLoss,yGain) in [(yLong,yShort),(yShort,yLong)] do
      let required ← checkedAdd maintenance (← checkedAdd xLoss yLoss)
      let resources ← checkedAdd equity (← checkedAdd xGain yGain)
      assertLe required resources

def venues : List (String × Spec) :=
  [("prop-curve", (propCurve.run {}).2),
   ("dark-batch-auction", (darkBatchAuction.run {}).2),
   ("risk-cone-margin", (riskConeMargin.run {}).2)]

def targets := "kernel" :: venues.map Prod.fst

def program (name : String) : Option Cone.Dag :=
  if name == "kernel" then some kernel
  else (venues.lookup name).bind compile

/-- Construct a candidate assignment from consecutive little-endian input
words. The executable row evaluator decides acceptance independently. -/
def accepts (p : Spec) (inputs : Array UInt64) : Bool := Id.run do
  let some d := compile p | return false
  let mut w := Array.replicate SPLIFF_M (0 : Int)
  let mut i := 0
  let mut j := 0
  for g in gates p do
    match g with
    | .input =>
      if j / 64 ≥ inputs.size then return false
      w := w.set! i (if inputs[j/64]!.toNat.testBit (j%64) then 1 else 0)
      j := j+1
    | .maj x y z =>
      let result := (x.val w + y.val w + z.val w) / 2
      w := w.set! i result
    | .require _ => pure ()
    i := i+1
  return j == inputs.size * 64 && (Cone.evaluate d w).all (fun b => b == 0 || b == 1)

end Smashies.SmashLang
