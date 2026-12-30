-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffProofs
import Smashies.Protocol.EpochPir

/-!
  Public-input and multi-block SHA-256 chaining boundary wiring over the
  `32,768 × 64` positive-cone trace, together with two-transcript special
  soundness and constructive opening extraction over the 8-slot `R_{P_LS}`
  NTT ring.
-/

namespace Smashies.PublicWiringBridge
open Spliff SpliffAbi Field PositiveConeGram.Gates

/-! ## 1. Public-Boundary & Multi-Block SHA-256 Chaining Constraints -/

/-- Integer witness/virtual trace indexed by `(column, row)`. -/
structure BitTrace where
  w : Nat → Nat → Int
  v : Nat → Nat → Int

/-- Adapt an executable `Spliff.Trace` to a `BitTrace`. -/
def BitTrace.ofTrace (tr : Spliff.Trace) : BitTrace where
  w col row := (tr.w[col]?.getD #[])[row]?.getD 0
  v col row := (tr.v[col]?.getD #[])[row]?.getD 0

/-- Designated public statement digest fields pinned to terminal compression columns. -/
inductive StatementField where
  | domain
  | nf0
  | nf1
  | cm0
  | cm1
  | policy
  deriving BEq, DecidableEq, Repr

/-- Canonical enumeration of all six pinned statement digest fields. -/
def allStatementFields : List StatementField :=
  [.domain, .nf0, .nf1, .cm0, .cm1, .policy]

theorem mem_allStatementFields (f : StatementField) : f ∈ allStatementFields := by
  cases f <;> simp [allStatementFields]

/-- Extract the 32-byte digest from `SpliffStatement` for a designated field. -/
def statementHash (s : SpliffStatement) : StatementField → ByteArray
  | .domain => s.domain
  | .nf0    => s.nf0
  | .nf1    => s.nf1
  | .cm0    => s.cm0
  | .cm1    => s.cm1
  | .policy => s.policyCommit

/-- Public column-layout schedule for multi-block SHA-256 chaining and
    statement-digest pinning. -/
structure ScheduleSpec where
  activeCols : Nat
  activeBound : activeCols ≤ SPLIFF_K
  isMsgStart : Nat → Bool
  colDomain : Nat
  colNf0 : Nat
  colNf1 : Nat
  colCm0 : Nat
  colCm1 : Nat
  colPolicy : Nat

/-- Terminal compression column assigned to each public statement digest field. -/
def ScheduleSpec.terminalCol (sched : ScheduleSpec) : StatementField → Nat
  | .domain => sched.colDomain
  | .nf0    => sched.colNf0
  | .nf1    => sched.colNf1
  | .cm0    => sched.colCm0
  | .cm1    => sched.colCm1
  | .policy => sched.colPolicy

/-- Input SHA-256 chaining word bit at offset `0..255` in column `col`. -/
def ivBit (tr : BitTrace) (col bit : Nat) : Int := tr.w col bit

/-- Input 64-byte message block bit at offset `256..767` in column `col`. -/
def msgBit (tr : BitTrace) (col bit : Nat) : Int := tr.w col (256 + bit)

/-- Read a cone wire index (`< SPLIFF_M` from `W`, `≥ SPLIFF_M` from `V`). -/
def portWire (tr : BitTrace) (col wire : Nat) : Int :=
  if wire < SPLIFF_M then tr.w col wire else tr.v col (wire - SPLIFF_M)

/-- Output SHA-256 digest port bit `0..255` of column `col`. -/
def digestBit (digestPorts : Array Nat) (tr : BitTrace) (col bit : Nat) : Int :=
  portWire tr col digestPorts[bit]!

/-- FIPS 180-4 initial chaining state bit `b` (`0 ≤ b < 256`, word-major, LSB-first). -/
def sha256InitialBit (bit : Nat) : Int :=
  Int.ofNat (((Sha256.initial[bit / 32]!.toNat) >>> (bit % 32)) % 2)

/-- Bit `b` (`0 ≤ b < 256`) of a 32-byte big-endian SHA-256 digest. -/
def hashBit (digest : ByteArray) (bit : Nat) : Int :=
  Int.ofNat ((Spliff.beWord digest (4 * (bit / 32)) >>> (bit % 32)) % 2)

/-- Declarative public-boundary wiring relation over `(W, V)`:
    (a) every fresh message start pins its IV to `Sha256.initial`,
    (b) every continuation column chains its IV from the previous column's digest port,
    (c) every designated terminal column pins its digest port to the statement digest. -/
def BoundaryEqs (digestPorts : Array Nat) (s : SpliffStatement)
    (sched : ScheduleSpec) (tr : BitTrace) : Prop :=
  (∀ k, k < sched.activeCols → sched.isMsgStart k = true →
    ∀ b, b < 256 → ivBit tr k b = sha256InitialBit b) ∧
  (∀ k, k + 1 < sched.activeCols → sched.isMsgStart (k + 1) = false →
    ∀ b, b < 256 → ivBit tr (k + 1) b = digestBit digestPorts tr k b) ∧
  (∀ f : StatementField, ∀ b, b < 256 →
    digestBit digestPorts tr (sched.terminalCol f) b = hashBit (statementHash s f) b)

/-- Concrete linear boundary equation pairs `(lhs, rhs)` for IV initialization,
    cross-column IV chaining, and terminal statement digest pinning. -/
def ivStartEqs (sched : ScheduleSpec) (tr : BitTrace) : List (Int × Int) :=
  (List.range sched.activeCols).flatMap fun k =>
    if sched.isMsgStart k then
      (List.range 256).map fun b => (ivBit tr k b, sha256InitialBit b)
    else []

def ivChainEqs (digestPorts : Array Nat) (sched : ScheduleSpec) (tr : BitTrace) :
    List (Int × Int) :=
  (List.range sched.activeCols).flatMap fun k =>
    if k + 1 < sched.activeCols && !sched.isMsgStart (k + 1) then
      (List.range 256).map fun b => (ivBit tr (k + 1) b, digestBit digestPorts tr k b)
    else []

def terminalPinEqs (digestPorts : Array Nat) (s : SpliffStatement)
    (sched : ScheduleSpec) (tr : BitTrace) : List (Int × Int) :=
  allStatementFields.flatMap fun f =>
    (List.range 256).map fun b =>
      (digestBit digestPorts tr (sched.terminalCol f) b, hashBit (statementHash s f) b)

/-- Complete boundary constraint list `BoundaryEqs` as concrete `(lhs, rhs)` pairs. -/
def boundaryEqList (digestPorts : Array Nat) (s : SpliffStatement)
    (sched : ScheduleSpec) (tr : BitTrace) : List (Int × Int) :=
  ivStartEqs sched tr ++ ivChainEqs digestPorts sched tr ++ terminalPinEqs digestPorts s sched tr

/-- Executable public-boundary wiring checker. -/
def checkPublicWiring (digestPorts : Array Nat) (s : SpliffStatement)
    (sched : ScheduleSpec) (tr : BitTrace) : Bool :=
  (boundaryEqList digestPorts s sched tr).all (fun p => p.1 == p.2)

private theorem ivStartEqs_eq_iff (sched : ScheduleSpec) (tr : BitTrace) :
    (∀ p ∈ ivStartEqs sched tr, p.1 = p.2) ↔
    (∀ k, k < sched.activeCols → sched.isMsgStart k = true →
      ∀ b, b < 256 → ivBit tr k b = sha256InitialBit b) := by
  constructor
  · intro h k hk hs b hb
    apply h (ivBit tr k b, sha256InitialBit b)
    simp only [ivStartEqs, List.mem_flatMap, List.mem_range]
    refine ⟨k, hk, ?_⟩
    simp only [hs, ite_true, List.mem_map, List.mem_range]
    exact ⟨b, hb, rfl⟩
  · intro h p hp
    simp only [ivStartEqs, List.mem_flatMap, List.mem_range] at hp
    rcases hp with ⟨k, hk, hmem⟩
    by_cases hs : sched.isMsgStart k = true
    · simp only [hs, ite_true, List.mem_map, List.mem_range] at hmem
      rcases hmem with ⟨b, hb, rfl⟩
      exact h k hk hs b hb
    · simp [hs] at hmem

private theorem ivChainEqs_eq_iff (digestPorts : Array Nat) (sched : ScheduleSpec)
    (tr : BitTrace) :
    (∀ p ∈ ivChainEqs digestPorts sched tr, p.1 = p.2) ↔
    (∀ k, k + 1 < sched.activeCols → sched.isMsgStart (k + 1) = false →
      ∀ b, b < 256 → ivBit tr (k + 1) b = digestBit digestPorts tr k b) := by
  constructor
  · intro h k hk hc b hb
    apply h (ivBit tr (k + 1) b, digestBit digestPorts tr k b)
    simp only [ivChainEqs, List.mem_flatMap, List.mem_range]
    refine ⟨k, by omega, ?_⟩
    simp only [hk, hc, decide_true, Bool.not_false, Bool.and_self, ite_true,
      List.mem_map, List.mem_range]
    exact ⟨b, hb, rfl⟩
  · intro h p hp
    simp only [ivChainEqs, List.mem_flatMap, List.mem_range] at hp
    rcases hp with ⟨k, _, hmem⟩
    by_cases hcond : k + 1 < sched.activeCols ∧ sched.isMsgStart (k + 1) = false
    · have hbool : (decide (k + 1 < sched.activeCols) && !sched.isMsgStart (k + 1)) = true := by
        simp [hcond.1, hcond.2]
      simp only [hbool, ite_true, List.mem_map, List.mem_range] at hmem
      rcases hmem with ⟨b, hb, rfl⟩
      exact h k hcond.1 hcond.2 b hb
    · have hbool : (decide (k + 1 < sched.activeCols) && !sched.isMsgStart (k + 1)) = false := by
        by_cases hlt : k + 1 < sched.activeCols
        · have hs : sched.isMsgStart (k + 1) = true := by
            cases hval : sched.isMsgStart (k + 1)
            · exfalso; exact hcond ⟨hlt, hval⟩
            · rfl
          simp [hlt, hs]
        · simp [hlt]
      simp [hbool] at hmem

private theorem terminalPinEqs_eq_iff (digestPorts : Array Nat) (s : SpliffStatement)
    (sched : ScheduleSpec) (tr : BitTrace) :
    (∀ p ∈ terminalPinEqs digestPorts s sched tr, p.1 = p.2) ↔
    (∀ f : StatementField, ∀ b, b < 256 →
      digestBit digestPorts tr (sched.terminalCol f) b = hashBit (statementHash s f) b) := by
  constructor
  · intro h f b hb
    apply h (digestBit digestPorts tr (sched.terminalCol f) b, hashBit (statementHash s f) b)
    simp only [terminalPinEqs, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨f, mem_allStatementFields f, b, hb, rfl⟩
  · intro h p hp
    simp only [terminalPinEqs, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨f, _, b, hb, rfl⟩
    exact h f b hb

/-- Exact equivalence between the enumerated equation list and `BoundaryEqs`. -/
theorem boundaryEqList_all_eq_iff (digestPorts : Array Nat) (s : SpliffStatement)
    (sched : ScheduleSpec) (tr : BitTrace) :
    (∀ p ∈ boundaryEqList digestPorts s sched tr, p.1 = p.2) ↔
    BoundaryEqs digestPorts s sched tr := by
  unfold boundaryEqList BoundaryEqs
  constructor
  · intro h
    refine ⟨(ivStartEqs_eq_iff sched tr).mp ?_,
            (ivChainEqs_eq_iff digestPorts sched tr).mp ?_,
            (terminalPinEqs_eq_iff digestPorts s sched tr).mp ?_⟩
    · intro p hp; exact h p (List.mem_append_left _ (List.mem_append_left _ hp))
    · intro p hp; exact h p (List.mem_append_left _ (List.mem_append_right _ hp))
    · intro p hp; exact h p (List.mem_append_right _ hp)
  · rintro ⟨h1, h2, h3⟩ p hp
    rcases List.mem_append.mp hp with hp12 | hp3
    · rcases List.mem_append.mp hp12 with hp1 | hp2
      · exact (ivStartEqs_eq_iff sched tr).mpr h1 p hp1
      · exact (ivChainEqs_eq_iff digestPorts sched tr).mpr h2 p hp2
    · exact (terminalPinEqs_eq_iff digestPorts s sched tr).mpr h3 p hp3

/-- The executable checker `checkPublicWiring` decides `BoundaryEqs` exactly. -/
theorem checkPublicWiring_iff (digestPorts : Array Nat) (s : SpliffStatement)
    (sched : ScheduleSpec) (tr : BitTrace) :
    checkPublicWiring digestPorts s sched tr = true ↔ BoundaryEqs digestPorts s sched tr := by
  unfold checkPublicWiring
  rw [List.all_eq_true]
  simp only [beq_iff_eq]
  exact boundaryEqList_all_eq_iff digestPorts s sched tr

/-- Explicit per-field statement-digest pinning theorem directly projecting
    every column field of `ScheduleSpec` (`colDomain`, `colNf0`, `colNf1`,
    `colCm0`, `colCm1`, `colPolicy`). -/
theorem boundary_pins_all_statement_fields (digestPorts : Array Nat) (s : SpliffStatement)
    (sched : ScheduleSpec) (tr : BitTrace)
    (hWiring : BoundaryEqs digestPorts s sched tr) :
    (∀ b < 256, digestBit digestPorts tr sched.colDomain b = hashBit s.domain b) ∧
    (∀ b < 256, digestBit digestPorts tr sched.colNf0 b = hashBit s.nf0 b) ∧
    (∀ b < 256, digestBit digestPorts tr sched.colNf1 b = hashBit s.nf1 b) ∧
    (∀ b < 256, digestBit digestPorts tr sched.colCm0 b = hashBit s.cm0 b) ∧
    (∀ b < 256, digestBit digestPorts tr sched.colCm1 b = hashBit s.cm1 b) ∧
    (∀ b < 256, digestBit digestPorts tr sched.colPolicy b = hashBit s.policyCommit b) :=
  ⟨hWiring.2.2 .domain, hWiring.2.2 .nf0, hWiring.2.2 .nf1,
   hWiring.2.2 .cm0, hWiring.2.2 .cm1, hWiring.2.2 .policy⟩

/-! ### 1A. Positive-Cone Integer Quadratic Boundary Defect (Zero Soundness Error) -/

/-- Tail-recursive sum-of-squares positive-cone boundary defect over `ℤ`: `∑_e (lhs_e - rhs_e)^2`. -/
def boundaryDefect (eqs : List (Int × Int)) : Int :=
  eqs.foldl (fun acc p => acc + (p.1 - p.2) * (p.1 - p.2)) 0

private theorem boundaryDefect_foldl_shift (eqs : List (Int × Int)) (init : Int) :
    eqs.foldl (fun acc p => acc + (p.1 - p.2) * (p.1 - p.2)) init =
    init + eqs.foldl (fun acc p => acc + (p.1 - p.2) * (p.1 - p.2)) 0 := by
  induction eqs generalizing init with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + (p.1 - p.2) * (p.1 - p.2)), ih ((p.1 - p.2) * (p.1 - p.2))]
    omega

private theorem boundaryDefect_cons (l r : Int) (rest : List (Int × Int)) :
    boundaryDefect ((l, r) :: rest) = (l - r) * (l - r) + boundaryDefect rest := by
  unfold boundaryDefect
  simp only [List.foldl_cons, Int.zero_add]
  exact boundaryDefect_foldl_shift rest ((l - r) * (l - r))

theorem boundaryDefect_nonneg (eqs : List (Int × Int)) : 0 ≤ boundaryDefect eqs := by
  induction eqs with
  | nil => decide
  | cons p rest ih =>
    rcases p with ⟨l, r⟩
    have hsq := mul_self_nonneg (l - r)
    rw [boundaryDefect_cons]
    omega

theorem boundaryDefect_eq_zero_iff_mem (eqs : List (Int × Int)) :
    boundaryDefect eqs = 0 ↔ ∀ p ∈ eqs, p.1 = p.2 := by
  induction eqs with
  | nil => simp [boundaryDefect]
  | cons p rest ih =>
    rcases p with ⟨l, r⟩
    have hsq := mul_self_nonneg (l - r)
    have hrest := boundaryDefect_nonneg rest
    rw [boundaryDefect_cons]
    constructor
    · intro hz q hq
      have h1 : (l - r) * (l - r) = 0 := by omega
      have h2 : boundaryDefect rest = 0 := by omega
      have hlr : l = r := by
        have := (mul_self_eq_zero_iff (l - r)).mp h1
        omega
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact hlr
      · exact ih.mp h2 q hmem
    · intro hall
      have hlr : l = r := hall (l, r) (List.mem_cons_self ..)
      have hrest0 : boundaryDefect rest = 0 :=
        ih.mpr (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      simp [hlr, hrest0]

/-- Unconditional zero-error positive-cone boundary identity over `ℤ`:
    `∑_e (lhs_e - rhs_e)^2 = 0` holds iff every IV-chaining and terminal-pin
    equation in `BoundaryEqs` holds. -/
theorem boundary_defect_zero_iff (digestPorts : Array Nat) (s : SpliffStatement)
    (sched : ScheduleSpec) (tr : BitTrace) :
    boundaryDefect (boundaryEqList digestPorts s sched tr) = 0 ↔
    BoundaryEqs digestPorts s sched tr := by
  rw [boundaryDefect_eq_zero_iff_mem, boundaryEqList_all_eq_iff]

/-- Every boolean-wire boundary equation contributes at most `1` to `boundaryDefect`,
    bounding the defect tightly below `P61` (no modular wraparound). -/
theorem boundaryDefect_le_length_of_bits (eqs : List (Int × Int))
    (hbits : ∀ p ∈ eqs, (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1)) :
    0 ≤ boundaryDefect eqs ∧ boundaryDefect eqs ≤ Int.ofNat eqs.length := by
  refine ⟨boundaryDefect_nonneg eqs, ?_⟩
  induction eqs with
  | nil => simp [boundaryDefect]
  | cons p rest ih =>
    rcases p with ⟨l, r⟩
    have hp := hbits (l, r) (List.mem_cons_self ..)
    have hsq : (l - r) * (l - r) ≤ 1 := by
      rcases hp.1 with rfl | rfl <;> rcases hp.2 with rfl | rfl <;> decide
    have htail := ih (fun q hq => hbits q (List.mem_cons_of_mem _ hq))
    rw [boundaryDefect_cons]
    simp only [List.length_cons, Int.ofNat_eq_natCast, Int.natCast_add,
      Int.natCast_one] at htail ⊢
    omega

/-- Upper bound on total boundary equations for any `activeCols ≤ SPLIFF_K` schedule:
    `64 * 256` IV equations (mutually exclusive start/chain per column) `+ 6 * 256`
    terminal digest pins `= 17,920 ≪ P61`. -/
theorem boundaryEqList_length_bound (digestPorts : Array Nat) (s : SpliffStatement)
    (sched : ScheduleSpec) (tr : BitTrace) :
    (boundaryEqList digestPorts s sched tr).length ≤ (SPLIFF_K + 6) * 256 ∧
    (SPLIFF_K + 6) * 256 < P61 := by
  let startRow : Nat → List (Int × Int) := fun k =>
    if sched.isMsgStart k then (List.range 256).map fun b => (ivBit tr k b, sha256InitialBit b)
    else []
  let chainRow : Nat → Nat → List (Int × Int) := fun m k =>
    if k + 1 < m && !sched.isMsgStart (k + 1) then
      (List.range 256).map fun b => (ivBit tr (k + 1) b, digestBit digestPorts tr k b)
    else []
  have hStartPlusChain : ∀ m,
      ((List.range m).flatMap startRow).length +
      ((List.range m).flatMap (chainRow m)).length ≤ m * 256 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
      rw [List.flatMap_append, List.flatMap_singleton, List.length_append]
      have hlast : (chainRow (m + 1) m).length = 0 := by
        simp [chainRow]
      rw [hlast, Nat.add_zero]
      cases m with
      | zero =>
        simp only [List.range_zero, List.flatMap_nil, List.length_nil, Nat.zero_add,
          Nat.one_mul, startRow]
        split <;> simp
      | succ m' =>
        have hdiff :
            ((List.range (m' + 1)).flatMap (chainRow (m' + 2))).length =
            ((List.range (m' + 1)).flatMap (chainRow (m' + 1))).length +
            (if !sched.isMsgStart (m' + 1) then 256 else 0) := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
              List.flatMap_append, List.flatMap_singleton, List.length_append]
          have hpre : (List.range m').flatMap (chainRow (m' + 2)) =
                      (List.range m').flatMap (chainRow (m' + 1)) := by
            have hcongr : ∀ (xs : List Nat),
                (∀ k ∈ xs, chainRow (m' + 2) k = chainRow (m' + 1) k) →
                xs.flatMap (chainRow (m' + 2)) = xs.flatMap (chainRow (m' + 1)) := by
              intro xs hxs
              induction xs with
              | nil => rfl
              | cons x xs ihx =>
                simp only [List.flatMap_cons, hxs x (List.mem_cons_self ..),
                  ihx (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
            apply hcongr
            intro k hk
            rw [List.mem_range] at hk
            have h1 : k + 1 < m' + 2 := by omega
            have h2 : k + 1 < m' + 1 := by omega
            simp [chainRow, h1, h2]
          rw [hpre]
          have hlt1 : m' + 1 < m' + 2 := by omega
          have hlt2 : ¬ (m' + 1 < m' + 1) := by omega
          simp only [chainRow, hlt1, hlt2, decide_true, decide_false, Bool.true_and,
            Bool.false_and, Bool.false_eq_true, ite_false, List.length_nil, Nat.add_zero]
          cases sched.isMsgStart (m' + 1) <;> simp
        rw [hdiff]
        have hStartLast : (startRow (m' + 1)).length =
            if sched.isMsgStart (m' + 1) then 256 else 0 := by
          simp only [startRow]; split <;> simp
        rw [hStartLast]
        cases hms : sched.isMsgStart (m' + 1) <;> simp only [ite_true, ite_false,
          Bool.not_true, Bool.not_false, Bool.false_eq_true] <;> omega
  have hTerm : (terminalPinEqs digestPorts s sched tr).length = 6 * 256 := by
    simp [terminalPinEqs, allStatementFields]
  have hBound := sched.activeBound
  have hIV := hStartPlusChain sched.activeCols
  refine ⟨?_, by decide⟩
  simp only [boundaryEqList, List.length_append, hTerm]
  have hAct : sched.activeCols * 256 ≤ SPLIFF_K * 256 := Nat.mul_le_mul_right 256 hBound
  change (ivStartEqs sched tr).length + (ivChainEqs digestPorts sched tr).length + 6 * 256 ≤
         (SPLIFF_K + 6) * 256
  change ((List.range sched.activeCols).flatMap startRow).length +
         ((List.range sched.activeCols).flatMap (chainRow sched.activeCols)).length ≤
         sched.activeCols * 256 at hIV
  unfold ivStartEqs ivChainEqs
  dsimp only [startRow, chainRow] at hIV
  omega

/-! ### 1B. Horner Challenge-Batching Homomorphism over `Fp3` -/

/-- Big-endian Horner linear functional over `Fp3` (matching `SpliffGram.route`). -/
def hornerFp3 (γ : Fp3) (xs : List Int) : Fp3 :=
  xs.foldl (fun acc x => acc * γ + Fp3.scalar x) Fp3.zero

private theorem fp3_reduce_idem (x : Fp3) : x.reduce.reduce = x.reduce := by
  simp [Fp3.reduce]

private theorem fp3_add_reduce_eq (x y : Fp3) : (x + y).reduce = x + y := by
  change (Fp3.reduce _).reduce = Fp3.reduce _
  simp [Fp3.reduce]

private theorem fp3_mul_reduce_eq (x y : Fp3) : (x * y).reduce = x * y := by
  change (Fp3.reduce _).reduce = Fp3.reduce _
  simp [Fp3.reduce]

private theorem fp3_add_zero_right (x : Fp3) : x + Fp3.zero = x.reduce := by
  change Fp3.add x Fp3.zero = x.reduce
  simp [Fp3.add, Fp3.zero, Fp3.scalar, Fp3.reduce]

private theorem fp3_add_zero_left (x : Fp3) : Fp3.zero + x = x.reduce := by
  change Fp3.add Fp3.zero x = x.reduce
  simp [Fp3.add, Fp3.zero, Fp3.scalar, Fp3.reduce]

private theorem fp3_add_comm (x y : Fp3) : x + y = y + x := by
  change Fp3.add x y = Fp3.add y x
  simp [Fp3.add, Int.add_comm]

private theorem fp3_sub_eq_add_neg (x y : Fp3) : x - y = x + (-y) := by
  change Fp3.sub x y = Fp3.add x (Fp3.neg y)
  simp only [Fp3.sub, Fp3.add, Fp3.neg, Fp3.zero, Fp3.scalar, Fp3.reduce,
    Int.zero_emod, Int.zero_sub, Fp3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, Int.sub_eq_add_neg])

private theorem fp3_sub_add_cancel (a b c d : Fp3) :
    (a + c) - (b + d) = (a - b) + (c - d) := by
  change Fp3.sub (Fp3.add a c) (Fp3.add b d) = Fp3.add (Fp3.sub a b) (Fp3.sub c d)
  simp only [Fp3.sub, Fp3.add, Fp3.reduce, Fp3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [Int.sub_emod, Int.emod_emod, Int.emod_emod, ← Int.sub_emod,
         Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod];
     congr 1; omega)

private theorem fp3_mul_zero (γ : Fp3) : γ * Fp3.zero = Fp3.zero := by
  have hz : Fp3.zero + Fp3.zero = Fp3.zero := by decide
  have h1 : γ * Fp3.zero = γ * Fp3.zero + γ * Fp3.zero := by
    conv => lhs; rw [← hz]
    exact Fp3.mul_add γ Fp3.zero Fp3.zero
  have h2 := congrArg (fun u => u + -(γ * Fp3.zero)) h1
  rw [Fp3.add_neg, Fp3.add_assoc, Fp3.add_neg, fp3_add_zero_right, fp3_mul_reduce_eq] at h2
  exact h2.symm

private theorem fp3_neg_mul (y γ : Fp3) : (-y) * γ = -(y * γ) := by
  have hsum : y * γ + (-y) * γ = Fp3.zero := by
    rw [Fp3.mul_comm y γ, Fp3.mul_comm (-y) γ, ← Fp3.mul_add, Fp3.add_neg, fp3_mul_zero]
  have h := congrArg (fun u => -(y * γ) + u) hsum
  rw [← Fp3.add_assoc, fp3_add_comm (-(y * γ)) (y * γ), Fp3.add_neg,
      fp3_add_zero_left, fp3_mul_reduce_eq, fp3_add_zero_right] at h
  have hnegRed : (-(y * γ)).reduce = -(y * γ) := by
    change (Fp3.reduce _).reduce = Fp3.reduce _
    simp [Fp3.reduce]
  rw [hnegRed] at h
  exact h

private theorem fp3_mul_sub (x y γ : Fp3) : (x - y) * γ = x * γ - y * γ := by
  rw [fp3_sub_eq_add_neg, Fp3.mul_comm (x + -y) γ, Fp3.mul_add,
      Fp3.mul_comm γ x, Fp3.mul_comm γ (-y), fp3_neg_mul, ← fp3_sub_eq_add_neg]

private theorem fp3_scalar_sub (a b : Int) :
    Fp3.scalar a - Fp3.scalar b = Fp3.scalar (a - b) := by
  change Fp3.sub (Fp3.scalar a) (Fp3.scalar b) = Fp3.scalar (a - b)
  simp only [Fp3.sub, Fp3.scalar, Fp3.reduce, Fp3.mk.injEq]
  refine ⟨?_, by decide, by decide⟩
  rw [Int.sub_emod, Int.emod_emod, Int.emod_emod, ← Int.sub_emod]

private theorem hornerFp3_foldl_sub (γ : Fp3) (eqs : List (Int × Int)) (accL accR : Fp3) :
    (eqs.map Prod.fst).foldl (fun acc x => acc * γ + Fp3.scalar x) accL -
    (eqs.map Prod.snd).foldl (fun acc x => acc * γ + Fp3.scalar x) accR =
    (eqs.map (fun p => p.1 - p.2)).foldl (fun acc x => acc * γ + Fp3.scalar x) (accL - accR) := by
  induction eqs generalizing accL accR with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [ih, fp3_sub_add_cancel, fp3_mul_sub, fp3_scalar_sub]

/-- Horner batching homomorphism over `Fp3`: subtracting the RHS linear functional
    from the LHS linear functional equals evaluating the challenge polynomial on
    the coordinate-wise difference vector `lhs_e - rhs_e`. -/
theorem horner_batch_homomorphism_fp3 (γ : Fp3) (eqs : List (Int × Int)) :
    hornerFp3 γ (eqs.map Prod.fst) - hornerFp3 γ (eqs.map Prod.snd) =
    hornerFp3 γ (eqs.map (fun p => p.1 - p.2)) := by
  unfold hornerFp3
  have hz : Fp3.zero - Fp3.zero = Fp3.zero := by decide
  rw [hornerFp3_foldl_sub, hz]

/-- Completeness of Horner challenge batching over `Fp3`: any trace satisfying
    `BoundaryEqs` annihilates the random-challenge linear fold for every `γ : Fp3`. -/
theorem boundary_eqs_annihilate_horner_fp3 (digestPorts : Array Nat) (s : SpliffStatement)
    (sched : ScheduleSpec) (tr : BitTrace)
    (hWiring : BoundaryEqs digestPorts s sched tr) (γ : Fp3) :
    let eqs := boundaryEqList digestPorts s sched tr
    hornerFp3 γ (eqs.map Prod.fst) = hornerFp3 γ (eqs.map Prod.snd) := by
  intro eqs
  have hall : ∀ p ∈ eqs, p.1 = p.2 := (boundaryEqList_all_eq_iff digestPorts s sched tr).mpr hWiring
  have hmap : eqs.map Prod.fst = eqs.map Prod.snd := List.map_congr_left hall
  rw [hmap]

/-! ### 1C. Univariate Schwartz–Zippel Root-Count Bound over `F_{P_LS}` -/

/-- Tail-recursive big-endian Horner linear fold modulo `P_LS`. -/
def hornerPLS (γ : Int) (xs : List Int) : Int :=
  xs.foldl (fun acc x => (acc * γ + x) % (P_LS : Int)) 0

/-- Little-endian univariate polynomial evaluation modulo `P_LS`
    (`evalPolyPLS [a₀, a₁, …, a_d] x = (∑ aᵢ x^i) mod P_LS`), defined
    via tail-recursive `hornerPLS` on the reversed coefficient list. -/
def evalPolyPLS (cs : List Int) (x : Int) : Int :=
  hornerPLS x cs.reverse

private theorem evalPolyPLS_nil (x : Int) : evalPolyPLS [] x = 0 := rfl

private theorem evalPolyPLS_cons (a : Int) (cs : List Int) (x : Int) :
    evalPolyPLS (a :: cs) x = (a + x * evalPolyPLS cs x) % (P_LS : Int) := by
  unfold evalPolyPLS hornerPLS
  rw [List.reverse_cons, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [Int.add_comm, Int.mul_comm]

private theorem evalPolyPLS_emod (cs : List Int) (x : Int) :
    evalPolyPLS cs x % (P_LS : Int) = evalPolyPLS cs x := by
  cases cs with
  | nil => simp [evalPolyPLS_nil]
  | cons a cs => simp [evalPolyPLS_cons]

theorem hornerPLS_eq_evalPolyPLS_reverse (γ : Int) (xs : List Int) :
    hornerPLS γ xs = evalPolyPLS xs.reverse γ := by
  unfold evalPolyPLS
  rw [List.reverse_reverse]

private theorem evalPolyPLS_sub (xs ys : List Int) (hlen : xs.length = ys.length) (x : Int) :
    (evalPolyPLS xs x - evalPolyPLS ys x) % (P_LS : Int) =
    evalPolyPLS (List.zipWith (· - ·) xs ys) x := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [evalPolyPLS_nil]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [evalPolyPLS_cons, List.zipWith_cons_cons]
      rw [← ih bs hlen]
      rw [Int.sub_emod, Int.emod_emod, Int.emod_emod, ← Int.sub_emod]
      rw [Int.add_emod (a - b), Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
      congr 1
      grind

/-- Tail-recursive `O(N)` Ruffini synthetic division loop over big-endian coefficients,
    producing the little-endian quotient directly. -/
private def ruffiniGo (r acc : Int) (out : List Int) : List Int → List Int
  | [] => out
  | c :: rest =>
      let next := acc * r + c
      ruffiniGo r next (next :: out) rest

/-- Unreduced Horner accumulator matching `ruffiniGo`'s running `acc`. -/
private def ruffiniAcc (r acc : Int) (xs : List Int) : Int :=
  xs.foldl (fun a c => a * r + c) acc

/-- `O(N)` tail-recursive Ruffini synthetic division of a little-endian polynomial
    by `(X - r)`. -/
private def syntheticQuot (cs : List Int) (r : Int) : List Int :=
  match cs with
  | [] | [_] => []
  | _ :: tail => ruffiniGo r 0 [] tail.reverse

private theorem ruffiniGo_length (r acc : Int) (out xs : List Int) :
    (ruffiniGo r acc out xs).length = out.length + xs.length := by
  induction xs generalizing acc out with
  | nil => simp [ruffiniGo]
  | cons c rest ih =>
    simp only [ruffiniGo, List.length_cons]
    rw [ih]
    simp only [List.length_cons]; omega

private theorem ruffiniGo_append_singleton (r acc : Int) (out xs : List Int) (b : Int) :
    ruffiniGo r acc out (xs ++ [b]) = (ruffiniAcc r acc xs * r + b) :: ruffiniGo r acc out xs := by
  induction xs generalizing acc out with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.cons_append, ruffiniGo, ruffiniAcc, List.foldl_cons]
    exact ih (acc * r + c) ((acc * r + c) :: out)

private theorem ruffiniAcc_emod_eq_horner (r : Int) (xs : List Int) (init : Int) :
    ruffiniAcc r init xs % (P_LS : Int) =
    xs.foldl (fun a c => (a * r + c) % (P_LS : Int)) (init % (P_LS : Int)) := by
  induction xs generalizing init with
  | nil => rfl
  | cons c rest ih =>
    simp only [ruffiniAcc, List.foldl_cons] at ih ⊢
    rw [ih (init * r + c)]
    have hstep : (init * r + c) % (P_LS : Int) = (init % (P_LS : Int) * r + c) % (P_LS : Int) := by
      symm
      rw [Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
    rw [hstep]

private theorem ruffiniAcc_reverse_emod (r : Int) (bs : List Int) :
    ruffiniAcc r 0 bs.reverse % (P_LS : Int) = evalPolyPLS bs r := by
  rw [ruffiniAcc_emod_eq_horner]
  unfold evalPolyPLS hornerPLS
  rw [Int.zero_emod]

private theorem syntheticQuot_length (cs : List Int) (r : Int) :
    (syntheticQuot cs r).length = cs.length - 1 := by
  cases cs with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      simp only [syntheticQuot, ruffiniGo_length, List.length_nil, Nat.zero_add,
        List.length_reverse, List.length_cons, Nat.add_sub_cancel]

private theorem ruffiniGo_getLast (r acc : Int) (out xs : List Int) (hout : out ≠ []) :
    (ruffiniGo r acc out xs).getLast (by
      intro heq
      have hlen := ruffiniGo_length r acc out xs
      rw [heq] at hlen
      simp only [List.length_nil] at hlen
      have := List.length_pos_iff.mpr hout
      omega) = out.getLast hout := by
  induction xs generalizing acc out with
  | nil => rfl
  | cons c rest ih =>
    simp only [ruffiniGo]
    have hcons : (acc * r + c) :: out ≠ [] := by simp
    rw [ih (acc * r + c) ((acc * r + c) :: out) hcons, List.getLast_cons hout]

private theorem syntheticQuot_getLast (a b : Int) (bs : List Int) (r : Int) :
    (syntheticQuot (a :: b :: bs) r).getLast (by
      intro h
      have := syntheticQuot_length (a :: b :: bs) r
      rw [h] at this; simp at this) = (a :: b :: bs).getLast (by simp) := by
  have haux : ∀ (ys : List Int) (hd : Int) (tl : List Int) (hrev : ys.reverse = hd :: tl),
      (ruffiniGo r 0 [] ys.reverse).getLast (by
        intro h
        have hlen := ruffiniGo_length r 0 [] ys.reverse
        rw [h, hrev] at hlen; simp at hlen) = hd := by
    intro ys hd tl hrev
    have hne : ruffiniGo r 0 [] (hd :: tl) ≠ [] := by
      intro h
      have hlen := ruffiniGo_length r 0 [] (hd :: tl)
      rw [h] at hlen; simp at hlen
    have hEq : (ruffiniGo r 0 [] ys.reverse).getLast (by
        intro h
        have hlen := ruffiniGo_length r 0 [] ys.reverse
        rw [h, hrev] at hlen; simp at hlen) =
               (ruffiniGo r 0 [] (hd :: tl)).getLast hne := by
      simp [hrev]
    rw [hEq]
    simp only [ruffiniGo, Int.zero_mul, Int.zero_add]
    rw [ruffiniGo_getLast r hd [hd] tl (by simp), List.getLast_singleton]
  have hrevNe : (b :: bs).reverse ≠ [] := by simp
  obtain ⟨hd, tl, hrev⟩ := List.exists_cons_of_ne_nil hrevNe
  simp only [syntheticQuot]
  rw [haux (b :: bs) hd tl hrev]
  have h1 := List.getLast_eq_head_reverse (l := b :: bs) (by simp)
  rw [List.getLast_cons (by simp), h1]
  simp [hrev]

private theorem syntheticQuot_cons_cons (a b : Int) (bs : List Int) (r : Int) :
    syntheticQuot (a :: b :: bs) r =
    (ruffiniAcc r 0 bs.reverse * r + b) :: syntheticQuot (b :: bs) r := by
  cases bs with
  | nil => rfl
  | cons c cs =>
    simp only [syntheticQuot]
    rw [List.reverse_cons (a := b) (as := c :: cs)]
    exact ruffiniGo_append_singleton r 0 [] (c :: cs).reverse b

/-- Exact polynomial remainder identity modulo `P_LS`:
    `p(x) - p(r) ≡ (x - r) · q(x) (mod P_LS)`. -/
theorem evalPolyPLS_factor (cs : List Int) (r x : Int) :
    (evalPolyPLS cs x - evalPolyPLS cs r) % (P_LS : Int) =
    ((x - r) * evalPolyPLS (syntheticQuot cs r) x) % (P_LS : Int) := by
  induction cs with
  | nil => simp [evalPolyPLS_nil, syntheticQuot]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [evalPolyPLS_cons, evalPolyPLS_nil, syntheticQuot, Int.mul_zero,
        Int.add_zero, Int.sub_self, Int.zero_emod]
    | cons b bs =>
      have hLead : (ruffiniAcc r 0 bs.reverse * r + b) % (P_LS : Int) = evalPolyPLS (b :: bs) r := by
        rw [evalPolyPLS_cons, Int.add_comm b, Int.mul_comm r, ← ruffiniAcc_reverse_emod]
        symm
        rw [Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
      have hRHS :
          ((x - r) * evalPolyPLS (syntheticQuot (a :: b :: bs) r) x) % (P_LS : Int) =
          ((x - r) * evalPolyPLS (b :: bs) r +
           x * (evalPolyPLS (b :: bs) x - evalPolyPLS (b :: bs) r)) % (P_LS : Int) := by
        rw [syntheticQuot_cons_cons, evalPolyPLS_cons]
        rw [Int.mul_emod (x - r), Int.emod_emod, ← Int.mul_emod, Int.mul_add, Int.add_emod]
        rw [Int.mul_emod (x - r) (ruffiniAcc r 0 bs.reverse * r + b), hLead,
            ← evalPolyPLS_emod (b :: bs) r, ← Int.mul_emod (x - r)]
        have hcomm : (x - r) * (x * evalPolyPLS (syntheticQuot (b :: bs) r) x) =
                     x * ((x - r) * evalPolyPLS (syntheticQuot (b :: bs) r) x) := by grind
        rw [hcomm, Int.mul_emod x, ← ih, ← Int.mul_emod, ← Int.add_emod, evalPolyPLS_emod]
      have hLHS :
          (evalPolyPLS (a :: b :: bs) x - evalPolyPLS (a :: b :: bs) r) % (P_LS : Int) =
          ((x - r) * evalPolyPLS (b :: bs) r +
           x * (evalPolyPLS (b :: bs) x - evalPolyPLS (b :: bs) r)) % (P_LS : Int) := by
        simp only [evalPolyPLS_cons]
        rw [Int.sub_emod, Int.emod_emod, Int.emod_emod, ← Int.sub_emod]
        congr 1; grind
      rw [hLHS, hRHS]

/-- `F_{P_LS}` is an integral domain (via `Spliff.pls_prime`): if `x, r < P_LS`, `x ≠ r`,
    and `((x - r) * y) % P_LS = 0`, then `y % P_LS = 0`. -/
private theorem pls_cancel_nonzero_diff (x r : Nat) (y : Int)
    (hx : x < P_LS) (hr : r < P_LS) (hne : x ≠ r)
    (hprod : ((Int.ofNat x - Int.ofNat r) * y) % (P_LS : Int) = 0) :
    y % (P_LS : Int) = 0 := by
  have hdvd : (P_LS : Int) ∣ (Int.ofNat x - Int.ofNat r) * y := Int.dvd_iff_emod_eq_zero.mpr hprod
  have hdvdNat : P_LS ∣ (Int.ofNat x - Int.ofNat r).natAbs * y.natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [Int.natAbs_mul] using h1
  have hdiffPos : 0 < (Int.ofNat x - Int.ofNat r).natAbs := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hdiffLt : (Int.ofNat x - Int.ofNat r).natAbs < P_LS := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hcop : Nat.gcd P_LS (Int.ofNat x - Int.ofNat r).natAbs = 1 :=
    pls_prime _ hdiffPos hdiffLt
  have hyNat : P_LS ∣ y.natAbs := euclid_dvd hcop hdvdNat
  have hyInt : (P_LS : Int) ∣ y := by
    rcases hyNat with ⟨k, hk⟩
    by_cases hneg : 0 ≤ y
    · refine ⟨Int.ofNat k, ?_⟩
      have h1 : y = (y.natAbs : Int) := by omega
      rw [h1, hk, Int.natCast_mul]; rfl
    · refine ⟨-Int.ofNat k, ?_⟩
      have h1 : y = -(y.natAbs : Int) := by omega
      rw [h1, hk, Int.natCast_mul, Int.mul_neg]; rfl
  exact Int.dvd_iff_emod_eq_zero.mp hyInt

/-- Tail-recursive drop of leading coefficients vanishing modulo `P_LS`. -/
private def dropZeroHead : List Int → List Int
  | [] => []
  | c :: rest => if c % (P_LS : Int) == 0 then dropZeroHead rest else c :: rest

/-- Drop trailing coefficients that vanish modulo `P_LS` (tail-recursive via reversal). -/
private def trimZerosPLS (cs : List Int) : List Int :=
  (dropZeroHead cs.reverse).reverse

private theorem hornerPLS_dropZeroHead (x : Int) (ys : List Int) :
    hornerPLS x (dropZeroHead ys) = hornerPLS x ys := by
  induction ys with
  | nil => rfl
  | cons c rest ih =>
    simp only [dropZeroHead]
    by_cases hc : c % (P_LS : Int) = 0
    · simp only [hc, beq_self_eq_true, ite_true]
      rw [ih]
      unfold hornerPLS
      simp only [List.foldl_cons, Int.zero_mul, Int.zero_add, hc]
    · simp [hc]

private theorem trimZerosPLS_eval (cs : List Int) (x : Int) :
    evalPolyPLS (trimZerosPLS cs) x = evalPolyPLS cs x := by
  unfold trimZerosPLS evalPolyPLS
  rw [List.reverse_reverse, hornerPLS_dropZeroHead]

private theorem dropZeroHead_length_le (ys : List Int) :
    (dropZeroHead ys).length ≤ ys.length := by
  induction ys with
  | nil => simp [dropZeroHead]
  | cons c rest ih =>
    simp only [dropZeroHead]
    split
    · simp only [List.length_cons]; omega
    · exact Nat.le_refl _

private theorem trimZerosPLS_length_le (cs : List Int) :
    (trimZerosPLS cs).length ≤ cs.length := by
  unfold trimZerosPLS
  rw [List.length_reverse]
  have h := dropZeroHead_length_le cs.reverse
  rwa [List.length_reverse] at h

private theorem dropZeroHead_nonempty_head (ys : List Int)
    (hnz : ∃ c ∈ ys, c % (P_LS : Int) ≠ 0) :
    ∃ h t, dropZeroHead ys = h :: t ∧ h % (P_LS : Int) ≠ 0 := by
  induction ys with
  | nil => rcases hnz with ⟨_, h, _⟩; simp at h
  | cons c rest ih =>
    by_cases hc : c % (P_LS : Int) = 0
    · simp only [dropZeroHead, hc, beq_self_eq_true, ite_true]
      apply ih
      rcases hnz with ⟨d, hd, hdnz⟩
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact absurd hc hdnz
      · exact ⟨d, hmem, hdnz⟩
    · refine ⟨c, rest, ?_, hc⟩
      simp [dropZeroHead, hc]

private theorem trimZerosPLS_nonempty_and_last_ne (cs : List Int)
    (hnz : ∃ c ∈ cs, c % (P_LS : Int) ≠ 0) :
    ∃ (hne : trimZerosPLS cs ≠ []), (trimZerosPLS cs).getLast hne % (P_LS : Int) ≠ 0 := by
  have hnzRev : ∃ c ∈ cs.reverse, c % (P_LS : Int) ≠ 0 := by
    rcases hnz with ⟨c, hc, hcnz⟩
    exact ⟨c, List.mem_reverse.mpr hc, hcnz⟩
  obtain ⟨h, t, hdrop, hnzH⟩ := dropZeroHead_nonempty_head cs.reverse hnzRev
  unfold trimZerosPLS
  rw [hdrop, List.reverse_cons]
  refine ⟨by simp, ?_⟩
  rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_singleton]
  exact hnzH

private theorem nodup_filter {α : Type} (p : α → Bool) (xs : List α) (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hnotmem, hnd⟩ := List.nodup_cons.mp h
    simp only [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun hm => hnotmem (List.mem_filter.mp hm).1, ih hnd⟩
    · exact ih hnd

private theorem filter_length_le_of_subset {α : Type} (xs ys : List α)
    (hnodup : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have ⟨hnotmem, hnd⟩ := List.nodup_cons.mp hnodup
    have hx : x ∈ ys := hsub x (List.mem_cons_self ..)
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hx
    have hsub' : ∀ a ∈ xs, a ∈ l1 ++ l2 := by
      intro a ha
      have hmem := hsub a (List.mem_cons_of_mem _ ha)
      rcases List.mem_append.mp hmem with h1 | h2
      · exact List.mem_append_left _ h1
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact absurd ha hnotmem
        · exact List.mem_append_right _ h2'
    have hrec := ih (l1 ++ l2) hnd hsub'
    simp only [List.length_append, List.length_cons] at hrec ⊢
    omega

/-- Fundamental root-count bound over `F_{P_LS}`: a polynomial of degree `d`
    with leading coefficient `≢ 0 (mod P_LS)` has at most `d` roots in any
    duplicate-free subset `S ⊆ {0, …, P_LS - 1}`. -/
private theorem poly_roots_le_deg_aux (d : Nat) :
    ∀ (cs : List Int) (hne : cs ≠ []),
      cs.length = d + 1 → cs.getLast hne % (P_LS : Int) ≠ 0 →
      ∀ (S : List Nat), S.Nodup → (∀ x ∈ S, x < P_LS) →
        (S.filter (fun x => evalPolyPLS cs (Int.ofNat x) == 0)).length ≤ d := by
  induction d with
  | zero =>
    intro cs hne hlen hlast S _ _
    cases cs with
    | nil => contradiction
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.getLast_singleton] at hlast
        have hfilt : S.filter (fun x => evalPolyPLS [a] (Int.ofNat x) == 0) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x _
          simp [evalPolyPLS_cons, evalPolyPLS_nil, hlast]
        rw [hfilt]; simp
      | cons _ _ => simp at hlen
  | succ d ih =>
    intro cs hne hlen hlast S hNodup hSlt
    let roots := S.filter (fun x => evalPolyPLS cs (Int.ofNat x) == 0)
    change roots.length ≤ d + 1
    cases hroots : roots with
    | nil => simp
    | cons r rest =>
      have hrMem : r ∈ roots := by rw [hroots]; exact List.mem_cons_self ..
      have hrFilt := List.mem_filter.mp hrMem
      have hrInS : r ∈ S := hrFilt.1
      have hrLt : r < P_LS := hSlt r hrInS
      have hrRoot : evalPolyPLS cs (Int.ofNat r) = 0 := beq_iff_eq.mp hrFilt.2
      cases cs with
      | nil => contradiction
      | cons a tail =>
        cases tail with
        | nil => simp at hlen
        | cons b bs =>
          let q := syntheticQuot (a :: b :: bs) (Int.ofNat r)
          have hqLen : q.length = d + 1 := by
            have h1 := syntheticQuot_length (a :: b :: bs) (Int.ofNat r)
            change q.length = (a :: b :: bs).length - 1 at h1
            omega
          have hqNe : q ≠ [] := by
            intro h; rw [h] at hqLen; simp at hqLen
          have hqLast : q.getLast hqNe % (P_LS : Int) ≠ 0 := by
            rw [syntheticQuot_getLast]
            exact hlast
          have hRootsNodup : roots.Nodup := nodup_filter _ S hNodup
          rw [hroots] at hRootsNodup
          have ⟨hrNotInRest, hRestNodup⟩ := List.nodup_cons.mp hRootsNodup
          have hSub : ∀ x ∈ rest, x ∈ S.filter (fun y => evalPolyPLS q (Int.ofNat y) == 0) := by
            intro x hx
            have hxInRoots : x ∈ roots := by rw [hroots]; exact List.mem_cons_of_mem _ hx
            have hxFilt := List.mem_filter.mp hxInRoots
            have hxInS : x ∈ S := hxFilt.1
            have hxLt : x < P_LS := hSlt x hxInS
            have hxRoot : evalPolyPLS (a :: b :: bs) (Int.ofNat x) = 0 := beq_iff_eq.mp hxFilt.2
            have hxr : x ≠ r := by
              intro h; subst h; exact hrNotInRest hx
            have hfac := evalPolyPLS_factor (a :: b :: bs) (Int.ofNat r) (Int.ofNat x)
            rw [hxRoot, hrRoot, Int.sub_self, Int.zero_emod] at hfac
            have hqZero := pls_cancel_nonzero_diff x r (evalPolyPLS q (Int.ofNat x))
              hxLt hrLt hxr hfac.symm
            rw [evalPolyPLS_emod] at hqZero
            exact List.mem_filter.mpr ⟨hxInS, beq_iff_eq.mpr hqZero⟩
          have hBoundRest : rest.length ≤ (S.filter (fun y => evalPolyPLS q (Int.ofNat y) == 0)).length :=
            filter_length_le_of_subset rest _ hRestNodup hSub
          have hRec := ih q hqNe hqLen hqLast S hNodup hSlt
          simp only [List.length_cons]
          omega

/-- General univariate root-count bound over `F_{P_LS}`: any polynomial with at least
    one coefficient `≢ 0 (mod P_LS)` vanishes at most `cs.length - 1` times on any
    duplicate-free subset `S ⊆ {0, …, P_LS - 1}`. -/
theorem poly_roots_le_length_sub_one (cs : List Int) (hnz : ∃ c ∈ cs, c % (P_LS : Int) ≠ 0)
    (S : List Nat) (hNodup : S.Nodup) (hSlt : ∀ x ∈ S, x < P_LS) :
    (S.filter (fun x => evalPolyPLS cs (Int.ofNat x) == 0)).length ≤ cs.length - 1 := by
  obtain ⟨hne, hlast⟩ := trimZerosPLS_nonempty_and_last_ne cs hnz
  have hlenPos : 0 < (trimZerosPLS cs).length := List.length_pos_iff.mpr hne
  have hfiltEq : S.filter (fun x => evalPolyPLS cs (Int.ofNat x) == 0) =
                 S.filter (fun x => evalPolyPLS (trimZerosPLS cs) (Int.ofNat x) == 0) := by
    apply List.filter_congr
    intro x _
    rw [trimZerosPLS_eval]
  rw [hfiltEq]
  have hbound := poly_roots_le_deg_aux ((trimZerosPLS cs).length - 1) (trimZerosPLS cs) hne
    (by omega) hlast S hNodup hSlt
  have htrimLe := trimZerosPLS_length_le cs
  omega

/-- Univariate Schwartz–Zippel soundness & completeness for the boundary linear
    functional over `F_{P_LS}`:
    1. If `BoundaryEqs` holds, LHS and RHS Horner folds agree for EVERY challenge `γ`.
    2. If `BoundaryEqs` fails on any boolean/small wire (`|l - r| < P_LS`), at most
       `E - 1` challenges in any nodup set `S ⊆ [0, P_LS)` can make the folds collide. -/
theorem schwartz_zippel_linear_fold_sound (digestPorts : Array Nat) (s : SpliffStatement)
    (sched : ScheduleSpec) (tr : BitTrace) :
    let eqs := boundaryEqList digestPorts s sched tr
    let lhs := eqs.map Prod.fst
    let rhs := eqs.map Prod.snd
    (BoundaryEqs digestPorts s sched tr → ∀ γ : Int, hornerPLS γ lhs = hornerPLS γ rhs) ∧
    (¬ BoundaryEqs digestPorts s sched tr →
      (∀ p ∈ eqs, (p.1 - p.2).natAbs < P_LS) →
      ∀ (S : List Nat), S.Nodup → (∀ γ ∈ S, γ < P_LS) →
        (S.filter (fun γ => hornerPLS (Int.ofNat γ) lhs == hornerPLS (Int.ofNat γ) rhs)).length ≤
          eqs.length - 1) := by
  intro eqs lhs rhs
  constructor
  · intro hWiring γ
    have hall := (boundaryEqList_all_eq_iff digestPorts s sched tr).mpr hWiring
    have hmap : lhs = rhs := List.map_congr_left hall
    rw [hmap]
  · intro hNotWiring hSmall S hNodup hSlt
    have hNotAll : ¬ ∀ p ∈ eqs, p.1 = p.2 := by
      intro h
      exact hNotWiring ((boundaryEqList_all_eq_iff digestPorts s sched tr).mp h)
    have hExistsBad : ∃ p ∈ eqs, p.1 ≠ p.2 := by
      apply Classical.byContradiction
      intro hno
      apply hNotAll
      intro p hp
      apply Classical.byContradiction
      intro hne
      exact hno ⟨p, hp, hne⟩
    obtain ⟨pBad, hpMem, hpNe⟩ := hExistsBad
    let diffRev := List.zipWith (· - ·) lhs.reverse rhs.reverse
    have hnz : ∃ c ∈ diffRev, c % (P_LS : Int) ≠ 0 := by
      have hzip : diffRev = (eqs.map (fun p => p.1 - p.2)).reverse := by
        dsimp [diffRev, lhs, rhs]
        induction eqs with
        | nil => rfl
        | cons q qs ih =>
          simp only [List.map_cons, List.reverse_cons]
          have hlen : (qs.map Prod.fst).reverse.length = (qs.map Prod.snd).reverse.length := by simp
          rw [List.zipWith_append hlen]
          simp [ih]
      rw [hzip]
      refine ⟨pBad.1 - pBad.2, List.mem_reverse.mpr (List.mem_map.mpr ⟨pBad, hpMem, rfl⟩), ?_⟩
      have hlt := hSmall pBad hpMem
      intro hmod0
      have hdvd : P_LS ∣ (pBad.1 - pBad.2).natAbs := by
        have h1 := Int.natAbs_dvd_natAbs.mpr (Int.dvd_iff_emod_eq_zero.mpr hmod0)
        simpa using h1
      have hpos : 0 < (pBad.1 - pBad.2).natAbs := by omega
      have hle : P_LS ≤ (pBad.1 - pBad.2).natAbs := Nat.le_of_dvd hpos hdvd
      omega
    have hfiltEq :
        S.filter (fun γ => hornerPLS (Int.ofNat γ) lhs == hornerPLS (Int.ofNat γ) rhs) =
        S.filter (fun γ => evalPolyPLS diffRev (Int.ofNat γ) == 0) := by
      apply List.filter_congr
      intro γ _
      rw [hornerPLS_eq_evalPolyPLS_reverse, hornerPLS_eq_evalPolyPLS_reverse]
      have hsub := evalPolyPLS_sub lhs.reverse rhs.reverse (by simp [lhs, rhs]) (Int.ofNat γ)
      change (evalPolyPLS lhs.reverse (Int.ofNat γ) == evalPolyPLS rhs.reverse (Int.ofNat γ)) =
             (evalPolyPLS diffRev (Int.ofNat γ) == 0)
      rw [← hsub]
      have hrange : ∀ (p : List Int), 0 ≤ evalPolyPLS p (Int.ofNat γ) ∧
          evalPolyPLS p (Int.ofNat γ) < (P_LS : Int) := by
        intro p
        cases p with
        | nil => simp [evalPolyPLS_nil]; decide
        | cons a cs =>
          simp only [evalPolyPLS_cons]
          exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
      have hL := hrange lhs.reverse
      have hR := hrange rhs.reverse
      rw [Int.ofNat_eq_natCast] at hL hR ⊢
      by_cases heq : evalPolyPLS lhs.reverse (γ : Int) = evalPolyPLS rhs.reverse (γ : Int)
      · rw [heq]; simp
      · have hmodne : (evalPolyPLS lhs.reverse (γ : Int) -
                       evalPolyPLS rhs.reverse (γ : Int)) % (P_LS : Int) ≠ 0 := by
          intro hz
          have hdvd := Int.dvd_iff_emod_eq_zero.mpr hz
          rcases hdvd with ⟨k, hk⟩
          have hk0 : k = 0 := by
            by_cases hk1 : k ≥ 1
            · have : (P_LS : Int) * k ≥ (P_LS : Int) := by
                have := Int.mul_le_mul_of_nonneg_left hk1 (show (0 : Int) ≤ (P_LS : Int) by decide)
                omega
              omega
            · by_cases hk2 : k ≤ -1
              · have : (P_LS : Int) * k ≤ -(P_LS : Int) := by
                  have := Int.mul_le_mul_of_nonneg_left hk2 (show (0 : Int) ≤ (P_LS : Int) by decide)
                  omega
                omega
              · omega
          subst hk0
          omega
        rw [beq_eq_false_iff_ne.mpr heq, beq_eq_false_iff_ne.mpr hmodne]
    rw [hfiltEq]
    have hbound := poly_roots_le_length_sub_one diffRev hnz S hNodup hSlt
    have hlen : diffRev.length = eqs.length := by simp [diffRev, lhs, rhs]
    omega

/-! ## 2. Multi-Block SHA-256 Chaining Induction -/

/-- Eight 32-bit SHA-256 chaining state words. -/
abbrev ShaState := Fin 8 → UInt32

/-- Sixteen 32-bit big-endian SHA-256 message block words. -/
abbrev ShaBlock := Fin 16 → UInt32

/-- FIPS 180-4 initial chaining state as a `ShaState`. -/
def initialShaState : ShaState := fun i => Sha256.initial[i.val]!

/-- Multi-block Merkle–Damgård fold over a sequence of 64-byte message blocks. -/
def multiBlockFold (compress : ShaState → ShaBlock → ShaState)
    (st : ShaState) : List ShaBlock → ShaState
  | [] => st
  | blk :: rest => multiBlockFold compress (compress st blk) rest

/-- Bit `b` (`0 ≤ b < 256`) of a `ShaState`, word-major, LSB-first within each 32-bit word. -/
def stateBits (st : ShaState) (bit : Nat) : Int :=
  if h : bit / 32 < 8 then
    Int.ofNat (((st ⟨bit / 32, h⟩).toNat >>> (bit % 32)) % 2)
  else 0

/-- Serialize an 8-word `ShaState` to its 32-byte big-endian digest (matching `Smashies.sha256`). -/
def stateToBytes (st : ShaState) : ByteArray :=
  ByteArray.mk <| Array.ofFn fun i : Fin 32 =>
    (st ⟨i.val / 4, by omega⟩ >>> (24 - (i.val % 4).toUInt32 * 8)).toUInt8

theorem stateBits_initial (b : Nat) (hb : b < 256) :
    stateBits initialShaState b = sha256InitialBit b := by
  have h8 : b / 32 < 8 := by omega
  simp [stateBits, h8, initialShaState, sha256InitialBit]

private theorem multiBlockFold_append (compress : ShaState → ShaBlock → ShaState)
    (st : ShaState) (xs ys : List ShaBlock) :
    multiBlockFold compress st (xs ++ ys) =
    multiBlockFold compress (multiBlockFold compress st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => exact ih (compress st x)

/-- Induction over any `b`-block message (`b ≥ 1`) starting at column `k₀`:
    when `BoundaryEqs` holds and each active column's compression port matches
    `compress`, the terminal column `k₀ + b - 1` outputs the exact multi-block
    SHA-256 chaining state of the concatenated blocks. -/
theorem chained_columns_authenticate_multiblock_sha
    (digestPorts : Array Nat) (s : SpliffStatement) (sched : ScheduleSpec) (tr : BitTrace)
    (compress : ShaState → ShaBlock → ShaState)
    (k₀ : Nat) (blocks : List ShaBlock)
    (hNonEmpty : blocks ≠ [])
    (hFit : k₀ + blocks.length ≤ sched.activeCols)
    (hWiring : BoundaryEqs digestPorts s sched tr)
    (hStart : sched.isMsgStart k₀ = true)
    (hCont : ∀ j, 1 ≤ j → j < blocks.length → sched.isMsgStart (k₀ + j) = false)
    (hStep : ∀ (j : Nat) (hj : j < blocks.length) (st : ShaState),
      (∀ b, b < 256 → ivBit tr (k₀ + j) b = stateBits st b) →
      (∀ b, b < 256 → digestBit digestPorts tr (k₀ + j) b = stateBits (compress st blocks[j]) b)) :
    ∀ b, b < 256 →
      digestBit digestPorts tr (k₀ + blocks.length - 1) b =
      stateBits (multiBlockFold compress initialShaState blocks) b := by
  have hPrefix : ∀ (m : Nat), 1 ≤ m → m ≤ blocks.length →
      ∀ b, b < 256 →
        digestBit digestPorts tr (k₀ + m - 1) b =
        stateBits (multiBlockFold compress initialShaState (blocks.take m)) b := by
    intro m hm1 hmLe
    induction m with
    | zero => omega
    | succ m' ih =>
      cases m' with
      | zero =>
        have hlt0 : 0 < blocks.length := by omega
        have htake1 : blocks.take 1 = [blocks[0]] := by
          cases blocks with
          | nil => contradiction
          | cons blk rest => rfl
        rw [htake1]
        simp only [Nat.add_sub_cancel, multiBlockFold]
        apply hStep 0 hlt0 initialShaState
        intro b hb
        rw [Nat.add_zero, stateBits_initial b hb]
        exact hWiring.1 k₀ (by omega) hStart b hb
      | succ m'' =>
        have hPrev : ∀ b, b < 256 →
            digestBit digestPorts tr (k₀ + (m'' + 1) - 1) b =
            stateBits (multiBlockFold compress initialShaState (blocks.take (m'' + 1))) b :=
          ih (by omega) (by omega)
        have hlt : m'' + 1 < blocks.length := by omega
        have htake : blocks.take (m'' + 2) = blocks.take (m'' + 1) ++ [blocks[m'' + 1]] :=
          List.take_succ_eq_append_getElem hlt
        rw [htake, multiBlockFold_append]
        simp only [multiBlockFold]
        have hcolEq : k₀ + (m'' + 2) - 1 = k₀ + (m'' + 1) := by omega
        rw [hcolEq]
        apply hStep (m'' + 1) hlt (multiBlockFold compress initialShaState (blocks.take (m'' + 1)))
        intro b hb
        have hchain := hWiring.2.1 (k₀ + m'') (by omega)
          (by simpa [Nat.add_assoc] using hCont (m'' + 1) (by omega) hlt) b hb
        have hcolPrev : k₀ + (m'' + 1) - 1 = k₀ + m'' := by omega
        have hcolNext : k₀ + m'' + 1 = k₀ + (m'' + 1) := by omega
        rw [← hcolNext, hchain, ← hcolPrev]
        exact hPrev b hb
  have hLenPos : 1 ≤ blocks.length := List.length_pos_iff.mpr hNonEmpty
  have hres := hPrefix blocks.length hLenPos (Nat.le_refl _)
  simpa [List.take_length] using hres

private theorem beWord_bytes_eq (digest : ByteArray) (w : UInt32) (wordIdx : Nat)
    (hbits : ∀ k, k < 32 →
      Int.ofNat ((w.toNat >>> k) % 2) = Int.ofNat ((beWord digest (4 * wordIdx) >>> k) % 2)) :
    beWord digest (4 * wordIdx) = w.toNat := by
  have hbeLt : beWord digest (4 * wordIdx) < 2 ^ 32 := by
    unfold beWord
    have b0 : digest[4 * wordIdx]!.toNat < 256 := UInt8.toNat_lt _
    have b1 : digest[4 * wordIdx + 1]!.toNat < 256 := UInt8.toNat_lt _
    have b2 : digest[4 * wordIdx + 2]!.toNat < 256 := UInt8.toNat_lt _
    have b3 : digest[4 * wordIdx + 3]!.toNat < 256 := UInt8.toNat_lt _
    omega
  have hwLt : w.toNat < 2 ^ 32 := w.toNat_lt
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 32
  · have h := Int.ofNat.inj (hbits k hk)
    simp only [Nat.testBit]
    rw [Nat.and_comm 1 (beWord digest (4 * wordIdx) >>> k), Nat.and_one_is_mod,
        Nat.and_comm 1 (w.toNat >>> k), Nat.and_one_is_mod, h]
  · have h1 : Nat.testBit (beWord digest (4 * wordIdx)) k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hbeLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : Nat.testBit w.toNat k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hwLt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, h2]

private theorem byteArray_getElem!_eq_data (b : ByteArray) (i : Nat) (h : i < b.size) :
    b[i]! = b.data[i] := by
  rw [getElem!_pos b i h]
  rfl

private theorem beWord_to_bytes_eq (stFin : ShaState) (dig : ByteArray)
    (hSize : dig.size = 32)
    (hWords : ∀ (wIdx : Nat) (hw : wIdx < 8), beWord dig (4 * wIdx) = (stFin ⟨wIdx, hw⟩).toNat) :
    stateToBytes stFin = dig := by
  apply ByteArray.ext
  apply Array.ext
  · simp only [stateToBytes, Array.size_ofFn]
    exact hSize.symm
  · intro i hi1 _
    have hi32 : i < 32 := by
      simp only [stateToBytes, Array.size_ofFn] at hi1
      exact hi1
    let wIdx := i / 4
    have hw : wIdx < 8 := by omega
    have hWord := hWords wIdx hw
    have h0 : 4 * wIdx < dig.size := by omega
    have h1 : 4 * wIdx + 1 < dig.size := by omega
    have h2 : 4 * wIdx + 2 < dig.size := by omega
    have h3 : 4 * wIdx + 3 < dig.size := by omega
    unfold beWord at hWord
    rw [byteArray_getElem!_eq_data dig (4 * wIdx) h0,
        byteArray_getElem!_eq_data dig (4 * wIdx + 1) h1,
        byteArray_getElem!_eq_data dig (4 * wIdx + 2) h2,
        byteArray_getElem!_eq_data dig (4 * wIdx + 3) h3] at hWord
    simp only [stateToBytes, Array.getElem_ofFn]
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change ((stFin ⟨wIdx, hw⟩ >>> (24 - (i % 4).toUInt32 * 8)).toUInt8).toNat =
           dig.data[i].toNat
    have b0 := dig.data[4 * wIdx].toNat_lt
    have b1 := dig.data[4 * wIdx + 1].toNat_lt
    have b2 := dig.data[4 * wIdx + 2].toNat_lt
    have b3 := dig.data[4 * wIdx + 3].toNat_lt
    have hrem : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hrem with r | r | r | r
    · have hiEq : i = 4 * wIdx := by omega
      rw [r, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
      have hsh : (24 - (0 : Nat).toUInt32 * 8).toNat % 32 = 24 := by decide
      rw [hsh, ← hWord, Nat.shiftRight_eq_div_pow]
      simp only [hiEq]; omega
    · have hiEq : i = 4 * wIdx + 1 := by omega
      rw [r, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
      have hsh : (24 - (1 : Nat).toUInt32 * 8).toNat % 32 = 16 := by decide
      rw [hsh, ← hWord, Nat.shiftRight_eq_div_pow]
      simp only [hiEq]; omega
    · have hiEq : i = 4 * wIdx + 2 := by omega
      rw [r, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
      have hsh : (24 - (2 : Nat).toUInt32 * 8).toNat % 32 = 8 := by decide
      rw [hsh, ← hWord, Nat.shiftRight_eq_div_pow]
      simp only [hiEq]; omega
    · have hiEq : i = 4 * wIdx + 3 := by omega
      rw [r, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
      have hsh : (24 - (3 : Nat).toUInt32 * 8).toNat % 32 = 0 := by decide
      rw [hsh, ← hWord, Nat.shiftRight_eq_div_pow]
      simp only [hiEq]; omega

/-- If the terminal column of a `b`-block message is pinned to a designated
    `StatementField`, then `BoundaryEqs` forces the serialized multi-block digest
    to equal `statementHash s field` byte-for-byte. -/
theorem terminal_column_pins_statement_digest
    (digestPorts : Array Nat) (s : SpliffStatement) (sched : ScheduleSpec) (tr : BitTrace)
    (compress : ShaState → ShaBlock → ShaState)
    (field : StatementField) (k₀ : Nat) (blocks : List ShaBlock)
    (hNonEmpty : blocks ≠ [])
    (hFit : k₀ + blocks.length ≤ sched.activeCols)
    (hTerm : sched.terminalCol field = k₀ + blocks.length - 1)
    (hSize : (statementHash s field).size = 32)
    (hWiring : BoundaryEqs digestPorts s sched tr)
    (hStart : sched.isMsgStart k₀ = true)
    (hCont : ∀ j, 1 ≤ j → j < blocks.length → sched.isMsgStart (k₀ + j) = false)
    (hStep : ∀ (j : Nat) (hj : j < blocks.length) (st : ShaState),
      (∀ b, b < 256 → ivBit tr (k₀ + j) b = stateBits st b) →
      (∀ b, b < 256 → digestBit digestPorts tr (k₀ + j) b = stateBits (compress st blocks[j]) b)) :
    stateToBytes (multiBlockFold compress initialShaState blocks) = statementHash s field := by
  let finalSt := multiBlockFold compress initialShaState blocks
  have hChain := chained_columns_authenticate_multiblock_sha digestPorts s sched tr compress
    k₀ blocks hNonEmpty hFit hWiring hStart hCont hStep
  apply beWord_to_bytes_eq finalSt (statementHash s field) hSize
  intro wIdx hw
  apply beWord_bytes_eq (statementHash s field) (finalSt ⟨wIdx, hw⟩) wIdx
  intro k hk
  have hb : 32 * wIdx + k < 256 := by omega
  have h1 := hChain (32 * wIdx + k) hb
  have h2 := hWiring.2.2 field (32 * wIdx + k) hb
  rw [hTerm] at h2
  have hdiv : (32 * wIdx + k) / 32 = wIdx := by omega
  have hmod : (32 * wIdx + k) % 32 = k := by omega
  have heq := h1.symm.trans h2
  simp only [stateBits, hashBit, hdiv, hmod, hw, dite_true] at heq
  exact heq

/-- Pure FIPS 180-4 single-block compression on 8-word state and 16-word block arrays. -/
def sha256CompressWords (st blk : Array UInt32) : Array UInt32 := Id.run do
  let rot := fun (x n : UInt32) => (x >>> n) ||| (x <<< (32 - n))
  let mut w : Array UInt32 := blk
  for i in [16:64] do
    let x := w[i - 15]!
    let y := w[i - 2]!
    w := w.push (w[i - 16]! + (rot x 7 ^^^ rot x 18 ^^^ (x >>> 3)) +
      w[i - 7]! + (rot y 17 ^^^ rot y 19 ^^^ (y >>> 10)))
  let mut a := st[0]!; let mut b := st[1]!; let mut c := st[2]!; let mut d := st[3]!
  let mut e := st[4]!; let mut f := st[5]!; let mut g := st[6]!; let mut h := st[7]!
  for i in [:64] do
    let t := h + (rot e 6 ^^^ rot e 11 ^^^ rot e 25) +
      (g ^^^ (e &&& (f ^^^ g))) + Sha256.constants[i]! + w[i]!
    let u := (rot a 2 ^^^ rot a 13 ^^^ rot a 22) + ((a &&& b) ^^^ ((a ^^^ b) &&& c))
    h := g; g := f; f := e; e := d + t; d := c; c := b; b := a; a := t + u
  return #[st[0]! + a, st[1]! + b, st[2]! + c, st[3]! + d,
           st[4]! + e, st[5]! + f, st[6]! + g, st[7]! + h]

/-- FIPS 180-4 single-block compression lifted to `ShaState → ShaBlock → ShaState`. -/
def sha256Compress (st : ShaState) (blk : ShaBlock) : ShaState :=
  let out := sha256CompressWords (Array.ofFn st) (Array.ofFn blk)
  fun i => out[i.val]!

/-- Pad an arbitrary byte message into FIPS 180-4 64-byte word-array blocks. -/
def padMessageWords (msg : ByteArray) : List (Array UInt32) := Id.run do
  let bits := msg.size.toUInt64 * 8
  let pad := (119 - msg.size % 64) % 64
  let mut data := msg.push 128
  for _ in [:pad] do data := data.push 0
  for i in [:8] do data := data.push (bits >>> (56 - i.toUInt64 * 8)).toUInt8
  let mut out : List (Array UInt32) := []
  for b in [:data.size / 64] do
    let pos := 64 * b
    let mut blk := Array.emptyWithCapacity 16
    for j in [:16] do
      let idx := pos + j * 4
      blk := blk.push ((data[idx]!.toUInt32 <<< 24) ||| (data[idx + 1]!.toUInt32 <<< 16) |||
        (data[idx + 2]!.toUInt32 <<< 8) ||| data[idx + 3]!.toUInt32)
    out := blk :: out
  return out.reverse

/-- Pad an arbitrary byte message into FIPS 180-4 `ShaBlock`s. -/
def padMessageBlocks (msg : ByteArray) : List ShaBlock :=
  (padMessageWords msg).map fun blk j => blk[j.val]!

/-- Multi-block padding & fold check: `padMessageBlocks` splits the 56-byte NIST
    multi-block test string into exactly 2 64-byte blocks and `"abc"` into 1 block
    with exact FIPS 180-4 word 0 (`0x61626380`) and 64-bit length trailer word 15 (`24`),
    and `multiBlockFold` reduces a 2-block list to two chained compressions. -/
theorem sha256_multiblock_padding_sound :
    (padMessageBlocks "abc".toUTF8).length = 1 ∧
    (padMessageBlocks "abc".toUTF8).head! ⟨0, by decide⟩ = 0x61626380 ∧
    (padMessageBlocks "abc".toUTF8).head! ⟨15, by decide⟩ = 24 ∧
    (padMessageBlocks "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8).length = 2 ∧
    ∀ (compress : ShaState → ShaBlock → ShaState) (st : ShaState) (b0 b1 : ShaBlock),
      multiBlockFold compress st [b0, b1] = compress (compress st b0) b1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          fun _ _ _ _ => rfl⟩

/-! ## 3. `R_{P_LS}` 2-Transcript Special Soundness & Constructive Witness Extraction -/

/-- Coordinate-wise integer vector difference `a - b`. -/
def vecSubInt (a b : Array Int) : Array Int :=
  (Array.range a.size).map fun i => a[i]! - b[i]!

/-- Coordinate-wise modular difference `(a - b) mod P_LS` on `Array Nat`. -/
def vecSubMod (a b : Array Nat) : Array Nat :=
  (Array.range a.size).map fun i => (a[i]! + P_LS - b[i]! % P_LS) % P_LS

private theorem int_emod_eq_add_mul (x p : Int) : ∃ k : Int, x % p = x + p * k := by
  obtain ⟨k, hk⟩ := Int.dvd_emod_sub_self (m := p) (x := x)
  exact ⟨k, by omega⟩

private theorem nat_sub_mod_linear_add_gen (p : Nat) (hp : 0 < p) (u1 u2 v1 v2 : Nat)
    (hu2 : u2 < p) (hv2 : v2 < p) :
    ((u1 + p - u2) % p + (v1 + p - v2) % p) % p =
    ((u1 + v1) % p + p - (u2 + v2) % p) % p := by
  have hModLt : (u2 + v2) % p < p := Nat.mod_lt _ hp
  have hInt : (((u1 + p - u2) % p + (v1 + p - v2) % p : Nat) : Int) % (p : Int) =
              ((((u1 + v1) % p + p - (u2 + v2) % p : Nat) : Int)) % (p : Int) := by
    have h1 : ((u1 + p - u2 : Nat) : Int) = (u1 : Int) + (p : Int) - (u2 : Int) := by omega
    have h2 : ((v1 + p - v2 : Nat) : Int) = (v1 : Int) + (p : Int) - (v2 : Int) := by omega
    have h3 : (((u1 + v1) % p + p - (u2 + v2) % p : Nat) : Int) =
              (((u1 + v1) % p : Nat) : Int) + (p : Int) - (((u2 + v2) % p : Nat) : Int) := by omega
    rw [Int.natCast_add, Int.natCast_emod, Int.natCast_emod, h1, h2, h3,
        Int.natCast_emod, Int.natCast_emod, Int.natCast_add, Int.natCast_add]
    obtain ⟨k1, hk1⟩ := int_emod_eq_add_mul ((u1 : Int) + (p : Int) - u2) (p : Int)
    obtain ⟨k2, hk2⟩ := int_emod_eq_add_mul ((v1 : Int) + (p : Int) - v2) (p : Int)
    obtain ⟨k3, hk3⟩ := int_emod_eq_add_mul ((u1 : Int) + v1) (p : Int)
    obtain ⟨k4, hk4⟩ := int_emod_eq_add_mul ((u2 : Int) + v2) (p : Int)
    rw [hk1, hk2, hk3, hk4]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    refine ⟨k1 + k2 - k3 + k4 + 1, ?_⟩
    rw [Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_one]
    omega
  exact Int.ofNat.inj (by simpa [Int.natCast_emod] using hInt)

private theorem nat_sub_mod_linear_add (u1 u2 v1 v2 : Nat)
    (hu2 : u2 < P_LS) (hv2 : v2 < P_LS) :
    ((u1 + P_LS - u2) % P_LS + (v1 + P_LS - v2) % P_LS) % P_LS =
    ((u1 + v1) % P_LS + P_LS - (u2 + v2) % P_LS) % P_LS :=
  nat_sub_mod_linear_add_gen P_LS (by decide) u1 u2 v1 v2 hu2 hv2

private theorem nat_sub_mod_linear_sub_gen (p : Nat) (hp : 0 < p) (u1 u2 v1 v2 : Nat)
    (hu2 : u2 < p) (hv1 : v1 < p) (hv2 : v2 < p) :
    ((u1 + p - u2) % p + p - (v1 + p - v2) % p) % p =
    ((u1 + p - v1) % p + p - (u2 + p - v2) % p) % p := by
  have hlt1 : (v1 + p - v2) % p < p := Nat.mod_lt _ hp
  have hlt2 : (u2 + p - v2) % p < p := Nat.mod_lt _ hp
  have hInt :
      (((u1 + p - u2) % p + p - (v1 + p - v2) % p : Nat) : Int) % (p : Int) =
      (((u1 + p - v1) % p + p - (u2 + p - v2) % p : Nat) : Int) % (p : Int) := by
    have ha : (((u1 + p - u2) % p + p - (v1 + p - v2) % p : Nat) : Int) =
              (((u1 + p - u2) % p : Nat) : Int) + (p : Int) - (((v1 + p - v2) % p : Nat) : Int) := by omega
    have hb : (((u1 + p - v1) % p + p - (u2 + p - v2) % p : Nat) : Int) =
              (((u1 + p - v1) % p : Nat) : Int) + (p : Int) - (((u2 + p - v2) % p : Nat) : Int) := by omega
    have h1 : ((u1 + p - u2 : Nat) : Int) = (u1 : Int) + (p : Int) - u2 := by omega
    have h2 : ((v1 + p - v2 : Nat) : Int) = (v1 : Int) + (p : Int) - v2 := by omega
    have h3 : ((u1 + p - v1 : Nat) : Int) = (u1 : Int) + (p : Int) - v1 := by omega
    have h4 : ((u2 + p - v2 : Nat) : Int) = (u2 : Int) + (p : Int) - v2 := by omega
    rw [ha, hb, Int.natCast_emod, Int.natCast_emod, Int.natCast_emod, Int.natCast_emod, h1, h2, h3, h4]
    obtain ⟨k1, hk1⟩ := int_emod_eq_add_mul ((u1 : Int) + (p : Int) - u2) (p : Int)
    obtain ⟨k2, hk2⟩ := int_emod_eq_add_mul ((v1 : Int) + (p : Int) - v2) (p : Int)
    obtain ⟨k3, hk3⟩ := int_emod_eq_add_mul ((u1 : Int) + (p : Int) - v1) (p : Int)
    obtain ⟨k4, hk4⟩ := int_emod_eq_add_mul ((u2 : Int) + (p : Int) - v2) (p : Int)
    rw [hk1, hk2, hk3, hk4]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    refine ⟨k1 - k2 - k3 + k4, ?_⟩
    rw [Int.mul_add, Int.mul_sub, Int.mul_sub]
    omega
  exact Int.ofNat.inj (by simpa [Int.natCast_emod] using hInt)

private theorem nat_sub_mod_linear_sub (u1 u2 v1 v2 : Nat)
    (hu2 : u2 < P_LS) (hv1 : v1 < P_LS) (hv2 : v2 < P_LS) :
    ((u1 + P_LS - u2) % P_LS + P_LS - (v1 + P_LS - v2) % P_LS) % P_LS =
    ((u1 + P_LS - v1) % P_LS + P_LS - (u2 + P_LS - v2) % P_LS) % P_LS :=
  nat_sub_mod_linear_sub_gen P_LS (by decide) u1 u2 v1 v2 hu2 hv1 hv2

private theorem nat_sub_mod_mul_right_gen (p : Nat) (hp : 0 < p) (a b w : Nat) (hb : b < p) :
    ((a + p - b) % p * w) % p = (a * w % p + p - b * w % p) % p := by
  have hbw : b * w % p < p := Nat.mod_lt _ hp
  have hInt : ((((a + p - b) % p * w) % p : Nat) : Int) =
              (((a * w % p + p - b * w % p) % p : Nat) : Int) := by
    have h1 : ((a + p - b : Nat) : Int) = (a : Int) + (p : Int) - b := by omega
    have h2 : ((a * w % p + p - b * w % p : Nat) : Int) =
              ((a * w % p : Nat) : Int) + (p : Int) - ((b * w % p : Nat) : Int) := by omega
    rw [Int.natCast_emod, Int.natCast_mul, Int.natCast_emod, h1,
        Int.natCast_emod, h2, Int.natCast_emod, Int.natCast_emod, Int.natCast_mul, Int.natCast_mul]
    obtain ⟨k1, hk1⟩ := int_emod_eq_add_mul ((a : Int) + (p : Int) - b) (p : Int)
    obtain ⟨k2, hk2⟩ := int_emod_eq_add_mul ((a : Int) * w) (p : Int)
    obtain ⟨k3, hk3⟩ := int_emod_eq_add_mul ((b : Int) * w) (p : Int)
    rw [hk1, hk2, hk3]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    refine ⟨w + k1 * w - k2 - 1 + k3, ?_⟩
    have hL : ((a : Int) + (p : Int) - b + (p : Int) * k1) * w =
              (a : Int) * w - (b : Int) * w + (p : Int) * (w + k1 * w) := by
      rw [Int.add_mul, Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
    rw [hL, Int.mul_add (p : Int) _ k3, Int.mul_sub (p : Int) _ 1, Int.mul_sub (p : Int) _ k2,
        Int.mul_add (p : Int) _ (k1 * w), Int.mul_one]
    omega
  exact Int.ofNat.inj hInt

private theorem nat_sub_mod_mul_right (a b w : Nat) (hb : b < P_LS) :
    ((a + P_LS - b) % P_LS * w) % P_LS =
    (a * w % P_LS + P_LS - b * w % P_LS) % P_LS :=
  nat_sub_mod_mul_right_gen P_LS (by decide) a b w hb

private theorem residue_sub_eq_gen (p : Nat) (hp : 0 < p) (a b : Int) :
    ((a - b) % (p : Int)).toNat = ((a % (p : Int)).toNat + p - (b % (p : Int)).toNat) % p := by
  have hP : (0 : Int) < (p : Int) := by omega
  have ha : 0 ≤ a % (p : Int) ∧ a % (p : Int) < (p : Int) :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩
  have hb : 0 ≤ b % (p : Int) ∧ b % (p : Int) < (p : Int) :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩
  have hab : 0 ≤ (a - b) % (p : Int) ∧ (a - b) % (p : Int) < (p : Int) :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩
  have hInt : ((((a - b) % (p : Int)).toNat : Nat) : Int) =
              ((((a % (p : Int)).toNat + p - (b % (p : Int)).toNat) % p : Nat) : Int) := by
    have h1 : (((a % (p : Int)).toNat + p - (b % (p : Int)).toNat : Nat) : Int) =
              (a % (p : Int)) + (p : Int) - (b % (p : Int)) := by omega
    rw [Int.natCast_emod, h1, Int.toNat_of_nonneg hab.1]
    obtain ⟨k1, hk1⟩ := int_emod_eq_add_mul a (p : Int)
    obtain ⟨k2, hk2⟩ := int_emod_eq_add_mul b (p : Int)
    rw [hk1, hk2]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    refine ⟨-k1 - 1 + k2, ?_⟩
    rw [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.mul_one]
    omega
  exact Int.ofNat.inj hInt

private theorem residue_sub_eq (a b : Int) :
    residue (a - b) = (residue a + P_LS - residue b) % P_LS :=
  residue_sub_eq_gen P_LS (by decide) a b

private theorem butterflies_lt (t x : Array Nat) (h i : Nat) (hi : i < 256) :
    (butterflies t h x)[i]! < P_LS := by
  rw [butterflies_get t x h i hi]
  dsimp only
  split <;> exact Nat.mod_lt _ (by decide)

private theorem butterfly_base_lt (h i : Nat) (hh : h = 1 ∨ h = 2 ∨ h = 4) (hi : i < 256) :
    i / (64 * h) * (64 * h) + i % (32 * h) < 256 ∧
    i / (64 * h) * (64 * h) + i % (32 * h) + 32 * h < 256 := by
  rcases hh with rfl | rfl | rfl <;> omega

/-- Linearity of every DIT butterfly layer of `Spliff.ntt` under modular subtraction. -/
theorem butterflies_sub_mod (t x y : Array Nat) (h : Nat) (hh : h = 1 ∨ h = 2 ∨ h = 4)
    (hxSz : x.size = 256) (hyLt : ∀ i < 256, y[i]! < P_LS) :
    butterflies t h (vecSubMod x y) = vecSubMod (butterflies t h x) (butterflies t h y) := by
  apply Array.ext
  · simp only [butterflies, vecSubMod, Array.size_map, Array.size_range, SPLIFF_RING_DEG]
  · intro i hi1 _
    have hi : i < 256 := by
      simpa only [butterflies, Array.size_map, Array.size_range, SPLIFF_RING_DEG] using hi1
    have hLHS : (butterflies t h (vecSubMod x y))[i] = (butterflies t h (vecSubMod x y))[i]! :=
      (getElem!_pos (butterflies t h (vecSubMod x y)) i hi1).symm
    have hRHS : (vecSubMod (butterflies t h x) (butterflies t h y))[i] =
                ((butterflies t h x)[i]! + P_LS - (butterflies t h y)[i]! % P_LS) % P_LS := by
      simp only [vecSubMod, Array.getElem_map, Array.getElem_range]
    rw [hLHS, hRHS, butterflies_get t (vecSubMod x y) h i hi,
        butterflies_get t x h i hi, butterflies_get t y h i hi]
    dsimp only
    obtain ⟨hBaseLt, hHalfLt⟩ := butterfly_base_lt h i hh hi
    have hsubAt : ∀ idx < 256, (vecSubMod x y)[idx]! = (x[idx]! + P_LS - y[idx]!) % P_LS := by
      intro idx hidx
      rw [getElem!_pos (vecSubMod x y) idx (by simp only [vecSubMod, Array.size_map, Array.size_range, hxSz]; exact hidx)]
      simp only [vecSubMod, Array.getElem_map, Array.getElem_range, Nat.mod_eq_of_lt (hyLt idx hidx)]
    rw [hsubAt _ hBaseLt, hsubAt _ hHalfLt]
    rw [nat_sub_mod_mul_right _ _ _ (hyLt _ hHalfLt)]
    have hu2 := hyLt _ hBaseLt
    have hv1 : x[i / (64 * h) * (64 * h) + i % (32 * h) + 32 * h]! *
               t[i % (32 * h) / 32 * (8 / h)]! % P_LS < P_LS := Nat.mod_lt _ (by decide)
    have hv2 : y[i / (64 * h) * (64 * h) + i % (32 * h) + 32 * h]! *
               t[i % (32 * h) / 32 * (8 / h)]! % P_LS < P_LS := Nat.mod_lt _ (by decide)
    split
    · rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < P_LS))]
      exact nat_sub_mod_linear_add _ _ _ _ hu2 hv2
    · rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < P_LS))]
      exact nat_sub_mod_linear_sub _ _ _ _ hu2 hv1 hv2

private theorem twist_sub_mod (tbl : Array Nat) (a b : Array Int)
    (ha : a.size = 256) (hb : b.size = 256) :
    ((Array.range 256).map fun i =>
      let k := reverse3 (i / 32)
      ((vecSubInt a b).map residue)[k * 32 + i % 32]! * tbl[k]! % P_LS) =
    vecSubMod
      ((Array.range 256).map fun i =>
        let k := reverse3 (i / 32)
        (a.map residue)[k * 32 + i % 32]! * tbl[k]! % P_LS)
      ((Array.range 256).map fun i =>
        let k := reverse3 (i / 32)
        (b.map residue)[k * 32 + i % 32]! * tbl[k]! % P_LS) := by
  apply Array.ext
  · simp only [vecSubMod, Array.size_map, Array.size_range]
  · intro i hi1 _
    have hi : i < 256 := by simpa only [Array.size_map, Array.size_range] using hi1
    simp only [vecSubMod, Array.getElem_map, Array.getElem_range]
    have hrevLt : reverse3 (i / 32) < 8 := by unfold reverse3; omega
    have hidxLt : reverse3 (i / 32) * 32 + i % 32 < 256 := by omega
    have hgSub : ((vecSubInt a b).map residue)[reverse3 (i / 32) * 32 + i % 32]! =
                 residue (a[reverse3 (i / 32) * 32 + i % 32]! - b[reverse3 (i / 32) * 32 + i % 32]!) := by
      rw [getElem!_pos ((vecSubInt a b).map residue) _
            (by simp only [Array.size_map, vecSubInt, Array.size_range, ha]; exact hidxLt)]
      simp only [Array.getElem_map, vecSubInt, Array.getElem_range]
    have hgA : (a.map residue)[reverse3 (i / 32) * 32 + i % 32]! =
               residue a[reverse3 (i / 32) * 32 + i % 32]! := by
      rw [getElem!_pos (a.map residue) _ (by simp only [Array.size_map, ha]; exact hidxLt),
          Array.getElem_map, getElem!_pos a _ (by rw [ha]; exact hidxLt)]
    have hgB : (b.map residue)[reverse3 (i / 32) * 32 + i % 32]! =
               residue b[reverse3 (i / 32) * 32 + i % 32]! := by
      rw [getElem!_pos (b.map residue) _ (by simp only [Array.size_map, hb]; exact hidxLt),
          Array.getElem_map, getElem!_pos b _ (by rw [hb]; exact hidxLt)]
    have hgL : (Array.map (fun i => (a.map residue)[reverse3 (i / 32) * 32 + i % 32]! * tbl[reverse3 (i / 32)]! % P_LS)
                (Array.range 256))[i]! =
               (a.map residue)[reverse3 (i / 32) * 32 + i % 32]! * tbl[reverse3 (i / 32)]! % P_LS := by
      rw [getElem!_pos _ i (by simp only [Array.size_map, Array.size_range]; exact hi)]
      simp only [Array.getElem_map, Array.getElem_range]
    have hgR : (Array.map (fun i => (b.map residue)[reverse3 (i / 32) * 32 + i % 32]! * tbl[reverse3 (i / 32)]! % P_LS)
                (Array.range 256))[i]! =
               (b.map residue)[reverse3 (i / 32) * 32 + i % 32]! * tbl[reverse3 (i / 32)]! % P_LS := by
      rw [getElem!_pos _ i (by simp only [Array.size_map, Array.size_range]; exact hi)]
      simp only [Array.getElem_map, Array.getElem_range]
    rw [hgL, hgR, hgSub, hgA, hgB, residue_sub_eq]
    have hrb : residue b[reverse3 (i / 32) * 32 + i % 32]! < P_LS := by
      unfold residue
      have hlt := Int.emod_lt_of_pos (b[reverse3 (i / 32) * 32 + i % 32]!) (show (0 : Int) < (P_LS : Int) by decide)
      have hnn := Int.emod_nonneg (b[reverse3 (i / 32) * 32 + i % 32]!) (show (P_LS : Int) ≠ 0 by decide)
      omega
    rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < P_LS))]
    exact nat_sub_mod_mul_right _ _ _ hrb

/-- Exact linearity of the executable forward NTT `Spliff.ntt` under integer subtraction. -/
theorem ntt_sub_mod (a b : Array Int) (ha : a.size = 256) (hb : b.size = 256) :
    ntt ((vecSubInt a b).map residue) = vecSubMod (ntt (a.map residue)) (ntt (b.map residue)) := by
  have hszSub : ((vecSubInt a b).map residue).size = 256 := by
    simp only [Array.size_map, vecSubInt, Array.size_range, ha]
  have hszA : (a.map residue).size = 256 := by simp only [Array.size_map, ha]
  have hszB : (b.map residue).size = 256 := by simp only [Array.size_map, hb]
  rw [ntt_forward _ hszSub, ntt_forward _ hszA, ntt_forward _ hszB]
  dsimp only
  rw [twist_sub_mod _ a b ha hb]
  rw [butterflies_sub_mod _ _ _ 1 (.inl rfl) (by simp only [Array.size_map, Array.size_range])
        (fun i hi => by
          rw [getElem!_pos _ i (by simp only [Array.size_map, Array.size_range]; exact hi),
              Array.getElem_map]
          exact Nat.mod_lt _ (by decide : 0 < P_LS))]
  rw [butterflies_sub_mod _ _ _ 2 (.inr (.inl rfl))
        (by simp only [butterflies, Array.size_map, Array.size_range, SPLIFF_RING_DEG])
        (fun i hi => butterflies_lt _ _ 1 i hi)]
  rw [butterflies_sub_mod _ _ _ 4 (.inr (.inr rfl))
        (by simp only [butterflies, Array.size_map, Array.size_range, SPLIFF_RING_DEG])
        (fun i hi => butterflies_lt _ _ 2 i hi)]

private theorem ntt_size_256 (xs : Array Nat) (hx : xs.size = 256) : (ntt xs).size = 256 := by
  rw [ntt_forward xs hx]
  simp only [butterflies, Array.size_map, Array.size_range, SPLIFF_RING_DEG]

private theorem flatMap_range_size (n : Nat) (f : Nat → Array Nat)
    (hf : ∀ i < n, (f i).size = 256) :
    ((Array.range n).flatMap f).size = 256 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Array.range_succ, Array.flatMap_append, Array.flatMap_singleton, Array.size_append,
        ih (fun i hi => hf i (by omega)), hf n (by omega)]
    omega

private theorem flatMap_range_getElem! (n : Nat) (f : Nat → Array Nat) (j : Nat)
    (hf : ∀ k < n, (f k).size = 256) (hj : j < 256 * n) :
    ((Array.range n).flatMap f)[j]! = (f (j / 256))[j % 256]! := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Array.range_succ, Array.flatMap_append, Array.flatMap_singleton]
    have hprevSz : ((Array.range n).flatMap f).size = 256 * n :=
      flatMap_range_size n f (fun k hk => hf k (by omega))
    by_cases hlt : j < 256 * n
    · rw [getElem!_pos _ _ (by rw [Array.size_append, hprevSz]; omega),
          Array.getElem_append_left (by omega),
          ← getElem!_pos _ _ (by omega)]
      exact ih (fun k hk => hf k (by omega)) hlt
    · have hjEq : j / 256 = n := by omega
      have hjMod : j - 256 * n = j % 256 := by omega
      rw [getElem!_pos ((Array.range n).flatMap f ++ f n) j
            (by rw [Array.size_append, hprevSz, hf n (by omega)]; omega),
          Array.getElem_append_right (by omega)]
      rw [← getElem!_pos (f n) (j - ((Array.range n).flatMap f).size)
            (by rw [hprevSz, hf n (by omega)]; omega)]
      rw [hprevSz, hjMod, hjEq]

private theorem transform_size_eq (x : Array Int) (hxm : x.size % 256 = 0) :
    (transform x).size = x.size := by
  unfold transform
  rw [flatMap_range_size (x.size / 256) _ (fun i hi =>
    ntt_size_256 _ (by simp only [Array.size_map, Array.size_extract]; omega))]
  omega

/-- Exact linearity of `Spliff.transform` across multi-ring integer vectors
    under coordinate-wise subtraction. -/
theorem transform_sub_mod (a b : Array Int) (heq : a.size = b.size) (hdiv : a.size % 256 = 0) :
    transform (vecSubInt a b) = vecSubMod (transform a) (transform b) := by
  have hsz1 : (transform (vecSubInt a b)).size = a.size := by
    have := transform_size_eq (vecSubInt a b) (by simp [vecSubInt, hdiv])
    simpa [vecSubInt] using this
  have hsz2 : (transform a).size = a.size := transform_size_eq a hdiv
  have hgetBlock : ∀ (x : Array Int) (hx : x.size % 256 = 0) (idx : Nat) (hidx : idx < x.size),
      (transform x)[idx]! =
      (ntt ((x.extract (256 * (idx / 256)) (256 * (idx / 256) + 256)).map residue))[idx % 256]! := by
    intro x hx idx hidx
    unfold transform
    exact flatMap_range_getElem! (x.size / 256) _ idx
      (fun k hk => ntt_size_256 _ (by simp only [Array.size_map, Array.size_extract]; omega))
      (by omega)
  apply Array.ext
  · simp [vecSubMod, hsz1, hsz2]
  · intro idx hi1 hi2
    have hidx : idx < a.size := by omega
    rw [← getElem!_pos (transform (vecSubInt a b)) idx hi1,
        hgetBlock (vecSubInt a b) (by simp [vecSubInt, hdiv]) idx (by simp [vecSubInt, hidx])]
    simp only [vecSubMod, Array.getElem_map, Array.getElem_range]
    rw [hgetBlock a hdiv idx hidx, hgetBlock b (by omega) idx (by omega)]
    have hblkLt : 256 * (idx / 256) + 256 ≤ a.size := by omega
    have hexEq : (vecSubInt a b).extract (256 * (idx / 256)) (256 * (idx / 256) + 256) =
                 vecSubInt (a.extract (256 * (idx / 256)) (256 * (idx / 256) + 256))
                           (b.extract (256 * (idx / 256)) (256 * (idx / 256) + 256)) := by
      apply Array.ext
      · simp only [Array.size_extract, vecSubInt, Array.size_map, Array.size_range]
      · intro j hj1 _
        have hj : j < 256 := by
          simp only [Array.size_extract, vecSubInt, Array.size_map, Array.size_range] at hj1
          omega
        simp only [Array.getElem_extract, vecSubInt, Array.getElem_map, Array.getElem_range]
        rw [getElem!_pos (a.extract (256 * (idx / 256)) (256 * (idx / 256) + 256)) j (by simp only [Array.size_extract]; omega),
            getElem!_pos (b.extract (256 * (idx / 256)) (256 * (idx / 256) + 256)) j (by simp only [Array.size_extract]; omega)]
        simp only [Array.getElem_extract]
        rw [getElem!_pos a (256 * (idx / 256) + j) (by omega), getElem!_pos b (256 * (idx / 256) + j) (by omega)]
    rw [hexEq, ntt_sub_mod _ _ (by simp only [Array.size_extract]; omega) (by simp only [Array.size_extract]; omega)]
    have hnttSz : (ntt ((a.extract (256 * (idx / 256)) (256 * (idx / 256) + 256)).map residue)).size = 256 :=
      ntt_size_256 _ (by simp only [Array.size_map, Array.size_extract]; omega)
    rw [getElem!_pos (vecSubMod _ _) (idx % 256) (by simp only [vecSubMod, Array.size_map, Array.size_range, hnttSz]; omega)]
    simp only [vecSubMod, Array.getElem_map, Array.getElem_range]

private theorem nat_sub_mod_swap_gen (p a1 a2 b1 b2 : Nat)
    (ha2 : a2 < p) (hb1 : b1 < p) (hb2 : b2 < p)
    (h : (a1 + p - b1) % p = (a2 + p - b2) % p) :
    (a1 + p - a2) % p = (b1 + p - b2) % p := by
  have hInt : (((a1 + p - a2) % p : Nat) : Int) = (((b1 + p - b2) % p : Nat) : Int) := by
    have hEqInt : (((a1 + p - b1) % p : Nat) : Int) = (((a2 + p - b2) % p : Nat) : Int) :=
      congrArg Int.ofNat h
    have h1 : ((a1 + p - b1 : Nat) : Int) = (a1 : Int) + (p : Int) - b1 := by omega
    have h2 : ((a2 + p - b2 : Nat) : Int) = (a2 : Int) + (p : Int) - b2 := by omega
    have h3 : ((a1 + p - a2 : Nat) : Int) = (a1 : Int) + (p : Int) - a2 := by omega
    have h4 : ((b1 + p - b2 : Nat) : Int) = (b1 : Int) + (p : Int) - b2 := by omega
    rw [Int.natCast_emod, Int.natCast_emod, h1, h2] at hEqInt
    rw [Int.natCast_emod, Int.natCast_emod, h3, h4]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at hEqInt ⊢
    have hsame : ((a1 : Int) + (p : Int) - a2) - (b1 + (p : Int) - b2) =
                 ((a1 : Int) + (p : Int) - b1) - (a2 + (p : Int) - b2) := by omega
    rw [hsame]; exact hEqInt
  exact Int.ofNat.inj hInt

private theorem nat_sub_add_cancel_mod_gen (p : Nat) (hp : 0 < p) (a b : Nat) :
    ((a % p + p - b % p) % p + b) % p = a % p := by
  have hb : b % p < p := Nat.mod_lt _ hp
  have ha : a % p < p := Nat.mod_lt _ hp
  have hInt : ((((a % p + p - b % p) % p + b) % p : Nat) : Int) = ((a % p : Nat) : Int) := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : ((a % p + p - b % p + b : Nat) : Int) =
              ((a % p : Nat) : Int) + (p : Int) - ((b % p : Nat) : Int) + (b : Int) := by omega
    rw [Int.natCast_emod, h1]
    obtain ⟨k, hk⟩ := int_emod_eq_add_mul (b : Int) (p : Int)
    rw [Int.natCast_emod b p, hk]
    have heq : ((a % p : Nat) : Int) + (p : Int) - ((b : Int) + (p : Int) * k) + (b : Int) =
               ((a % p : Nat) : Int) + (p : Int) * (1 - k) := by
      rw [Int.mul_sub, Int.mul_one]; omega
    rw [heq, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : ((a % p : Nat) : Int) < (p : Int))]
  exact Int.ofNat.inj hInt

private theorem nat_eq_sub_mod_of_add_mod_gen (p x y z : Nat)
    (hx : x < p) (hy : y < p) (h : (x + y) % p = z) :
    x = (z + p - y) % p := by
  by_cases hlt : x + y < p
  · rw [Nat.mod_eq_of_lt hlt] at h
    rw [← h, show x + y + p - y = x + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · have hge : p ≤ x + y := by omega
    have hsub : x + y - p < p := by omega
    have hmod : (x + y) % p = x + y - p := by
      have := Nat.mod_eq_sub_mod hge
      rw [this, Nat.mod_eq_of_lt hsub]
    rw [hmod] at h
    rw [← h, show x + y - p + p - y = x by omega, Nat.mod_eq_of_lt hx]

/-- Direct two-transcript difference equation on the executable `Spliff.recoverT`:
    if two transcripts `(c₁, v₁)` and `(c₂, v₂)` recover the identical first
    message `T` for the same proof buffer `p`, then at every row `r < 7` and
    coefficient `k < 256`, the difference of `matVec leafKey v` equals the
    difference of `ringProduct c leaf_r` modulo `P_LS`. -/
theorem recoverT_two_transcript_diff (p : ByteArray) (c₁ c₂ v₁ v₂ : Array Nat)
    (hSameT : recoverT p c₁ v₁ = recoverT p c₂ v₂)
    (hMat2 : ∀ i < SPLIFF_NSIS, (matVec leafKey v₂)[i]! < P_LS)
    (hProd1 : ∀ r < SPLIFF_KAPPA, ∀ k < 256,
      (ringProduct c₁ ((Array.range 256).map fun j => rootAt p Wire.leaf0 (r * 256 + j)))[k]! < P_LS)
    (hProd2 : ∀ r < SPLIFF_KAPPA, ∀ k < 256,
      (ringProduct c₂ ((Array.range 256).map fun j => rootAt p Wire.leaf0 (r * 256 + j)))[k]! < P_LS) :
    ∀ r < SPLIFF_KAPPA, ∀ k < 256,
      let leaf := (Array.range 256).map fun j => rootAt p Wire.leaf0 (r * 256 + j)
      ((matVec leafKey v₁)[r * 256 + k]! + P_LS - (matVec leafKey v₂)[r * 256 + k]!) % P_LS =
      ((ringProduct c₁ leaf)[k]! + P_LS - (ringProduct c₂ leaf)[k]!) % P_LS := by
  intro r hr k hk leaf
  have hi : r * 256 + k < SPLIFF_NSIS := by
    simp only [SPLIFF_NSIS, SPLIFF_KAPPA, SPLIFF_RING_DEG] at *; omega
  have hAt := congrArg (fun a => a[r * 256 + k]!) hSameT
  rw [recoverT_get p c₁ v₁ _ hi, recoverT_get p c₂ v₂ _ hi] at hAt
  have hdiv : (r * 256 + k) / 256 = r := by omega
  have hmod : (r * 256 + k) % 256 = k := by omega
  simp only [hdiv, hmod] at hAt
  exact nat_sub_mod_swap_gen P_LS _ _ _ _ (hMat2 _ hi) (hProd1 r hr k hk) (hProd2 r hr k hk) hAt

/-! ### 3A. Pure Algebraic 8-Slot NTT Ring `R_{P_LS} ≅ ∏_{s < 8} F_{P_LS}[Y]/(Y^32 - ζ_s)` -/

/-- One degree-32 NTT slot polynomial in `F_{P_LS}[Y] / (Y^32 - ζ_s)`. -/
abbrev SlotPoly := Fin 32 → Nat

/-- All 8 NTT slots of an element of `R_{P_LS} = Z_{P_LS}[X] / (X^256 + 1)`. -/
abbrev SlotRing := Fin 8 → SlotPoly

/-- Reduce a slot polynomial modulo `P_LS`. -/
def slotReduce (a : SlotPoly) : SlotPoly := fun i => a i % P_LS

/-- Multiplicative identity `1` in a degree-32 slot. -/
def slotOne : SlotPoly := fun i => if i.val = 0 then 1 else 0

/-- Additive identity `0` in a degree-32 slot. -/
def slotZero : SlotPoly := fun _ => 0

/-- Componentwise addition modulo `P_LS` in a slot. -/
def slotAdd (a b : SlotPoly) : SlotPoly := fun i => (a i + b i) % P_LS

/-- Componentwise subtraction modulo `P_LS` in a slot. -/
def slotSub (a b : SlotPoly) : SlotPoly := fun i => (a i % P_LS + P_LS - b i % P_LS) % P_LS

/-- Tail-recursive helper sum over `0..n-1` in `Nat`. -/
private def sumRangeGo (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => sumRangeGo f n (acc + f n)

/-- Tail-recursive sum over `0..n-1` in `Nat`. -/
def sumRange (n : Nat) (f : Nat → Nat) : Nat := sumRangeGo f n 0

private theorem sumRangeGo_shift (f : Nat → Nat) (n acc : Nat) :
    sumRangeGo f n acc = acc + sumRangeGo f n 0 := by
  induction n generalizing acc with
  | zero => simp [sumRangeGo]
  | succ n ih =>
    simp only [sumRangeGo, Nat.zero_add]
    rw [ih (acc + f n), ih (f n)]
    omega

private theorem sumRange_zero (f : Nat → Nat) : sumRange 0 f = 0 := rfl

private theorem sumRange_succ (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = sumRange n f + f n := by
  unfold sumRange
  simp only [sumRangeGo, Nat.zero_add]
  rw [sumRangeGo_shift f n (f n), Nat.add_comm]

private theorem sumRange_zero_fn (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRange_succ, ih]

private theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]; omega

private theorem sumRange_mul_left (c n : Nat) (f : Nat → Nat) :
    c * sumRange n f = sumRange n (fun i => c * f i) := by
  induction n with
  | zero => simp [sumRange_zero]
  | succ n ih => rw [sumRange_succ, sumRange_succ, Nat.mul_add, ih]

private theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [sumRange_zero]
    exact (sumRange_zero_fn n).symm
  | succ m ihm =>
    rw [sumRange_succ, ihm, ← sumRange_add]
    apply sumRange_congr_aux
    intro j _
    rw [sumRange_succ]
where
  sumRange_congr_aux (k : Nat) (g₁ g₂ : Nat → Nat) (h : ∀ i < k, g₁ i = g₂ i) :
      sumRange k g₁ = sumRange k g₂ := by
    induction k with
    | zero => rfl
    | succ k ihk => rw [sumRange_succ, sumRange_succ, ihk (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumRange_split (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange_zero]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, sumRange_succ, sumRange_succ, ih]
    omega

private theorem sumRange_rev (n : Nat) (f : Nat → Nat) :
    sumRange n (fun i => f (n - 1 - i)) = sumRange n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have hsplit : sumRange (n + 1) (fun i => f (n - i)) =
                  sumRange 1 (fun i => f (n - i)) + sumRange n (fun i => f (n - (1 + i))) := by
      have := sumRange_split 1 n (fun i => f (n - i))
      simpa [Nat.add_comm 1 n] using this
    rw [show (fun i => f (n + 1 - 1 - i)) = (fun i => f (n - i)) by funext i; simp]
    rw [hsplit]
    have h1 : sumRange 1 (fun i => f (n - i)) = f n := by simp [sumRange_succ, sumRange_zero]
    have h2 : sumRange n (fun i => f (n - (1 + i))) = sumRange n (fun i => f (n - 1 - i)) := by
      congr 1; funext i; congr 1; omega
    rw [h1, h2, ih f, sumRange_succ, Nat.add_comm]

private theorem sumRange_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i < n, f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumRange_mod (n : Nat) (f g : Nat → Nat)
    (h : ∀ i < n, f i % P_LS = g i % P_LS) :
    sumRange n f % P_LS = sumRange n g % P_LS := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, Nat.add_mod, ih (fun i hi => h i (by omega)),
        h n (by omega), ← Nat.add_mod]

/-- Skew-cyclic shift by `Y^i` in `F_{P_LS}[Y] / (Y^32 - r)`. -/
def slotShift (r : Nat) (b : SlotPoly) (i k : Nat) : Nat :=
  if _ : i ≤ k then
    if hk : k - i < 32 then b ⟨k - i, hk⟩ else 0
  else
    if hk : 32 + k - i < 32 then r * b ⟨32 + k - i, hk⟩ else 0

/-- Raw unreduced skew-cyclic product in `Z[Y] / (Y^32 - r)`. -/
def slotMulRaw (r : Nat) (a b : SlotPoly) : SlotPoly :=
  fun k => sumRange 32 fun i =>
    if hi : i < 32 then a ⟨i, hi⟩ * slotShift r b i k.val else 0

/-- Exact degree-32 slot product in `F_{P_LS}[Y] / (Y^32 - slotRoot s)`. -/
def slotMul (s : Fin 8) (a b : SlotPoly) : SlotPoly :=
  fun k => slotMulRaw (slotRoot s.val) a b k % P_LS

private theorem slotMul_lt (s : Fin 8) (a b : SlotPoly) (k : Fin 32) :
    slotMul s a b k < P_LS :=
  Nat.mod_lt _ (by decide)

private theorem slotShift_shift (r : Nat) (c : SlotPoly) (i j k : Nat)
    (hi : i < 32) (hj : j < 32) (hk : k < 32) :
    slotShift r (fun m => slotShift r c j m.val) i k =
    slotShift r (fun m => slotShift r c i m.val) j k := by
  by_cases h1 : i + j ≤ k
  · have hiLe : i ≤ k := by omega
    have hjLe : j ≤ k := by omega
    have hjLe1 : j ≤ k - i := by omega
    have hiLe2 : i ≤ k - j := by omega
    have hlt1 : k - i < 32 := by omega
    have hlt2 : k - j < 32 := by omega
    have hlt3 : k - i - j < 32 := by omega
    have hlt4 : k - j - i < 32 := by omega
    simp only [slotShift, hiLe, hjLe, hjLe1, hiLe2, hlt1, hlt2, hlt3, hlt4, dite_true]
    apply congrArg c; apply Fin.ext; simp; omega
  · by_cases h2 : i + j ≤ k + 32
    · -- Exactly one wrap by `r` on both sides
      by_cases hiLe : i ≤ k
      · have hjGt1 : ¬ (j ≤ k - i) := by omega
        have hlt1 : k - i < 32 := by omega
        have hlt3 : 32 + (k - i) - j < 32 := by omega
        by_cases hjLe : j ≤ k
        · have hiGt2 : ¬ (i ≤ k - j) := by omega
          have hlt2 : k - j < 32 := by omega
          have hlt4 : 32 + (k - j) - i < 32 := by omega
          simp only [slotShift, hiLe, hjLe, hjGt1, hiGt2, hlt1, hlt2, hlt3, hlt4, dite_true, dite_false]
          congr 1; apply congrArg c; apply Fin.ext; simp; omega
        · have hlt2 : 32 + k - j < 32 := by omega
          have hiLe2 : i ≤ 32 + k - j := by omega
          have hlt4 : 32 + k - j - i < 32 := by omega
          simp only [slotShift, hiLe, hjLe, hjGt1, hiLe2, hlt1, hlt2, hlt3, hlt4, dite_true, dite_false]
          congr 1; apply congrArg c; apply Fin.ext; simp; omega
      · have hlt1 : 32 + k - i < 32 := by omega
        have hjLe1 : j ≤ 32 + k - i := by omega
        have hlt3 : 32 + k - i - j < 32 := by omega
        by_cases hjLe : j ≤ k
        · have hlt2 : k - j < 32 := by omega
          have hiGt2 : ¬ (i ≤ k - j) := by omega
          have hlt4 : 32 + (k - j) - i < 32 := by omega
          simp only [slotShift, hiLe, hjLe, hjLe1, hiGt2, hlt1, hlt2, hlt3, hlt4, dite_true, dite_false]
          congr 1; apply congrArg c; apply Fin.ext; simp; omega
        · have hlt2 : 32 + k - j < 32 := by omega
          have hiLe2 : i ≤ 32 + k - j := by omega
          have hlt4 : 32 + k - j - i < 32 := by omega
          simp only [slotShift, hiLe, hjLe, hjLe1, hiLe2, hlt1, hlt2, hlt3, hlt4, dite_true, dite_false]
          congr 1; apply congrArg c; apply Fin.ext; simp; omega
    · -- Both wrap (`i > k`, `j > k`, `i + j > k + 32`), factor `r * r` on both sides
      have hiGt : ¬ (i ≤ k) := by omega
      have hjGt : ¬ (j ≤ k) := by omega
      have hlt1 : 32 + k - i < 32 := by omega
      have hlt2 : 32 + k - j < 32 := by omega
      have hjGt1 : ¬ (j ≤ 32 + k - i) := by omega
      have hiGt2 : ¬ (i ≤ 32 + k - j) := by omega
      have hlt3 : 32 + (32 + k - i) - j < 32 := by omega
      have hlt4 : 32 + (32 + k - j) - i < 32 := by omega
      simp only [slotShift, hiGt, hjGt, hjGt1, hiGt2, hlt1, hlt2, hlt3, hlt4, dite_true, dite_false]
      congr 2; apply congrArg c; apply Fin.ext; simp; omega

private theorem slotShift_mulRaw (r : Nat) (a b : SlotPoly) (i k : Nat)
    (hi : i < 32) (hk : k < 32) :
    slotShift r (slotMulRaw r a b) i k =
    sumRange 32 fun j =>
      if hj : j < 32 then a ⟨j, hj⟩ * slotShift r (fun m => slotShift r b j m.val) i k else 0 := by
  by_cases hle : i ≤ k
  · have hlt : k - i < 32 := by omega
    have hL : slotShift r (slotMulRaw r a b) i k = slotMulRaw r a b ⟨k - i, hlt⟩ := by
      simp [slotShift, hle, hlt]
    rw [hL]
    unfold slotMulRaw
    apply sumRange_congr 32
    intro j hj
    simp only [hj, dite_true]
    have hR : slotShift r (fun m => slotShift r b j m.val) i k = slotShift r b j (k - i) := by
      simp [slotShift, hle, hlt]
    rw [hR]
  · have hlt : 32 + k - i < 32 := by omega
    have hL : slotShift r (slotMulRaw r a b) i k = r * slotMulRaw r a b ⟨32 + k - i, hlt⟩ := by
      simp [slotShift, hle, hlt]
    rw [hL]
    unfold slotMulRaw
    rw [sumRange_mul_left]
    apply sumRange_congr 32
    intro j hj
    simp only [hj, dite_true]
    have hR : slotShift r (fun m => slotShift r b j m.val) i k = r * slotShift r b j (32 + k - i) := by
      simp [slotShift, hle, hlt]
    rw [hR, ← Nat.mul_assoc, Nat.mul_comm r (a ⟨j, hj⟩), Nat.mul_assoc]

private theorem slotMulRaw_comm (r : Nat) (a b : SlotPoly) :
    slotMulRaw r a b = slotMulRaw r b a := by
  funext k
  unfold slotMulRaw
  have hk := k.isLt
  have hL : (sumRange 32 fun i => if hi : i < 32 then a ⟨i, hi⟩ * slotShift r b i k.val else 0) =
            (sumRange (k.val + 1) fun i => if hi : i < 32 then a ⟨i, hi⟩ * slotShift r b i k.val else 0) +
            (sumRange (31 - k.val) fun t => if hi : k.val + 1 + t < 32 then a ⟨k.val + 1 + t, hi⟩ * slotShift r b (k.val + 1 + t) k.val else 0) := by
    have h := sumRange_split (k.val + 1) (31 - k.val)
      (fun i => if hi : i < 32 then a ⟨i, hi⟩ * slotShift r b i k.val else 0)
    have h32 : k.val + 1 + (31 - k.val) = 32 := by omega
    rw [h32] at h
    exact h
  have hR : (sumRange 32 fun i => if hi : i < 32 then b ⟨i, hi⟩ * slotShift r a i k.val else 0) =
            (sumRange (k.val + 1) fun i => if hi : i < 32 then b ⟨i, hi⟩ * slotShift r a i k.val else 0) +
            (sumRange (31 - k.val) fun t => if hi : k.val + 1 + t < 32 then b ⟨k.val + 1 + t, hi⟩ * slotShift r a (k.val + 1 + t) k.val else 0) := by
    have h := sumRange_split (k.val + 1) (31 - k.val)
      (fun i => if hi : i < 32 then b ⟨i, hi⟩ * slotShift r a i k.val else 0)
    have h32 : k.val + 1 + (31 - k.val) = 32 := by omega
    rw [h32] at h
    exact h
  rw [hL, hR]
  congr 1
  · rw [← sumRange_rev (k.val + 1)]
    apply sumRange_congr (k.val + 1)
    intro i hi
    have h1 : k.val + 1 - 1 - i < 32 := by omega
    have h2 : i < 32 := by omega
    simp only [h1, h2, dite_true, slotShift]
    have hle1 : k.val + 1 - 1 - i ≤ k.val := by omega
    have hle2 : i ≤ k.val := by omega
    have hlt1 : k.val - (k.val + 1 - 1 - i) < 32 := by omega
    have hlt2 : k.val - i < 32 := by omega
    simp only [hle1, hle2, hlt1, hlt2, dite_true]
    have hFin1 : (⟨k.val - (k.val + 1 - 1 - i), hlt1⟩ : Fin 32) = ⟨i, h2⟩ := by
      apply Fin.ext; simp; omega
    have hFin2 : (⟨k.val + 1 - 1 - i, h1⟩ : Fin 32) = ⟨k.val - i, hlt2⟩ := by
      apply Fin.ext; simp
    rw [hFin1, hFin2]
    exact Nat.mul_comm _ _
  · rw [← sumRange_rev (31 - k.val)]
    apply sumRange_congr (31 - k.val)
    intro t ht
    have h1 : k.val + 1 + (31 - k.val - 1 - t) < 32 := by omega
    have h2 : k.val + 1 + t < 32 := by omega
    simp only [h1, h2, dite_true, slotShift]
    have hgt1 : ¬ (k.val + 1 + (31 - k.val - 1 - t) ≤ k.val) := by omega
    have hgt2 : ¬ (k.val + 1 + t ≤ k.val) := by omega
    have hlt1 : 32 + k.val - (k.val + 1 + (31 - k.val - 1 - t)) < 32 := by omega
    have hlt2 : 32 + k.val - (k.val + 1 + t) < 32 := by omega
    simp only [hgt1, hgt2, hlt1, hlt2, dite_false, dite_true]
    have hA : (⟨32 + k.val - (k.val + 1 + t), hlt2⟩ : Fin 32) =
              ⟨k.val + 1 + (31 - k.val - 1 - t), h1⟩ := by apply Fin.ext; simp; omega
    have hB : (⟨32 + k.val - (k.val + 1 + (31 - k.val - 1 - t)), hlt1⟩ : Fin 32) =
              ⟨k.val + 1 + t, h2⟩ := by apply Fin.ext; simp; omega
    rw [hA, hB]
    rw [Nat.mul_left_comm, Nat.mul_comm (a _), ← Nat.mul_left_comm]

private theorem slotMulRaw_exchange (r : Nat) (x y a : SlotPoly) :
    slotMulRaw r x (slotMulRaw r y a) = slotMulRaw r y (slotMulRaw r x a) := by
  funext k
  have hL : slotMulRaw r x (slotMulRaw r y a) k =
      sumRange 32 fun i => sumRange 32 fun j =>
        if hi : i < 32 then if hj : j < 32 then
          x ⟨i, hi⟩ * (y ⟨j, hj⟩ * slotShift r (fun m => slotShift r a j m.val) i k.val)
        else 0 else 0 := by
    unfold slotMulRaw
    apply sumRange_congr 32
    intro i hi
    simp only [hi, dite_true]
    rw [show (fun k => sumRange 32 fun j => if hj : j < 32 then y ⟨j, hj⟩ * slotShift r a j k.val else 0) =
             slotMulRaw r y a from rfl]
    rw [slotShift_mulRaw r y a i k.val hi k.isLt, sumRange_mul_left]
    apply sumRange_congr 32
    intro j hj
    simp only [hj, dite_true]
  have hR : slotMulRaw r y (slotMulRaw r x a) k =
      sumRange 32 fun j => sumRange 32 fun i =>
        if hi : i < 32 then if hj : j < 32 then
          x ⟨i, hi⟩ * (y ⟨j, hj⟩ * slotShift r (fun m => slotShift r a j m.val) i k.val)
        else 0 else 0 := by
    unfold slotMulRaw
    apply sumRange_congr 32
    intro j hj
    simp only [hj, dite_true]
    rw [show (fun k => sumRange 32 fun i => if hi : i < 32 then x ⟨i, hi⟩ * slotShift r a i k.val else 0) =
             slotMulRaw r x a from rfl]
    rw [slotShift_mulRaw r x a j k.val hj k.isLt, sumRange_mul_left]
    apply sumRange_congr 32
    intro i hi
    simp only [hi, dite_true]
    rw [slotShift_shift r a j i k.val hj hi k.isLt]
    exact Nat.mul_left_comm _ _ _
  rw [hL, hR, sumRange_swap]

private theorem slotMul_mod_right (s : Fin 8) (a b : SlotPoly) :
    slotMul s a (slotReduce b) = slotMul s a b := by
  funext k
  unfold slotMul slotMulRaw slotReduce
  apply sumRange_mod 32
  intro i hi
  simp only [hi, dite_true, slotShift]
  split
  · split
    · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    · rfl
  · split
    · rw [Nat.mul_mod (a ⟨i, hi⟩), Nat.mul_mod (slotRoot s.val), Nat.mod_mod,
          ← Nat.mul_mod (slotRoot s.val), ← Nat.mul_mod (a ⟨i, hi⟩)]
    · rfl

theorem slotMul_comm (s : Fin 8) (a b : SlotPoly) :
    slotMul s a b = slotMul s b a := by
  funext k; unfold slotMul; rw [slotMulRaw_comm]

theorem slotMul_assoc (s : Fin 8) (a b c : SlotPoly) :
    slotMul s (slotMul s a b) c = slotMul s a (slotMul s b c) := by
  rw [slotMul_comm s (slotMul s a b) c]
  have hL : slotMul s c (slotMul s a b) =
            fun k => slotMulRaw (slotRoot s.val) c (slotMulRaw (slotRoot s.val) a b) k % P_LS :=
    slotMul_mod_right s c (slotMulRaw (slotRoot s.val) a b)
  have hR : slotMul s a (slotMul s b c) =
            fun k => slotMulRaw (slotRoot s.val) a (slotMulRaw (slotRoot s.val) b c) k % P_LS :=
    slotMul_mod_right s a (slotMulRaw (slotRoot s.val) b c)
  rw [hL, hR, slotMulRaw_exchange, slotMulRaw_comm (slotRoot s.val) c b]

theorem slotMul_one_left (s : Fin 8) (a : SlotPoly) :
    slotMul s slotOne a = slotReduce a := by
  funext k
  unfold slotMul slotMulRaw slotReduce
  have hsplit :
      (sumRange 32 fun i => if hi : i < 32 then slotOne ⟨i, hi⟩ * slotShift (slotRoot s.val) a i k.val else 0) =
      (sumRange 1 fun i => if hi : i < 32 then slotOne ⟨i, hi⟩ * slotShift (slotRoot s.val) a i k.val else 0) +
      (sumRange 31 fun i => if hi : 1 + i < 32 then slotOne ⟨1 + i, hi⟩ * slotShift (slotRoot s.val) a (1 + i) k.val else 0) :=
    sumRange_split 1 31 (fun i => if hi : i < 32 then slotOne ⟨i, hi⟩ * slotShift (slotRoot s.val) a i k.val else 0)
  rw [hsplit]
  have h0 : sumRange 1 (fun i => if hi : i < 32 then slotOne ⟨i, hi⟩ * slotShift (slotRoot s.val) a i k.val else 0) = a k := by
    simp [sumRange_succ, sumRange_zero, slotOne, slotShift, k.isLt]
  have hrest : sumRange 31 (fun i => if hi : 1 + i < 32 then slotOne ⟨1 + i, hi⟩ * slotShift (slotRoot s.val) a (1 + i) k.val else 0) = 0 := by
    rw [← sumRange_zero_fn 31]
    apply sumRange_congr 31
    intro i hi
    have hlt : 1 + i < 32 := by omega
    simp [hlt, slotOne]
  rw [h0, hrest, Nat.add_zero]

theorem slotMul_add_right (s : Fin 8) (a b c : SlotPoly) :
    slotMul s a (slotAdd b c) = slotAdd (slotMul s a b) (slotMul s a c) := by
  have hmod : slotMul s a (slotAdd b c) = slotMul s a (fun i => b i + c i) :=
    slotMul_mod_right s a (fun i => b i + c i)
  rw [hmod]
  funext k
  unfold slotMul slotAdd slotMulRaw
  have hsum : (sumRange 32 fun i => if hi : i < 32 then a ⟨i, hi⟩ * slotShift (slotRoot s.val) (fun m => b m + c m) i k.val else 0) =
              (sumRange 32 fun i => if hi : i < 32 then a ⟨i, hi⟩ * slotShift (slotRoot s.val) b i k.val else 0) +
              (sumRange 32 fun i => if hi : i < 32 then a ⟨i, hi⟩ * slotShift (slotRoot s.val) c i k.val else 0) := by
    rw [← sumRange_add]
    apply sumRange_congr 32
    intro i hi
    simp only [hi, dite_true, slotShift]
    by_cases hle : i ≤ k.val
    · simp only [hle, dite_true]
      by_cases hlt : k.val - i < 32
      · simp only [hlt, dite_true, Nat.mul_add]
      · simp [hlt]
    · simp only [hle, dite_false]
      by_cases hlt : 32 + k.val - i < 32
      · simp only [hlt, dite_true, Nat.mul_add]
      · simp [hlt]
  rw [hsum, Nat.add_mod]

theorem slotMul_add_left (s : Fin 8) (a b c : SlotPoly) :
    slotMul s (slotAdd a b) c = slotAdd (slotMul s a c) (slotMul s b c) := by
  rw [slotMul_comm, slotMul_add_right, slotMul_comm s c a, slotMul_comm s c b]

theorem slotMul_sub_left (s : Fin 8) (a b c : SlotPoly) :
    slotMul s (slotSub a b) c = slotSub (slotMul s a c) (slotMul s b c) := by
  have hadd : slotAdd (slotSub a b) b = slotReduce a := by
    funext k
    exact nat_sub_add_cancel_mod_gen P_LS (by decide) (a k) (b k)
  have hmul := congrArg (fun x => slotMul s x c) hadd
  rw [slotMul_add_left, slotMul_comm s (slotReduce a) c, slotMul_mod_right, slotMul_comm s c a] at hmul
  funext k
  have hk := congrFun hmul k
  unfold slotAdd at hk
  unfold slotSub
  have h1 : slotMul s (slotSub a b) c k < P_LS := slotMul_lt s (slotSub a b) c k
  have h2 : slotMul s a c k < P_LS := slotMul_lt s a c k
  have h3 : slotMul s b c k < P_LS := slotMul_lt s b c k
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  exact nat_eq_sub_mod_of_add_mod_gen P_LS _ _ _ h1 h3 hk

/-- Matrix-vector product over `R_{P_LS}` in 8-slot NTT form (`7 × 16` matrix `A`
    times `16`-ring vector `v`). -/
def slotMatVec (A : Fin SPLIFF_KAPPA → Fin SPLIFF_LEAF_RINGS → SlotRing)
    (v : Fin SPLIFF_LEAF_RINGS → SlotRing) : Fin SPLIFF_KAPPA → SlotRing :=
  fun r s k =>
    (sumRange SPLIFF_LEAF_RINGS fun col =>
      if hc : col < SPLIFF_LEAF_RINGS then
        slotMul s (A r ⟨col, hc⟩ s) (v ⟨col, hc⟩ s) k
      else 0) % P_LS

/-- Scale every ring entry of a 16-ring vector by `u : SlotRing` in NTT-slot form. -/
def slotScaleVec (u : SlotRing) (v : Fin SPLIFF_LEAF_RINGS → SlotRing) :
    Fin SPLIFF_LEAF_RINGS → SlotRing :=
  fun col s => slotMul s (u s) (v col s)

/-- Componentwise subtraction of two 16-ring vectors in NTT-slot form. -/
def slotVecSub (v₁ v₂ : Fin SPLIFF_LEAF_RINGS → SlotRing) :
    Fin SPLIFF_LEAF_RINGS → SlotRing :=
  fun col s => slotSub (v₁ col s) (v₂ col s)

/-- Pure algebraic `recoverT` in 8-slot NTT form: `T = A · v - c · leaf0 (mod P_LS)`. -/
def slotRecoverT (A : Fin SPLIFF_KAPPA → Fin SPLIFF_LEAF_RINGS → SlotRing)
    (leaf0 : Fin SPLIFF_KAPPA → SlotRing) (c : SlotRing)
    (v : Fin SPLIFF_LEAF_RINGS → SlotRing) : Fin SPLIFF_KAPPA → SlotRing :=
  fun r s => slotSub (slotMatVec A v r s) (slotMul s (c s) (leaf0 r s))

/-- Read an NTT-transformed single ring (`Array Nat`, 256 coeffs) into `SlotRing`. -/
def toSlotRing (arr : Array Nat) : SlotRing :=
  fun s i => arr[32 * s.val + i.val]! % P_LS

/-- Read an NTT-transformed 16-ring vector (`Array Nat`, 4096 coeffs) into
    `Fin SPLIFF_LEAF_RINGS → SlotRing`. -/
def toSlotVec (arr : Array Nat) : Fin SPLIFF_LEAF_RINGS → SlotRing :=
  fun col s i => arr[256 * col.val + 32 * s.val + i.val]! % P_LS

/-- A constant slot polynomial acts coefficient by coefficient. -/
theorem slotMul_scalar (s : Fin 8) (x : Nat) (a : SlotPoly) (k : Fin 32) :
    slotMul s (fun j => x * slotOne j) a k = (x * a k) % P_LS := by
  have h : slotMulRaw (slotRoot s.val) (fun j => x * slotOne j) a k =
      x * slotMulRaw (slotRoot s.val) slotOne a k := by
    unfold slotMulRaw
    rw [sumRange_mul_left]
    apply sumRange_congr
    intro i hi
    simp only [hi, dite_true, Nat.mul_assoc]
  unfold slotMul
  rw [h, ← Nat.mul_mod_mod]
  change (x * slotMul s slotOne a k) % P_LS = _
  rw [slotMul_one_left, slotReduce, Nat.mul_mod_mod]

private theorem radix_sum (n : Nat) (a : Nat → Nat) :
    sumRange n (fun i => 15^i * a i) % P_LS =
      (List.range n).foldr (fun i z => (15*z + a i)%P_LS) 0 := by
  let step := fun i z => (15*z + a i)%P_LS
  have carry (l : List Nat) (x : Nat) :
      l.foldr step (x % P_LS) = (l.foldr step 0 + 15^l.length * x) % P_LS := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, ih, List.foldr_cons, List.length_cons, Nat.pow_succ]
      unfold step
      rw [Nat.mod_add_mod, ← Nat.mod_add_mod (15 * (_ % P_LS)), Nat.mul_mod_mod,
        Nat.mod_add_mod, Nat.mul_add]
      congr 1
      ac_rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, ← Nat.mod_add_mod, ih, List.range_succ, List.foldr_append]
    simpa only [step,List.length_range,List.foldr_cons,List.foldr_nil,Nat.mul_zero,Nat.zero_add]
      using (carry (List.range n) (a n)).symm

/-- The same linear functional in each output row lets the existing
    two-transcript theorem recover this ring equation as well. -/
def radixKey : Fin SPLIFF_KAPPA → Fin SPLIFF_LEAF_RINGS → SlotRing :=
  fun _ col _ k => 15^col.val * slotOne k

def radixRoot (stmt p : ByteArray) : Fin SPLIFF_KAPPA → SlotRing :=
  fun _ s k => target (bridgeHash stmt p) p s.val * slotOne k

theorem radix_product (v : Array Nat) (row : Fin SPLIFF_KAPPA) (s : Fin 8) (k : Fin 32) :
    slotMatVec radixKey (toSlotVec v) row s k = bridgeEval v (32*s.val+k.val) := by
  unfold bridgeEval
  rw [← radix_sum SPLIFF_LEAF_RINGS (fun i => v[i*256+(32*s.val+k.val)]!)]
  apply sumRange_mod
  intro i hi
  simp only [hi,dite_true]
  unfold radixKey
  rw [slotMul_scalar]
  simp only [toSlotVec,Nat.mod_mod,Nat.mul_mod_mod,
    Nat.add_assoc,Nat.mul_comm i 256]

theorem radix_recovery (stmt p : ByteArray) (c v : Array Nat) (row : Fin SPLIFF_KAPPA)
    (s : Fin 8) (k : Fin 32) :
    slotRecoverT radixKey (radixRoot stmt p) (toSlotRing c) (toSlotVec v) row s k =
      (recoverRing stmt p c v)[32*s.val+k.val]! := by
  have index : 32*s.val+k.val < SPLIFF_RING_DEG := by unfold SPLIFF_RING_DEG; omega
  rw [recoverRing_get _ _ _ _ _ index, show (32*s.val+k.val)/32 = s.val by omega]
  unfold slotRecoverT slotSub
  rw [radix_product,slotMul_comm]
  unfold radixRoot
  rw [slotMul_scalar]
  simp only [toSlotRing,Nat.mod_mod,Nat.mul_mod_mod]
  rw [Nat.mul_comm (target _ _ _)]
  unfold P_LS
  omega

private theorem nat_mod_sub_lhs_gen (p : Nat) (a b : Nat) (hb : b < p) :
    (a + p - b) % p = (a % p + p - b) % p := by
  have hInt : (((a + p - b) % p : Nat) : Int) = (((a % p + p - b) % p : Nat) : Int) := by
    have h1 : ((a + p - b : Nat) : Int) = (a : Int) + (p : Int) - b := by omega
    have h2 : ((a % p + p - b : Nat) : Int) = ((a % p : Nat) : Int) + (p : Int) - b := by omega
    rw [Int.natCast_emod, Int.natCast_emod, h1, h2, Int.natCast_emod]
    obtain ⟨k, hk⟩ := int_emod_eq_add_mul (a : Int) (p : Int)
    rw [hk]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    refine ⟨-k, ?_⟩
    rw [Int.mul_neg]
    omega
  exact Int.ofNat.inj hInt

private theorem nat_mod_sub_lhs (a b : Nat) (hb : b < P_LS) :
    (a + P_LS - b) % P_LS = (a % P_LS + P_LS - b) % P_LS :=
  nat_mod_sub_lhs_gen P_LS a b hb

theorem toSlotRing_vecSubMod (a b : Array Nat) (ha : a.size = 256) :
    ∀ s : Fin 8, toSlotRing (vecSubMod a b) s = slotSub (toSlotRing a s) (toSlotRing b s) := by
  intro s
  funext i
  have hidx : 32 * s.val + i.val < 256 := by have := s.isLt; have := i.isLt; omega
  unfold toSlotRing slotSub
  rw [getElem!_pos (vecSubMod a b) _ (by simp only [vecSubMod, Array.size_map, Array.size_range, ha]; exact hidx)]
  simp only [vecSubMod, Array.getElem_map, Array.getElem_range]
  rw [Nat.mod_mod, Nat.mod_mod, Nat.mod_mod]
  exact nat_mod_sub_lhs _ _ (Nat.mod_lt _ (by decide))

theorem toSlotVec_vecSubMod (a b : Array Nat) (ha : a.size = SPLIFF_LEAF_SCALARS) :
    toSlotVec (vecSubMod a b) = slotVecSub (toSlotVec a) (toSlotVec b) := by
  funext col s i
  have hidx : 256 * col.val + 32 * s.val + i.val < SPLIFF_LEAF_SCALARS := by
    have := col.isLt; have := s.isLt; have := i.isLt
    simp only [SPLIFF_LEAF_SCALARS, SPLIFF_LEAF_RINGS, SPLIFF_RING_DEG] at *; omega
  unfold toSlotVec slotVecSub slotSub
  rw [getElem!_pos (vecSubMod a b) _ (by simp only [vecSubMod, Array.size_map, Array.size_range, ha]; exact hidx)]
  simp only [vecSubMod, Array.getElem_map, Array.getElem_range]
  rw [Nat.mod_mod, Nat.mod_mod, Nat.mod_mod]
  exact nat_mod_sub_lhs _ _ (Nat.mod_lt _ (by decide))

private theorem sumRange_sub_mod (n : Nat) (f₁ f₂ : Nat → Nat)
    (h₂ : ∀ i < n, f₂ i < P_LS) :
    (sumRange n fun i => (f₁ i + P_LS - f₂ i) % P_LS) % P_LS =
    (sumRange n f₁ % P_LS + P_LS - sumRange n f₂ % P_LS) % P_LS := by
  induction n with
  | zero =>
    simp only [sumRange_zero, Nat.zero_mod, Nat.zero_add, Nat.sub_zero, Nat.mod_self]
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ]
    rw [Nat.add_mod, ih (fun i hi => h₂ i (by omega)), Nat.mod_mod]
    have hu2 : sumRange n f₂ % P_LS < P_LS := Nat.mod_lt _ (by decide)
    have hv2 : f₂ n < P_LS := h₂ n (by omega)
    rw [nat_sub_mod_linear_add _ _ _ _ hu2 hv2]
    have hL : (sumRange n f₁ % P_LS + f₁ n) % P_LS = (sumRange n f₁ + f₁ n) % P_LS := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hR : (sumRange n f₂ % P_LS + f₂ n) % P_LS = (sumRange n f₂ + f₂ n) % P_LS := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hL, hR]

/-- Matrix-vector linearity under subtraction in every NTT slot. -/
theorem slotMatVec_sub (A : Fin SPLIFF_KAPPA → Fin SPLIFF_LEAF_RINGS → SlotRing)
    (v₁ v₂ : Fin SPLIFF_LEAF_RINGS → SlotRing) (r : Fin SPLIFF_KAPPA) (s : Fin 8) :
    slotMatVec A (slotVecSub v₁ v₂) r s =
    slotSub (slotMatVec A v₁ r s) (slotMatVec A v₂ r s) := by
  funext k
  unfold slotMatVec slotVecSub
  let f₁ : Nat → Nat := fun col =>
    if hc : col < SPLIFF_LEAF_RINGS then slotMul s (A r ⟨col, hc⟩ s) (v₁ ⟨col, hc⟩ s) k else 0
  let f₂ : Nat → Nat := fun col =>
    if hc : col < SPLIFF_LEAF_RINGS then slotMul s (A r ⟨col, hc⟩ s) (v₂ ⟨col, hc⟩ s) k else 0
  have hterm : ∀ col < SPLIFF_LEAF_RINGS,
      (if hc : col < SPLIFF_LEAF_RINGS then
        slotMul s (A r ⟨col, hc⟩ s) (slotSub (v₁ ⟨col, hc⟩ s) (v₂ ⟨col, hc⟩ s)) k
      else 0) = (f₁ col + P_LS - f₂ col) % P_LS := by
    intro col hc
    simp only [f₁, f₂, hc, dite_true]
    rw [slotMul_comm, slotMul_sub_left, slotMul_comm s (v₁ ⟨col, hc⟩ s),
        slotMul_comm s (v₂ ⟨col, hc⟩ s)]
    unfold slotSub
    rw [Nat.mod_eq_of_lt (slotMul_lt s _ _ k), Nat.mod_eq_of_lt (slotMul_lt s _ _ k)]
  rw [sumRange_congr SPLIFF_LEAF_RINGS _ _ hterm]
  unfold slotSub
  rw [Nat.mod_mod, Nat.mod_mod]
  exact sumRange_sub_mod SPLIFF_LEAF_RINGS f₁ f₂ (fun col hc => by
    simp only [f₂, hc, dite_true]; exact slotMul_lt s _ _ k)

/-- Module associativity: scaling every input ring of `v` by `u : SlotRing` scales
    every row of `slotMatVec A v` by `u` in every slot. -/
theorem slotMatVec_scale_right (A : Fin SPLIFF_KAPPA → Fin SPLIFF_LEAF_RINGS → SlotRing)
    (u : SlotRing) (v : Fin SPLIFF_LEAF_RINGS → SlotRing)
    (r : Fin SPLIFF_KAPPA) (s : Fin 8) :
    slotMatVec A (slotScaleVec u v) r s = slotMul s (u s) (slotMatVec A v r s) := by
  have hgen : ∀ n,
      (fun k => (sumRange n fun col =>
        if hc : col < SPLIFF_LEAF_RINGS then
          slotMul s (A r ⟨col, hc⟩ s) (slotMul s (u s) (v ⟨col, hc⟩ s)) k
        else 0) % P_LS) =
      slotMul s (u s) (fun k => (sumRange n fun col =>
        if hc : col < SPLIFF_LEAF_RINGS then
          slotMul s (A r ⟨col, hc⟩ s) (v ⟨col, hc⟩ s) k
        else 0) % P_LS) := by
    intro n
    induction n with
    | zero =>
      funext k
      change 0 % P_LS = slotMulRaw (slotRoot s.val) (u s) (fun _ => 0 % P_LS) k % P_LS
      unfold slotMulRaw
      have hcongr : (sumRange 32 fun i => if hi : i < 32 then u s ⟨i, hi⟩ * slotShift (slotRoot s.val) (fun _ => 0 % P_LS) i k.val else 0) =
                    sumRange 32 (fun _ => 0) := by
        apply sumRange_congr 32
        intro i hi
        simp only [hi, dite_true, slotShift]
        split <;> split <;> simp
      rw [hcongr, sumRange_zero_fn 32]
    | succ n ih =>
      by_cases hc : n < SPLIFF_LEAF_RINGS
      · have hstep :
            (fun k => (sumRange (n + 1) fun col =>
              if hc : col < SPLIFF_LEAF_RINGS then
                slotMul s (A r ⟨col, hc⟩ s) (slotMul s (u s) (v ⟨col, hc⟩ s)) k
              else 0) % P_LS) =
            slotAdd
              (fun k => (sumRange n fun col =>
                if hc : col < SPLIFF_LEAF_RINGS then
                  slotMul s (A r ⟨col, hc⟩ s) (slotMul s (u s) (v ⟨col, hc⟩ s)) k
                else 0) % P_LS)
              (slotMul s (A r ⟨n, hc⟩ s) (slotMul s (u s) (v ⟨n, hc⟩ s))) := by
          funext k
          simp only [sumRange_succ, hc, dite_true, slotAdd]
          rw [Nat.add_mod, Nat.mod_eq_of_lt (slotMul_lt s _ _ k)]
        have hstepR :
            (fun k => (sumRange (n + 1) fun col =>
              if hc : col < SPLIFF_LEAF_RINGS then
                slotMul s (A r ⟨col, hc⟩ s) (v ⟨col, hc⟩ s) k
              else 0) % P_LS) =
            slotAdd
              (fun k => (sumRange n fun col =>
                if hc : col < SPLIFF_LEAF_RINGS then
                  slotMul s (A r ⟨col, hc⟩ s) (v ⟨col, hc⟩ s) k
                else 0) % P_LS)
              (slotMul s (A r ⟨n, hc⟩ s) (v ⟨n, hc⟩ s)) := by
          funext k
          simp only [sumRange_succ, hc, dite_true, slotAdd]
          rw [Nat.add_mod, Nat.mod_eq_of_lt (slotMul_lt s _ _ k)]
        rw [hstep, hstepR, ih, slotMul_add_right]
        congr 1
        rw [← slotMul_assoc, slotMul_comm s (A r ⟨n, hc⟩ s) (u s), slotMul_assoc]
      · simp only [sumRange_succ, hc, dite_false, Nat.add_zero]
        exact ih
  exact hgen SPLIFF_LEAF_RINGS

/-- `R_{P_LS}` 2-transcript special soundness:
    Given two accepting terminal transcripts `(c₁, z₁)` and `(c₂, z₂)` for the
    same commitment `leaf0` and same first message `T` (`slotRecoverT`), with
    ternary challenges (`c₁ ≠ c₂`) and `‖z₁‖_∞, ‖z₂‖_∞ ≤ B`:
    1. In every row `r ∈ Fin 7` and every degree-32 NTT slot `s ∈ Fin 8`:
       `(c₁ - c₂) · leaf0_r = (A · (z₁ - z₂))_r` in `F_{P_LS}[Y]/(Y^32 - ζ_s)`
       under the real `Spliff.transform` NTT!
    2. `‖z₁ - z₂‖_∞ ≤ 2 · B`,
    3. `‖c₁ - c₂‖_∞ ≤ 2`,
    4. `c₁ - c₂` has a nonzero coefficient,
    5. The Lyubashevsky–Seiler EUROCRYPT'18 Thm 1.1 integer invertibility criterion
       `2^8 · 8^4 < P_LS` holds (`SpliffAbi.ls_parameters`). -/
theorem two_transcript_special_soundness
    (A : Fin SPLIFF_KAPPA → Fin SPLIFF_LEAF_RINGS → SlotRing)
    (leaf0 : Fin SPLIFF_KAPPA → SlotRing)
    (c₁ c₂ z₁ z₂ : Array Int) (B : Nat)
    (hc1Sz : c₁.size = SPLIFF_RING_DEG) (hc2Sz : c₂.size = SPLIFF_RING_DEG)
    (hcNe : c₁ ≠ c₂)
    (hc1Tern : ∀ i < SPLIFF_RING_DEG, c₁[i]!.natAbs ≤ 1)
    (hc2Tern : ∀ i < SPLIFF_RING_DEG, c₂[i]!.natAbs ≤ 1)
    (hz1Sz : z₁.size = SPLIFF_LEAF_SCALARS) (hz2Sz : z₂.size = SPLIFF_LEAF_SCALARS)
    (hz1Bnd : ∀ i < SPLIFF_LEAF_SCALARS, z₁[i]!.natAbs ≤ B)
    (hz2Bnd : ∀ i < SPLIFF_LEAF_SCALARS, z₂[i]!.natAbs ≤ B)
    (hSameT : slotRecoverT A leaf0 (toSlotRing (transform c₁)) (toSlotVec (transform z₁)) =
              slotRecoverT A leaf0 (toSlotRing (transform c₂)) (toSlotVec (transform z₂))) :
    (∀ (r : Fin SPLIFF_KAPPA) (s : Fin 8),
      slotMul s (toSlotRing (transform (vecSubInt c₁ c₂)) s) (leaf0 r s) =
      slotMatVec A (toSlotVec (transform (vecSubInt z₁ z₂))) r s) ∧
    (∀ i < SPLIFF_LEAF_SCALARS, (vecSubInt z₁ z₂)[i]!.natAbs ≤ 2 * B) ∧
    (∀ i < SPLIFF_RING_DEG, (vecSubInt c₁ c₂)[i]!.natAbs ≤ 2) ∧
    (∃ i < SPLIFF_RING_DEG, c₁[i]! ≠ c₂[i]!) ∧
    (2 : Nat) ^ 8 * 8 ^ 4 < P_LS := by
  have htrC : transform (vecSubInt c₁ c₂) = vecSubMod (transform c₁) (transform c₂) :=
    transform_sub_mod c₁ c₂ (hc1Sz.trans hc2Sz.symm) (by rw [hc1Sz]; decide)
  have htrZ : transform (vecSubInt z₁ z₂) = vecSubMod (transform z₁) (transform z₂) :=
    transform_sub_mod z₁ z₂ (hz1Sz.trans hz2Sz.symm) (by rw [hz1Sz]; decide)
  refine ⟨?_, ?_, ?_, ?_, ls_parameters.2.2.2.2.1⟩
  · intro r s
    rw [htrC, htrZ]
    rw [toSlotRing_vecSubMod _ _ (by rw [transform_size_eq c₁ (by rw [hc1Sz]; decide), hc1Sz]; rfl)]
    rw [toSlotVec_vecSubMod _ _ (by rw [transform_size_eq z₁ (by rw [hz1Sz]; decide), hz1Sz])]
    rw [slotMul_sub_left, slotMatVec_sub]
    funext k
    have hk := congrFun (congrFun (congrFun hSameT r) s) k
    unfold slotRecoverT slotSub at hk
    unfold slotSub
    have hltA1 : slotMatVec A (toSlotVec (transform z₁)) r s k < P_LS := Nat.mod_lt _ (by decide)
    have hltA2 : slotMatVec A (toSlotVec (transform z₂)) r s k < P_LS := Nat.mod_lt _ (by decide)
    have hltC1 : slotMul s (toSlotRing (transform c₁) s) (leaf0 r s) k < P_LS := slotMul_lt s _ _ k
    have hltC2 : slotMul s (toSlotRing (transform c₂) s) (leaf0 r s) k < P_LS := slotMul_lt s _ _ k
    rw [Nat.mod_eq_of_lt hltA1, Nat.mod_eq_of_lt hltA2,
        Nat.mod_eq_of_lt hltC1, Nat.mod_eq_of_lt hltC2] at hk ⊢
    exact (nat_sub_mod_swap_gen P_LS _ _ _ _ hltA2 hltC1 hltC2 hk).symm
  · intro i hi
    rw [getElem!_pos (vecSubInt z₁ z₂) i (by simp only [vecSubInt, Array.size_map, Array.size_range, hz1Sz]; exact hi)]
    simp only [vecSubInt, Array.getElem_map, Array.getElem_range]
    have h1 := hz1Bnd i hi
    have h2 := hz2Bnd i hi
    have htri := Int.natAbs_sub_le z₁[i]! z₂[i]!
    omega
  · intro i hi
    rw [getElem!_pos (vecSubInt c₁ c₂) i (by simp only [vecSubInt, Array.size_map, Array.size_range, hc1Sz]; exact hi)]
    simp only [vecSubInt, Array.getElem_map, Array.getElem_range]
    have h1 := hc1Tern i hi
    have h2 := hc2Tern i hi
    have htri := Int.natAbs_sub_le c₁[i]! c₂[i]!
    omega
  · apply Classical.byContradiction
    intro hno
    apply hcNe
    apply Array.ext (hc1Sz.trans hc2Sz.symm)
    intro i hi1 hi2
    have hi : i < SPLIFF_RING_DEG := by omega
    apply Classical.byContradiction
    intro hne
    apply hno
    refine ⟨i, hi, ?_⟩
    rw [getElem!_pos c₁ i hi1, getElem!_pos c₂ i hi2]
    exact hne

/-- Constructive witness extraction from two accepting transcripts:
    given a slot-inverse witness `invDiff` satisfying `invDiff · (c₁ - c₂) = 1`
    in every degree-32 NTT slot, the extracted vector
    `x̂ = invDiff · (z₁ - z₂)` opens the commitment `leaf0` identically under `A`. -/
theorem special_sound_extract_opening
    (A : Fin SPLIFF_KAPPA → Fin SPLIFF_LEAF_RINGS → SlotRing)
    (leaf0 : Fin SPLIFF_KAPPA → SlotRing)
    (c₁ c₂ z₁ z₂ : Array Int) (B : Nat) (invDiff : SlotRing)
    (hc1Sz : c₁.size = SPLIFF_RING_DEG) (hc2Sz : c₂.size = SPLIFF_RING_DEG)
    (hcNe : c₁ ≠ c₂)
    (hc1Tern : ∀ i < SPLIFF_RING_DEG, c₁[i]!.natAbs ≤ 1)
    (hc2Tern : ∀ i < SPLIFF_RING_DEG, c₂[i]!.natAbs ≤ 1)
    (hz1Sz : z₁.size = SPLIFF_LEAF_SCALARS) (hz2Sz : z₂.size = SPLIFF_LEAF_SCALARS)
    (hz1Bnd : ∀ i < SPLIFF_LEAF_SCALARS, z₁[i]!.natAbs ≤ B)
    (hz2Bnd : ∀ i < SPLIFF_LEAF_SCALARS, z₂[i]!.natAbs ≤ B)
    (hSameT : slotRecoverT A leaf0 (toSlotRing (transform c₁)) (toSlotVec (transform z₁)) =
              slotRecoverT A leaf0 (toSlotRing (transform c₂)) (toSlotVec (transform z₂)))
    (hInv : ∀ s : Fin 8, slotMul s (invDiff s) (toSlotRing (transform (vecSubInt c₁ c₂)) s) = slotOne) :
    let extracted := slotScaleVec invDiff (toSlotVec (transform (vecSubInt z₁ z₂)))
    (∀ (r : Fin SPLIFF_KAPPA) (s : Fin 8), slotMatVec A extracted r s = slotReduce (leaf0 r s)) ∧
    (∀ i < SPLIFF_LEAF_SCALARS, (vecSubInt z₁ z₂)[i]!.natAbs ≤ 2 * B) ∧
    (∀ i < SPLIFF_RING_DEG, (vecSubInt c₁ c₂)[i]!.natAbs ≤ 2) ∧
    (∃ i < SPLIFF_RING_DEG, c₁[i]! ≠ c₂[i]!) := by
  intro extracted
  obtain ⟨hRel, hZBnd, hCBnd, hDiff, _⟩ :=
    two_transcript_special_soundness A leaf0 c₁ c₂ z₁ z₂ B
      hc1Sz hc2Sz hcNe hc1Tern hc2Tern hz1Sz hz2Sz hz1Bnd hz2Bnd hSameT
  refine ⟨?_, hZBnd, hCBnd, hDiff⟩
  intro r s
  rw [slotMatVec_scale_right, ← hRel r s, ← slotMul_assoc, hInv s, slotMul_one_left]

/-! ## 4. Kernel-Checked Non-Vacuity Examples (Discharging Every Premise) -/

/-- Symbolic spike array `[val, 0, …, 0]` of length `n`, avoiding `Array.replicate`
    unfolding inside kernel reduction. -/
private def spikeArray (n : Nat) (val : Int) : Array Int :=
  Array.ofFn fun i : Fin n => if i.val = 0 then val else 0

private theorem spikeArray_size (n : Nat) (val : Int) : (spikeArray n val).size = n :=
  Array.size_ofFn

private theorem spikeArray_getElem (n : Nat) (val : Int) (i : Nat) (hi : i < (spikeArray n val).size) :
    (spikeArray n val)[i] = if i = 0 then val else 0 := by
  simp only [spikeArray, Array.getElem_ofFn]

private theorem spikeArray_getElem! (n : Nat) (val : Int) (i : Nat) (hi : i < n) :
    (spikeArray n val)[i]! = if i = 0 then val else 0 := by
  rw [getElem!_pos (spikeArray n val) i (by rw [spikeArray_size]; exact hi), spikeArray_getElem]

/-- Constant polynomial `[val, 0, …, 0]` of length `SPLIFF_RING_DEG` (256). -/
private def constPoly256 (val : Int) : Array Int := spikeArray SPLIFF_RING_DEG val

/-- Constant `v` in NTT-slot representation: `(v % P_LS, 0, …, 0)` in every slot. -/
private def slotConst (v : Nat) : SlotPoly := fun i => if i.val = 0 then v % P_LS else 0

private theorem butterflies_spread (t x : Array Nat) (h v : Nat)
    (hh : h = 1 ∨ h = 2 ∨ h = 4) (hv : v < P_LS)
    (hx : ∀ i < 256, x[i]! = if i % 32 = 0 ∧ i < 32 * h then v else 0) :
    ∀ i < 256, (butterflies t h x)[i]! = if i % 32 = 0 ∧ i < 64 * h then v else 0 := by
  intro i hi
  rw [butterflies_get t x h i hi]
  dsimp only
  obtain ⟨hBaseLt, hHalfLt⟩ := butterfly_base_lt h i hh hi
  have hHalfZero : x[i / (64 * h) * (64 * h) + i % (32 * h) + 32 * h]! = 0 := by
    rw [hx _ hHalfLt]
    have hge : ¬ (i / (64 * h) * (64 * h) + i % (32 * h) + 32 * h < 32 * h) := by omega
    simp [hge]
  rw [hHalfZero, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.sub_zero]
  have hBaseEq : x[i / (64 * h) * (64 * h) + i % (32 * h)]! =
                 if i % 32 = 0 ∧ i < 64 * h then v else 0 := by
    rw [hx _ hBaseLt]
    have hiff : ((i / (64 * h) * (64 * h) + i % (32 * h)) % 32 = 0 ∧
                 i / (64 * h) * (64 * h) + i % (32 * h) < 32 * h) ↔
                (i % 32 = 0 ∧ i < 64 * h) := by
      rcases hh with rfl | rfl | rfl <;> omega
    simp [hiff]
  rw [hBaseEq]
  split
  · split <;> simp [Nat.mod_eq_of_lt hv]
  · split
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hv]
    · simp

private theorem reverse3_eq_zero_iff (n : Nat) (hn : n < 8) : reverse3 n = 0 ↔ n = 0 := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem vecSubInt_spike (n : Nat) (a b : Int) :
    vecSubInt (spikeArray n a) (spikeArray n b) = spikeArray n (a - b) := by
  apply Array.ext
  · simp only [vecSubInt, Array.size_map, Array.size_range, spikeArray_size]
  · intro i hi1 hi2
    have hi : i < n := by
      simpa only [vecSubInt, Array.size_map, Array.size_range, spikeArray_size] using hi1
    simp only [vecSubInt, Array.getElem_map, Array.getElem_range]
    rw [spikeArray_getElem! n a i hi, spikeArray_getElem! n b i hi, spikeArray_getElem n (a - b) i hi2]
    by_cases h0 : i = 0
    · simp only [h0, ite_true]
    · simp only [h0, ite_false, Int.sub_self]

private theorem ntt_constPoly_2 :
    toSlotRing (transform (vecSubInt (constPoly256 1) (constPoly256 (-1)))) =
    fun _ => slotConst 2 := by
  have hsub : vecSubInt (constPoly256 1) (constPoly256 (-1)) = constPoly256 2 :=
    vecSubInt_spike SPLIFF_RING_DEG 1 (-1)
  rw [hsub]
  have hszC : (constPoly256 2).size = 256 := by
    rw [constPoly256, spikeArray_size]; rfl
  have hntt : ∀ i < 256, (ntt ((constPoly256 2).map residue))[i]! = if i % 32 = 0 then 2 else 0 := by
    rw [ntt_forward _ (by simp only [Array.size_map, hszC])]
    dsimp only
    have hfull : ∀ (tbl : Array Nat), tbl[0]! = 1 →
        ∀ i < 256,
          (butterflies tbl 4 (butterflies tbl 2 (butterflies tbl 1
            ((Array.range 256).map fun j =>
              ((constPoly256 2).map residue)[reverse3 (j / 32) * 32 + j % 32]! *
                tbl[reverse3 (j / 32)]! % P_LS))))[i]! =
          if i % 32 = 0 then 2 else 0 := by
      intro tbl htbl0
      have h0 : ∀ i < 256,
          ((Array.range 256).map fun j =>
            ((constPoly256 2).map residue)[reverse3 (j / 32) * 32 + j % 32]! *
              tbl[reverse3 (j / 32)]! % P_LS)[i]! =
          if i % 32 = 0 ∧ i < 32 * 1 then 2 else 0 := by
        intro i hi
        rw [getElem!_pos _ i (by simp only [Array.size_map, Array.size_range]; exact hi)]
        simp only [Array.getElem_map, Array.getElem_range]
        have hrev : reverse3 (i / 32) < 8 := by unfold reverse3; omega
        have hidx : reverse3 (i / 32) * 32 + i % 32 < 256 := by omega
        rw [getElem!_pos ((constPoly256 2).map residue) _ (by simp only [Array.size_map, hszC]; exact hidx),
            Array.getElem_map, ← getElem!_pos (constPoly256 2) _ (by rw [hszC]; exact hidx)]
        dsimp only [constPoly256]
        rw [spikeArray_getElem! SPLIFF_RING_DEG 2 _ hidx]
        by_cases hi0 : i = 0
        · subst hi0
          have hrev0 : reverse3 0 = 0 := rfl
          rw [hrev0, htbl0]
          decide
        · have hnzIdx : reverse3 (i / 32) * 32 + i % 32 ≠ 0 := by
            intro hz
            have hr0 : reverse3 (i / 32) = 0 := by omega
            have hm0 : i % 32 = 0 := by omega
            have hd0 : i / 32 = 0 := (reverse3_eq_zero_iff (i / 32) (by omega)).mp hr0
            omega
          have hcond : ¬ (i % 32 = 0 ∧ i < 32 * 1) := by omega
          simp only [hnzIdx, ite_false, hcond]
          rw [show residue 0 = 0 by decide, Nat.zero_mul, Nat.zero_mod]
      have h1 := butterflies_spread tbl _ 1 2 (.inl rfl) (by decide) h0
      have h2 := butterflies_spread tbl _ 2 2 (.inr (.inl rfl)) (by decide) h1
      have h3 := butterflies_spread tbl _ 4 2 (.inr (.inr rfl)) (by decide) h2
      intro i hi
      simpa [hi] using h3 i hi
    exact hfull _ (by rfl)
  funext s i
  unfold toSlotRing slotConst
  have hidx : 32 * s.val + i.val < 256 := by have := s.isLt; have := i.isLt; omega
  have htr : (transform (constPoly256 2))[32 * s.val + i.val]! =
             (ntt ((constPoly256 2).map residue))[32 * s.val + i.val]! := by
    unfold transform
    have h := flatMap_range_getElem! (256 / 256)
      (fun j => ntt (((constPoly256 2).extract (256 * j) (256 * j + 256)).map residue))
      (32 * s.val + i.val)
      (fun k hk => ntt_size_256 _ (by simp only [Array.size_map, Array.size_extract, hszC]; omega))
      (by omega)
    rw [hszC]
    have hdiv : (32 * s.val + i.val) / 256 = 0 := by omega
    have hmod : (32 * s.val + i.val) % 256 = 32 * s.val + i.val := by omega
    have hex : (constPoly256 2).extract 0 256 = constPoly256 2 := by
      apply Array.ext
      · simp only [Array.size_extract, hszC]; decide
      · intro j hj1 _; simp only [Array.getElem_extract, Nat.zero_add]
    simpa [hdiv, hmod, hex] using h
  rw [htr, hntt _ hidx]
  have hmod : (32 * s.val + i.val) % 32 = i.val := by have := i.isLt; omega
  rw [hmod]
  by_cases hi0 : i.val = 0 <;> simp [hi0]

/-- Exact multiplicative inverse of `2` modulo `P_LS` (`2 * 1073741625 = P_LS + 1`). -/
private def invTwoSlotRing : SlotRing := fun _ => slotConst ((P_LS + 1) / 2)

private theorem invTwo_mul_two :
    ∀ s : Fin 8, slotMul s (invTwoSlotRing s)
      (toSlotRing (transform (vecSubInt (constPoly256 1) (constPoly256 (-1)))) s) = slotOne := by
  rw [ntt_constPoly_2]
  intro s
  funext k
  unfold slotMul slotMulRaw invTwoSlotRing slotConst slotOne
  have hsplit :
      (sumRange 32 fun i =>
        if hi : i < 32 then
          (if i = 0 then (P_LS + 1) / 2 % P_LS else 0) *
          slotShift (slotRoot s.val) (fun j => if j.val = 0 then 2 % P_LS else 0) i k.val
        else 0) =
      (sumRange 1 fun i =>
        if hi : i < 32 then
          (if i = 0 then (P_LS + 1) / 2 % P_LS else 0) *
          slotShift (slotRoot s.val) (fun j => if j.val = 0 then 2 % P_LS else 0) i k.val
        else 0) +
      (sumRange 31 fun i =>
        if hi : 1 + i < 32 then
          (if 1 + i = 0 then (P_LS + 1) / 2 % P_LS else 0) *
          slotShift (slotRoot s.val) (fun j => if j.val = 0 then 2 % P_LS else 0) (1 + i) k.val
        else 0) :=
    sumRange_split 1 31 (fun i =>
      if hi : i < 32 then
        (if i = 0 then (P_LS + 1) / 2 % P_LS else 0) *
        slotShift (slotRoot s.val) (fun j => if j.val = 0 then 2 % P_LS else 0) i k.val
      else 0)
  rw [hsplit]
  have hrest : sumRange 31 (fun i =>
      if hi : 1 + i < 32 then
        (if 1 + i = 0 then (P_LS + 1) / 2 % P_LS else 0) *
        slotShift (slotRoot s.val) (fun j => if j.val = 0 then 2 % P_LS else 0) (1 + i) k.val
      else 0) = 0 := by
    have hEq := sumRange_congr 31
      (fun i => if hi : 1 + i < 32 then
        (if 1 + i = 0 then (P_LS + 1) / 2 % P_LS else 0) *
        slotShift (slotRoot s.val) (fun j => if j.val = 0 then 2 % P_LS else 0) (1 + i) k.val
      else 0)
      (fun _ => 0)
      (fun i hi => by
        have hlt : 1 + i < 32 := by omega
        have hne : 1 + i ≠ 0 := by omega
        simp only [hlt, dite_true, hne, ite_false, Nat.zero_mul])
    exact hEq.trans (sumRange_zero_fn 31)
  rw [hrest, Nat.add_zero]
  simp only [sumRange_succ, sumRange_zero, Nat.zero_add, show (0 : Nat) < 32 by decide,
    dite_true, ite_true, slotShift, Nat.zero_le, Nat.sub_zero, k.isLt]
  by_cases hk0 : k.val = 0
  · simp only [hk0, ite_true]; decide
  · simp [hk0]

/-- Concrete kernel-checked non-vacuity witness discharging every premise of
    `special_sound_extract_opening` and `two_transcript_special_soundness`:
    `A` is the identity projection on column 0, `leaf0` is the constant-`1` vector,
    `c₁ = +1`, `c₂ = -1`, `z₁ = +1`, `z₂ = -1`, `T = 0`, and extraction recovers
    `slotMatVec A extracted = leaf0` identically. -/
theorem special_sound_nonvacuity_example :
    let A : Fin SPLIFF_KAPPA → Fin SPLIFF_LEAF_RINGS → SlotRing :=
      fun _ col _ => if col.val = 0 then slotOne else slotZero
    let leaf0 : Fin SPLIFF_KAPPA → SlotRing := fun _ _ => slotOne
    let c₁ := constPoly256 1
    let c₂ := constPoly256 (-1)
    let z₁ := spikeArray SPLIFF_LEAF_SCALARS 1
    let z₂ := spikeArray SPLIFF_LEAF_SCALARS (-1)
    let extracted := slotScaleVec invTwoSlotRing (toSlotVec (transform (vecSubInt z₁ z₂)))
    (∀ (r : Fin SPLIFF_KAPPA) (s : Fin 8), slotMatVec A extracted r s = slotReduce (leaf0 r s)) ∧
    (∀ i < SPLIFF_LEAF_SCALARS, (vecSubInt z₁ z₂)[i]!.natAbs ≤ 2) ∧
    (∃ i < SPLIFF_RING_DEG, c₁[i]! ≠ c₂[i]!) := by
  intro A leaf0 c₁ c₂ z₁ z₂ extracted
  let col0 : Fin SPLIFF_LEAF_RINGS := ⟨0, by decide⟩
  have htrChunk : ∀ (v : Int),
      toSlotVec (transform (spikeArray SPLIFF_LEAF_SCALARS v)) col0 =
      toSlotRing (transform (constPoly256 v)) := by
    intro v
    funext s i
    unfold toSlotVec toSlotRing
    have hidx : 32 * s.val + i.val < 256 := by have := s.isLt; have := i.isLt; omega
    have hszZ : (spikeArray SPLIFF_LEAF_SCALARS v).size = 4096 := by
      rw [spikeArray_size]; decide
    have hszC : (constPoly256 v).size = 256 := by
      rw [constPoly256, spikeArray_size]; decide
    have h1 : (transform (spikeArray SPLIFF_LEAF_SCALARS v))[32 * s.val + i.val]! =
              (ntt (((spikeArray SPLIFF_LEAF_SCALARS v).extract 0 256).map residue))[32 * s.val + i.val]! := by
      unfold transform
      have h := flatMap_range_getElem! (4096 / 256)
        (fun j => ntt (((spikeArray SPLIFF_LEAF_SCALARS v).extract (256 * j) (256 * j + 256)).map residue))
        (32 * s.val + i.val)
        (fun k hk => ntt_size_256 _ (by simp only [Array.size_map, Array.size_extract, hszZ]; omega))
        (by omega)
      rw [hszZ]
      have hdiv : (32 * s.val + i.val) / 256 = 0 := by omega
      have hmod : (32 * s.val + i.val) % 256 = 32 * s.val + i.val := by omega
      simpa [hdiv, hmod] using h
    have h2 : (transform (constPoly256 v))[32 * s.val + i.val]! =
              (ntt (((constPoly256 v).extract 0 256).map residue))[32 * s.val + i.val]! := by
      unfold transform
      have h := flatMap_range_getElem! (256 / 256)
        (fun j => ntt (((constPoly256 v).extract (256 * j) (256 * j + 256)).map residue))
        (32 * s.val + i.val)
        (fun k hk => ntt_size_256 _ (by simp only [Array.size_map, Array.size_extract, hszC]; omega))
        (by omega)
      rw [hszC]
      have hdiv : (32 * s.val + i.val) / 256 = 0 := by omega
      have hmod : (32 * s.val + i.val) % 256 = 32 * s.val + i.val := by omega
      simpa [hdiv, hmod] using h
    have hexEq : (spikeArray SPLIFF_LEAF_SCALARS v).extract 0 256 =
                 (constPoly256 v).extract 0 256 := by
      apply Array.ext
      · simp only [Array.size_extract, hszZ, hszC]; decide
      · intro j hj1 _
        have hj : j < 256 := by simp only [Array.size_extract, hszZ] at hj1; omega
        simp only [Array.getElem_extract, Nat.zero_add, constPoly256]
        rw [spikeArray_getElem SPLIFF_LEAF_SCALARS v j (by rw [hszZ]; omega),
            spikeArray_getElem SPLIFF_RING_DEG v j (by rw [spikeArray_size]; exact hj)]
    simp only [col0, Nat.mul_zero, Nat.zero_add]
    rw [h1, h2, hexEq]
  have hMatEq : ∀ (v : Fin SPLIFF_LEAF_RINGS → SlotRing) (r : Fin SPLIFF_KAPPA) (s : Fin 8),
      slotMatVec A v r s = slotReduce (v col0 s) := by
    intro v r s
    funext k
    unfold slotMatVec slotReduce
    have hsplit :
        (sumRange SPLIFF_LEAF_RINGS fun col =>
          if hc : col < SPLIFF_LEAF_RINGS then slotMul s (A r ⟨col, hc⟩ s) (v ⟨col, hc⟩ s) k else 0) =
        (sumRange 1 fun col =>
          if hc : col < SPLIFF_LEAF_RINGS then slotMul s (A r ⟨col, hc⟩ s) (v ⟨col, hc⟩ s) k else 0) +
        (sumRange 15 fun col =>
          if hc : 1 + col < SPLIFF_LEAF_RINGS then slotMul s (A r ⟨1 + col, hc⟩ s) (v ⟨1 + col, hc⟩ s) k else 0) :=
      sumRange_split 1 15 (fun col =>
        if hc : col < SPLIFF_LEAF_RINGS then slotMul s (A r ⟨col, hc⟩ s) (v ⟨col, hc⟩ s) k else 0)
    rw [hsplit]
    have h0 : sumRange 1 (fun col =>
        if hc : col < SPLIFF_LEAF_RINGS then slotMul s (A r ⟨col, hc⟩ s) (v ⟨col, hc⟩ s) k else 0) =
        slotReduce (v col0 s) k := by
      simp only [sumRange_succ, sumRange_zero, Nat.zero_add,
        show (0 : Nat) < SPLIFF_LEAF_RINGS by decide, dite_true]
      have hA0 : A r col0 s = slotOne := rfl
      change slotMul s (A r col0 s) (v col0 s) k = _
      rw [hA0, slotMul_one_left]
    have hrest : sumRange 15 (fun col =>
        if hc : 1 + col < SPLIFF_LEAF_RINGS then
          slotMul s (A r ⟨1 + col, hc⟩ s) (v ⟨1 + col, hc⟩ s) k
        else 0) = 0 := by
      have hEq15 := sumRange_congr 15
        (fun col => if hc : 1 + col < SPLIFF_LEAF_RINGS then
          slotMul s (A r ⟨1 + col, hc⟩ s) (v ⟨1 + col, hc⟩ s) k else 0)
        (fun _ => 0)
        (fun col hcol => by
          have hlt : 1 + col < SPLIFF_LEAF_RINGS := by simp only [SPLIFF_LEAF_RINGS]; omega
          simp only [hlt, dite_true]
          have hAz : A r ⟨1 + col, hlt⟩ s = slotZero := by simp [A]
          rw [hAz]
          unfold slotMul slotMulRaw slotZero
          have hEq32 := sumRange_congr 32
            (fun i => if hi : i < 32 then 0 * slotShift (slotRoot s.val) (v ⟨1 + col, hlt⟩ s) i k.val else 0)
            (fun _ => 0)
            (fun i hi => by simp [hi])
          rw [hEq32, sumRange_zero_fn 32]; decide)
      exact hEq15.trans (sumRange_zero_fn 15)
    rw [h0, hrest, Nat.add_zero]
    simp [slotReduce]
  have hSameT :
      slotRecoverT A leaf0 (toSlotRing (transform c₁)) (toSlotVec (transform z₁)) =
      slotRecoverT A leaf0 (toSlotRing (transform c₂)) (toSlotVec (transform z₂)) := by
    funext r s k
    unfold slotRecoverT
    rw [hMatEq, hMatEq, htrChunk 1, htrChunk (-1)]
    have hleaf : leaf0 r s = slotOne := rfl
    rw [hleaf, slotMul_comm, slotMul_one_left, slotMul_comm s _ slotOne, slotMul_one_left]
    simp only [slotSub, slotReduce, Nat.mod_mod]
    have hself : ∀ x : Nat, (x % P_LS + P_LS - x % P_LS) % P_LS = 0 := fun x => by
      have := Nat.mod_lt x (by decide : 0 < P_LS)
      have heq : x % P_LS + P_LS - x % P_LS = P_LS := by omega
      rw [heq]; exact Nat.mod_self P_LS
    rw [hself, hself]
  have hExt := special_sound_extract_opening A leaf0 c₁ c₂ z₁ z₂ 1 invTwoSlotRing
    (spikeArray_size SPLIFF_RING_DEG 1)
    (spikeArray_size SPLIFF_RING_DEG (-1))
    (by
      intro heq
      have h0 := congrArg (fun a => a[0]!) heq
      dsimp only [c₁, c₂, constPoly256] at h0
      rw [spikeArray_getElem! SPLIFF_RING_DEG 1 0 (by decide),
          spikeArray_getElem! SPLIFF_RING_DEG (-1) 0 (by decide)] at h0
      simp at h0)
    (fun i hi => by
      dsimp only [c₁, constPoly256]
      rw [spikeArray_getElem! SPLIFF_RING_DEG 1 i hi]
      split <;> decide)
    (fun i hi => by
      dsimp only [c₂, constPoly256]
      rw [spikeArray_getElem! SPLIFF_RING_DEG (-1) i hi]
      split <;> decide)
    (spikeArray_size SPLIFF_LEAF_SCALARS 1)
    (spikeArray_size SPLIFF_LEAF_SCALARS (-1))
    (fun i hi => by
      rw [spikeArray_getElem! SPLIFF_LEAF_SCALARS 1 i hi]
      split <;> decide)
    (fun i hi => by
      rw [spikeArray_getElem! SPLIFF_LEAF_SCALARS (-1) i hi]
      split <;> decide)
    hSameT invTwo_mul_two
  exact ⟨hExt.1, hExt.2.1, hExt.2.2.2⟩

/-- Concrete kernel-checked non-vacuity witness discharging `boundary_defect_zero_iff`,
    `checkPublicWiring_iff`, `boundary_eqs_annihilate_horner_fp3`, and
    `terminal_column_pins_statement_digest` on a 2-block chained trace. -/
theorem public_wiring_nonvacuity_example :
    let ports : Array Nat := (Array.range 256).map (fun i => SPLIFF_M + i)
    let idCompress : ShaState → ShaBlock → ShaState := fun st _ => st
    let initBytes := stateToBytes initialShaState
    let stmt : SpliffStatement :=
      { action := ACT_SHIELD_TRANSFER, asset := 0, branch := 0,
        domain := initBytes, anchor := initBytes, nf0 := initBytes,
        nf1 := initBytes, cm0 := initBytes, cm1 := initBytes,
        policyCommit := initBytes }
    let sched : ScheduleSpec :=
      { activeCols := 2, activeBound := by decide,
        isMsgStart := fun k => k == 0,
        colDomain := 1, colNf0 := 1, colNf1 := 1, colCm0 := 1, colCm1 := 1, colPolicy := 1 }
    let tr : BitTrace :=
      { w := fun _ b => sha256InitialBit b,
        v := fun _ b => sha256InitialBit b }
    checkPublicWiring ports stmt sched tr = true ∧
    boundaryDefect (boundaryEqList ports stmt sched tr) = 0 ∧
    stateToBytes (multiBlockFold idCompress initialShaState [fun _ => 0, fun _ => 0]) =
      statementHash stmt .domain := by
  intro ports idCompress initBytes stmt sched tr
  have hPorts : ∀ b < 256, digestBit ports tr 0 b = sha256InitialBit b ∧
                           digestBit ports tr 1 b = sha256InitialBit b := by
    intro b hb
    unfold digestBit portWire
    rw [getElem!_pos ports b (by simp only [ports, Array.size_map, Array.size_range]; exact hb)]
    simp only [ports, Array.getElem_map, Array.getElem_range]
    have hge : ¬ (SPLIFF_M + b < SPLIFF_M) := by omega
    simp only [hge, ite_false, tr, Nat.add_sub_cancel_left, and_self]
  have hHash : ∀ b < 256, hashBit initBytes b = sha256InitialBit b := by
    intro b hb
    have hword : beWord (stateToBytes initialShaState) (4 * (b / 32)) =
                 Sha256.initial[b / 32]!.toNat := by
      have h8 : b / 32 = 0 ∨ b / 32 = 1 ∨ b / 32 = 2 ∨ b / 32 = 3 ∨
                b / 32 = 4 ∨ b / 32 = 5 ∨ b / 32 = 6 ∨ b / 32 = 7 := by omega
      rcases h8 with h | h | h | h | h | h | h | h <;> rw [h] <;> decide +kernel
    change Int.ofNat ((beWord (stateToBytes initialShaState) (4 * (b / 32)) >>> (b % 32)) % 2) =
           Int.ofNat ((Sha256.initial[b / 32]!.toNat >>> (b % 32)) % 2)
    rw [hword]
  have hWiring : BoundaryEqs ports stmt sched tr := by
    refine ⟨?_, ?_, ?_⟩
    · intro k _ _ b _; rfl
    · intro k hk _ b hb
      have hk0 : k = 0 := by simp only [sched] at hk; omega
      subst hk0
      exact (hPorts b hb).1.symm
    · intro f b hb
      have hcol : sched.terminalCol f = 1 := by cases f <;> rfl
      have hfld : statementHash stmt f = initBytes := by cases f <;> rfl
      rw [hcol, hfld, (hPorts b hb).2, hHash b hb]
  refine ⟨(checkPublicWiring_iff ports stmt sched tr).mpr hWiring,
          (boundary_defect_zero_iff ports stmt sched tr).mpr hWiring, ?_⟩
  apply terminal_column_pins_statement_digest ports stmt sched tr idCompress .domain 0
    [fun _ => 0, fun _ => 0] (by simp) (by decide) rfl
    (by simp [statementHash, stmt, initBytes, stateToBytes, ByteArray.size])
    hWiring rfl (fun j hj1 hj2 => by
      have hj : j = 1 := by simp at hj2; omega
      rw [hj]; rfl)
  intro j hj st hst b hb
  have h1 : j = 0 ∨ j = 1 := by simp at hj; omega
  have hstEq : stateBits st b = sha256InitialBit b := by
    have := hst b hb
    simpa [ivBit, tr] using this.symm
  rcases h1 with rfl | rfl
  · exact (hPorts b hb).1.trans hstEq.symm
  · exact (hPorts b hb).2.trans hstEq.symm

end Smashies.PublicWiringBridge
