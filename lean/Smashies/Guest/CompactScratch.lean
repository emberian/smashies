-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Guest.SpliffPages
import Smashies.Guest.SpliffVerifierAsm
import Smashies.Spliff.SpliffCone
import Smashies.System.ProgramProofs

/-!
Compact guest allocation. The equality results isolate the expansion
schedule and a separate, conditional sparse reverse pass.
-/
namespace Smashies.CompactScratch
open Spliff SpliffAbi

def COMPACT_WORKSPACE_LEN := Layout.WORKSPACE_LEN
def COMPACT_SCRATCH_LEN := SpliffPages.scratchLen
def solanaRentExemptLamports (bytes : Nat) := (bytes + 128) * (2 * 3480)

theorem compact_scratch_rent_strictly_below_0_30_sol :
    COMPACT_WORKSPACE_LEN = 2048 ∧ SpliffPages.proofOff = 96 ∧
    SpliffPages.proofLen = 40520 ∧ COMPACT_SCRATCH_LEN = 42664 ∧
    solanaRentExemptLamports COMPACT_SCRATCH_LEN = 297832320 ∧
    solanaRentExemptLamports COMPACT_SCRATCH_LEN < 300000000 ∧
    solanaRentExemptLamports 1638680 = 11406103680 ∧
    38 * solanaRentExemptLamports COMPACT_SCRATCH_LEN <
      solanaRentExemptLamports 1638680 ∧
    382 * solanaRentExemptLamports COMPACT_SCRATCH_LEN <
      10 * solanaRentExemptLamports 1638680 := by decide

/-- For half-open regions in one address space, compare *each* end with
every subsequent base. Heap and account offsets have separate origins. -/
def LayoutFits (limit : Nat) (regions : List (Nat × Nat)) : Prop :=
  (∀ r ∈ regions, r.1 + r.2 ≤ limit) ∧
  regions.Pairwise (fun r s => r.1 + r.2 ≤ s.1)

def nttBytes := (SPLIFF_LEAF_RINGS + 1) * SPLIFF_RING_DEG * 4
def windowBytes := 2 * SPLIFF_RING_DEG * 4
def recoveredBytes := SPLIFF_NSIS * 4
def rsBytes := 15 * 24

theorem compact_stage1_memory :
    LayoutFits COMPACT_WORKSPACE_LEN [(0,32),(32,rsBytes),(392,24),(416,12*24)] ∧
    LayoutFits Sbpf.HEAP_SIZE [(0,2048),(2048,(64+64+8)*24),(8208,64),
      (9216,128*24),(12288,16*8),(13312,128*48),(20480,257*24)] ∧
    13312 + 2 * SPLIFF_NSIS * 4 = 27648 := by
  simp [LayoutFits, COMPACT_WORKSPACE_LEN, Layout.WORKSPACE_LEN, rsBytes, Sbpf.HEAP_SIZE,
    SPLIFF_NSIS, SPLIFF_KAPPA, SPLIFF_RING_DEG]

/-- Root input lengths include all scheduled padding. Only the last
    commitment in each reduction has to fit a single data block. -/
theorem commitment_byte_budget :
    let capacity := SPLIFF_BLK_DATA_RINGS * SPLIFF_RING_DEG
    let layer := fun n => ((n+capacity-1)/capacity) * SPLIFF_NSIS * SPLIFF_PB_DIGITS
    let a := layer ((SPLIFF_K*SPLIFF_M+2)/3)
    let b := layer a
    let c := layer b
    let metadata := 5*SPLIFF_K*(SPLIFF_K+1)/2 + SPLIFF_K*(3*SPLIFF_BIN1_ROWS+48)
    SPLIFF_Z_MAX = 16256 ∧ SPLIFF_K*SPLIFF_TAU = 1792 ∧
    a = 315392 ∧ b = 71680 ∧ capacity < b ∧ c + 32*48 = 30208 ∧ c + 32*48 ≤ capacity ∧
    metadata = 145728 ∧ layer metadata = 43008 ∧ layer metadata ≤ capacity ∧
    let z := 4*SPLIFF_M*SPLIFF_TAU + 3*(SPLIFF_BIN1_ROWS+1) + 36*48
    z = 1837507 ∧ layer z = 415744 ∧ layer (layer z) = 100352 ∧
    layer (layer (layer z)) = 28672 ∧ layer (layer (layer z)) ≤ capacity ∧
    Wire.rootBytes = 6944 ∧ Wire.size = 40520 := by decide

theorem compact_stage2_memory_disjoint_in_32k_heap_and_2k_work :
    LayoutFits 32768 [(0,2048),(2048,2048),(4096,1024),(5120,1024),(6144,1024),
      (8192,3072),(12288,128),(13312,nttBytes),(30720,windowBytes)] ∧
    LayoutFits COMPACT_WORKSPACE_LEN [(0,32)] ∧
    13312 + nttBytes = 30720 ∧ 30720 + windowBytes = 32768 ∧
    recoveredBytes = 1024 + 3*2048 ∧ recoveredBytes = 7168 := by
  simp [LayoutFits, nttBytes, windowBytes, recoveredBytes, COMPACT_WORKSPACE_LEN, Layout.WORKSPACE_LEN,
    SPLIFF_LEAF_RINGS, SPLIFF_RING_DEG, SPLIFF_NSIS, SPLIFF_KAPPA]

/-! Stage 2. Index the convolution exactly as expandFn and macFn do.
The NTT input is immutable across rank rows. Each continuation must rebuild
it from the sealed proof. Decode leaf coefficients directly from that proof. -/

abbrev Column := Fin (SPLIFF_LEAF_RINGS + 1)
abbrev Window := Array UInt32

def signedCoeff (c v : Array Nat) (col : Column) (i : Nat) : Nat :=
  if col.val == SPLIFF_LEAF_RINGS then (P_LS - c[i]!) % P_LS
  else v[col.val * SPLIFF_RING_DEG + i]!

theorem signedCoeff_columns (c v : Array Nat) (i : Nat) :
    signedCoeff c v ⟨16,by decide⟩ i = (P_LS - c[i]!) % P_LS ∧
    ∀ j : Fin 16, signedCoeff c v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ i = v[256 * j.val + i]! := by
  refine ⟨rfl, ?_⟩
  intro j
  have h : (j.val == SPLIFF_LEAF_RINGS) = false :=
    beq_eq_false_iff_ne.mpr (Nat.ne_of_lt j.isLt)
  simp [signedCoeff, h, SPLIFF_RING_DEG, Nat.mul_comm]

def expandOneRing (c v : Array Nat) (col : Column) : Window :=
  Array.ofFn fun k : Fin (2 * SPLIFF_RING_DEG) =>
    let slot := k.val / 64
    let i := slot * 32 + k.val % 32
    let x := signedCoeff c v col i
    (if k.val % 64 < 32 then slotRoot slot * x % P_LS else x).toUInt32

/-- Every wrapped and unwrapped word of the single-column window. -/
theorem expandOneRing_words (c v : Array Nat) (col : Column)
    (s j : Nat) (hs : s < SPLIFF_SLOT_COUNT) (hj : j < SPLIFF_SLOT_DEG) :
    let x := signedCoeff c v col (s * 32 + j)
    (expandOneRing c v col)[s * 64 + j]! = (slotRoot s * x % P_LS).toUInt32 ∧
    (expandOneRing c v col)[s * 64 + 32 + j]! = x.toUInt32 := by
  simp only [SPLIFF_SLOT_COUNT, SPLIFF_SLOT_DEG] at hs hj
  dsimp only [expandOneRing]
  rw [getElem!_pos _ _ (by simp only [Array.size_ofFn, SPLIFF_RING_DEG]; omega),
      getElem!_pos _ _ (by simp only [Array.size_ofFn, SPLIFF_RING_DEG]; omega),
      Array.getElem_ofFn, Array.getElem_ofFn]
  simp only [show (s*64+j)/64 = s by omega, show (s*64+32+j)/64 = s by omega,
    show (s*64+j)%32 = j by omega, show (s*64+32+j)%32 = j by omega,
    ite_eq_left (show (s*64+j)%64 < 32 by omega),
    ite_eq_right (show ¬(s*64+32+j)%64 < 32 by omega), and_self]

theorem one_ring_fits (c v : Array Nat) (col : Column) :
    (expandOneRing c v col).size * 4 = 2048 ∧
    (∀ i j : Nat, i < 256 → j < 32 →
      i / 32 * 64 + i % 32 + 32 - j < (expandOneRing c v col).size) := by
  simp only [expandOneRing, Array.size_ofFn, SPLIFF_RING_DEG]
  exact ⟨trivial, by intro i j hi hj; omega⟩

private def macColumn (key : Array Nat) (p : ByteArray) (row : Nat) (acc : Array Nat)
    (col : Column) (ring : Window) : Array Nat :=
  (Array.range SPLIFF_RING_DEG).map fun i =>
    let start := if col.val == 0 then 0 else acc[i]!
    (List.range 32).foldl (fun z j =>
      let k := 32 * (i / 32) + j
      let a := if col.val == SPLIFF_LEAF_RINGS then rootAt p Wire.leaf0 (row * 256 + k)
               else key[(row * SPLIFF_LEAF_RINGS + col.val) * 256 + k]!
      let b := ring[i / 32 * 64 + i % 32 + 32 - j]!
      (z + a * b.toNat) % P_LS) start

/-- For a given output word, the first column clears the accumulator,
the last selects the packed leaf, and the other columns select the VK. -/
theorem macColumn_word (key : Array Nat) (p : ByteArray) (row : Nat) (acc : Array Nat) (col : Column)
    (ring : Window) (i : Nat) (hi : i < 256) :
    (macColumn key p row acc col ring)[i]! =
      (List.range 32).foldl (fun z j =>
        let k := i / 32 * 32 + j
        let a := if col.val = 16 then rootAt p Wire.leaf0 (row * 256 + k)
                 else key[(row * 16 + col.val) * 256 + k]!
        (z + a * ring[i / 32 * 64 + i % 32 + 32 - j]!.toNat) % P_LS)
        (if col.val = 0 then 0 else acc[i]!) := by
  rw [getElem!_pos _ _ (by simpa [macColumn,SPLIFF_RING_DEG] using hi)]
  simp only [macColumn, Array.getElem_map, Array.getElem_range, beq_iff_eq,
    SPLIFF_LEAF_RINGS, Nat.mul_comm 32 (i / 32)]

def wideStage2 (stmt p : ByteArray) (c v : Array Nat) : ByteArray × ByteArray :=
  let wide := Array.ofFn (expandOneRing c v)
  let t := (Array.range SPLIFF_KAPPA).flatMap fun row =>
    (List.finRange (SPLIFF_LEAF_RINGS + 1)).foldl
      (fun acc col => macColumn leafKey p row acc col wide[col.val]!) #[]
  (encodePLS t, encodePLS (recoverRing stmt p c v))

def compactStage2 (stmt p : ByteArray) (c v : Array Nat) : ByteArray × ByteArray :=
  let t := (Array.range SPLIFF_KAPPA).flatMap fun row =>
    (List.finRange (SPLIFF_LEAF_RINGS + 1)).foldl
      (fun acc col => macColumn leafKey p row acc col (expandOneRing c v col)) #[]
  -- The bridge reads the original NTT inputs, never an expanded column.
  (encodePLS t, encodePLS (recoverRing stmt p c v))

/-- Equality of the serialized commitment and bridge words. This isolates the
scheduling change from correctness of the machine multiplication routine. -/
theorem compactStage2_recovers_identical_T_and_ring (stmt p : ByteArray) (c v : Array Nat) :
    compactStage2 stmt p c v = wideStage2 stmt p c v := by
  have read (col : Column) : (Array.ofFn (expandOneRing c v))[col.val]! = expandOneRing c v col := by
    rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]
  simp only [wideStage2, compactStage2, read]

private theorem encodePLS_width (xs : Array Nat) : (encodePLS xs).size = xs.size * 4 := by
  have loop (ns : List Nat) (buf : ByteArray) :
      (ns.foldl (fun b x => putLE b x 4) buf).size = buf.size + ns.length * 4 := by
    induction ns generalizing buf with
    | nil => simp
    | cons x rest ih =>
      have step : (putLE buf x 4).size = buf.size + 4 := by
        simp [putLE, show List.range' 0 4 = [0,1,2,3] by decide]
      rw [List.foldl_cons, ih, step, List.length_cons]
      omega
  simp only [encodePLS, Array.forIn_pure_yield_eq_foldl, bind_pure, Id.run_pure,
    ← Array.foldl_toList, loop, Array.length_toList]
  simp; rfl

private theorem rank_width (p : ByteArray) (c v : Array Nat) (row : Nat) :
    ((List.finRange (SPLIFF_LEAF_RINGS + 1)).foldl
      (fun acc col => macColumn leafKey p row acc col (expandOneRing c v col)) #[]).size =
    SPLIFF_RING_DEG := by
  have tail (cols : List Column) (a : Array Nat) (h : a.size = SPLIFF_RING_DEG) :
      (cols.foldl (fun acc col => macColumn leafKey p row acc col (expandOneRing c v col)) a).size =
        SPLIFF_RING_DEG := by
    induction cols generalizing a with
    | nil => exact h
    | cons col cols ih => exact ih _ (by simp [macColumn])
  rw [List.finRange_succ, List.foldl_cons]
  exact tail _ _ (by simp [macColumn])

theorem compactStage2_widths (stmt p : ByteArray) (c v : Array Nat) :
    (compactStage2 stmt p c v).1.size = 7168 ∧ (compactStage2 stmt p c v).2.size = 1024 := by
  simp only [compactStage2, encodePLS_width, Array.size_flatMap, rank_width,
    recoverRing, Array.size_map, Array.size_range, ← Array.sum_toList, Array.toList_map, Array.toList_range]
  decide

/-! Reverse walk. The register file stores only virtual coordinates that
have received a contribution since the start of the pass. Read the original
weight on a miss. Retire the row before inserting its predecessors. -/

abbrev Bank := List (Nat × Fp3)
abbrev State (α : Type) := Array Fp3 × α × Fp3

def lookup (weights : Array Fp3) (j : Nat) : Bank → Fp3
  | [] => weights[j]!
  | (k,x)::rest => if j = k then x else lookup weights j rest

def retire (i : Nat) (b : Bank) : Bank := b.filter (fun x => x.1 != i)

def write (cap : Nat) (weights : Array Fp3) (b : Bank) (j : Nat) (x : Fp3) : Bank :=
  ((j, lookup weights j b + x) :: retire j b).take cap

def addAt (a : Array Fp3) (i : Nat) (x : Fp3) := a.set! i (a[i]! + x)

def edge {α} (update : α → Nat → Fp3 → α) (r : Fp3) (s : State α)
    (e : Nat × Int) : State α :=
  let x := r.scaleInt e.2
  if e.1 == Cone.unitWire then (s.1, s.2.1, s.2.2 + x)
  else if e.1 < SPLIFF_M then (addAt s.1 e.1 x, s.2)
  else (s.1, update s.2.1 (e.1 - SPLIFF_M) x, s.2.2)

def rowStep {α} (read : α → Nat → Fp3) (drop : Nat → α → α)
    (update : α → Nat → Fp3 → α) (d : Cone.Dag) (s : State α) (k : Nat) : State α :=
  let i := d.size - 1 - k
  let r := read s.2.1 i
  let w := if d[i]!.isEmpty then addAt s.1 i r else s.1
  d[i]!.foldl (edge update r) (w, drop i s.2.1, s.2.2)

def dense := rowStep (fun v i => v[i]!) (fun _ v => v) addAt
def sparse (cap : Nat) (w : Array Fp3) :=
  rowStep (fun b j => lookup w j b) retire (write cap w)

def output {α} (s : State α) := (s.1,s.2.2)
def initial {α} (v : α) : State α := (Array.replicate SPLIFF_M Fp3.zero, v, Fp3.zero)

def streamFoldedAdjoint (cap : Nat) (d : Cone.Dag) (weights : Array Fp3) :=
  output ((List.range' 0 d.size).foldl (sparse cap weights d) (initial []))

private theorem dense_eq (d : Cone.Dag) (weights : Array Fp3) :
    Cone.adjoint d weights =
    output ((List.range' 0 d.size).foldl (dense d) (initial weights)) := by
  simp only [Cone.adjoint, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  have push {α : Type} (p : Prop) [Decidable p] (x y : α) :
      (if p then pure (.yield x) else pure (.yield y) : Id (ForInStep α)) =
      pure (.yield (if p then x else y)) := by split <;> rfl
  simp only [push, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  apply congrArg (output (α := Array Fp3))
  congr 1
  funext s k
  dsimp only [dense, rowStep, edge, addAt]
  split <;> rfl

/-- A public, value-independent liveness calculation. Keep one tag per
distinct referenced virtual wire and remove it at its defining row. -/
def discardTag (i : Nat) (tags : List Nat) := tags.filter (· != i)

def touch (tags : List Nat) (e : Nat × Int) :=
  if e.1 == Cone.unitWire then tags
  else if e.1 < SPLIFF_M then tags
  else let j := e.1 - SPLIFF_M; j :: discardTag j tags

/-- A four-row execution at cursor 1. Row 2 consumes slot 2, updates a
committed carry and the affine constant, then references virtual 0 twice.
The second contribution must hit the first without evicting slot 1. -/
theorem active_slot_reuse :
    let terms : Cone.Terms := [(2,-2),(65535,1),(32768,1),(32768,1)]
    let w := #[Fp3.scalar 1, Fp3.scalar 2, Fp3.scalar 3, Fp3.scalar 4]
    let bank : Bank := [(2,Fp3.scalar 5),(1,Fp3.scalar 6)]
    let start : State Bank := (w,bank,Fp3.scalar 7)
    let step := sparse 2 #[Fp3.scalar 11,Fp3.scalar 12,Fp3.scalar 13,Fp3.scalar 14]
    touch [1] (2,-2) = [1] ∧ touch [1] (65535,1) = [1] ∧
    touch [1] (32768,1) = [0,1] ∧ touch [1] (32769,1) = [1] ∧
    terms.foldl touch (discardTag 2 [2,1]) = [0,1] ∧
    step #[[],[],terms,[]] start 1 =
      (#[Fp3.scalar 1,Fp3.scalar 2,Fp3.scalar (-7),Fp3.scalar 4],
        [(0,Fp3.scalar 21),(1,Fp3.scalar 6)],Fp3.scalar 12) ∧
    step #[[],[],[],[]] start 1 =
      (#[Fp3.scalar 1,Fp3.scalar 2,Fp3.scalar 8,Fp3.scalar 4],
        [(1,Fp3.scalar 6)],Fp3.scalar 7) := by decide

def termsFit (cap : Nat) (tags : List Nat) : Cone.Terms → Prop
  | [] => True
  | e::es => (touch tags e).length ≤ cap ∧ termsFit cap (touch tags e) es

def liveBound (cap : Nat) (d : Cone.Dag) (tags : List Nat) : Nat → Prop
  | 0 => True
  | i+1 =>
    let keep := discardTag i tags
    termsFit cap keep d[i]! ∧ liveBound cap d (d[i]!.foldl touch keep) i

private theorem retire_tags (b : Bank) (i : Nat) :
    (retire i b).map Prod.fst = discardTag i (b.map Prod.fst) := by
  induction b with
  | nil => rfl
  | cons e es ih =>
    unfold retire discardTag at *
    simp only [List.map_cons, List.filter_cons]
    split <;> simp only [List.map_cons, ih]

private theorem retire_read (b : Bank) (weights : Array Fp3) (i j : Nat) (hne : j ≠ i) :
    lookup weights j (retire i b) = lookup weights j b := by
  induction b with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨k,v⟩
    unfold retire at *
    by_cases h : k = i
    · subst k; simp [lookup, hne, ih]
    · simp [lookup, h, ih]

private def Related (weights : Array Fp3) (n : Nat) (tags : List Nat)
    (a : State (Array Fp3)) (b : State Bank) : Prop :=
  a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ b.2.1.map Prod.fst = tags ∧
    n ≤ a.2.1.size ∧ ∀ j < n, a.2.1[j]! = lookup weights j b.2.1

private theorem edge_related (cap : Nat) (weights : Array Fp3) (n : Nat) (tags : List Nat)
    (a : State (Array Fp3)) (b : State Bank) (r : Fp3) (e : Nat × Int)
    (rel : Related weights n tags a b) (fit : (touch tags e).length ≤ cap) :
    Related weights n (touch tags e) (edge addAt r a e) (edge (write cap weights) r b e) := by
  rcases a with ⟨w,v,c⟩
  rcases b with ⟨w',bank,c'⟩
  rcases rel with ⟨rfl,rfl,rfl,sz,eq⟩
  dsimp only [edge, touch, Related] at *
  by_cases hu : e.1 == Cone.unitWire
  · simp only [ite_eq_left hu, true_and]; exact ⟨sz,eq⟩
  by_cases hw : e.1 < SPLIFF_M
  · simp only [ite_eq_right hu, ite_eq_left hw, true_and]; exact ⟨sz,eq⟩
  simp only [ite_eq_right hu, ite_eq_right hw] at fit ⊢
  let u := e.1 - SPLIFF_M
  let x := r.scaleInt e.2
  have len : ((u,lookup weights u bank + x) :: retire u bank).length ≤ cap := by
    simpa only [List.length_cons, ← retire_tags, List.length_map] using fit
  unfold write addAt
  rw [List.take_of_length_le len]
  refine ⟨trivial,trivial,?_,?_,?_⟩
  · rw [List.map_cons, retire_tags]
  · rw [Array.size_set!]; exact sz
  · intro j hj
    by_cases h : j = e.1 - SPLIFF_M
    · subst j
      rw [Array.getElem!_set!_self _ _ _ (Nat.lt_of_lt_of_le hj sz), eq _ hj]
      simp [lookup,u,x]
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm h), eq _ hj]
      simp [lookup, u, h, retire_read bank weights _ _ h]

private theorem terms_related (cap : Nat) (weights : Array Fp3) (n : Nat) (tags : List Nat)
    (a : State (Array Fp3)) (b : State Bank) (r : Fp3) (es : Cone.Terms)
    (rel : Related weights n tags a b) (fit : termsFit cap tags es) :
    Related weights n (es.foldl touch tags)
      (es.foldl (edge addAt r) a) (es.foldl (edge (write cap weights) r) b) := by
  induction es generalizing a b tags with
  | nil => exact rel
  | cons e es ih =>
    rw [termsFit] at fit
    exact ih _ _ _ (edge_related cap weights n tags a b r e rel fit.1) fit.2

private theorem walk_related (cap : Nat) (d : Cone.Dag) (weights : Array Fp3)
    (n k : Nat) (tags : List Nat) (a : State (Array Fp3)) (b : State Bank)
    (count : d.size = k + n) (rel : Related weights n tags a b)
    (fit : liveBound cap d tags n) :
    output ((List.range' k n).foldl (dense d) a) =
    output ((List.range' k n).foldl (sparse cap weights d) b) := by
  induction n generalizing k a b tags with
  | zero => exact Prod.ext rel.1 rel.2.1
  | succ i ih =>
    rw [liveBound] at fit
    rw [List.range'_succ, List.foldl_cons, List.foldl_cons]
    apply ih (k+1) _ _ _ (by omega) _ fit.2
    have idx : d.size - 1 - k = i := by omega
    rcases rel with ⟨hw,hc,ht,sz,eq⟩
    dsimp only [dense, sparse, rowStep]
    rw [idx, eq i (by omega), hw]
    apply terms_related _ _ _ _ _ _ _ _ _ fit.1
    refine ⟨rfl,hc,?_,Nat.le_of_succ_le sz,?_⟩
    · rw [retire_tags, ht]
    · intro j hj
      rw [eq j (by omega), retire_read _ _ _ _ (Nat.ne_of_lt hj)]

/-- The bound concerns the virtual file alone. Weights are read-only and
can be generated at first use. Committed outputs, tags, and the affine
constant have separate storage costs. -/
theorem circular_or_remap_virtual_adjoint_equiv (d : Cone.Dag) (weights : Array Fp3)
    (W_max : Nat) (size : d.size ≤ weights.size)
    (fit : liveBound W_max d [] d.size) :
    streamFoldedAdjoint W_max d weights = Cone.adjoint d weights := by
  rw [dense_eq]
  exact (walk_related W_max d weights d.size 0 [] (initial weights) (initial [])
    (by simp) ⟨rfl,rfl,rfl,size,fun _ _ => rfl⟩ fit).symm

/-- A chain with two references to the same predecessor, an affine term
and an identity row needs one slot. The slot changes owners in row 1. -/
theorem one_slot_chain (x y z : Fp3) :
    let d : Cone.Dag := #[[],[(32768,1),(65535,-1)],[(32769,1),(32769,-2)]]
    streamFoldedAdjoint 1 d #[x,y,z] = Cone.adjoint d #[x,y,z] := by
  intro d
  apply circular_or_remap_virtual_adjoint_equiv _ _ _ (by simp [d])
  simp [d, liveBound, termsFit, touch, discardTag, Cone.unitWire, SPLIFF_M]

end Smashies.CompactScratch
