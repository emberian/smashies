-- SPDX-License-Identifier: AGPL-3.0-only
import Spliff.SystemTheorems
import Spliff.OuterCascade
import Spliff.ZeroKnowledge
import Spliff.AdaptiveQrom
import Smashies.Spliff.ConeSemantics
import Smashies.Spliff.PlsUnitsAndDerived
import Smashies.Spliff.SpliffProofs
import Smashies.Spliff.OuterEvaluation

/-! The descriptor below uses the core codec. The executable Smashies DAG uses
a different numbering convention and encodes identity rows as empty lists.
Public SHA connections run between columns and are checked separately. -/
namespace Smashies.SpliffCoreBridge
open Smashies.Spliff Smashies.SpliffAbi Smashies.ConeSemantics Smashies.PublicWiringBridge
open PositiveConeGram.Gates PositiveConeGram.SchwartzZippel PositiveConeGram.Extraction
open PositiveConeGram.SecurityReduction PositiveConeGram.GameExtractor
open _root_.Spliff.Circuits _root_.Spliff.System
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def column (w : Vec) := Array.ofFn fun i : Fin SPLIFF_M => w i.val

/-- Each row gets two instruction addresses. The first is private to
the row and the second is the virtual wire seen by subsequent rows. -/
def temp (i : Nat) := 2 + SPLIFF_M + 2*i
def resultWire (i : Nat) := temp i + 1
def source (i : Nat) := if i < SPLIFF_M then 2+i else resultWire (i-SPLIFF_M)

def lowerTerm (t : Nat × Int) : Nat × Int :=
  (if t.1 == Cone.unitWire then 1 else source t.1, t.2)

def lowerOp (row : Cone.Terms × Nat) : Op :=
  if row.1.isEmpty then [(2 + row.2, 1)] else row.1.map lowerTerm

/-- The pinned codec permits at most nine terms. SHA wide rows have
up to ten. Their partial sums are linear operations, never Boolean rows. -/
def rowOps (row : Cone.Terms × Nat) : List Op :=
  let op := lowerOp row
  [op.take 9, (temp row.2,1) :: op.drop 9]

def descriptor (d : Cone.Dag) : ConeDesc where
  key := "smashies"
  n := SPLIFF_M
  inputs := 0
  ties := 0
  rows := (List.range d.size).map resultWire
  outputs := []
  ops := d.toList.zipIdx.flatMap rowOps

/-- The first two inputs, a constant and a backward reference exercise
both numbering conventions on a small prefix. -/
theorem descriptor_prefix :
    let d := descriptor #[[],[],[(Cone.unitWire,1),(3,-2),(SPLIFF_M+1,1)]]
    d.rows = [32771,32773,32775] ∧
    d.ops = [[(2,1)],[(32770,1)],[(3,1)],[(32772,1)],[(1,1),(5,-2),(32773,1)],[(32774,1)]] := by
  decide +kernel

private theorem col_read (w : Vec) (i : Nat) (hi : i < SPLIFF_M) :
    (column w)[i]! = w i := by
  rw [getElem!_pos _ _ (by simpa [column] using hi)]
  exact Array.getElem_ofFn _

private theorem read_push (v : Array Int) (x : Int) (i : Nat) :
    (v.push x)[i]! = if i = v.size then x else v[i]! := by
  split
  · subst i
    rw [getElem!_pos _ _ (by simp), Array.getElem_push_eq]
  · by_cases h : i < v.size
    · rw [getElem!_pos _ _ (by simp; omega), Array.getElem_push_lt h, getElem!_pos v i h]
    · rw [getElem!_neg _ _ (by simp; omega), getElem!_neg v i h]

private theorem lower_sum (w : Vec) (v : Array Int) (mem : Vec)
    (one : mem 1 = 1)
    (read : ∀ i, mem (source i) = if i < SPLIFF_M then w i else v[i - SPLIFF_M]!)
    (ts : Cone.Terms) :
    evalOpTerm mem (ts.map lowerTerm) = evalTerms (column w) v 1 ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨j,b⟩
    simp only [List.map_cons, lowerTerm, evalOpTerm, evalTerms_cons, ih, evalTerm]
    split
    · rw [one]
    · rw [read]
      split
      · rw [col_read w j (by assumption)]
      · rfl

private def memory (d : Cone.Dag) (w : Vec) :=
  (descriptor d).evalWire (fun _ => false) w

private def Matches (d : Cone.Dag) (w : Vec) : Prop :=
  memory d w 1 = 1 ∧
  ∀ i, memory d w (source i) =
    if i < SPLIFF_M then w i else (Cone.evaluate d (column w) 1)[i - SPLIFF_M]!

private theorem term_append (mem : Vec) (a b : Op) :
    evalOpTerm mem (a ++ b) = evalOpTerm mem a + evalOpTerm mem b := by
  induction a with
  | nil => simp [evalOpTerm]
  | cons t ts ih => cases t; simp [evalOpTerm,ih,Int.add_assoc]

private theorem source_ne_temp (i r : Nat) : source i ≠ temp r := by
  unfold source resultWire temp
  split <;> omega

private theorem row_value (mem : Vec) (ts : Cone.Terms) (i : Nat) (hi : i < SPLIFF_M) :
    let op := lowerOp (ts,i)
    evalOpTerm (stepMem (temp i) (op.take 9) mem) ((temp i,1)::op.drop 9) =
      evalOpTerm mem op := by
  intro op
  have avoid : ∀ t ∈ op, t.1 ≠ temp i := by
    intro t ht
    simp only [op,lowerOp] at ht
    split at ht
    · obtain rfl := List.mem_singleton.mp ht
      simp only [temp]
      omega
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
    simp only [lowerTerm]
    split
    · unfold temp; omega
    · exact source_ne_temp _ _
  have unmodified := @evalOpTerm_congr (stepMem (temp i) (op.take 9) mem) mem
    (op.drop 9) (fun t ht => ite_eq_right (avoid t (List.mem_of_mem_drop ht)))
  rw [evalOpTerm,unmodified,Int.one_mul]
  simp only [stepMem,ite_true]
  rw [← term_append,List.take_append_drop]

private theorem ops_length (xs : List (Cone.Terms × Nat)) :
    (xs.flatMap rowOps).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    rfl

def RowBounds (d : Cone.Dag) : Prop :=
  ∀ row ∈ d.toList, row.length ≤ 10 ∧
    ∀ t ∈ row, t.1 < 2*SPLIFF_M ∧ -128 ≤ t.2 ∧ t.2 ≤ 127 ∧ t.2 ≠ 0

private theorem codec_pair (ts : Cone.Terms) (i : Nat) (hi : i < SPLIFF_M)
    (width : ts.length ≤ 10)
    (small : ∀ t ∈ ts, t.1 < 2*SPLIFF_M ∧ -128 ≤ t.2 ∧ t.2 ≤ 127 ∧ t.2 ≠ 0) :
    ∀ op ∈ rowOps (ts,i), WfOp op := by
  let terms := lowerOp (ts,i)
  have len : 1 ≤ terms.length ∧ terms.length ≤ 10 := by
    cases ts with
    | nil => simp [terms,lowerOp]
    | cons t ts => simpa [terms,lowerOp] using width
  have valid : ∀ t ∈ terms, WfOpTerm t := by
    intro t ht
    simp only [terms,lowerOp] at ht
    split at ht
    · obtain rfl := List.mem_singleton.mp ht
      unfold SPLIFF_M at hi
      simp only [WfOpTerm]; omega
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp ht
    obtain ⟨bound,coeff⟩ := small u mem
    refine ⟨?_,?_,coeff⟩ <;> unfold SPLIFF_M at bound <;>
      simp only [lowerTerm,source,resultWire,temp,SPLIFF_M] <;>
      (by_cases hu : (u.1 == Cone.unitWire) = true <;> by_cases lt : u.1 < 32768 <;>
        simp only [hu,lt,Bool.false_eq_true,ite_true,ite_false] <;> omega)
  intro op hop
  change op ∈ [terms.take 9,(temp i,1)::terms.drop 9] at hop
  rcases List.mem_cons.mp hop with rfl|other
  · rw [WfOp,List.length_take]
    exact ⟨by omega, by omega, fun _ ht => valid _ (List.mem_of_mem_take ht)⟩
  obtain rfl := List.mem_singleton.mp other
  rw [WfOp,List.length_cons,List.length_drop]
  refine ⟨by omega,by omega,?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl|rest
  · unfold SPLIFF_M at hi
    simp only [WfOpTerm,temp,SPLIFF_M]
    omega
  exact valid t (List.mem_of_mem_drop rest)

theorem descriptor_well_formed (d : Cone.Dag) (size : d.size = SPLIFF_M)
    (bound : RowBounds d) : WfConeCodec (descriptor d) := by
  have key : WfConeKey "smashies" := by unfold WfConeKey; decide +kernel
  refine ⟨key,by change SPLIFF_M < 2^32; decide,by change 0 < 2^32; decide,
    by change 0 < 2^32; decide,by change 0 < 2^32; decide,?_,?_,?_,by simp [descriptor],?_⟩
  · simp only [descriptor,ops_length,List.length_zipIdx,Array.length_toList,size]; decide
  · simp [descriptor,size]
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    have lt := List.mem_range.mp hi
    rw [size] at lt
    unfold resultWire temp
    unfold SPLIFF_M at *
    omega
  · intro op h
    obtain ⟨⟨row,i⟩,mem,inPair⟩ := List.mem_flatMap.mp h
    obtain ⟨_,hi,eq⟩ := List.mem_zipIdx mem
    have lt : i < SPLIFF_M := by simpa [size] using hi
    obtain ⟨width,small⟩ := bound row (eq.symm ▸ List.getElem_mem _)
    exact codec_pair _ _ lt width small op inPair

theorem wide_row_encoding :
    rowOps (List.replicate 9 (0,1) ++ [(SPLIFF_M,1)],3) =
      [List.replicate 9 (2,1),[(32776,1),(32771,1)]] := by decide +kernel

private theorem matches_push (d : Cone.Dag) (w : Vec) (h : Matches d w)
    (row : Cone.Terms) (room : d.size < SPLIFF_M) : Matches (d.push row) w := by
  let op := lowerOp (row,d.size)
  let mid := stepMem (temp d.size) (op.take 9) (memory d w)
  have next : memory (d.push row) w =
      stepMem (resultWire d.size) ((temp d.size,1)::op.drop 9) mid := by
    have ops : (descriptor (d.push row)).ops =
        ((descriptor d).ops ++ [op.take 9]) ++ [[(temp d.size,1)] ++ op.drop 9] := by
      simp only [descriptor,Array.toList_push,List.zipIdx_append,List.flatMap_append,
        Nat.zero_add,List.zipIdx_cons,List.zipIdx_nil,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,Array.length_toList,List.append_assoc]
      rfl
    have len : (descriptor d).ops.length = 2*d.size := by
      simp only [descriptor,ops_length,List.length_zipIdx,Array.length_toList]
    funext k
    change evalOpsList (2 + SPLIFF_M) (baseWireMem 0 SPLIFF_M (fun _ => false) w)
      (descriptor (d.push row)).ops k = _
    rw [ops,evalOpsList_append,evalOpsList_append,List.length_append,len,List.length_singleton,
      ← Nat.add_assoc]
    rfl
  have val : evalOpTerm mid ((temp d.size,1)::op.drop 9) =
      evalRow (column w) (Cone.evaluate d (column w) 1) 1 d.size row := by
    apply (row_value (memory d w) row d.size room).trans
    simp only [lowerOp,evalRow]
    split
    · have read := h.2 d.size
      simp only [source,ite_eq_left room] at read
      simp [evalOpTerm, read, col_read w d.size room]
    · exact lower_sum _ _ _ h.1 h.2 _
  unfold Matches
  rw [next, evaluate_push]
  have low : 1 ≠ temp d.size := by unfold temp; omega
  have high : 1 ≠ resultWire d.size := by unfold resultWire temp; omega
  constructor
  · simp only [stepMem,mid,ite_eq_right high,ite_eq_right low,h.1]
  intro i
  have read : mid (source i) = memory d w (source i) := ite_eq_right (source_ne_temp _ _)
  change (if source i = resultWire d.size then evalOpTerm mid _ else mid (source i)) = _
  rw [val,read,h.2,read_push,evaluate_size]
  by_cases hi : i < SPLIFF_M
  · have ne : source i ≠ resultWire d.size := by
      simp only [source,ite_eq_left hi,resultWire,temp]; omega
    simp only [ite_eq_left hi,ite_eq_right ne]
  · have eq : source i = resultWire d.size ↔ i - SPLIFF_M = d.size := by
      simp only [source,ite_eq_right hi,resultWire,temp]; omega
    simp only [ite_eq_right hi,eq]

private theorem matches_all (d : Cone.Dag) (w : Vec) (size : d.size ≤ SPLIFF_M) :
    Matches d w := by
  have init : Matches #[] w := by
    constructor
    · rfl
    intro i
    simp only [memory, ConeDesc.evalWire, descriptor, List.zipIdx_nil, List.flatMap_nil,
      evalOpsList, baseWireMem, evaluate_empty]
    by_cases hi : i < SPLIFF_M
    · simp [source,hi,show 2 + i ≠ 1 by omega,show ¬ 2 + i < 2 by omega]
    · simp only [source,ite_eq_right hi,resultWire,temp]
      rw [getElem!_neg (#[] : Array Int) _ (by simp)]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
          ite_eq_right (by omega)]
      rfl
  have aux (xs : List Cone.Terms) (acc : Cone.Dag) (ok : Matches acc w)
      (bound : (xs.foldl Array.push acc).size ≤ SPLIFF_M) : Matches (xs.foldl Array.push acc) w := by
    have len (ys : List Cone.Terms) (a : Cone.Dag) :
        (ys.foldl Array.push a).size = a.size + ys.length := by
      induction ys generalizing a <;> simp [*]
    induction xs generalizing acc with
    | nil => exact ok
    | cons x xs ih =>
      apply ih _ _ bound
      apply matches_push _ _ ok
      rw [len, List.length_cons] at bound
      omega
  have rebuild (xs : List Cone.Terms) (a : Cone.Dag) :
      (xs.foldl Array.push a).toList = a.toList ++ xs := by
    induction xs generalizing a <;> simp [*]
  have hd : d.toList.foldl Array.push #[] = d := Array.ext' (by rw [rebuild]; simp)
  exact hd ▸ aux d.toList #[] init (hd.symm ▸ size)

/-- Exact integer semantics, including empty rows and the constant wire. -/
theorem evalCone_iff_diagonal (d : Cone.Dag) (size : d.size = SPLIFF_M) (w : Vec) :
    evalCone (descriptor d) (fun _ => false) (fun _ => false) w = true ↔
      let v := Cone.evaluate d (column w) 1
      sqNorm v.toList = v.toList.sum := by
  have read (i : Nat) : (descriptor d).evalWire (fun _ => false) w (resultWire i) =
      (Cone.evaluate d (column w) 1)[i]! := by
    change memory d w _ = _
    have hv := (matches_all d w (Nat.le_of_eq size)).2 (SPLIFF_M + i)
    simpa only [source,ite_eq_right (show ¬ SPLIFF_M + i < SPLIFF_M by omega),
      Nat.add_sub_cancel_left] using hv
  apply Iff.trans _ (Cone.diagonal_iff d (column w)).symm
  unfold evalCone
  simp only [
    show (descriptor d).ties = 0 from rfl, show (descriptor d).outputs = [] from rfl,
    List.length_nil, List.range_zero, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  have rows : (descriptor d).rows = (List.range d.size).map resultWire := rfl
  rw [rows, List.length_map, List.length_range]
  constructor
  · rintro ⟨_,h⟩ i hi
    have mem := List.mem_map_of_mem (f := resultWire)
      (List.mem_range.mpr (show i < d.size by rwa [evaluate_size] at hi))
    simpa only [read, getElem!_pos (Cone.evaluate d (column w) 1) i hi] using h _ mem
  · intro h
    refine ⟨size, ?_⟩
    intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    have hv : i < (Cone.evaluate d (column w) 1).size := by
      rw [evaluate_size]; exact List.mem_range.mp hi
    simpa only [read, getElem!_pos (Cone.evaluate d (column w) 1) i hv] using h i hv

def matrixTrace (d : Cone.Dag) (W : Nat → Array Int) : BitTrace where
  w a i := (W a)[i]!
  v a i := (Cone.evaluate d (W a) 1)[i]!

/-- The message bytes, including padding, must occupy the designated columns. -/
def MessageAt (s : SpliffStatement) (sc : ScheduleSpec) (W : Nat → Array Int)
    (f : StatementField) (msg : ByteArray) : Prop :=
  let blocks := padMessageBlocks msg
  ∃ start, start + blocks.length ≤ sc.activeCols ∧
    sc.terminalCol f = start + blocks.length - 1 ∧ (statementHash s f).size = 32 ∧
    sc.isMsgStart start = true ∧
    (∀ j, 1 ≤ j → j < blocks.length → sc.isMsgStart (start+j) = false) ∧
    ∀ j (hj : j < blocks.length) (k : Fin 16), ∀ i < 32,
      (W (start+j))[256 + 32*k.val + i]! =
        Int.ofNat (((blocks[j] k).toNat >>> i) % 2)

def slice (w : Array Int) (off n : Nat) :=
  listBitsToNat ((List.range n).map fun i => w[off + i]!)

theorem slice_example : slice #[1,0,0,1,1,0] 2 3 = 6 := by decide +kernel

def ArithmeticPorts (tpl : Cone.Ports × Cone.Dag) (w : Array Int) : Prop :=
  let v := Cone.evaluate tpl.2 w 1
  wordVal w v tpl.1.product = slice w (27648+80) 64 + slice w 27648 16 * slice w (27648+16) 64 ∧
  wireVal w v tpl.1.selected = w[29848 + slice w 29840 8]! ∧
  ∀ j < 9, let off := 30869 + 198*j
           slice w off 66 < 2^64 → slice w (off+66) 66 < 2^64 →
           wordVal w v tpl.1.sums[j]! = slice w off 66 + slice w (off+66) 66

private theorem data_port (d : Cone.Dag) (W : Nat → Array Int) (a u : Nat)
    (hu : DataWire SPLIFF_M u) : portWire (matrixTrace d W) a u =
      wireVal (W a) (Cone.evaluate d (W a) 1) u := by
  have align : ∀ j < 32767, (matrixTrace d W).w a j = (W a)[j]! ∧
      (matrixTrace d W).v a j = (Cone.evaluate d (W a) 1)[j]! := by
    simp only [matrixTrace, and_self, implies_true]
  exact hu.portWire_eq_wireVal _ _ _ _ align

theorem column_ports (tpl : Cone.Ports × Cone.Dag) (spec : ConeTemplateSpec tpl)
    (w : Vec) (checked : evalCone (descriptor tpl.2) (fun _ => false)
      (fun _ => false) w = true) :
    IsBinaryVec SPLIFF_M w ∧ ArithmeticPorts tpl (column w) := by
  obtain ⟨bits,_,prod,lut,sums⟩ := spec.2.2.2.2.2 (column w)
    ((evalCone_iff_diagonal _ spec.1 _).mp checked)
  refine ⟨fun i hi => ?_, prod.2.2.2.2, lut.2.2, fun j hj => (sums j hj).2.2⟩
  rw [← col_read w i hi]
  exact (bits i hi).1

theorem authenticated_digest (tpl : Cone.Ports × Cone.Dag) (spec : ConeTemplateSpec tpl)
    (s : SpliffStatement) (sc : ScheduleSpec) (W : Nat → Array Int)
    (ports : ∀ b < 256, DataWire SPLIFF_M tpl.1.digest[b]!)
    (checked : ∀ a < SPLIFF_K, let v := Cone.evaluate tpl.2 (W a) 1
                              sqNorm v.toList = v.toList.sum)
    (wiring : checkPublicWiring tpl.1.digest s sc (matrixTrace tpl.2 W) = true) :
    ∀ f msg, MessageAt s sc W f msg → sha256 msg = statementHash s f := by
  have facts (a : Nat) (ha : a < SPLIFF_K) := spec.2.2.2.2.2 (W a)
    (checked a ha)
  intro f msg h
  obtain ⟨start,fit,term,width,first,cont,load⟩ := h
  obtain ⟨ne,fold⟩ := multiblock_fold_eq_sha256 msg
  rw [← fold]
  apply terminal_column_pins_statement_digest tpl.1.digest s sc (matrixTrace tpl.2 W)
    sha256Compress f start _ ne fit term width ((checkPublicWiring_iff _ _ _ _).mp wiring) first cont
  intro j hj st iv b hb
  have ha : start+j < SPLIFF_K := by have := sc.activeBound; omega
  unfold digestBit
  rw [data_port _ _ _ _ (ports b hb)]
  simp only [ivBit, matrixTrace] at iv
  exact ((facts _ ha).2.1 st _ iv (load j hj) b hb).2

def spendMessage (d : ByteArray) (sp : Spend) :=
  nfMessage d sp.sk (sp.note.cm d) sp.idx (sp.note.value == 0)

theorem spend_message_domains (d : ByteArray) (sp : Spend) :
    (sp.note.value = 0 → spendMessage d sp =
      nfMessage d sp.sk (sp.note.cm d) sp.idx true) ∧
    (0 < sp.note.value → spendMessage d sp =
      nfMessage d sp.sk (sp.note.cm d) sp.idx false) := by
  constructor
  · intro h; simp [spendMessage,h]
  · intro h; rw [spendMessage,beq_eq_false_iff_ne.mpr (Nat.ne_of_gt h)]

def outputMessage (d : ByteArray) (n : Note) := noteMessage d n.asset n.value n.pk n.salt

/-- Checks outside the five SHA bindings. These include the private action
predicate, ownership and the two membership paths. -/
def PrivateChecks (s : SpliffStatement) (w : Witness) : Prop :=
  s.valid ∧ w.covenantsOK s ∧
  (Perp.isAction s.action || [w.left.note,w.right.note,w.out0,w.out1].all (·.asset != ASSET_PERP_POS)) ∧
  w.reserves.size = (if s.action == ACT_FILL_ORDER then 16 else if Perp.isAction s.action then Perp.tailBytes
    else if s.action == ACT_PROP_AMM || s.action == ACT_CROSS_MINI_PROP then 256 else 0) ∧ w.context.size = contextLength s.action w.context.size ∧
  [w.terms.allow,w.terms.alternative,w.terms.inbox].all (·.size == 32) ∧
  w.pool.size = 64 ∧ w.opening.size = 32 ∧ [w.sold,w.received,w.earliest].all (· < 2^64) ∧
  w.left.valid (w.leftDomain s) s.anchor w.covenants.1 ∧ w.right.valid w.domain s.anchor w.covenants.2 ∧
  w.out0.valid ∧ w.out1.valid ∧ w.predicate s

def LayoutChecks (s : SpliffStatement) (sc : ScheduleSpec) (W : Nat → Array Int) (w : Witness) : Prop :=
  MessageAt s sc W .domain (frame #[w.pool,w.context]) ∧
  MessageAt s sc W .nf0 (spendMessage (w.leftDomain s) w.left) ∧
  MessageAt s sc W .nf1 (spendMessage w.domain w.right) ∧
  MessageAt s sc W .cm0 (outputMessage (w.out0Domain s) w.out0) ∧
  MessageAt s sc W .cm1 (outputMessage w.domain w.out1)

theorem checked_action_of_columns (s : SpliffStatement) (sc : ScheduleSpec)
    (W : Nat → Array Int) (w : Witness) (checks : PrivateChecks s w) (layout : LayoutChecks s sc W w)
    (auth : ∀ f msg, MessageAt s sc W f msg → sha256 msg = statementHash s f) :
    checkWitness s w = true := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩ := checks
  obtain ⟨dom,n0,n1,c0,c1⟩ := layout
  simp only [beq_iff_eq] at d
  simp only [checkWitness, Lang.privateTailBytes_eq, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,(auth _ _ dom).symm⟩,h⟩,i⟩,
    j⟩,k⟩,l⟩,m⟩,auth _ _ n0⟩,auth _ _ n1⟩,auth _ _ c0⟩,auth _ _ c1⟩,n⟩

open PositiveConeGram.TopLevel PositiveConeGram.Composition

structure Fork where
  key : Fin SPLIFF_KAPPA → Fin SPLIFF_LEAF_RINGS → SlotRing
  root : Fin SPLIFF_KAPPA → SlotRing
  c₀ : Array Int
  c₁ : Array Int
  z₀ : Array Int
  z₁ : Array Int

def Fork.Valid (f : Fork) : Prop :=
  PlsUnitsAndDerived.Ternary f.c₀ ∧ PlsUnitsAndDerived.Ternary f.c₁ ∧ f.c₀ ≠ f.c₁ ∧
  f.z₀.size = SPLIFF_LEAF_SCALARS ∧ f.z₁.size = SPLIFF_LEAF_SCALARS ∧
  (∀ i < SPLIFF_LEAF_SCALARS, f.z₀[i]!.natAbs ≤ SPLIFF_RESP_LINF_MAX) ∧
  (∀ i < SPLIFF_LEAF_SCALARS, f.z₁[i]!.natAbs ≤ SPLIFF_RESP_LINF_MAX) ∧
  slotRecoverT f.key f.root (toSlotRing (transform f.c₀)) (toSlotVec (transform f.z₀)) =
    slotRecoverT f.key f.root (toSlotRing (transform f.c₁)) (toSlotVec (transform f.z₁))

def Fork.opening (f : Fork) :=
  slotScaleVec (PlsUnitsAndDerived.transformInverse (vecSubInt f.c₀ f.c₁))
    (toSlotVec (transform (vecSubInt f.z₀ f.z₁)))

def Fork.Opens (f : Fork) := ∀ r s, slotMatVec f.key f.opening r s = slotReduce (f.root r s)

theorem fork_opening (f : Fork) (valid : f.Valid) :
    f.Opens ∧ ∀ i < SPLIFF_LEAF_SCALARS, (vecSubInt f.z₀ f.z₁)[i]!.natAbs < P_LS := by
  obtain ⟨a,b,c,d,e,g,h,i⟩ := valid
  obtain ⟨opened,bound,_⟩ := PlsUnitsAndDerived.pls_unconditional_two_transcript_opening_extraction
    f.key f.root _ _ _ _ SPLIFF_RESP_LINF_MAX a b c d e g h i
  exact ⟨opened,fun k hk => Nat.lt_of_le_of_lt (bound k hk) (by decide)⟩

/-- The same extracted vector opens the leaf and its full radix projection.
    The second hypothesis concerns the reconstructed words themselves.
    Obtaining both equalities by rewinding a hash transcript remains separate. -/
theorem fork_ring_opening (f : Fork) (stmt pre : ByteArray) (valid : f.Valid)
    (common : recoverRing stmt pre (transform f.c₀) (transform f.z₀) =
      recoverRing stmt pre (transform f.c₁) (transform f.z₁)) :
    f.Opens ∧
    (∀ row s, slotMatVec radixKey f.opening row s = slotReduce (radixRoot stmt pre row s)) ∧
    (∀ i < SPLIFF_LEAF_SCALARS, (vecSubInt f.z₀ f.z₁)[i]!.natAbs ≤ 2*SPLIFF_RESP_LINF_MAX) := by
  have opened := (fork_opening f valid).1
  obtain ⟨a,b,c,d,e,g,h,_⟩ := valid
  have same : slotRecoverT radixKey (radixRoot stmt pre)
      (toSlotRing (transform f.c₀)) (toSlotVec (transform f.z₀)) =
      slotRecoverT radixKey (radixRoot stmt pre)
      (toSlotRing (transform f.c₁)) (toSlotVec (transform f.z₁)) := by
    funext row s k
    rw [radix_recovery,radix_recovery,common]
  obtain ⟨ring,bounded,_⟩ := PlsUnitsAndDerived.pls_unconditional_two_transcript_opening_extraction
    radixKey (radixRoot stmt pre) _ _ _ _ SPLIFF_RESP_LINF_MAX a b c d e g h same
  exact ⟨opened,ring,bounded⟩

/-- The strict profile is an input to the imported extraction theorem.
The ABI gives a specific obstruction to specializing it to the deployed fold. -/
theorem production_profile_bounds :
    ¬ CertifiedStrictProfile smashiesGramParams ∧
    (P_LS : Int) < betaUniq smashiesGramParams ∧
    (P_LS : Int) < betaConsUncond smashiesGramParams := by
  exact ⟨fold_error.2, by decide, by decide⟩

structure Game where
  p : GramParams
  S : List Int
  mix : List _root_.Spliff.Fp3
  sc : List _root_.Spliff.Fp3
  A : Mat
  C : Nat → Vec
  round2 : Mat → (Nat → Vec) × Mat
  round3 : Mat → Mat → Nat → Vec

def Game.Valid (g : Game) : Prop :=
  g.p.M = SPLIFF_M ∧ g.p.K = SPLIFF_K ∧ g.p.q = P_LS ∧
  CertifiedStrictProfile g.p ∧ ValidChallengeAlphabet g.p g.S ∧
  g.mix.Nodup ∧ 0 < g.mix.length ∧ g.sc.Nodup ∧ 0 < g.sc.length ∧
  4 * (betaUniq g.p * betaUniq g.p) < (P_LS : Int)^2 ∧
  4 * (betaConsUncond g.p * betaConsUncond g.p) < (P_LS : Int)^2

def Game.Heavy (g : Game) (c : ConeDesc) : Prop :=
  let p := g.p
  let zero := fun _ : Nat => false
  let count := sumBin1MatNat p.M p.nProj fun J =>
    countPerColPublicIoAdversaryAccept p c.n (c.ties + c.outputs.length)
      (coneLinearOp c zero) (fun _ => coneConstVec c zero) (conePubMatrix c zero)
      (conePubTarget c zero (fun _ => zero) (fun _ => zero)) g.S
      g.A J g.C (g.round2 J).1 (g.round2 J).2 (g.round3 J)
  Frac.ofDiv p.K (2 ^ p.nProj) + romPerQueryGramError p.K g.S.length p.tau <
    Frac.ofDiv count ((4 ^ (p.nProj * p.M)) * (g.S.length ^ (p.K * p.tau)))

def Game.Committed (g : Game) (W : Nat → Vec) : Prop :=
  ∀ a < SPLIFF_K, ∀ k < nSis g.p, ip SPLIFF_M (g.A k) (W a) % (P_LS : Int) =
    g.C a k % (P_LS : Int)

def Game.Short (g : Game) (z : Vec) : Prop :=
  (∃ i < SPLIFF_M, ¬ (P_LS : Int) ∣ z i) ∧
  (∀ k < nSis g.p, ip SPLIFF_M (g.A k) z % (P_LS : Int) = 0) ∧
  4 * sq SPLIFF_M z < (P_LS : Int)^2

private theorem collision_bound (g : Game) (hm : g.p.M = SPLIFF_M) (hq : g.p.q = P_LS)
    {z : Vec} {b : Int} (h : MSISCollisionLe g.p g.A b z) (bound : 4*(b*b) < (P_LS : Int)^2) :
    g.Short z := by
  unfold MSISCollisionLe at h
  rw [hm,hq] at h
  exact ⟨h.1,h.2.1,by have := h.2.2; omega⟩

/-- This tests compatibility of the dimension and shortness hypotheses.
It is a separate mathematical example, with a smaller challenge alphabet. -/
theorem strict_dimensions_example :
    let p := { smashiesGramParams with bAlpha := 10, deltaMax := 20, tau := 36 }
    CertifiedStrictProfile p ∧
    4 * (betaUniq p * betaUniq p) < (P_LS : Int)^2 ∧
    4 * (betaConsUncond p * betaConsUncond p) < (P_LS : Int)^2 := by
  dsimp only
  decide +kernel

def Game.Witness (g : Game) (s : SpliffStatement) (W : Nat → Vec) : Prop :=
  g.Committed W ∧
  (∀ a < SPLIFF_K, IsBinaryVec SPLIFF_M (W a) ∧ ArithmeticPorts Cone.template (column (W a))) ∧
  ∃ w, checkWitness s w = true ∧
    (s.action = ACT_FILL_ORDER → w.out0.pk = w.terms.inbox ∧ w.out0.value = w.received)

/-- Commitments alone do not tell us how to decode private action inputs.
The linker supplies the residual checks and block placement for a committed
opening. It need not establish any of the five public digest equalities. -/
def Linked (g : Game) (f : Fork) (s : SpliffStatement) : Prop :=
  ∀ W, g.Committed W → f.Opens →
    ∃ sc w, checkPublicWiring Cone.template.1.digest s sc (matrixTrace Cone.template.2 (fun a => column (W a))) = true ∧
      LayoutChecks s sc (fun a => column (W a)) w ∧ PrivateChecks s w

private theorem finish_batch (g : Game) (s : SpliffStatement) (f : Fork)
    (opened : f.Opens) (link : Linked g f s)
    (ports : ∀ b < 256, DataWire SPLIFF_M Cone.template.1.digest[b]!)
    (W : Nat → Vec) (commit : g.Committed W)
    (ok : ∀ a < SPLIFF_K, evalCone (descriptor Cone.template.2) (fun _ => false)
      (fun _ => false) (W a) = true) : g.Witness s W := by
  have spec := positive_cone_column_end_to_end_sound
  obtain ⟨sc,w,wiring,layout,checks⟩ := link W commit opened
  have diag (a : Nat) (ha : a < SPLIFF_K) :=
    (evalCone_iff_diagonal Cone.template.2 spec.1 (W a)).mp (ok a ha)
  have auth := authenticated_digest Cone.template spec s sc (fun a => column (W a)) ports diag wiring
  have valid := checked_action_of_columns s sc _ w checks layout auth
  refine ⟨commit,fun a ha => column_ports Cone.template spec (W a) (ok a ha),w,valid,fun act => ?_⟩
  have fill := PlsUnitsAndDerived.zero_rug_order_fill_guarantees s w valid act
  exact ⟨fill.1,fill.2.2.1⟩

/-- Interactive extraction above the core Gram threshold. A fork supplies
the slot opening. The projection, codec and linking obligations are explicit. -/
theorem cone_dag_lowers_to_spliff_system_relation (g : Game) (s : SpliffStatement)
    (f : Fork) (fork : f.Valid) (valid : g.Valid)
    (widths : RowBounds Cone.template.2)
    (ports : ∀ b < 256, DataWire SPLIFF_M Cone.template.1.digest[b]!)
    (heavy : g.Heavy (descriptor Cone.template.2)) (link : Linked g f s) :
    f.Opens ∧ ((∃ W, g.Witness s W) ∨ ∃ z, g.Short z) := by
  obtain ⟨hm,hk,hq,strict,alpha,ndm,pm,nds,ps,bu,bc⟩ := valid
  have opened := (fork_opening f fork).1
  refine ⟨opened,?_⟩
  let c := descriptor Cone.template.2
  let zero := fun _ : Nat => false
  have codec := descriptor_well_formed _ positive_cone_column_end_to_end_sound.1 widths
  have dec := decodeCone_encodeCone c codec
  have core := spliff_succinct_end_to_end_knowledge_soundness g.p 15 (encodeCone c)
    zero (fun _ => zero) (fun _ => zero) g.S g.mix g.sc g.A g.C g.round2 g.round3
    strict alpha ndm pm nds ps
  have rows : c.rows.length = c.n := codec.2.2.2.2.2.2.1
  have out := core.2.2 c dec hm.symm rows (Nat.zero_le _) (fun _ _ _ _ => rfl) heavy
  cases out with
  | msisUniq _ _ _ _ _ _ _ _ _ _ _ _ _ col =>
    exact .inr ⟨_,collision_bound g hm hq col bu⟩
  | msisCons _ _ _ _ _ _ _ _ _ col =>
    exact .inr ⟨_,collision_bound g hm hq col bc⟩
  | validWitness other hdec _ _ _ fam _ sat =>
    have eq := Option.some.inj (hdec.symm.trans dec)
    subst other
    let W := extractPerColWitnessMatrix g.p fam
    refine .inl ⟨W,finish_batch g s f opened link ports W ?_ ?_⟩
    · intro a ha k hk'
      have h := (sat a (hk.symm ▸ ha)).1 k hk'
      rw [hm,hq] at h
      exact h
    · exact fun a ha => (sat a (hk.symm ▸ ha)).2

/-- Counts of tapes still rejecting after n rounds. This premise concerns
the terminal loop and is independent of the projection count. -/
def RetryCounts (r : Nat → Nat) : Prop :=
  0 < r 0 ∧ ∀ i < 128, 41 * r (i+1) ≤ r i

theorem retry_counts_tail (r : Nat → Nat) (h : RetryCounts r) :
    Frac.ofDiv (r 128) (r 0) < (Frac.ofDiv 1 41)^24 := by
  have bound (i : Nat) (hi : i ≤ 128) : r i * 41^i ≤ r 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.pow_succ, Nat.mul_comm (41^i), ← Nat.mul_assoc, Nat.mul_comm (r _)]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (h.2 i hi)) (ih (by omega))
  rw [Frac.lt_def, Frac.ofDiv, dite_eq_left h.1]
  change r 128 * 41^24 < 1^24 * r 0
  rw [Nat.one_pow, Nat.one_mul]
  by_cases hz : r 128 = 0
  · rw [hz,Nat.zero_mul]; exact h.1
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by decide : 41^24 < 41^128)
    (Nat.pos_of_ne_zero hz)) (bound 128 (Nat.le_refl _))

/-- The executable guard is a mean-square shift test. -/
theorem accepted_shift_variance (y z : Array Int) (u : Nat) (accepted : acceptShift y z u) :
    12^2 * sqSum (z.zipWith (· - ·) y) ≤ 27894275200 * SPLIFF_LEAF_SCALARS ∧
    checkRespBounds z = true := by
  simp only [acceptShift, Bool.and_eq_true, decide_eq_true_eq] at accepted
  rw [← cdt_variance]
  exact ⟨accepted.1.1.2,accepted.2⟩

open _root_.Spliff.Leaf
abbrev Cubic := _root_.Spliff.Fp3

/-- The leaf estimate does not need a strict profile. Apply it at the ABI
dimensions without assuming that a single accepted transcript is heavy. -/
noncomputable def abiLeaf (α G : Mat) (Z : Nat → Vec) : PerColInstance :=
  let c := descriptor Cone.template.2
  let zero : Nat → Bool := default
  { M := SPLIFF_M, K := SPLIFF_K, τ := SPLIFF_TAU, m := 15, nPub := 0
    L := coneLinearOp c zero, c_col := fun _ => coneConstVec c zero
    L_pub := conePubMatrix c zero, pubTarget := conePubTarget c zero default default
    α := α, G := G, Z := Z }

theorem heavy_leaf_forces_integer_gram (α G : Mat) (Z : Nat → Vec)
    (mix sc : List Cubic) (ndm : mix.Nodup) (pm : 0 < mix.length)
    (nds : sc.Nodup) (ps : 0 < sc.length)
    (P : (Nat → Cubic) → (Nat → Cubic) → _root_.Spliff.Strategy Cubic) (bV bG : Nat) :
    let d := abiLeaf α G Z
    (∀ j < d.τ, ∀ i < 2^d.m, (d.V j i).natAbs ≤ bV) →
    (∀ a < d.K, ∀ b < d.K, (G a b).natAbs ≤ bG) →
    (∀ a < d.K, ∀ j < d.τ, (α a j).natAbs ≤ SPLIFF_ALPHA_MAX) →
    2 * d.residualEntryBound bV bG SPLIFF_ALPHA_MAX < _root_.Spliff.p →
    Frac.ofDiv 2 mix.length + Frac.ofDiv 30 sc.length <
      Frac.ofDiv (d.countJointLeafAcceptFp3 mix sc P)
        (mix.length ^ (2*SPLIFF_TAU) * sc.length ^ 15) →
    d.checkV6AndPorts = true ∧ ∀ j < d.τ, ∀ k < d.τ, d.residual j k = 0 := by
  intro d hv hg ha limit heavy
  have exclude (bad : d.checkV6AndPorts = false ∨
      ∃ j < d.τ, ∃ k < d.τ, d.residual j k ≠ 0) : False := by
    have cap := (d.leaf_closure_Fp3 bV bG SPLIFF_ALPHA_MAX hv hg ha limit bad
      mix sc ndm pm nds ps P).2
    have clash := Frac.lt_of_le_of_lt cap heavy
    rw [Frac.lt_def] at clash
    exact Nat.lt_irrefl _ clash
  exact ⟨by cases e : d.checkV6AndPorts with
           | true => rfl
           | false => exact False.elim (exclude (.inl e)),
    fun j hj k hk => Classical.byContradiction fun h => exclude (.inr ⟨j,hj,k,hk,h⟩)⟩

/-- The honest core verifier uses the lowered operations and the actual
ABI Gram dimensions. No strict extraction profile is needed here. -/
def HonestRun (A : Mat) (W : Nat → Vec) : Prop :=
  let p := smashiesGramParams
  let c := descriptor Cone.template.2
  let zero := fun _ : Nat => false
  let L := coneLinearOp c zero
  let offset := fun _ : Nat => coneConstVec c zero
  let G : Mat := fun a b => ip c.n (perColAffineWire p.M L offset a (W a))
    (perColAffineWire p.M L offset b (W b))
  ∀ (J α : Mat) (l r : Nat → Cubic) (rs : List Cubic),
    rs.length = 15 → AlphaBounded p α →
    (∀ a < p.K, sq p.nProj (honestProj p J W a) ≤ p.bProj*p.bProj) →
    let d : PerColInstance :=
      { M := p.M, K := p.K, τ := p.tau, m := 15, nPub := c.ties + c.outputs.length
        L := L, c_col := offset, L_pub := conePubMatrix c zero
        pubTarget := conePubTarget c zero (fun _ => zero) (fun _ => zero)
        α := α, Z := honestFold p W α, G := G }
    verifySuccinctSpliff p 15 (encodeCone c) zero (fun _ => zero) (fun _ => zero) A J
      (honestCommit p A W) (honestProj p J W) G α (honestFold p W α) l r
      (_root_.Spliff.honest 15 (d.tableFp3 l) (d.tableFp3 r)) rs = true

theorem smashies_honest_prover_completeness_and_retry_tail
    (A : Mat) (W : Nat → Vec) (widths : RowBounds Cone.template.2)
    (diagonal : ∀ a < SPLIFF_K, let v := Cone.evaluate Cone.template.2 (column (W a)) 1
                               sqNorm v.toList = v.toList.sum)
    (r : Nat → Nat) (rates : RetryCounts r) :
    HonestRun A W ∧
    (let p := smashiesGramParams
     countBin1AnyColFail p.K p.nProj p.M p.bProj W < 4^(p.nProj*p.M)) ∧
    Frac.ofDiv (r 128) (r 0) < (Frac.ofDiv 1 41)^24 ∧
    (Frac.ofDiv 1 41)^24 < Frac.twoNeg 128 ∧
    (∀ y z u, acceptShift y z u = true →
      12^2 * sqSum (z.zipWith (· - ·) y) ≤ 27894275200 * SPLIFF_LEAF_SCALARS) := by
  have spec := positive_cone_column_end_to_end_sound
  have check (a : Nat) (ha : a < SPLIFF_K) :=
    (evalCone_iff_diagonal Cone.template.2 spec.1 (W a)).mpr (diagonal a ha)
  have codec := descriptor_well_formed _ spec.1 widths
  have result := spliff_honest_completeness_and_liveness smashiesGramParams 15
    (descriptor Cone.template.2) (fun _ => false) (fun _ _ => false) (fun _ _ => false)
    A W codec rfl codec.2.2.2.2.2.2.1 (Nat.zero_le _) rfl (fun _ _ _ _ => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun a ha => (column_ports _ spec (W a) (check a ha)).1) check
  obtain ⟨count,tail⟩ := result.2 (by decide) (by decide) (by decide) (by decide)
  exact ⟨result.1,count,retry_counts_tail r rates,tail,
    fun y z u h => (accepted_shift_variance y z u h).1⟩

section Quantum
open _root_.Spliff.AdaptiveQrom _root_.Spliff.AdaptiveQrom.Quantum
open _root_.Spliff.OuterCascade

/-- Use the actual Gram parameters and the linear part of the lowered DAG. -/
def anchorFor (c : ConeDesc) (pub : Nat → Bool) (z : Mat) (den : Nat → Nat)
    (hops : List Nat) : Anchor :=
  ⟨smashiesGramParams,15,hops,z,den,coneLinearOp c pub,fun _ => coneConstVec c pub⟩

/-- The descriptor has no primary public inputs. -/
noncomputable abbrev anchor := anchorFor (descriptor Cone.template.2) default

def fsDomains := [TAG_FS_U1,TAG_FS_U2,TAG_FS_U3,TAG_FS_ALPHA,TAG_FS_SUMCHECK,
  TAG_FS_CASCADE,TAG_FS_GAUSS,TAG_FS_LINEAR]

/-- The two openings have different moduli. Q36 needs the scalar gcd
hypothesis. The P_LS fork uses the actual polynomial transform. -/
theorem smashies_adaptive_qrom_and_cascade_soundness
    {W X V Y : Type} {N M : Nat} [Register W] [Register X] [DecidableEq X] [NeZero N]
    [Register V] [Register Y] [DecidableEq Y] [NeZero M]
    (z : Mat) (den : Nat → Nat) (hops : List Nat)
    (pin : (anchor z den hops).Pinned) (bad : (anchor z den hops).FalseOpening)
    (fresh : Bool)
    (dualReal : _root_.Spliff.AdaptiveQrom.Game W X N)
    (dual : Experiment ((anchor z den hops).protocol fresh) W X N)
    (ext : Measurement (Basis W X N))
    (inj : ∀ s, (ext.key s).InjectiveOnShort SPLIFF_M)
    (plainReal : _root_.Spliff.AdaptiveQrom.Game V Y M)
    (plain : Experiment ((anchor z den hops).protocol fresh) V Y M)
    (measured : Measurement (Basis V Y M))
    (mlwe collapse binding : Rat)
    (switch : dualReal.chance - winProb dual.alg (ext.measuredWin (anchor z den hops) dual) ≤ mlwe)
    (gap : plainReal.chance - winProb plain.alg (measured.measuredWin (anchor z den hops) plain) ≤ collapse)
    (pair : winProb plain.alg (fun _ => measured.pairCollision (anchor z den hops)) ≤ binding)
    (s : Hop) (wit : Mat) (b : Nat) (r t : List _root_.Spliff.OuterCascade.F) (c₀ c₁ : Vec)
    (pre : s.Committed wit b) (safe : 2 * _root_.Spliff.Split.bound s.cols b < P_LS)
    (single : s.cols = SPLIFF_LEAF_COLS) (a₀ : s.Accept b r t c₀) (a₁ : s.Accept b r t c₁)
    (cop : Int.gcd (c₁ 0 - c₀ 0) (Q36 : Int) = 1)
    (f : Fork) (fork : f.Valid) :
    fsDomains.Nodup ∧ (anchor z den hops).rounds fresh = 17 + hops.sum + fresh.toNat ∧
    dualReal.chance ≤ mlwe + ((dual.alg.steps.length : Rat)+1)^2 * (2*(anchor z den hops).maxRate) ∧
    (let rhs := (2*(plain.alg.steps.length : Rat)+1)^4 * plain.openingProbability 2 +
       ((plain.alg.steps.length : Rat)+1)^2 * (2*_root_.Spliff.AdaptiveQrom.value scRate)
     winProb plain.alg plain.success ≤ rhs ∧ plainReal.chance ≤ collapse + (binding + rhs)) ∧
    HopGeneralOutcome s wit b r t c₀ (fun _ => c₁) ∧ f.Opens ∧
    (∀ i, slotMul i (PlsUnitsAndDerived.transformInverse (vecSubInt f.c₀ f.c₁) i)
      (toSlotRing (transform (vecSubInt f.c₀ f.c₁)) i) = slotOne) := by
  let a := anchor z den hops
  have pos : 0 < a.B := by change 0 < (127 : Int).toNat; decide
  have tau : 1 ≤ a.gp.tau := by change 1 ≤ SPLIFF_TAU; decide
  have bounds := spliff_bona_fide_adaptive_qrom_soundness a pin pos tau bad fresh dualReal dual
    ext inj plainReal plain measured mlwe collapse binding switch gap pair
  have raw := spliff_composed_multiround_qrom_soundness a pin pos tau bad fresh plain
  have cascade := lyubashevsky_seiler_single_col_sound pre
    (Nat.lt_trans safe (by decide : P_LS < Q36)) single a₀ a₁ cop
  obtain ⟨sz,nz,_,_⟩ := PlsUnitsAndDerived.challenge_difference f.c₀ f.c₁
    fork.1 fork.2.1 fork.2.2.1
  have diff := (PlsUnitsAndDerived.pls_unconditional_two_transcript_opening_extraction
    f.key f.root f.c₀ f.c₁ f.z₀ f.z₁ SPLIFF_RESP_LINF_MAX fork.1 fork.2.1 fork.2.2.1
    fork.2.2.2.1 fork.2.2.2.2.1 fork.2.2.2.2.2.1 fork.2.2.2.2.2.2.1 fork.2.2.2.2.2.2.2)
  exact ⟨by decide,rfl,bounds.1,⟨raw,bounds.2.1⟩,cascade,diff.1,
    PlsUnitsAndDerived.bounded_coefficients_unit _ sz nz
      (fun i hi => Nat.le_trans (diff.2.2.1 i hi) (by decide))⟩
end Quantum

open _root_.Spliff.ZK PositiveConeGram.Gadgets

def ruleCount (w : Witness) :=
  w.covenants.1.isSome.toNat + w.covenants.2.isSome.toNat

theorem rule_count_exact (w : Witness) :
    ruleCount w = ([w.covenants.1,w.covenants.2].filterMap id).length ∧ ruleCount w ≤ 2 := by
  unfold ruleCount
  cases w.covenants.1 <;> cases w.covenants.2 <;> simp

def work (s : SpliffStatement) (w : Witness) (base budget : Nat) :=
  scheduledColumns s.priceE6 (base + 3 * ruleCount w) (budget - ruleCount w)

theorem schedule_public (s : SpliffStatement) (w : Witness) (base budget : Nat)
    (ok : w.covenantsOK s) (fits : ruleCount w ≤ budget) :
    work s w base budget = scheduledColumns s.priceE6 base budget := by
  by_cases free : s.priceE6 = 0
  · simp [work,ruleCount,unpriced_covenants_absent ok free]
  have pos : 0 < s.priceE6 := by omega
  exact (priced_schedule_independent s.priceE6 base budget _ pos fits).trans
    (by simp [scheduledColumns,pos])

abbrev ZCoin := ConcreteZkCoin P_LS SPLIFF_NSIS 15 SPLIFF_TAU SPLIFF_M
abbrev ZView := Option (ConcreteZkView P_LS SPLIFF_NSIS 15 SPLIFF_TAU SPLIFF_M)
abbrev Pad := Fin SPLIFF_NSIS → Residue (P_LS : Int)

/-- Inputs to the finite, uniform-box experiment. No identification of its
randomness space with a seeded Gaussian sampler is assumed. -/
structure ExperimentData where
  A : Mat
  alpha : Mat
  W : Nat → Vec
  pad : Pad → Pad
  rs : Nat → Cubic
  wit : SumcheckTranscript 15
  left : Cubic
  right : Cubic
  mask : Nat
  coins : List ZCoin

def ExperimentData.Valid (x : ExperimentData) : Prop :=
  ValidSumcheckChain 15 x.rs x.wit ∧
  SPLIFF_Z_MAX ≤ x.mask ∧
  AlphaBounded smashiesGramParams x.alpha ∧
  (∀ a < SPLIFF_K, IsBinaryVec SPLIFF_M (x.W a)) ∧
  ValidFullZkCoinSpace x.mask x.coins

def ExperimentData.real (x : ExperimentData) : ZCoin → ZView :=
  mkRealZkView (q := P_LS) (by decide) SPLIFF_NSIS SPLIFF_M 15 SPLIFF_TAU SPLIFF_K
    x.pad x.A (x.W 0) x.rs x.wit x.left x.right x.mask SPLIFF_Z_MAX x.alpha x.W

def ExperimentData.hybrid (x : ExperimentData) : ZCoin → ZView :=
  mkHyb1UniformPadView (q := P_LS) (by decide) SPLIFF_NSIS SPLIFF_M 15 SPLIFF_TAU SPLIFF_K
    x.A (x.W 0) x.rs x.wit x.left x.right x.mask SPLIFF_Z_MAX x.alpha x.W

def ExperimentData.sim (x : ExperimentData) : ZCoin → ZView :=
  mkSimZkView x.rs x.mask SPLIFF_Z_MAX

def ExperimentData.shift (x : ExperimentData) (j i : Nat) :=
  sumR SPLIFF_K (fun a => x.W a i * x.alpha a j)

theorem shift_bound (x : ExperimentData) (h : x.Valid) :
    InBoxMat SPLIFF_M SPLIFF_TAU SPLIFF_Z_MAX x.shift := by
  intro j hj i hi
  have aux (k : Nat) (hk : k ≤ SPLIFF_K) :
      let s := sumR k (fun a => x.W a i * x.alpha a j)
      (      -((k : Int)*127) ≤ s ∧ s ≤ (k : Int)*127) := by
    induction k with
    | zero => simp [sumR]
    | succ k ih =>
      have ha : -(127 : Int) ≤ x.alpha k j ∧ x.alpha k j ≤ 127 := h.2.2.1 k hk j hj
      have prev := ih (by omega)
      rcases h.2.2.2.1 k hk i hi with e|e <;> simp only [sumR,e,Int.zero_mul,Int.one_mul] <;> omega
  exact aux SPLIFF_K (Nat.le_refl _)

def Hiding (x : ExperimentData) : Prop :=
  OnePreimage (shiftLibraMask 15 x.wit (zeroWitnessTranscript 15)) ∧
  (∀ Z, InBoxMat SPLIFF_M SPLIFF_TAU ((x.mask : Int) - SPLIFF_Z_MAX) Z →
    ∃ R, InBoxMat SPLIFF_M SPLIFF_TAU x.mask R ∧
      (∀ j < SPLIFF_TAU, ∀ i < SPLIFF_M, realMaskedZ SPLIFF_K x.W x.alpha R j i = Z j i) ∧
      ∀ T, (∀ j < SPLIFF_TAU, ∀ i < SPLIFF_M, realMaskedZ SPLIFF_K x.W x.alpha T j i = Z j i) →
        ∀ j < SPLIFF_TAU, ∀ i < SPLIFF_M, T j i = R j i) ∧
  (∀ D : ZView → Bool, (x.coins.filter (fun c => D (x.hybrid c))).length =
    (x.coins.filter (fun c => D (x.sim c))).length) ∧
  ∀ D : ZView → Bool, distAdv x.coins x.real x.sim D ≤ distAdv x.coins x.real x.hybrid D

theorem smashies_hvzk_simulator_and_mlwe_hiding (x : ExperimentData) (h : x.Valid) :
    Hiding x ∧
    ∀ (s : SpliffStatement) (w : Witness) (base budget : Nat),
      w.covenantsOK s → ruleCount w ≤ budget →
      ∀ D : Nat → ZView → Bool,
        (x.coins.filter (fun c => D (work s w base budget) (x.hybrid c))).length =
        (x.coins.filter (fun c => D (scheduledColumns s.priceE6 base budget) (x.sim c))).length := by
  have rank := production_blinding_rank_certified.1
  have regime : CertifiedRejectionRegime SPLIFF_Z_MAX (12*SPLIFF_Z_MAX) x.mask :=
    ⟨Nat.le_refl _,h.2.1⟩
  have bound := shift_bound x h
  have red (D : ZView → Bool) := concrete_zk_simulator_mlwe_reduction (q := P_LS)
    (by decide) SPLIFF_NSIS SPLIFF_M 3584 15 SPLIFF_TAU SPLIFF_K rank (by decide)
    x.pad x.A (x.W 0) x.rs x.wit h.1 x.left x.right x.mask SPLIFF_Z_MAX _ regime
    x.alpha x.W (fun j i => bound j.val j.isLt i.val i.isLt) x.coins h.2.2.2.2 D
  have same (D : ZView → Bool) :
      (x.coins.filter (fun c => D (x.hybrid c))).length =
      (x.coins.filter (fun c => D (x.sim c))).length := (red D).2.2.2.2.1
  have interior : InBoxMat SPLIFF_M SPLIFF_TAU ((x.mask : Int) - SPLIFF_Z_MAX)
      (fun _ _ => 0) := by
    intro _ _ _ _
    have := h.2.1
    dsimp
    omega
  have core := spliff_zero_knowledge_simulator_hiding (q := P_LS) (by decide)
    SPLIFF_NSIS SPLIFF_M 3584 15 rank (by decide) x.A x.A (x.W 0) x.W x.W x.alpha
    x.rs x.wit h.1 x.left x.right SPLIFF_TAU SPLIFF_K x.mask SPLIFF_Z_MAX _ regime
    x.alpha x.W _ bound interior x.coins h.2.2.2.2.1 x.real x.hybrid x.sim same
  refine ⟨⟨(core (fun _ => true)).2.1.2.1, ?_,same,fun D => (core D).2.2.2⟩,?_⟩
  · intro Z hint
    have hit := hvzk_interior_box_pointwise_uniform SPLIFF_M SPLIFF_TAU SPLIFF_K
      x.mask SPLIFF_Z_MAX h.2.1 x.alpha x.W x.W Z bound bound hint
    exact ⟨_,hit.1,hit.2.1,hit.2.2.1⟩
  · intro s w base budget ok fits D
    rw [schedule_public s w base budget ok fits]
    exact same (D _)

end
end Smashies.SpliffCoreBridge
