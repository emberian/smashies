-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Protocol.TachyonNullifiers
import Smashies.System.FinancialCoalgebra
import Smashies.System.ChainedProtocolLife
import Smashies.System.ProtocolProgress

namespace Smashies
open Spliff SpliffAbi Located ChainedProtocolLife

namespace BlindRendezvous

structure Lot where
  vault : ByteArray
  priceE6 : Nat
  slot : Nat
  qtyA : Nat
  qtyB : Nat
  secret : ByteArray

def Lot.canonical (l : Lot) :=
  l.vault.size = 32 ∧ l.priceE6 < 2^64 ∧ l.slot < 2^64 ∧ l.qtyA < 2^64 ∧
  l.qtyB < 2^64 ∧ l.secret.size = 32

def Lot.message (l : Lot) :=
  frame #[tag 0x3D,l.vault,le l.priceE6 8,le l.slot 8,le l.qtyA 8,le l.qtyB 8,l.secret]

def Lot.blindLotTag32 (l : Lot) := sha256 l.message

private theorem lot_ext {x y : Lot} (v : x.vault = y.vault)
    (p : x.priceE6 = y.priceE6) (t : x.slot = y.slot) (a : x.qtyA = y.qtyA)
    (b : x.qtyB = y.qtyB) (s : x.secret = y.secret) : x = y := by
  cases x; cases y
  simp only [Lot.mk.injEq]
  exact ⟨v,p,t,a,b,s⟩

private theorem frame_seven (a b c d e f g : ByteArray) :
    frame #[a,b,c,d,e,f,g] = a ++ (b ++ (c ++ (d ++ (e ++ (f ++ g))))) := by
  simp only [frame_eq_list_foldl,List.foldl_cons,List.foldl_nil,
    ByteArray.empty_append,ByteArray.append_assoc]

private theorem lot_unique {l r : Lot} (left : l.canonical) (right : r.canonical)
    (e : l.message = r.message) : l = r := by
  simp only [Lot.message,frame_seven] at e
  have v := separate (separate e rfl).2 (left.1.trans right.1.symm)
  have p := separate v.2 (by simp only [le_size])
  have t := separate p.2 (by simp only [le_size])
  have a := separate t.2 (by simp only [le_size])
  have b := separate a.2 (by simp only [le_size])
  exact lot_ext v.1 (le_inj left.2.1 right.2.1 p.1)
    (le_inj left.2.2.1 right.2.2.1 t.1)
    (le_inj left.2.2.2.1 right.2.2.2.1 a.1)
    (le_inj left.2.2.2.2.1 right.2.2.2.2.1 b.1) b.2

private theorem hash_binding (a b : ByteArray) (h : sha256 a = sha256 b) :
    a = b ∨ Collision [a] [b] := by
  by_cases e : a = b
  · exact .inl e
  · exact .inr ⟨a,.head _,b,.head _,e,h⟩

theorem rendezvous_tag_binds_canonical_lot_or_located_collision {l r : Lot}
    (left : l.canonical) (right : r.canonical) (h : l.blindLotTag32 = r.blindLotTag32) :
    l = r ∨ Collision [l.message] [r.message] :=
  (hash_binding l.message r.message h).imp_left (lot_unique left right)

structure ReadyCrossTicket where
  orderId : ByteArray
  side : Bool
  blindLotTag32 : ByteArray
  readyReceiptKey : ByteArray
  expirySlot : Nat
  arrivalSeq : Nat
  deriving DecidableEq

def ReadyCrossTicket.bytes (m : ReadyCrossTicket) :=
  frame #[m.orderId,tag m.side.toUInt8,m.blindLotTag32,m.readyReceiptKey,
    le m.expirySlot 8,le m.arrivalSeq 8]

def ReadyCrossTicket.valid (m : ReadyCrossTicket) : Bool :=
  m.orderId.size == 32 && m.blindLotTag32.size == 32 && m.readyReceiptKey.size == 32 &&
  m.expirySlot < 2^64 && m.arrivalSeq < 2^64

theorem ticket_fields_spec (m : ReadyCrossTicket) (h : m.valid) :
    m.orderId.size = 32 ∧ m.blindLotTag32.size = 32 ∧ m.readyReceiptKey.size = 32 ∧
    m.expirySlot < 2^64 ∧ m.arrivalSeq < 2^64 ∧
    m.bytes = m.orderId ++ tag m.side.toUInt8 ++ m.blindLotTag32 ++ m.readyReceiptKey ++
      le m.expirySlot 8 ++ le m.arrivalSeq 8 ∧ m.bytes.size = 113 := by
  simp only [ReadyCrossTicket.valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at h
  obtain ⟨a,b,c,d,e⟩ := h
  refine ⟨a,b,c,d,e,?_,?_⟩ <;>
    simp [ReadyCrossTicket.bytes,frame_eq_list_foldl,le_size,tag_size,a,b,c]

/-- Local to the maker. The public expiry is a receipt TTL capped by the
maker's expiry. A B seller uses the reciprocal price comparison. -/
def qualifies (t : Terms) (l : Lot) (side : Bool) (branch conf earliest remaining ttl : Nat) :=
  l.slot ≤ ttl && ttl ≤ t.expiry && l.qtyA > 0 && l.qtyB > 0 &&
  l.qtyA*l.priceE6 == l.qtyB*1000000 &&
  (if side then t.permits (branch%128) l.priceE6 conf l.slot && earliest ≤ l.slot &&
     l.qtyA ≥ t.minOut && l.qtyB == remaining && remaining == t.locked && branch ≤ 1 &&
     l.qtyB*1000000*(10000-t.slipBps) ≤ l.qtyA*l.priceE6*10000
   else t.eligible branch l.priceE6 conf l.slot earliest remaining l.qtyA l.qtyB)

theorem qualifies_iff (t : Terms) (l : Lot) (side : Bool)
    (branch conf earliest remaining ttl : Nat) :
    qualifies t l side branch conf earliest remaining ttl = true ↔
      l.slot ≤ ttl ∧ ttl ≤ t.expiry ∧ 0 < l.qtyA ∧ 0 < l.qtyB ∧
      l.qtyA*l.priceE6 = l.qtyB*1000000 ∧
      (if side then t.permits (branch%128) l.priceE6 conf l.slot = true ∧
        earliest ≤ l.slot ∧ t.minOut ≤ l.qtyA ∧ l.qtyB = remaining ∧
        remaining = t.locked ∧ branch ≤ 1 ∧
        l.qtyB*1000000*(10000-t.slipBps) ≤ l.qtyA*l.priceE6*10000
       else t.eligible branch l.priceE6 conf l.slot earliest remaining l.qtyA l.qtyB = true) := by
  cases side <;> simp [qualifies,and_assoc]

def submit (t : Terms) (l : Lot) (side : Bool) (id receipt : ByteArray)
    (branch conf earliest remaining ttl seq : Nat) : Option ReadyCrossTicket :=
  if qualifies t l side branch conf earliest remaining ttl then
    some ⟨id,side,l.blindLotTag32,receipt,ttl,seq⟩
  else none

/-- Conditional noninterference for the matcher projection. Public
identifiers, receipt TTL, arrival and eligibility are observable. The
identity on receipt metadata pairs the two fibers in both directions. -/
theorem modeB_matcher_zero_policy_leakage_bijection (t₁ t₂ : Terms) (l : Lot)
    (side : Bool) (branch₁ branch₂ conf start₁ start₂ rem₁ rem₂ ttl : Nat)
    (ok₁ : qualifies t₁ l side branch₁ conf start₁ rem₁ ttl)
    (ok₂ : qualifies t₂ l side branch₂ conf start₂ rem₂ ttl) :
    ∀ id receipt seq,
    let a := submit t₁ l side id receipt branch₁ conf start₁ rem₁ ttl seq
    let b := submit t₂ l side id receipt branch₂ conf start₂ rem₂ ttl seq
    a = b ∧ a.map ReadyCrossTicket.bytes = b.map ReadyCrossTicket.bytes ∧
    ∀ m, a = some m ↔ m = ⟨id,side,l.blindLotTag32,receipt,ttl,seq⟩ := by
  intro id receipt seq
  simp [submit,ok₁,ok₂,eq_comm]

abbrev Line := List ReadyCrossTicket
abbrev Bucket := Bool → Line

/-- The order registry is shared by buckets and outlives dequeue and
expiry. Receipt authentication is supplied by the settlement layer. -/
structure Registry where
  next : Nat
  seen : ByteArray → Bool
  lines : ByteArray → Bucket

def emptyQueue : Registry := ⟨0,fun _ => false,fun _ _ => []⟩

def Registry.ordered (q : Registry) :=
  ∀ k side, (q.lines k side).Pairwise (fun a b => a.arrivalSeq < b.arrivalSeq) ∧
    ∀ m ∈ q.lines k side, m.blindLotTag32 = k ∧ m.side = side ∧
      m.arrivalSeq < q.next ∧ q.seen m.orderId = true

theorem empty_ordered : emptyQueue.ordered := by simp [Registry.ordered,emptyQueue]

def enqueue (q : Registry) (m : ReadyCrossTicket) (authenticated : Bool) : Option Registry :=
  if authenticated && m.valid && !q.seen m.orderId && m.arrivalSeq == q.next then
    some ⟨q.next+1,fun id => id == m.orderId || q.seen id,fun k s =>
      if m.blindLotTag32 = k ∧ m.side = s then q.lines k s ++ [m] else q.lines k s⟩
  else none

theorem enqueue_preserves_fifo {q u : Registry} (ordered : q.ordered)
    {m : ReadyCrossTicket} {auth : Bool} (run : enqueue q m auth = some u) :
    u.ordered ∧ u.next = q.next+1 ∧ q.seen m.orderId = false ∧ u.seen m.orderId = true ∧
    (∀ id, q.seen id → u.seen id) ∧
    (∀ x proof, x.orderId = m.orderId → enqueue u x proof = none) := by
  unfold enqueue at run
  split at run <;> try contradiction
  rename_i h
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at h
  cases run
  refine ⟨?_,rfl,h.1.2,by simp,fun id e => by simp [e],?_⟩
  · intro k s
    obtain ⟨sort,fields⟩ := ordered k s
    simp only
    split
    · rename_i same
      refine ⟨List.pairwise_append.mpr ⟨sort,by simp,?_⟩,?_⟩
      · intro a ha b hb
        simp only [List.mem_singleton] at hb
        rw [hb,h.2]
        exact (fields a ha).2.2.1
      · intro x hx
        rcases List.mem_append.mp hx with mem | mem
        · obtain ⟨a,b,c,d⟩ := fields x mem
          exact ⟨a,b,by omega,by simp [d]⟩
        · rw [List.mem_singleton.mp mem]
          exact ⟨same.1,same.2,by omega,by simp⟩
    · refine ⟨sort,?_⟩
      intro x hx
      obtain ⟨a,b,c,d⟩ := fields x hx
      exact ⟨a,b,by omega,by simp [d]⟩
  · intro x proof same
    simp [enqueue,same]

theorem enqueue_complete {q : Registry} {m : ReadyCrossTicket}
    (valid : m.valid) (fresh : q.seen m.orderId = false) (seq : m.arrivalSeq = q.next) :
    ∃ u, enqueue q m true = some u ∧
      u.lines m.blindLotTag32 m.side = q.lines m.blindLotTag32 m.side ++ [m] := by
  simp [enqueue,valid,fresh,seq]

def prune (now : Nat) (xs : Line) := xs.filter fun x => decide (now ≤ x.expirySlot)

/-- Constant work on the two indexed heads. Full stale-entry compaction
and index maintenance are separate costs in this reference implementation. -/
def popHeads (a b : Line) : Option (ReadyCrossTicket × ReadyCrossTicket × Line × Line) :=
  match a,b with
  | x::xs,y::ys => if x.orderId ≠ y.orderId then some (x,y,xs,ys) else none
  | _,_ => none

def stepRendezvousQueue (q : Registry) (k : ByteArray) (now : Nat) :
    Option (ReadyCrossTicket × ReadyCrossTicket) × Registry :=
  let a := prune now (q.lines k false)
  let b := prune now (q.lines k true)
  let update := fun (xs ys : Line) =>
    {q with lines := fun j s => if j = k then (if s then ys else xs) else q.lines j s}
  match popHeads a b with
  | none => (none,update a b)
  | some (x,y,xs,ys) => (some (x,y),update xs ys)

private theorem pruned_line {q : Registry} (ordered : q.ordered) (k : ByteArray)
    (side : Bool) (now : Nat) :
    let xs := prune now (q.lines k side)
    xs.Pairwise (fun a b => a.arrivalSeq < b.arrivalSeq) ∧
    ∀ x ∈ xs, x.blindLotTag32 = k ∧ x.side = side ∧ x.arrivalSeq < q.next ∧
      q.seen x.orderId ∧ now ≤ x.expirySlot := by
  refine ⟨(ordered k side).1.filter _,?_⟩
  intro x mem
  obtain ⟨hm,live⟩ := List.mem_filter.mp mem
  obtain ⟨a,b,c,d⟩ := (ordered k side).2 x hm
  exact ⟨a,b,c,d,of_decide_eq_true live⟩

theorem rendezvous_fifo_fair_and_no_stale_match {q u : Registry} (ordered : q.ordered)
    (k : ByteArray) (now : Nat) {a b : ReadyCrossTicket}
    (run : stepRendezvousQueue q k now = (some (a,b),u)) :
    a.side = false ∧ b.side = true ∧ a.blindLotTag32 = k ∧ b.blindLotTag32 = k ∧
    now ≤ a.expirySlot ∧ now ≤ b.expirySlot ∧ a.orderId ≠ b.orderId ∧
    prune now (q.lines k false) = a :: u.lines k false ∧
    prune now (q.lines k true) = b :: u.lines k true ∧
    (∀ x ∈ u.lines k false, a.arrivalSeq < x.arrivalSeq) ∧
    (∀ x ∈ u.lines k true, b.arrivalSeq < x.arrivalSeq) := by
  have A := pruned_line ordered k false now
  have B := pruned_line ordered k true now
  unfold stepRendezvousQueue at run
  simp only at run A B
  cases ha : prune now (q.lines k false) with
  | nil => simp [ha,popHeads] at run
  | cons x xs =>
    cases hb : prune now (q.lines k true) with
    | nil => simp [ha,hb,popHeads] at run
    | cons y ys =>
      rw [ha] at A
      rw [hb] at B
      by_cases eq : x.orderId = y.orderId
      · simp [ha,hb,popHeads,eq] at run
      simp [ha,hb,popHeads,eq] at run
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := run
      obtain ⟨ta,sa,_,_,la⟩ := A.2 x (.head _)
      obtain ⟨tb,sb,_,_,lb⟩ := B.2 y (.head _)
      refine ⟨sa,sb,ta,tb,la,lb,eq,by simp,by simp,?_,?_⟩ <;> simp
      · exact (List.pairwise_cons.mp A.1).1
      · exact (List.pairwise_cons.mp B.1).1

private theorem subline {q : Registry} (ordered : q.ordered) (k : ByteArray)
    (s : Bool) (now : Nat) (xs : Line) (sub : xs.Sublist (prune now (q.lines k s))) :
    xs.Pairwise (fun a b => a.arrivalSeq < b.arrivalSeq) ∧
    ∀ m ∈ xs, m.blindLotTag32 = k ∧ m.side = s ∧ m.arrivalSeq < q.next ∧
      q.seen m.orderId = true ∧ now ≤ m.expirySlot := by
  have h := pruned_line ordered k s now
  exact ⟨h.1.sublist sub,fun m mem => h.2 m (sub.subset mem)⟩

theorem step_preserves_registry {q : Registry} (ordered : q.ordered) (k : ByteArray) (now : Nat) :
    let u := (stepRendezvousQueue q k now).2
    u.ordered ∧ u.seen = q.seen ∧ u.next = q.next ∧
    (∀ s m, m ∈ u.lines k s → now ≤ m.expirySlot) ∧
    (∀ j, j ≠ k → u.lines j = q.lines j) := by
  intro u
  have parts : u.seen = q.seen ∧ u.next = q.next ∧
      (∀ j, j ≠ k → u.lines j = q.lines j) ∧
      ∀ s, (u.lines k s).Sublist (prune now (q.lines k s)) := by
    unfold u stepRendezvousQueue
    simp only
    split
    · exact ⟨rfl,rfl,fun j ne => by simp [ne],fun s => by cases s <;> simp⟩
    · rename_i a b xs ys eq
      unfold popHeads at eq
      split at eq <;> try contradiction
      rename_i _ _ _ _ ha hb
      split at eq <;> try contradiction
      cases eq
      refine ⟨rfl,rfl,fun j ne => by simp [ne],?_⟩
      intro s
      cases s <;> simp [ha,hb]
  obtain ⟨seen,next,other,sub⟩ := parts
  have live := fun s => subline ordered k s now _ (sub s)
  refine ⟨?_,seen,next,fun s m mem => ((live s).2 m mem).2.2.2.2,other⟩
  intro j s
  rw [seen,next]
  by_cases eq : j = k
  · subst j
    refine ⟨(live s).1,?_⟩
    intro m mem
    obtain ⟨a,b,c,d,_⟩ := (live s).2 m mem
    exact ⟨a,b,c,d⟩
  · rw [other j eq]
    exact ordered j s

end BlindRendezvous

namespace Tachyon
open Coalgebra

/-- Nullifiers are the interior shifted 256-bit values used by the index. -/
def InRange (n : Nat) := 0 < n ∧ n < top

private theorem adjacent_witness (xs : List Nat) (n prev : Nat) (lo : prev < n)
    (hi : n < top) (absent : n ∉ xs) :
    let ps := prev :: (xs ++ [top])
    ∃ i a b, i ≤ xs.length ∧ ps[i]? = some a ∧ ps[i+1]? = some b ∧ a < n ∧ n < b := by
  induction xs generalizing prev with
  | nil => exact ⟨0,prev,top,Nat.le_refl _,rfl,rfl,lo,hi⟩
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at absent
    by_cases less : n < x
    · exact ⟨0,prev,x,Nat.zero_le _,rfl,rfl,lo,less⟩
    obtain ⟨i,a,b,le,ha,hb,lt,gt⟩ := ih x (by omega) absent.2
    exact ⟨i+1,a,b,Nat.succ_le_succ le,ha,hb,lt,gt⟩

structure Opening where
  index : Nat
  gap : GapLeaf
  path : Path

def Opening.accepts (z : Opening) (root : ByteArray) (d n : Nat) :=
  verifyGap root d z.index n z.gap z.path

theorem gap_complete {t : GapTree} {n : Nat} (h : Honest t) (valid : InRange n)
    (absent : n ∉ t.cuts) :
    ∃ z : Opening, z.accepts t.root t.depth n ∧ t.get z.index = some z.gap ∧
      z.path = t.opening z.index := by
  obtain ⟨i,a,b,bound,ha,hb,lo,hi⟩ := adjacent_witness t.cuts n 0 valid.1 valid.2 absent
  have atGap : lookup t.cuts i = some ⟨a,b⟩ := by simp [lookup,points,ha,hb]
  have fits := Nat.lt_of_le_of_lt bound h.fits
  obtain ⟨walked,shapeOk⟩ := path_correct (bottom t.cuts) i t.depth (by simp [bottom]) fits
  have topBound := (gap_excludes _ _ _ h.sorted atGap).2.1
  refine ⟨⟨i,⟨a,b⟩,t.opening i⟩,?_,atGap,rfl⟩
  apply decide_eq_true
  refine ⟨fits,lo,hi,topBound,shapeOk,?_⟩
  have eq : bottom t.cuts i = sha256 (leafMsg (some ⟨a,b⟩)) := by simp [bottom,atGap]
  rw [eq] at walked
  exact walked.trans h.anchored.symm


/-- The history depth is supplied by the opener. Prove binding even for
the wrong depth by following the path from the root back to a leaf.
A branch preimage has 66 bytes. Leaf preimages have 1 or 67. -/
def nodeMessage (xs : List Nat) : Nat → Nat → ByteArray
  | 0,i => leafMsg (lookup xs i)
  | d+1,i => branchTag ++ (iterate up d (bottom xs) (2*i) ++ iterate up d (bottom xs) (2*i+1))

private theorem digest_at (xs : List Nat) (d i : Nat) :
    iterate up d (bottom xs) i = sha256 (nodeMessage xs d i) := by
  cases d with
  | zero => rfl
  | succ d => rw [iterate_succ]; rfl

private theorem digest_size (xs : List Nat) (d i : Nat) :
    (iterate up d (bottom xs) i).size = 32 := by rw [digest_at,sha256_size]

private theorem walk_size (x : ByteArray) (p : Path) (h : x.size = 32) :
    (walk branchTag x p).size = 32 := by
  induction p generalizing x with
  | nil => exact h
  | cons f p ih =>
    simp only [walk,List.foldl_cons] at ih ⊢
    exact ih (sha256 (msg branchTag f x)) (sha256_size _)

private theorem trace_push (x : ByteArray) (p : Path) (f : Located.Frame) :
    trace branchTag x (p ++ [f]) =
      trace branchTag x p ++ [msg branchTag f (walk branchTag x p)] := by
  induction p generalizing x with
  | nil => rw [List.nil_append,trace_cons]; rfl
  | cons a p ih =>
    simp only [List.cons_append,trace_cons,ih,walk,List.foldl_cons]

private theorem leaf_width (g : Option GapLeaf) :
    (leafMsg g).size = 1 ∨ (leafMsg g).size = 67 := by
  cases g with
  | none => exact .inl rfl
  | some g =>
    have w (n : Nat) : (word n).size = 33 := by simp [word,ByteArray.size]
    exact .inr (by simp [leafMsg,w,tag_size])

private def Binary (p : Path) :=
  ∀ f ∈ p, (f.before.size = 0 ∧ f.after.size = 32) ∨
    (f.before.size = 32 ∧ f.after.size = 0)

private theorem binary_shape {p : Path} {i d : Nat} (shapeOK : widths p = shape 2 i d) :
    Binary p := by
  induction d generalizing p i with
  | zero =>
    have h : p = [] := List.map_eq_nil_iff.mp shapeOK
    simp [h,Binary]
  | succ d ih =>
    unfold shape at shapeOK
    rw [steps_succ] at shapeOK
    cases p with
    | nil => contradiction
    | cons a p =>
      simp only [widths,List.map_cons,List.cons.injEq,Prod.mk.injEq] at shapeOK
      intro f mem
      rcases List.mem_cons.mp mem with rfl | h
      · omega
      · exact ih (i := i/2) shapeOK.2 f h

def TreeCollision (t : GapTree) (z : Opening) :=
  ∃ d ≤ t.depth, ∃ j, Collision (hashes (some z.gap) z.path) [nodeMessage t.cuts d j]

set_option maxHeartbeats 65000 in
private theorem follow {t : GapTree} {g : GapLeaf} {n : Nat} (honest : Honest t)
    (contains : g.contains n) (bound : g.hi ≤ top) (d j : Nat) (hd : d ≤ t.depth)
    (p : Path) (bin : Binary p)
    (root : walk branchTag (sha256 (leafMsg (some g))) p = iterate up d (bottom t.cuts) j) :
    n ∉ t.cuts ∨ ∃ k ≤ d, ∃ i, Collision (hashes (some g) p) [nodeMessage t.cuts k i] := by
  induction d generalizing p j with
  | zero =>
    rw [digest_at] at root
    rcases List.eq_nil_or_concat p with rfl | ⟨q,f,hp⟩
    · by_cases eq : leafMsg (some g) = leafMsg (lookup t.cuts j)
      · have ha : ∀ x, lookup t.cuts j = some x → x.lo ≤ top ∧ x.hi ≤ top := by
          intro x h
          have info := gap_excludes _ _ _ honest.sorted h
          exact ⟨info.1,info.2.1⟩
        have same := leaf_unique g _ ⟨Nat.le_trans (Nat.le_of_lt
          (Nat.lt_trans contains.1 contains.2)) bound,bound⟩ ha eq
        exact .inl ((gap_excludes _ _ _ honest.sorted same.symm).2.2 n contains)
      · exact .inr ⟨0,Nat.le_refl _,j,_,.head _,_,.head _,eq,root⟩
    · rw [List.concat_eq_append] at hp
      subst p
      have widthsOK := bin f (by simp)
      simp only [walk,List.foldl_append,List.foldl_cons,List.foldl_nil] at root
      unfold hashes
      rw [trace_push]
      refine .inr ⟨0,Nat.le_refl _,j,_,.tail _ (List.mem_append_right _ (.head _)),
        _,.head _,?_,root⟩
      intro same
      have len := congrArg ByteArray.size same
      have leaf := leaf_width (lookup t.cuts j)
      simp only [msg_bytes,ByteArray.size_append,walk_size _ _ (sha256_size _),
        show branchTag.size = 2 by rfl,nodeMessage] at len
      omega
  | succ d ih =>
    rw [digest_at] at root
    rcases List.eq_nil_or_concat p with rfl | ⟨q,f,hp⟩
    · refine .inr ⟨_,Nat.le_refl _,j,_,.head _,_,.head _,?_,root⟩
      intro same
      have len := congrArg ByteArray.size same
      simp only [nodeMessage,ByteArray.size_append,digest_size,show branchTag.size = 2 by rfl] at len
      have := leaf_width (some g)
      omega
    rw [List.concat_eq_append] at hp
    subst p
    let x := walk branchTag (sha256 (leafMsg (some g))) q
    have hx : x.size = 32 := walk_size _ _ (sha256_size _)
    have eq : sha256 (msg branchTag f x) = sha256 (nodeMessage t.cuts (d+1) j) := by
      simpa only [x,walk,List.foldl_append,List.foldl_cons,List.foldl_nil] using root
    unfold hashes
    rw [trace_push]
    by_cases same : msg branchTag f x = nodeMessage t.cuts (d+1) j
    · rw [msg_bytes,nodeMessage] at same
      have pair := (separate same rfl).2
      have child : ∃ i, x = iterate up d (bottom t.cuts) i := by
        rcases bin f (by simp) with ⟨a,_⟩ | ⟨a,b⟩
        · have empty : f.before = .empty := ByteArray.size_eq_zero_iff.mp a
          rw [empty,ByteArray.empty_append] at pair
          exact ⟨2*j,(separate pair (hx.trans (digest_size ..).symm)).1⟩
        · have empty : f.after = .empty := ByteArray.size_eq_zero_iff.mp b
          rw [empty,ByteArray.append_empty] at pair
          exact ⟨2*j+1,(separate pair (a.trans (digest_size ..).symm)).2⟩
      obtain ⟨i,hi⟩ := child
      rcases ih i (by omega) q (fun f h => bin f (List.mem_append_left _ h)) hi with freshCut | col
      · exact .inl freshCut
      obtain ⟨k,hk,r,m,hm,y,hy,ne,e⟩ := col
      refine .inr ⟨k,by omega,r,m,?_,y,hy,ne,e⟩
      simp only [hashes,List.mem_cons,List.mem_append] at hm ⊢
      exact hm.imp_right Or.inl
    · exact .inr ⟨_,Nat.le_refl _,j,_,.tail _ (List.mem_append_right _ (.head _)),
        _,.head _,same,eq⟩

theorem untrusted_depth_sound {t : GapTree} {z : Opening} {n d : Nat}
    (honest : Honest t) (ok : z.accepts t.root d n) :
    n ∉ t.cuts ∨ TreeCollision t z := by
  obtain ⟨_,lo,hi,bound,shapeOk,root⟩ := of_decide_eq_true ok
  exact follow honest (g := z.gap) ⟨lo,hi⟩ bound t.depth 0 (Nat.le_refl _) z.path
    (binary_shape shapeOk) (root.trans honest.anchored)


abbrev FourWordL1State := WindowedTachygramState

/-- Fixed ABI with 256-bit window number, 128-bit active depth and two
32-byte digests. The mathematical transition system uses unbounded Nat.
Reject unrepresentable counters at serialization. -/
def encodeHeader (s : FourWordL1State) : Option ByteArray :=
  if s.windowIdx < 2^256 ∧ s.activeDepth < 2^128 ∧ s.activeRoot.size = 32 ∧
      s.materializedUnionRoot.size = 32 then
    some (le s.windowIdx 32 ++ (le s.activeDepth 16 ++ (s.activeRoot ++ s.materializedUnionRoot)))
  else none

theorem header_exact {s : FourWordL1State} {b : ByteArray} (ok : encodeHeader s = some b) :
    b.size = 112 ∧ b = le s.windowIdx 32 ++
      (le s.activeDepth 16 ++ (s.activeRoot ++ s.materializedUnionRoot)) := by
  unfold encodeHeader at ok
  split at ok <;> try contradiction
  rename_i h
  cases ok
  exact ⟨by simp [le_size,h.2.2.1,h.2.2.2],rfl⟩

theorem header_injective {x y : FourWordL1State} {bytes : ByteArray}
    (hx : encodeHeader x = some bytes) (hy : encodeHeader y = some bytes) : x = y := by
  unfold encodeHeader at hx hy
  split at hx <;> try contradiction
  rename_i a
  split at hy <;> try contradiction
  rename_i b
  have w := separate (Option.some.inj (hx.trans hy.symm)) (by simp only [le_size])
  have d := separate w.2 (by simp only [le_size])
  have r := separate d.2 (a.2.2.1.trans b.2.2.1.symm)
  have eq := And.intro (le_inj a.1 b.1 w.1) (And.intro (le_inj a.2.1 b.2.1 d.1) r)
  cases x; cases y
  simp only [WindowedTachygramState.mk.injEq]
  exact eq

def verifyBoth (s : FourWordL1State) (n : Nat) (a b : Opening) (depth : Nat) : Bool :=
  a.accepts s.activeRoot s.activeDepth n && b.accepts s.materializedUnionRoot depth n

def Represents (xs : List Nat) (i : Index) :=
  Honest i.active ∧ Honest i.history ∧
  ∀ n, InRange n → (n ∈ xs ↔ n ∈ i.active.cuts ∨ n ∈ i.history.cuts)

theorem fresh_honest : Honest fresh := by
  refine ⟨?_,by decide,rfl,rfl⟩
  simp [fresh,build,points]

def emptyIndex : Index := ⟨0,fresh,fresh,fresh⟩

theorem represents_empty : Represents [] emptyIndex :=
  ⟨fresh_honest,fresh_honest,by simp [emptyIndex,fresh,build]⟩

theorem header_available {xs : List Nat} {i : Index} (rel : Represents xs i)
    (counter : i.number < 2^256) (depth : i.active.depth < 2^128) :
    ∃ b, encodeHeader i.state = some b ∧ b.size = 112 := by
  have a : i.active.root.size = 32 := by rw [rel.1.anchored,digest_size]
  have h : i.history.root.size = 32 := by rw [rel.2.1.anchored,digest_size]
  simp [encodeHeader,Index.state,counter,depth,a,h,le_size]

theorem two_gap_complete {xs : List Nat} {i : Index} {n : Nat}
    (rel : Represents xs i) (valid : InRange n) (unused : n ∉ xs) :
    ∃ a b, verifyBoth i.state n a b i.history.depth ∧
      i.active.get a.index = some a.gap ∧ i.history.get b.index = some b.gap := by
  rw [rel.2.2 n valid,not_or] at unused
  obtain ⟨a,ha,ga,_⟩ := gap_complete rel.1 valid unused.1
  obtain ⟨b,hb,gb,_⟩ := gap_complete rel.2.1 valid unused.2
  exact ⟨a,b,(Bool.and_eq_true ..).mpr ⟨ha,hb⟩,ga,gb⟩

theorem two_gap_spent_collision {xs : List Nat} {i : Index} {n d : Nat} {a b : Opening}
    (rel : Represents xs i) (valid : InRange n) (spent : n ∈ xs)
    (ok : verifyBoth i.state n a b d) :
    TreeCollision i.active a ∨ TreeCollision i.history b := by
  obtain ⟨ha,hb⟩ := (Bool.and_eq_true ..).mp ok
  rcases (rel.2.2 n valid).mp spent with hot | old
  · exact .inl ((untrusted_depth_sound (z := a) (d := i.active.depth) (n := n) rel.1 ha).resolve_left
      (fun h => h hot))
  · exact .inr ((untrusted_depth_sound (z := b) (d := d) (n := n) rel.2.1 hb).resolve_left
      (fun h => h old))

/-- The observation fixes the operation on both sides of the simulation.
The indexer rebuilds the committed successor with the existing burn and
rollover functions. Its cuts and paths are off chain. -/
inductive Operation where
  | spendNullifier (nf : Nat)
  | epochRollover

def pdaStep (xs : List Nat) : Operation → Option (List Nat)
  | .spendNullifier n => if 0 < n ∧ n < top ∧ n ∉ xs then some (n::xs) else none
  | .epochRollover => some xs

def indexStep (i : Index) : Operation → Option Index
  | .spendNullifier n => burn i n
  | .epochRollover => some (rollover i)

theorem rollover_represents {xs : List Nat} {i : Index} (rel : Represents xs i) :
    Represents xs (rollover i) := by
  have facts := (rollover_prunes_hot_window i).2.2.2.2.2.2
  refine ⟨fresh_honest,facts.1,?_⟩
  intro n hn
  rw [rel.2.2 n hn,facts.2 n hn.1 hn.2]
  simp [show (rollover i).active.cuts = [] from rfl,or_comm]

theorem spend_represents {xs : List Nat} {i : Index} {n : Nat} (rel : Represents xs i) :
    (n ∈ xs ∨ ¬ InRange n) ∧ burn i n = none ∨
    (n ∉ xs ∧ InRange n) ∧ ∃ u, burn i n = some u ∧ Represents (n::xs) u := by
  by_cases valid : InRange n
  · by_cases spent : n ∈ xs
    · left
      refine ⟨.inl spent,?_⟩
      rcases (rel.2.2 n valid).mp spent with hot | old
      · by_cases hist : n ∈ i.history.cuts <;> simp [burn,guard,hist,insertNullifier,hot]
      · simp [burn,guard,old]
    · right
      have unused := (not_congr (rel.2.2 n valid)).mp spent
      obtain ⟨hot,old⟩ := not_or.mp unused
      obtain ⟨u,ins,_,_⟩ := insertion_complete i.active n valid.1 valid.2 hot
      obtain ⟨_,_,_,hon,_,mem⟩ := insertion_exact _ _ _ ins
      refine ⟨⟨spent,valid⟩,{i with active := u},by simp [burn,guard,old,ins],hon,rel.2.1,?_⟩
      intro m hm
      simp only [List.mem_cons,rel.2.2 m hm,mem m hm.1 hm.2,or_assoc]
  · left
    refine ⟨.inr valid,?_⟩
    have bad : ¬ (0 < n ∧ n < top ∧ n ∉ i.active.cuts) := fun h => valid ⟨h.1,h.2.1⟩
    by_cases hist : n ∈ i.history.cuts <;> simp [burn,guard,hist,insertNullifier,bad]

/-- Rejections stutter and emit false. A successful move emits true. -/
def observeStep {S : Type} (run : S → Operation → Option S) :
    OpenSystem Operation Unit Bool S :=
  ⟨fun op s _ y t => y = (run s op).isSome ∧ t = (run s op).getD s⟩

theorem step_agreement {xs : List Nat} {i : Index} (rel : Represents xs i) (op : Operation) :
    (pdaStep xs op).isSome = (indexStep i op).isSome ∧
    Represents ((pdaStep xs op).getD xs) ((indexStep i op).getD i) := by
  cases op with
  | epochRollover => exact ⟨rfl,rollover_represents rel⟩
  | spendNullifier n =>
    rcases spend_represents (n := n) rel with ⟨bad,no⟩ | ⟨⟨unused,lo,hi⟩,u,run,next⟩
    · have h : ¬ (0 < n ∧ n < top ∧ n ∉ xs) := fun t =>
        bad.elim t.2.2 (fun nv => nv ⟨t.1,t.2.1⟩)
      simp [pdaStep,indexStep,h,no,rel]
    · simp [pdaStep,indexStep,unused,lo,hi,run,next]

theorem tachyon_four_word_state_bisimulates_pda_nullifier_set :
    Represents [] emptyIndex ∧
    Simulates (observeStep pdaStep) (observeStep indexStep) Represents ∧
    Simulates (observeStep indexStep) (observeStep pdaStep) (fun i xs => Represents xs i) ∧
    ∀ xs i, Represents xs i → ∀ n, InRange n →
      (n ∉ xs ↔ ∃ a b d, verifyBoth i.state n a b d ∧
        i.active.get a.index = some a.gap ∧ i.history.get b.index = some b.gap) ∧
      (n ∈ xs → ∀ a b d, verifyBoth i.state n a b d →
        TreeCollision i.active a ∨ TreeCollision i.history b) := by
  refine ⟨represents_empty,?_,?_,?_⟩
  · rintro xs i rel op _ y t ⟨rfl,rfl⟩
    have h := step_agreement rel op
    exact ⟨(),_,⟨h.1,rfl⟩,h.2⟩
  · rintro i xs rel op _ y t ⟨rfl,rfl⟩
    have h := step_agreement rel op
    exact ⟨(),_,⟨h.1.symm,rfl⟩,h.2⟩
  · intro xs i rel n valid
    refine ⟨⟨?_,?_⟩,fun spent _ _ _ ok => two_gap_spent_collision rel valid spent ok⟩
    · intro unused
      obtain ⟨a,b,h⟩ := two_gap_complete rel valid unused
      exact ⟨a,b,i.history.depth,h⟩
    · rintro ⟨a,b,d,ok,ga,gb⟩ hn
      obtain ⟨aa,bb⟩ := (Bool.and_eq_true ..).mp ok
      obtain ⟨_,al,ah,_⟩ := of_decide_eq_true aa
      obtain ⟨_,bl,bh,_⟩ := of_decide_eq_true bb
      rcases (rel.2.2 n valid).mp hn with hot|old
      · exact (gap_excludes _ _ _ rel.1.sorted ga).2.2 n ⟨al,ah⟩ hot
      · exact (gap_excludes _ _ _ rel.2.1.sorted gb).2.2 n ⟨bl,bh⟩ old


open ProgramProofs World Sbpf Layout

/-- The guest's three seeds. A digest represents its unsigned value
plus one in the gap index. The guest reserves the all-zero digest. -/
def spentAddress (id vault : Pubkey) (derive : Derive) (n : Nat) :=
  (derive ["spent".toUTF8,vault,le (n-1) 32] id).1

theorem spent_address_raw_digest (id vault : Pubkey) (derive : Derive) (digest : Nat) :
    spentAddress id vault derive (digest+1) =
      (derive ["spent".toUTF8,vault,le digest 32] id).1 ∧
    (InRange (digest+1) ↔ digest < 2^256) := by
  simp [spentAddress,InRange,top]
  omega

def clearPda (id : Pubkey) (w : World) (k : Pubkey) :=
  let b := record id (w k)
  b = .empty ∨ (ProgramProofs.tag b = MAGIC_NULLIFIER_U64 ∧ b.size = NULLIFIER_DATA_LEN ∧
    readU64LE b N_OFF_SPENT = 0)

theorem pda_two_root_opening_iff {xs : List Nat} {i : Index} (rel : Represents xs i)
    (id vault : Pubkey) (derive : Derive) (w : World) (n : Nat) (low : 1 < n) (hi : n < top)
    (census : ∀ m, 1 < m → m < top → (m ∈ xs ↔ Spent id w (spentAddress id vault derive m)))
    (formed : clearPda id w (spentAddress id vault derive n) ∨
      Spent id w (spentAddress id vault derive n))
    (binding : ∀ a b d, verifyBoth i.state n a b d →
      ¬ (TreeCollision i.active a ∨ TreeCollision i.history b)) :
    clearPda id w (spentAddress id vault derive n) ↔ ∃ a b d, verifyBoth i.state n a b d := by
  have valid : InRange n := ⟨by omega,hi⟩
  constructor
  · intro clear
    have absent : n ∉ xs := by
      intro mem
      obtain ⟨_,len,bit⟩ := (census n low hi).mp mem
      rcases clear with empty | ⟨_,_,zero⟩
      · rw [empty] at len
        contradiction
      · rw [zero] at bit
        contradiction
    obtain ⟨a,b,ok,_⟩ := two_gap_complete rel valid absent
    exact ⟨a,b,i.history.depth,ok⟩
  · rintro ⟨a,b,d,ok⟩
    exact formed.resolve_right fun used =>
      binding a b d ok (two_gap_spent_collision rel valid ((census n low hi).mpr used) ok)

end Tachyon

namespace CrossVenue
open Coalgebra PropAmm Layout

/-- The maker commits to the ordered asset pair and its orientation
within this pool. Prices use B per A, in millionths, in either direction. -/
structure Route where
  assetIn : Fin 8
  assetOut : Fin 8
  sellA : Bool
  terms : Terms
  opening : ByteArray
  domain : ByteArray
  venue : ByteArray

def Route.policy (r : Route) :=
  sha256 (frame #[tag TAG_ORDER_POL,tag r.assetIn.val.toUInt8,tag r.assetOut.val.toUInt8,
    tag r.sellA.toUInt8,r.venue,r.terms.commit r.opening])

structure Book where
  order : OnChainDcaOrder
  escrow : Note
  paid : List Note
  vault : PropVault
  stateCommit : ByteArray

/-- A fill instruction supplies the statement, maker notes and the
opening of the venue. A new salt is applied to the strict peak successor. -/
structure Fill where
  statement : SpliffStatement
  sold : Nat
  payout : Note
  change : Note
  oldSalt : ByteArray
  newSalt : ByteArray

def successor (r : Route) (o : VaultObs) (v : PropVault) (f : Fill) : PropVault :=
  recordMarks v o (tradePool o v.pool r.sellA f.sold f.payout.value) true

def settle (r : Route) (o : VaultObs) (b : Book) (f : Fill) : Book :=
  let v := successor r o b.vault f
  let ord : OnChainDcaOrder :=
    ⟨b.order.policyRoot,f.statement.cm1,b.order.generation+1,o.slot,
      if f.change.value = 0 then ORDER_STATUS_SMASHED else ORDER_STATUS_ACTIVE⟩
  ⟨ord,f.change,f.payout::b.paid,v,({v.pool with stateSalt := f.newSalt} : PropState).commit⟩

def orderAllows (r : Route) (o : VaultObs) (b : Book) (f : Fill) : Prop :=
  let t := r.terms
  let before := b.escrow.value
  let x := f.sold
  let y := f.payout.value
  let branch := f.statement.branch
  t.permits (branch%128) o.price o.conf o.slot ∧ t.minOut ≤ y ∧
  (if r.sellA then Policy.slippage o.price x y t.slipBps = true
   else x*1000000*(10000-t.slipBps) ≤ y*o.price*10000) ∧
  (if t.kind = 2 then
    b.order.generation*t.slice + before = t.locked ∧ x = t.slice ∧
    (b.order.generation = 0 ∨ b.order.lastSlot + t.interval ≤ o.slot) ∧
    branch = (if x < before then 128 else 0)
   else b.order.generation = 0 ∧ before = t.locked ∧ x = before ∧ branch ≤ 1)

def makerAllows (r : Route) (o : VaultObs) (b : Book) (f : Fill) : Prop :=
  let s := f.statement
  (r.assetIn ≠ r.assetOut ∧ r.opening.size = 32 ∧ r.venue.size = 32) ∧
  (s.valid ∧ s.action = ACT_FILL_ORDER ∧ s.asset = r.assetIn.val ∧ s.domain = r.domain) ∧
  (s.priceE6 = o.price ∧ s.confE6 = o.conf ∧ s.slot = o.slot) ∧
  (s.policyCommit = r.policy ∧ b.order.policyRoot = r.policy ∧ b.order.status = ORDER_STATUS_ACTIVE ∧
    b.order.generation+1 < 2^64 ∧ b.order.escrowCm = b.escrow.cm r.domain) ∧
  (s.cm0 = f.payout.cm r.domain ∧ s.cm1 = f.change.cm r.domain) ∧
  (b.escrow.valid ∧ f.payout.valid ∧ f.change.valid) ∧
  (b.escrow.asset = r.assetIn.val ∧ f.change.asset = r.assetIn.val ∧
    f.change.value + f.sold = b.escrow.value) ∧
  (f.change.pk = b.escrow.pk ∧ (f.change.value > 0 → f.change.salt = b.escrow.salt)) ∧
  (f.payout.asset = r.assetOut.val ∧ f.payout.pk = r.terms.inbox) ∧ orderAllows r o b f

def vaultAllows (r : Route) (o : VaultObs) (b : Book) (f : Fill) : Prop :=
  let a := {b.vault.pool with stateSalt := f.oldSalt}
  let z := {(successor r o b.vault f).pool with stateSalt := f.newSalt}
  propBounds a ∧ propBounds z ∧ f.oldSalt ≠ f.newSalt ∧ a.commit = b.stateCommit ∧
  CanonicalPropCurve o.curve ∧ a.curveCommit = sha256 o.curve.encode ∧
  Policy.bit o.curve.secretLut (Policy.regimeIdx o.slot o.price o.conf) = 1 ∧
  2*(if r.sellA then a.sell o.slot else a.buy o.slot) + f.payout.value < 2^64 ∧
  o.conf < o.price ∧ b.vault.pool.windowSlot ≤ o.slot ∧
  tradeAllowed o b.vault.pool r.sellA f.sold f.payout.value

/-- One transition consumes the active escrow and the old venue root.
The caller must supply the authenticated order and venue accounts. -/
def fillOrderAgainstPropVault (r : Route) (o : VaultObs) (b : Book) (f : Fill) (u : Book) :=
  makerAllows r o b f ∧ vaultAllows r o b f ∧ u = settle r o b f

def inputReserve (r : Route) (a : PropState) := if r.sellA then a.reserveA else a.reserveB
def outputReserve (r : Route) (a : PropState) := if r.sellA then a.reserveB else a.reserveA

def inventory (r : Route) (b : Book) (k : Fin 8) :=
  Amounts.total k.val (b.escrow :: b.paid) +
  (if k = r.assetIn then inputReserve r b.vault.pool else 0) +
  (if k = r.assetOut then outputReserve r b.vault.pool else 0)

private theorem reserve_deltas (r : Route) (o : VaultObs) (v : PropVault) (f : Fill)
    (ok : tradeAllowed o v.pool r.sellA f.sold f.payout.value) :
    let z := (successor r o v f).pool
    inputReserve r z = inputReserve r v.pool + f.sold ∧
    outputReserve r z + f.payout.value = outputReserve r v.pool := by
  have enough := ok.2.2.2.1
  cases d : r.sellA <;>
    simp [d,successor,recordMarks,tradePool,PropState.next,inputReserve,outputReserve] at enough ⊢ <;>
    omega

theorem fill_eight_asset_conservation {r : Route} {o : VaultObs} {b u : Book} {f : Fill}
    (run : fillOrderAgainstPropVault r o b f u) (k : Fin 8) :
    inventory r u k = inventory r b k := by
  obtain ⟨maker,vault,rfl⟩ := run
  obtain ⟨_,_,_,_,_,_,⟨asset,change,cash⟩,_,⟨paid,_⟩,_⟩ := maker
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ok⟩ := vault
  obtain ⟨i,j⟩ := reserve_deltas r o b.vault f ok
  have eqIn : r.assetIn.val = k.val ↔ k = r.assetIn := by rw [Fin.val_inj,eq_comm]
  have eqOut : r.assetOut.val = k.val ↔ k = r.assetOut := by rw [Fin.val_inj,eq_comm]
  simp only [inventory,settle,Amounts.total_cons,asset,change,paid,eqIn,eqOut,i]
  split <;> split <;> omega

theorem atomic_fill_fields_spec {r : Route} {o : VaultObs} {b u : Book} {f : Fill}
    (run : fillOrderAgainstPropVault r o b f u) :
    f.statement.action = ACT_FILL_ORDER ∧ f.statement.domain = r.domain ∧
    r.assetIn ≠ r.assetOut ∧ r.venue.size = 32 ∧ r.opening.size = 32 ∧
    b.order.status = ORDER_STATUS_ACTIVE ∧ b.order.policyRoot = r.policy ∧
    b.order.escrowCm = b.escrow.cm r.domain ∧
    b.stateCommit = ({b.vault.pool with stateSalt := f.oldSalt} : PropState).commit ∧
    u.stateCommit = ({u.vault.pool with stateSalt := f.newSalt} : PropState).commit ∧
    u.order.generation = b.order.generation+1 ∧ u.order.escrowCm = f.change.cm r.domain ∧
    u.escrow = f.change ∧ u.escrow.value + f.sold = b.escrow.value ∧
    u.paid = f.payout :: b.paid ∧ f.payout.asset = r.assetOut.val ∧
    f.payout.pk = r.terms.inbox ∧ r.terms.minOut ≤ f.payout.value ∧
    PropVaultSys.step o b.vault (.fillTrade r.sellA f.sold f.payout.value) () u.vault := by
  obtain ⟨maker,vault,rfl⟩ := run
  obtain ⟨route,statement,_,order,commitments,_,balance,_,delivery,allows⟩ := maker
  obtain ⟨_,_,_,anchor,_,_,_,_,price,time,trade⟩ := vault
  simp only [settle]
  exact ⟨statement.2.1,statement.2.2.2,route.1,route.2.2,route.2.1,order.2.2.1,order.2.1,
    order.2.2.2.2,anchor.symm,trivial,trivial,commitments.2,trivial,balance.2.2,trivial,
    delivery.1,delivery.2,allows.2.1,price,time,.fill _ _ _ trade⟩

theorem partial_fill_preserves_escrow_owner_and_capability
    {r : Route} {o : VaultObs} {b u : Book} {f : Fill}
    (run : fillOrderAgainstPropVault r o b f u) (partialFill : 0 < u.escrow.value) :
    u.escrow.pk = b.escrow.pk ∧ u.escrow.salt = b.escrow.salt ∧
    u.order.status = ORDER_STATUS_ACTIVE := by
  obtain ⟨maker,_,rfl⟩ := run
  obtain ⟨_,_,_,_,_,_,_,⟨owner,salt⟩,_,_⟩ := maker
  change 0 < f.change.value at partialFill
  simp only [settle,owner,salt partialFill,Nat.ne_of_gt partialFill,ite_false,and_self]

theorem fill_quote_and_risk_compliance {r : Route} {o : VaultObs} {b u : Book} {f : Fill}
    (run : fillOrderAgainstPropVault r o b f u) :
    let a := b.vault.pool
    let flow := if r.sellA then a.sell o.slot else a.buy o.slot
    let qty := f.payout.value
    let unit := if r.sellA then 1000000 else o.price
    let input := f.sold * if r.sellA then o.price else 1000000
    2*flow+qty < 2^64 ∧
    quote o.curve flow qty unit input o.price o.conf o.stale o.age (heavySide a o.price r.sellA) ∧
    riskCheck o.fair o.maxDrawdownBps a.highWaterNavE6 (markedNav a o)
      (markedNav u.vault.pool o) input (qty*unit) := by
  obtain ⟨_,vault,rfl⟩ := run
  obtain ⟨_,_,_,_,_,_,_,width,_,_,trade⟩ := vault
  simp only [settle,successor,recordMarks,markedNav]
  exact ⟨width,trade.2.2.2.2.1,trade.2.2.2.2.2⟩

def crossSystem (r : Route) : OpenSystem VaultObs Fill Unit Book :=
  ⟨fun o b f _ u => fillOrderAgainstPropVault r o b f u⟩

def Safe (r : Route) (start b : Book) : Prop :=
  (∀ k, inventory r b k = inventory r start k) ∧
  (∀ x ∈ b.paid, x.pk = r.terms.inbox ∧ x.asset = r.assetOut.val ∧ r.terms.minOut ≤ x.value) ∧
  Always PropVaultSys PropVaultInv b.vault

theorem atomic_cross_venue_always_safe (r : Route) (b : Book)
    (empty : b.paid = []) (safe : Always PropVaultSys PropVaultInv b.vault) :
    Always (crossSystem r) (Safe r b) b := by
  refine always_coinduct (X := Safe r b) ?_ ⟨fun _ => rfl,by simp [empty],safe⟩
  rintro t inv
  refine ⟨inv,?_⟩
  intro o f _ u run
  change fillOrderAgainstPropVault r o t f u at run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,paid,asset,pk,minimum,step⟩ := atomic_fill_fields_spec run
  refine ⟨fun k => (fill_eight_asset_conservation run k).trans (inv.1 k),?_,
    (always_unfold_iff.mp inv.2.2).2 _ _ _ _ step⟩
  intro x mem
  rw [paid] at mem
  rcases List.mem_cons.mp mem with rfl | prior
  · exact ⟨pk,asset,minimum⟩
  · exact inv.2.1 x prior

end CrossVenue
end Smashies
