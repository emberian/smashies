-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Protocol.EpochPir

/-! Off-chain materialized sorted-gap index. A nullifier is represented
by its unsigned 256-bit value plus one, reserving both sentinels. -/
namespace Smashies.Tachyon
open Spliff SpliffAbi Located

def top : Nat := 2^256 + 1

structure GapLeaf where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Inhabited

def GapLeaf.contains (g : GapLeaf) (n : Nat) := g.lo < n ∧ n < g.hi

def splitGap (g : GapLeaf) (n : Nat) : GapLeaf × GapLeaf :=
  (⟨g.lo,n⟩,⟨n,g.hi⟩)

theorem gap_split_strict_partition (g : GapLeaf) (n x : Nat) (h : g.contains n) :
    ((splitGap g n).1.contains x ∨ (splitGap g n).2.contains x ↔
      g.contains x ∧ x ≠ n) ∧
    ¬ ((splitGap g n).1.contains x ∧ (splitGap g n).2.contains x) ∧
    (splitGap g n).1.hi = n ∧ (splitGap g n).2.lo = n := by
  simp [GapLeaf.contains,splitGap] at *
  omega

/-- One extra byte represents the upper sentinel. -/
def word (x : Nat) : ByteArray :=
  ⟨Array.ofFn (fun i : Fin 33 => UInt8.ofNat (x / 256^i.val))⟩

theorem radix_unique (w x y : Nat) (hx : x < 256^w) (hy : y < 256^w)
    (h : ∀ i < w, x / 256^i % 256 = y / 256^i % 256) : x = y := by
  induction w generalizing x y with
  | zero => simp at hx hy; omega
  | succ w ih =>
    rw [Nat.pow_succ] at hx hy
    have low := h 0 (by omega)
    simp at low
    have high := ih (x/256) (y/256) (by omega) (by omega) (by
      intro i hi
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm 256,← Nat.pow_succ]
      exact h (i+1) (by omega))
    omega

theorem word_unique {x y : Nat} (hx : x ≤ top) (hy : y ≤ top) (h : word x = word y) :
    x = y := by
  have ht : top < 256^33 := by decide
  apply radix_unique 33 _ _ (Nat.lt_of_le_of_lt hx ht) (Nat.lt_of_le_of_lt hy ht)
  intro i hi
  have e := congrArg (fun a => a.data[i]?) h
  have v : UInt8.ofNat (x / 256^i) = UInt8.ofNat (y / 256^i) := by simpa [word,hi] using e
  exact congrArg UInt8.toNat v

def leafMsg : Option GapLeaf → ByteArray
  | none => tag TAG_TACHYON
  | some g => tag TAG_TACHYON ++ (word g.lo ++ word g.hi)

def branchTag := (tag TAG_TACHYON).push 1
def pairHash (l r : ByteArray) := sha256 (branchTag ++ (l ++ r))

def iterate {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | d+1, a => iterate f d (f a)

theorem iterate_succ {α : Type} (f : α → α) (d : Nat) (a : α) :
    iterate f (d+1) a = f (iterate f d a) := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => exact ih (f a)

def emptyRoot (d : Nat) :=
  iterate (fun x => pairHash x x) d (sha256 (leafMsg none))

abbrev Layer := Nat → ByteArray
def pairLayer (combine : ByteArray → ByteArray → ByteArray) (l : Layer) : Layer :=
  fun i => combine (l (2*i)) (l (2*i+1))

theorem pairLayer_at (combine : ByteArray → ByteArray → ByteArray) (l : Layer) (i : Nat) :
    pairLayer combine l i = combine (l (2*i)) (l (2*i+1)) := rfl

def up := pairLayer pairHash

theorem up_at (l : Layer) (i : Nat) : up l i = pairHash (l (2*i)) (l (2*i+1)) :=
  pairLayer_at pairHash l i

def side (l : Layer) (i : Nat) : Located.Frame :=
  if i%2 = 0 then ⟨.empty,l (i+1)⟩ else ⟨l (i-1),.empty⟩
def path (l : Layer) (i d : Nat) :=
  steps (l,i) (fun (r,j) => (up r,j/2)) (fun (r,j) => side r j) d

theorem pair_step (l : Layer) (i : Nat) (hw : ∀ j, (l j).size = 32) :
    sha256 (msg branchTag (side l i) (l i)) = up l (i/2) ∧
    ((side l i).before.size,(side l i).after.size) =
      (32*(i%2),32*(2-1-i%2)) := by
  by_cases h : i%2 = 0
  · have e : 2*(i/2) = i := by omega
    simp [msg_bytes,side,h,up_at,pairHash,e,hw]
  · have e : 2*(i/2) = i-1 := by omega
    have u : i-1+1 = i := by omega
    simp [msg_bytes,side,up_at,pairHash,e,u,hw,show i%2 = 1 by omega]

theorem path_correct (l : Layer) (i d : Nat) (hw : ∀ j, (l j).size = 32) (hi : i < 2^d) :
    walk branchTag (l i) (path l i d) = iterate up d l 0 ∧
    widths (path l i d) = shape 2 i d := by
  induction d generalizing i l with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    exact ⟨rfl,rfl⟩
  | succ d ih =>
    rw [Nat.pow_succ] at hi
    obtain ⟨a,b⟩ := ih (up l) (i/2) (by simp [up_at,pairHash]) (by omega)
    unfold path widths shape walk at *
    constructor
    · rw [steps_succ,List.foldl_cons,(pair_step l i hw).1,iterate,a]
    · rw [steps_succ,steps_succ,List.map_cons,(pair_step l i hw).2,b]

/-- cuts are sorted, excluding 0 and top. The adjacent pairs are the
active leaves. Padding is domain-separated from every occupied leaf. -/
def points (cuts : List Nat) := 0 :: (cuts ++ [top])
def lookup (cuts : List Nat) (i : Nat) : Option GapLeaf := do
  let p := points cuts
  return ⟨← p[i]?, ← p[i+1]?⟩
def bottom (cuts : List Nat) : Layer := fun i => sha256 (leafMsg (lookup cuts i))

structure GapTree where
  cuts : List Nat
  depth : Nat
  root : ByteArray
  blank : ByteArray

def GapTree.get (t : GapTree) (i : Nat) := lookup t.cuts i
def GapTree.opening (t : GapTree) (i : Nat) := path (bottom t.cuts) i t.depth

structure Honest (t : GapTree) : Prop where
  sorted : (points t.cuts).Pairwise (· ≤ ·)
  fits : t.cuts.length < 2^t.depth
  anchored : t.root = iterate up t.depth (bottom t.cuts) 0
  padding : t.blank = emptyRoot t.depth

theorem tail_empty (cuts : List Nat) (i : Nat) (h : cuts.length < i) :
    lookup cuts i = none := by
  have he : (points cuts)[i+1]? = none := List.getElem?_eq_none (by simp [points]; omega)
  simp [lookup, he]

/-- Exactly two hashes. Maintain the next empty root in the off-chain index. -/
def growTree (t : GapTree) : GapTree :=
  ⟨t.cuts,t.depth+1,pairHash t.root t.blank,pairHash t.blank t.blank⟩

theorem empty_subtree (cuts : List Nat) (d j : Nat) (h : cuts.length < j * 2^d) :
    iterate up d (bottom cuts) j = emptyRoot d := by
  induction d generalizing j with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at h
    simp [iterate,bottom,tail_empty _ _ h, emptyRoot]
  | succ d ih =>
    have ha : cuts.length < 2*j * 2^d := by
      rw [Nat.pow_succ, ← Nat.mul_assoc] at h
      rw [Nat.mul_assoc, Nat.mul_comm 2]
      exact h
    have hb : cuts.length < (2*j+1) * 2^d := by rw [Nat.add_mul]; omega
    rw [iterate_succ,up_at,ih _ ha,ih _ hb]
    exact (iterate_succ (fun x => pairHash x x) d _).symm

theorem growTree_preserves_lookup_and_tail_empty (t : GapTree) (h : Honest t) :
    Honest (growTree t) ∧ (growTree t).depth = t.depth+1 ∧
    (growTree t).root = pairHash t.root (emptyRoot t.depth) ∧
    (∀ i, i < 2^t.depth → (growTree t).get i = t.get i) ∧
    (∀ i, 2^t.depth ≤ i → (growTree t).get i = none) := by
  have hf := h.fits
  refine ⟨⟨h.sorted,?_,?_,?_⟩,rfl,?_,fun _ _ => rfl,fun i hi => tail_empty t.cuts i (by omega)⟩
  · simp only [growTree,Nat.pow_succ]; omega
  · simp only [growTree,iterate_succ,up_at,Nat.mul_zero,Nat.zero_add,h.anchored,h.padding]
    rw [empty_subtree t.cuts t.depth 1 (by simpa using hf)]
  · simp only [growTree,h.padding,emptyRoot,iterate_succ]
  · simp [growTree,h.padding]

theorem adjacent (cuts : List Nat) (i : Nat) (g : GapLeaf) (h : lookup cuts i = some g) :
    (points cuts)[i]? = some g.lo ∧ (points cuts)[i+1]? = some g.hi := by
  unfold lookup at h
  cases ha : (points cuts)[i]? <;> cases hb : (points cuts)[i+1]? <;> simp [ha,hb] at h
  subst g
  exact ⟨rfl,rfl⟩

theorem gap_excludes (cuts : List Nat) (i : Nat) (g : GapLeaf)
    (hs : (points cuts).Pairwise (· ≤ ·)) (h : lookup cuts i = some g) :
    g.lo ≤ top ∧ g.hi ≤ top ∧ ∀ n, g.contains n → n ∉ cuts := by
  obtain ⟨a,b⟩ := adjacent _ _ _ h
  obtain ⟨ha,ea⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hb,eb⟩ := List.getElem?_eq_some_iff.mp b
  have mono (u v : Nat) (hu : u < (points cuts).length) (hv : v < (points cuts).length)
      (hle : u ≤ v) : (points cuts)[u] ≤ (points cuts)[v] := by
    rcases Nat.eq_or_lt_of_le hle with e|e
    · subst v; exact Nat.le_refl _
    exact List.pairwise_iff_getElem.mp hs _ _ hu hv e
  have len : (points cuts).length = cuts.length + 2 := by simp [points]
  have last : (points cuts)[cuts.length+1]'(by omega) = top := by simp [points]
  have h1 := mono i (i+1) ha hb (by omega)
  have h2 := mono (i+1) (cuts.length+1) hb (by omega) (by omega)
  rw [last,eb] at h2
  rw [ea,eb] at h1
  refine ⟨Nat.le_trans h1 h2,h2,?_⟩
  intro n hn hn'
  have hm : n ∈ points cuts := by simp [points,hn']
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp hm
  unfold GapLeaf.contains at hn
  by_cases le : j ≤ i
  · have := mono j i hj ha le
    omega
  · have := mono (i+1) j hb hj (by omega)
    omega

end Smashies.Tachyon

namespace Smashies.Tachyon
open Located SpliffAbi Spliff

def verifyGap (root : ByteArray) (depth i n : Nat) (g : GapLeaf) (p : Path) :=
  decide (i < 2^depth ∧ g.lo < n ∧ n < g.hi ∧ g.hi ≤ top ∧
    widths p = shape 2 i depth ∧ walk branchTag (sha256 (leafMsg (some g))) p = root)

def hashes (leaf : Option GapLeaf) (p : Path) :=
  leafMsg leaf :: trace branchTag (sha256 (leafMsg leaf)) p

theorem leaf_unique (g : GapLeaf) (a : Option GapLeaf) (hg : g.lo ≤ top ∧ g.hi ≤ top)
    (ha : ∀ x, a = some x → x.lo ≤ top ∧ x.hi ≤ top)
    (h : leafMsg (some g) = leafMsg a) : some g = a := by
  cases a with
  | none =>
    have hs := congrArg ByteArray.size h
    have sz (x : Nat) : (word x).size = 33 := by simp [word,ByteArray.size]
    simp only [leafMsg,ByteArray.size_append,sz] at hs
    omega
  | some x =>
    have e := separate (separate h rfl).2 (by simp [word,ByteArray.size])
    have l := word_unique hg.1 (ha x rfl).1 e.1
    have r := word_unique hg.2 (ha x rfl).2 e.2
    cases g; cases x; simp_all

theorem nonmembership_sound_or_located_collision (t : GapTree) (i n : Nat) (g : GapLeaf)
    (p : Path) (honest : Honest t) (ok : verifyGap t.root t.depth i n g p = true) :
    (t.get i = some g ∧ n ∉ t.cuts) ∨
    Collision (hashes (some g) p) (hashes (t.get i) (t.opening i)) := by
  obtain ⟨hi,hl,hr,ht,hw,h⟩ := of_decide_eq_true ok
  obtain ⟨a,b⟩ := path_correct (bottom t.cuts) i t.depth (by simp [bottom]) hi
  have eq := h.trans (honest.anchored.trans a.symm)
  rcases binding branchTag (sha256 (leafMsg (some g))) (bottom t.cuts i) p
      (t.opening i) (by simp [bottom]) (hw.trans b.symm) eq with he | c
  · by_cases hm : leafMsg (some g) = leafMsg (t.get i)
    · have hg := leaf_unique g (t.get i) ⟨by omega,ht⟩ (by
        intro x hx
        have hh := gap_excludes _ _ _ honest.sorted hx
        exact ⟨hh.1,hh.2.1⟩) hm
      exact .inl ⟨hg.symm,(gap_excludes _ _ _ honest.sorted hg.symm).2.2 n ⟨hl,hr⟩⟩
    · exact .inr ⟨_,.head _,_,.head _,hm,he⟩
  · exact .inr c.cons

def keys (xs : List Nat) :=
  ((xs.filter fun n => decide (0 < n ∧ n < top)).eraseDups).mergeSort (fun a b => decide (a ≤ b))

theorem mem_keys (n : Nat) (xs : List Nat) :
    n ∈ keys xs ↔ n ∈ xs ∧ 0 < n ∧ n < top := by
  simp [keys]

theorem keys_sorted (xs : List Nat) : (points (keys xs)).Pairwise (· ≤ ·) := by
  have hs : (keys xs).Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; omega) (by simp; omega)
      (xs.filter fun n => decide (0 < n ∧ n < top)).eraseDups
    simpa [keys] using h
  rw [points,List.pairwise_cons,List.pairwise_append]
  exact ⟨fun a _ => Nat.zero_le a,hs,by simp,fun a ha b hb => by
    simp at hb
    exact hb.symm ▸ Nat.le_of_lt ((mem_keys a xs).mp ha).2.2⟩

def build (cuts : List Nat) (d : Nat) : GapTree :=
  ⟨cuts,d,iterate up d (bottom cuts) 0,emptyRoot d⟩

def materialize (xs : List Nat) : GapTree :=
  let sorted := keys xs
  build sorted (sorted.length.log2 + 1)

theorem materialize_honest (xs : List Nat) : Honest (materialize xs) :=
  ⟨keys_sorted xs,Nat.lt_log2_self,rfl,rfl⟩

/-- Reference indexer. Inserting a cut splits the unique adjacent interval.
Rebuild the sorted leaves off chain, preserving prior capacity. -/
def insertNullifier (t : GapTree) (n : Nat) : Option GapTree :=
  if 0 < n ∧ n < top ∧ n ∉ t.cuts then
    let xs := keys (n :: t.cuts)
    some (build xs (max t.depth (xs.length.log2 + 1)))
  else none

theorem insertion_complete (t : GapTree) (n : Nat)
    (lo : 0 < n) (hi : n < top) (freshCut : n ∉ t.cuts) :
    ∃ u, insertNullifier t n = some u ∧
      u.cuts = keys (n :: t.cuts) ∧ u.depth = max t.depth (u.cuts.length.log2 + 1) := by
  unfold insertNullifier
  rw [ite_eq_left ⟨lo,hi,freshCut⟩]
  exact ⟨_,rfl,rfl,rfl⟩

theorem insertion_exact (t u : GapTree) (n : Nat) (h : insertNullifier t n = some u) :
    0 < n ∧ n < top ∧ n ∉ t.cuts ∧ Honest u ∧ n ∈ u.cuts ∧
    (∀ m, 0 < m → m < top → (m ∈ u.cuts ↔ m = n ∨ m ∈ t.cuts)) := by
  unfold insertNullifier at h
  split at h
  · rename_i ok
    obtain ⟨lo,hi,unused⟩ := ok
    simp only [Option.some.injEq] at h
    subst u
    refine ⟨lo,hi,unused,⟨keys_sorted _,?_,rfl,rfl⟩,?_,?_⟩
    · exact Nat.lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
    · simp [build,mem_keys,lo,hi]
    · intro m hm hm'
      simp [build,mem_keys,hm,hm']
  · contradiction


def fresh := build [] 0

structure WindowedTachygramState where
  windowIdx : Nat
  activeDepth : Nat
  activeRoot : ByteArray
  materializedUnionRoot : ByteArray

structure Index where
  number : Nat
  previous : GapTree
  active : GapTree
  history : GapTree

def Index.state (s : Index) : WindowedTachygramState :=
  ⟨s.number,s.active.depth,s.active.root,s.history.root⟩

theorem state_number (s : Index) : s.state.windowIdx = s.number := rfl

def rollover (s : Index) : Index :=
  ⟨s.number+1,s.active,fresh,materialize (s.history.cuts ++ s.active.cuts)⟩

def burn (s : Index) (nf : Nat) : Option Index := do
  guard (nf ∉ s.history.cuts)
  let a ← insertNullifier s.active nf
  return {s with active := a}

theorem rollover_prunes_hot_window (s : Index) :
    (rollover s).state.windowIdx = s.state.windowIdx + 1 ∧
    (rollover s).previous = s.active ∧ (rollover s).active.cuts = [] ∧
    (rollover s).state.activeRoot = fresh.root ∧ (rollover s).state.activeDepth = 0 ∧
    (rollover s).state.materializedUnionRoot = (rollover s).history.root ∧
    Honest (rollover s).history ∧
    (∀ n, 0 < n → n < top →
      (n ∈ (rollover s).history.cuts ↔ n ∈ s.history.cuts ∨ n ∈ s.active.cuts)) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,materialize_honest _,?_⟩
  intro n lo hi
  change n ∈ keys _ ↔ _
  simp [mem_keys,lo,hi]

theorem union_path (s : Index) (i n : Nat) (g : GapLeaf) (p : Path)
    (h : verifyGap (rollover s).state.materializedUnionRoot (rollover s).history.depth i n g p = true) :
    (n ∉ s.history.cuts ∧ n ∉ s.active.cuts) ∨
    Collision (hashes (some g) p)
      (hashes ((rollover s).history.get i) ((rollover s).history.opening i)) := by
  have w := rollover_prunes_hot_window s
  rcases nonmembership_sound_or_located_collision (rollover s).history i n g p
    w.2.2.2.2.2.2.1 h with absent | c
  · obtain ⟨_,hl,hr,ht,_⟩ := of_decide_eq_true h
    have e := w.2.2.2.2.2.2.2 n (by omega) (by omega)
    exact .inl ⟨fun a => absent.2 (e.mpr (.inl a)),fun a => absent.2 (e.mpr (.inr a))⟩
  exact .inr c

/-- The induction step for any historical prefix of windows. The witness
list is ghost state. It is absent from both Index and the L1 commitment. -/
def Covers (s : Index) (windows : List (List Nat)) :=
  ∀ n, 0 < n → n < top → (n ∈ s.history.cuts ↔ ∃ w ∈ windows, n ∈ w)

theorem covers_empty : Covers ⟨0,fresh,fresh,fresh⟩ [] := by
  simp [Covers,fresh,build]

theorem covers_rollover (s : Index) (ws : List (List Nat)) (h : Covers s ws) :
    Covers (rollover s) (s.active.cuts :: ws) := by
  intro n lo hi
  rw [(rollover_prunes_hot_window s).2.2.2.2.2.2.2 n lo hi, h n lo hi]
  simp [or_comm]

def selfTest : Bool := Id.run do
  let some a := burn ⟨0,fresh,fresh,fresh⟩ 27 | return false
  let some b := burn a 4 | return false
  let some c := burn b 11 | return false
  let some d := burn c 9 | return false
  let some s := burn d (top-1) | return false
  if (burn s 11).isSome then return false
  let t := growTree s.active
  let rebuilt := build t.cuts t.depth
  if t.root != rebuilt.root || t.blank != rebuilt.blank then return false
  let s := rollover s
  let some t := burn s 8 | return false
  let s := rollover t
  if (burn s 27).isSome || (burn s 8).isSome then return false
  let a := s.history
  let some g := a.get 2 | return false
  let p := a.opening 2
  return s.previous.cuts == [8] && s.active.cuts.isEmpty &&
    verifyGap a.root a.depth 2 8 g p == false &&
    verifyGap a.root a.depth 3 10 ⟨9,11⟩ (a.opening 3) &&
    !verifyGap a.root a.depth 3 10 ⟨9,12⟩ (a.opening 3) &&
    !verifyGap a.root a.depth 3 10 ⟨9,11⟩ p

end Smashies.Tachyon
