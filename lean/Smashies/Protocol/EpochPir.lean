-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffCircuit

/-! Degree-256 wallet arithmetic, authenticated paths and a single-column,
single-server research client. No security-level or transport claim. -/
namespace Smashies

namespace Ring256
open SpliffAbi
abbrev I := Fin 256
abbrev Poly := I → Int
abbrev q : Int := P_LS

/-- Return data, not a partially applied function. This forces one
materialization at the call site before the inner loops. -/
@[noinline] def table {α : Type} (f : I → α) : Vector α 256 := Vector.ofFn f

@[simp] theorem table_eq {α : Type} (f : I → α) : (table f).get = f := by
  funext i
  change (Vector.ofFn f)[i.val] = f i
  rw [Vector.getElem_ofFn]

@[inline] def total (f : Poly) (is : List I) := is.foldl (fun a i => a + f i) 0

@[simp] theorem total_nil (f : Poly) : total f [] = 0 := rfl

theorem total_cons (f : Poly) (i : I) (is : List I) :
    total f (i :: is) = f i + total f is := by
  have h (l : List I) (x : Int) :
      l.foldl (fun a j => a + f j) x = x + total f l := by
    induction l generalizing x with
    | nil => simp
    | cons j js ih =>
      unfold total at *
      rw [List.foldl_cons, List.foldl_cons, ih (x + f j), ih (0 + f j)]
      omega
  exact (h is (0 + f i)).trans (by rw [Int.zero_add])

@[inline] def sum (f : Poly) := total f (List.finRange 256)

def shift (b : Poly) (i k : I) : Int :=
  if h : i.val ≤ k.val then b ⟨k.val - i.val, by omega⟩
  else -b ⟨256 + k.val - i.val, by omega⟩

def rev (b : Poly) (j : I) : Int :=
  if h : j.val = 0 then b 0 else -b ⟨256 - j.val, by omega⟩

def mul (a b : Poly) (k : I) := sum fun i => a i * shift b i k
def inner (a b : Poly) := sum fun i => a i * b i
def reduce (a : Poly) : Poly := fun i => a i % q
def add (a b : Poly) : Poly := fun i => a i + b i
theorem add_at (a b : Poly) (i : I) : add a b i = a i + b i := rfl

theorem rev_shift (b : Poly) (i k : I) : shift (rev b) i k = shift b k i := by
  unfold shift rev
  split <;> dsimp only <;> split <;> split <;> (try simp only [Int.neg_neg] at *) <;> first | omega | ((try apply congrArg Neg.neg); apply congrArg; apply Fin.ext; simp; omega)

theorem rotated_inner (a b : Poly) (k : I) : inner a (shift b k) = mul a (rev b) k := by
  simp [inner, mul, rev_shift]

theorem sum_add (f g : Poly) : sum (fun i => f i + g i) = sum f + sum g := by
  unfold sum
  induction List.finRange 256 with
  | nil => simp [total]
  | cons i is ih => rw [total_cons, ih, total_cons, total_cons]; omega

theorem scale_sum (x : Int) (f : Poly) : x * sum f = sum (fun i => x * f i) := by
  unfold sum
  induction List.finRange 256 with
  | nil => simp [total]
  | cons i is ih => rw [total_cons, Int.mul_add, ih, total_cons]

theorem swap_sum (f : I → Poly) :
    sum (fun i => sum (f i)) = sum (fun j => sum (fun i => f i j)) := by
  let l := List.finRange 256
  change total _ l = sum (fun j => total _ l)
  generalize l = xs
  induction xs with
  | nil =>
    simp only [total_nil]
    unfold sum
    induction List.finRange 256 with
    | nil => rfl
    | cons _ _ h => rw [total_cons, ← h]; rfl
  | cons i is ih => simp only [total_cons, ih, sum_add]

theorem shift_shift (a : Poly) (i j k : I) :
    shift (shift a j) i k = shift (shift a i) j k := by
  unfold shift
  split <;> dsimp only <;> split <;> split <;> (try dsimp only) <;> split <;>
    (try simp only [Int.neg_neg] at *) <;> first | omega | ((try apply congrArg Neg.neg); apply congrArg; apply Fin.ext; simp; omega)

theorem shift_mul (x a : Poly) (i k : I) :
    shift (mul x a) i k = sum (fun j => x j * shift (shift a j) i k) := by
  unfold shift mul
  split
  · rfl
  · rw [← Int.neg_one_mul, scale_sum]
    simp [Int.mul_neg, shift]

/-- Moving the two secret multipliers past each other, over the integers. -/
theorem exchange (x y a : Poly) : mul x (mul y a) = mul y (mul x a) := by
  funext k
  change sum (fun i => x i * shift (mul y a) i k) = sum (fun i => y i * shift (mul x a) i k)
  simp only [shift_mul, scale_sum]
  rw [swap_sum]
  apply congrArg sum
  funext i
  apply congrArg sum
  funext j
  rw [shift_shift, Int.mul_left_comm]

theorem mul_add (x a b : Poly) : mul x (add a b) = add (mul x a) (mul x b) := by
  funext k
  have h (i : I) : shift (add a b) i k = shift a i k + shift b i k := by
    unfold shift add
    split <;> omega
  simp only [mul, h, Int.mul_add, sum_add]
  rfl

theorem mul_reduce (x a : Poly) : reduce (mul x (reduce a)) = reduce (mul x a) := by
  funext k
  simp only [reduce, mul, sum]
  induction List.finRange 256 with
  | nil => rfl
  | cons i is ih =>
    rw [total_cons, total_cons, Int.add_emod, ih, ← Int.emod_add_emod, Int.add_emod _ (total _ is)]
    simp only [Int.add_emod, Int.mul_emod, Int.emod_emod] at *
    unfold shift
    have hh (x : Int) : -(x % q) % q = -x % q := by
      rw [← Int.neg_one_mul, ← Int.neg_one_mul x, Int.mul_emod, Int.emod_emod,
        ← Int.mul_emod]
    split <;> simp only [reduce, hh, Int.emod_emod]

end Ring256

namespace EpochPir
open Ring256 SpliffAbi

def poly (a : Array Int) : Poly := fun i => a[i.val]?.getD 0

def negacyclicShift (s : Array Int) (k : Nat) : Array Int :=
  Array.ofFn fun i =>
    let x := shift (poly s) ⟨k % 256, by omega⟩ i
    if k / 256 % 2 = 0 then x else -x

def negacyclicMul (a b : Array Int) : Array Int := Array.ofFn (mul (poly a) (poly b))
def negacyclicMulMod (a b : Array Int) := (negacyclicMul a b).map (· % q)
def negacyclicShiftMod (a : Array Int) (k : Nat) := (negacyclicShift a k).map (· % q)
def conjugate (b : Array Int) := Array.ofFn (rev (poly b))

@[simp] theorem poly_ofFn (f : Poly) : poly (Array.ofFn f) = f := by
  funext i
  simp [poly, i.isLt]

/-- For positive shifts, the adjoint acts on the secret. Conjugating
the row instead would produce the signed reverse of the desired vector. -/
theorem rotated_hint_toeplitz_equiv (dbRow s : Array Int) (k : I) :
    inner (poly dbRow) (poly (negacyclicShift s k.val)) =
      poly (negacyclicMul dbRow (conjugate s)) k ∧
    inner (poly dbRow) (poly (negacyclicShift s k.val)) % q =
      poly (negacyclicMulMod dbRow (conjugate s)) k := by
  have hs : poly (negacyclicShift s k.val) = shift (poly s) k := by
    simp [negacyclicShift, Nat.mod_eq_of_lt k.isLt, Nat.div_eq_of_lt k.isLt]
  rw [hs, rotated_inner]
  simp [negacyclicMulMod, negacyclicMul, conjugate, poly, k.isLt]

def delta : Int := q / 256
def decodeByte (x : Int) := ((x + delta / 2) % q) / delta

theorem decrypt_exact_of_noise_margin (m e : Int) (hm : 0 ≤ m ∧ m < 256)
    (he : - (delta / 2) < e ∧ e < delta / 2) :
    decodeByte ((m * delta + e) % q) = m := by
  unfold decodeByte
  rw [Int.emod_add_emod]
  change -4194303 < e ∧ e < 4194303 at he
  change ((m * 8388606 + e + 4194303) % 2147483249) / 8388606 = m
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem decrypt_shard {n : Nat} (m : Fin n → UInt8) (e : Fin n → Int)
    (he : ∀ i, -(delta / 2) < e i ∧ e i < delta / 2) :
    (fun i => decodeByte (((m i).toNat * delta + e i) % q)) =
    (fun i => ((m i).toNat : Int)) := by
  funext i
  exact decrypt_exact_of_noise_margin _ _ (by have := (m i).toNat_lt; omega) (he i)

end EpochPir
end Smashies

namespace Smashies.Located
open Spliff

/-- Bytes on either side of a 32-byte child in a fixed-slot hash input. -/
structure Frame where
  before : ByteArray
  after : ByteArray
  deriving Inhabited

abbrev Path := List Frame

def msg (domain : ByteArray) (f : Frame) (x : ByteArray) :=
  ByteArray.mk (domain.data ++ f.before.data ++ x.data ++ f.after.data)

theorem msg_bytes (domain : ByteArray) (f : Frame) (x : ByteArray) :
    msg domain f x = domain ++ (f.before ++ (x ++ f.after)) := by
  apply ByteArray.ext
  simp [msg, Array.append_assoc]

def walk (domain x : ByteArray) (p : Path) :=
  p.foldl (fun y f => sha256 (msg domain f y)) x

def trace (domain x : ByteArray) (p : Path) : List ByteArray :=
  List.zipWith (msg domain) p (p.scanl (fun y f => sha256 (msg domain f y)) x)

theorem trace_cons (domain x : ByteArray) (f : Frame) (fs : Path) :
    trace domain x (f :: fs) =
    msg domain f x :: trace domain (sha256 (msg domain f x)) fs := by
  simp [trace,List.scanl_cons]

def steps {α β : Type} (state : α) (next : α → α) (out : α → β) (d : Nat) :=
  (((List.replicate d ()).scanl (fun a _ => next a) state).take d).map out

theorem steps_succ {α β : Type} (a : α) (f : α → α) (g : α → β) (d : Nat) :
    steps a f g (d+1) = g a :: steps (f a) f g d := by
  simp [steps,List.replicate_succ,List.scanl_cons]

def Collision (left right : List ByteArray) :=
  ∃ m ∈ left, ∃ n ∈ right, m ≠ n ∧ sha256 m = sha256 n

theorem Collision.cons {l r : List ByteArray} {a b : ByteArray}
    (h : Collision l r) : Collision (a :: l) (b :: r) := by
  obtain ⟨x,hx,y,hy,p⟩ := h
  exact ⟨x,.tail _ hx,y,.tail _ hy,p⟩

theorem separate {a b x y : ByteArray} (h : a ++ x = b ++ y) (hs : a.size = b.size) :
    a = b ∧ x = y := by
  have e : a.data ++ x.data = b.data ++ y.data := by simpa using congrArg ByteArray.data h
  have t := Array.append_inj e hs
  exact ⟨ByteArray.ext t.1, ByteArray.ext t.2⟩

def shape (arity idx : Nat) (d : Nat) :=
  steps idx (· / arity) (fun i => (32 * (i % arity), 32 * (arity - 1 - i % arity))) d

def widths (p : Path) := p.map fun f => (f.before.size,f.after.size)

theorem binding (domain : ByteArray) (x y : ByteArray) (l r : Path)
    (hs : x.size = y.size) (hw : widths l = widths r)
    (h : walk domain x l = walk domain y r) :
    x = y ∨ Collision (trace domain x l) (trace domain y r) := by
  induction l generalizing r x y with
  | nil => cases r <;> simp_all [widths, walk]
  | cons a l ih =>
    cases r with
    | nil => simp [widths] at hw
    | cons b r =>
      simp only [widths,List.map_cons,List.cons.injEq,Prod.mk.injEq] at hw
      simp only [walk,List.foldl_cons] at h
      simp only [trace_cons]
      rcases ih (sha256 (msg domain a x)) (sha256 (msg domain b y)) r (by simp) hw.2 h with e | c
      · by_cases hm : msg domain a x = msg domain b y
        · rw [msg_bytes,msg_bytes] at hm
          have u := (separate hm rfl).2
          exact .inl (separate (separate u hw.1.1).2 hs).1
        · exact .inr ⟨_,.head _,_,.head _,hm,e⟩
      · exact .inr c.cons
end Smashies.Located

namespace Smashies.EpochPir
open SpliffAbi Spliff Located
def nodeTag := tag TAG_MERKLE_NODE
abbrev Digest := {b : ByteArray // b.size = 32}
abbrev Layer := Nat → Digest

def next (row : Layer) (j : Nat) : Digest :=
  ⟨sha256 (nodeTag ++ (row (4*j)).val ++ (row (4*j+1)).val ++
    (row (4*j+2)).val ++ (row (4*j+3)).val), by simp⟩

def siblings (row : Layer) (i : Nat) : Located.Frame :=
  let j := 4 * (i/4)
  let a := (row j).val
  let b := (row (j+1)).val
  let c := (row (j+2)).val
  let d := (row (j+3)).val
  match i%4 with
  | 0 => ⟨.empty, b ++ c ++ d⟩
  | 1 => ⟨a,c ++ d⟩
  | 2 => ⟨a ++ b,d⟩
  | _ => ⟨a ++ b ++ c,.empty⟩

def treeRoot (row : Layer) : Nat → ByteArray
  | 0 => (row 0).val
  | d+1 => treeRoot (next row) d

def treePath (row : Layer) (i d : Nat) :=
  steps (row,i) (fun (r,j) => (next r,j/4)) (fun (r,j) => siblings r j) d

theorem quad_step (row : Layer) (i : Nat) :
    sha256 (msg nodeTag (siblings row i) (row i).val) = (next row (i/4)).val ∧
    ((siblings row i).before.size, (siblings row i).after.size) =
      (32 * (i%4), 32 * (4-1-i%4)) := by
  have sz (j : Nat) := (row j).property
  have h : i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 ∨ i%4 = 3 := by omega
  rcases h with h|h|h|h
  all_goals
    have hi : (row i).val = (row (4*(i/4)+i%4)).val := by rw [Nat.div_add_mod]
    simp only [msg_bytes,hi,siblings,h,next]
    simp [ByteArray.append_assoc, sz]

theorem honest_path (row : Layer) (i d : Nat) (hi : i < 4^d) :
    walk nodeTag (row i).val (treePath row i d) = treeRoot row d ∧
    widths (treePath row i d) = shape 4 i d := by
  induction d generalizing row i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    exact ⟨rfl,rfl⟩
  | succ d ih =>
    rw [Nat.pow_succ] at hi
    obtain ⟨a,b⟩ := ih (next row) (i/4) (by omega)
    constructor
    · unfold walk treePath at *
      rw [steps_succ, List.foldl_cons, (quad_step row i).1, treeRoot, a]
    · unfold treePath widths shape at *
      rw [steps_succ, steps_succ]
      rw [List.map_cons, (quad_step row i).2, b]

structure HonestTree where
  leaves : Layer

def HonestTree.root (t : HonestTree) := treeRoot t.leaves SPLIFF_TREE_DEPTH
def HonestTree.get (t : HonestTree) (idx : Nat) := (t.leaves idx).val
def HonestTree.path (t : HonestTree) (idx : Nat) := treePath t.leaves idx SPLIFF_TREE_DEPTH

def verifyRetrievedShard (shard : ByteArray) (idx : Nat) (path : Path) (l1Root : ByteArray) :=
  decide (idx < SPLIFF_TREE_CAPACITY ∧ shard.size = 32 ∧
    widths path = shape 4 idx SPLIFF_TREE_DEPTH ∧ walk nodeTag shard path = l1Root)

theorem vpir_merkle_sound_or_located_collision
    (shard : ByteArray) (idx : Nat) (path : Path) (l1Root : ByteArray) (honestTree : HonestTree)
    (accept : verifyRetrievedShard shard idx path l1Root = true)
    (anchor : honestTree.root = l1Root) :
    shard = honestTree.get idx ∨
    Collision (trace nodeTag shard path) (trace nodeTag (honestTree.get idx) (honestTree.path idx)) := by
  obtain ⟨hi,hs,hw,h⟩ := of_decide_eq_true accept
  obtain ⟨hr,hp⟩ := honest_path honestTree.leaves idx SPLIFF_TREE_DEPTH hi
  exact binding nodeTag _ _ _ _ (hs.trans (honestTree.leaves idx).property.symm)
    (hw.trans hp.symm) (h.trans (hr.trans anchor).symm)

end Smashies.EpochPir

namespace Smashies.EpochPir
open Ring256 SpliffAbi Spliff Located

/-! Specialization to a 256-column epoch. The public query matrix is
multiplication by a public polynomial. Thus the mask is A*s and all its
shifts are A*shift(s,k). Encrypt its adjoint under an independent key z.
The server sees only (a,b), never s, z, the mask or the requested index.
No database-dependent preprocessing at the client. The complete u
polynomial is returned per byte. This costs bandwidth but avoids requiring
a separate modulus, key switching or a row selection scheme. -/

def selector (idx : I) : Poly := fun j => if j = idx then delta else 0
def query (mask err : Poly) (k idx : I) : Poly :=
  reduce (add (add (shift mask k) err) (selector idx))

structure EncryptedMask where
  a : Poly
  b : Poly

def encryptMask (a z mask err : Poly) : EncryptedMask :=
  ⟨a,(table (reduce (add (mul z a) (add (rev mask) err)))).get⟩

structure Batch where
  u : Poly
  v : Poly

def batch (row : Poly) (c : EncryptedMask) : Batch :=
  ⟨(table (reduce (mul row c.a))).get,(table (reduce (mul row c.b))).get⟩

structure Response where
  u : Poly
  value : Int

def respond (row : Poly) (h : Batch) (k : I) (request : Poly) : Response :=
  ⟨h.u,(inner row request - h.v k) % q⟩

def decrypt (z : Poly) (k : I) (reply : Response) :=
  decodeByte ((reply.value + mul z reply.u k) % q)

theorem select_one (row : Poly) (idx : I) : inner row (selector idx) = row idx * delta := by
  have aux (xs : List I) (h : xs.Nodup) :
      total (fun j => row j * selector idx j) xs =
        if idx ∈ xs then row idx * delta else 0 := by
    induction xs with
    | nil => simp
    | cons i is ih =>
      obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
      rw [total_cons,ih ht]
      by_cases e : i = idx
      · subst i; simp [selector,hn]
      · simp [selector,e,Ne.symm e]
  simpa [inner,sum] using aux (List.finRange 256) (List.nodup_finRange 256)

theorem inner_add (row a b : Poly) : inner row (add a b) = inner row a + inner row b := by
  simp only [inner,add,Int.mul_add,sum_add]

theorem inner_reduce (row a : Poly) : inner row (reduce a) % q = inner row a % q := by
  simp only [inner,reduce,sum]
  induction List.finRange 256 with
  | nil => rfl
  | cons i is ih =>
    rw [total_cons,total_cons,Int.add_emod,ih,Int.mul_emod,Int.emod_emod,← Int.mul_emod,← Int.add_emod]

theorem mul_mod (row a : Poly) (k : I) : mul row (reduce a) k % q = mul row a k % q := by
  simpa only [reduce] using congrFun (mul_reduce row a) k

theorem decrypt_response (row a z mask e f : Poly) (k idx : I)
    (byte : 0 ≤ row idx ∧ row idx < 256)
    (margin : -(delta/2) < inner row e - mul row f k ∧ inner row e - mul row f k < delta/2) :
    decrypt z k (respond row (batch row (encryptMask a z mask f)) k (query mask e k idx)) =
      row idx := by
  have out (x : Poly) : reduce x k = x k % q := by rw [reduce]
  unfold decrypt respond batch encryptMask query
  simp only [table_eq]
  rw [Int.emod_add_emod, out, Int.add_emod, mul_mod, Int.sub_emod, inner_reduce,
    Int.emod_emod, mul_mod, ← Int.sub_emod, ← Int.add_emod, inner_add, inner_add,
    select_one, rotated_inner, Ring256.mul_add, Ring256.mul_add, exchange row z a]
  simp only [add]
  have eq (x y : Int) :
      (x + inner row e + row idx * delta - (y + (x + mul row f k)) + y) =
      row idx * delta + (inner row e - mul row f k) := by omega
  rw [eq]
  exact decrypt_exact_of_noise_margin _ _ byte margin

/-- Independent streams for every epoch. A slot must never be reused. -/
def draw (seed : ByteArray) (label : UInt8) (i : I) :=
  sha256 (frame #[tag TAG_EPOCH_PIR,tag label,seed,tag i.val.toUInt8])

def publicPoly (seed : ByteArray) (label : UInt8) : Poly :=
  fun i => Int.ofNat (getLE (draw seed label i) 0 32 % P_LS)

def small (seed : ByteArray) (label : UInt8) : Poly :=
  fun i =>
    let b := draw seed label i
    (b[0]!.toNat % 4 : Nat) - (b[1]!.toNat % 4 : Int)

def recordBytes := 32 * (1 + 3 * SPLIFF_TREE_DEPTH)
def shardSize := recordBytes

/-- Fixed-width serialization. Child offsets are reconstructed locally
from the requested index, never chosen by the server. -/
def pack (leaf : ByteArray) (p : Path) :=
  frame (#[leaf] ++ p.toArray.map (fun f => frame #[f.before,f.after]))

def localCheck (idx : Nat) (root raw : ByteArray) : Option ByteArray := do
  guard (raw.size == shardSize)
  let leaf := raw.extract 0 32
  let p := (shape 4 idx SPLIFF_TREE_DEPTH).zipIdx.map fun ((b,_),level) =>
    let pos := 32 + 96*level
    Located.Frame.mk (raw.extract pos (pos+b)) (raw.extract (pos+b) (pos+96))
  guard (verifyRetrievedShard leaf idx p root)
  return leaf

/-- A local 256-note epoch, padded to the exact Vault depth. The reference
root uses Spliff.merkleParent4 independently of the verifier. -/
def fixture (domain : ByteArray) : ByteArray × Array ByteArray := Id.run do
  let mut layer := (Array.range 256).map fun i =>
    noteCommit domain 0 (1+i) (ownerPk (sha256 (le i 4))) (sha256 (le (256+i) 4))
  let mut rows := #[layer]
  for d in [:SPLIFF_TREE_DEPTH] do
    let pad := Tree.emptyRoot d
    let get := fun j => layer[j]?.getD pad
    layer := (Array.range ((layer.size+3)/4)).map fun j =>
      merkleParent4 (get (4*j)) (get (4*j+1)) (get (4*j+2)) (get (4*j+3))
    rows := rows.push layer
  let padding := (Array.range SPLIFF_TREE_DEPTH).map Tree.emptyRoot
  let shards := (Array.range 256).map fun idx =>
    let p := (List.range SPLIFF_TREE_DEPTH).map fun d =>
      let row := rows[d]!
      let read : Layer := fun j =>
        let x := row[j]?.getD padding[d]!
        if h : x.size = 32 then ⟨x,h⟩ else ⟨zero32,by decide⟩
      siblings read (idx/4^d)
    pack rows[0]![idx]! p
  return (layer[0]!,shards)

/-- Byte rows, dense public work. One setup computes all slots of each
encrypted hint, then the online pass has only one inner product per byte. -/
def prepare (db : Array ByteArray) (c : EncryptedMask) :=
  let rows := (Array.range shardSize).map fun j =>
    table fun i => Int.ofNat db[i.val]![j]!.toNat
  rows.map fun row => (row,batch row.get c)

def serve (prepared : Array (Vector Int 256 × Batch)) (k : I) (request : Poly) :=
  prepared.map fun (row,h) => respond row.get h k request

def receive (root : ByteArray) (idx k : I) (z : Poly) (reply : Array Response) :=
  localCheck idx.val root ⟨reply.map fun r => (decrypt z k r).toNat.toUInt8⟩

/-- Local transport harness. The index is kept on the client side.
The server input consists of setup, slot number and masked request only. -/
def syncDatabase (seed root : ByteArray) (db : Array ByteArray) (idx : I)
    (testRejection := false) : Option ByteArray := do
  guard (db.size == 256 && db.all (fun shard => shard.size == shardSize))
  let k : I := ⟨(sha256 seed)[0]!.toNat,(UInt8.toNat_lt _)⟩
  let z := (table (small seed 1)).get
  let a := (table (publicPoly seed 2)).get
  let publicA := (table (publicPoly "smashies-epoch-public".toUTF8 3)).get
  let mask := (table (reduce (mul (table (small seed 4)).get publicA))).get
  let setup := encryptMask a z mask (small seed 5)
  let prepared := prepare db setup
  let request := (table (query mask (small seed 6) k idx)).get
  let reply := serve prepared k request
  let result ← receive root idx k z reply
  if testRejection then
    let r ← reply[0]?
    let bad := reply.set! 0 { r with value := (r.value + delta) % q }
    guard (receive root idx k z bad).isNone
  return result

def sync (seed : ByteArray) (idx : I) : Option ByteArray :=
  let (root,db) := fixture (sha256 "epoch".toUTF8)
  syncDatabase seed root db idx

def selfTest (testSeed : ByteArray) : Bool := Id.run do
  let (root,db) := fixture (sha256 "epoch".toUTF8)
  for i in [:256] do
    if (localCheck i root db[i]!).isNone then return false
  let row := (table (publicPoly "row".toUTF8 9)).get
  let s := (table (small "secret".toUTF8 10)).get
  let h := (table (reduce (mul row (rev s)))).get
  for k in List.finRange 256 do
    if inner row (shift s k) % q != h k then return false
  return syncDatabase testSeed root db 173 true == some (db[173]!.extract 0 32)

end Smashies.EpochPir

namespace Smashies.EpochPir
open Ring256

theorem small_bound (seed : ByteArray) (label : UInt8) (i : I) :
    (small seed label i).natAbs ≤ 3 := by
  simp only [small]
  omega

theorem byte_sum_bound (row error : Poly)
    (hr : ∀ i, 0 ≤ row i ∧ row i < 256) (he : ∀ i, (error i).natAbs ≤ 3) :
    (inner row error).natAbs ≤ 195840 := by
  let f := fun i => row i * error i
  have aux (xs : List I) : (total f xs).natAbs ≤ 765 * xs.length := by
    induction xs with
    | nil => simp
    | cons i is ih =>
      have bound := hr i
      have h : (f i).natAbs ≤ 765 := by
        rw [show f i = row i * error i by rfl,Int.natAbs_mul]
        exact Nat.mul_le_mul (show (row i).natAbs ≤ 255 by omega) (he i)
      rw [total_cons,List.length_cons]
      have := Int.natAbs_add_le (f i) (total f is)
      omega
  have h := aux (List.finRange 256)
  rw [List.length_finRange] at h
  exact h

/-- Discharge the decryption premise even for adversarial byte contents
and the largest errors produced by either stream. -/
theorem sampled_decrypt (row a z mask : Poly) (seed : ByteArray) (k idx : I)
    (hr : ∀ i, 0 ≤ row i ∧ row i < 256) :
    decrypt z k (respond row (batch row (encryptMask a z mask (small seed 5))) k
      (query mask (small seed 6) k idx)) = row idx := by
  apply decrypt_response _ _ _ _ _ _ _ _ (hr idx)
  have h := byte_sum_bound row _ hr (small_bound seed 6)
  have h' : (mul row (small seed 5) k).natAbs ≤ 195840 := by
    apply byte_sum_bound row (fun i => shift (small seed 5) i k) hr
    intro i
    unfold shift
    split
    · apply small_bound
    · rw [Int.natAbs_neg]; apply small_bound
  have hd : delta / 2 = 4194303 := by decide
  rw [hd]
  omega

end Smashies.EpochPir
