-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Protocol.EpochPir

/-! Rank-two diversified delivery. Each multiplication uses integer lifts of
X^256 = -1. Public key and ciphertext coordinates are canonical residues.
This is research software, with no constant-time or composed security claim. -/
namespace Smashies.Stealth
open Ring256 SpliffAbi Spliff

abbrev Vec := Fin 2 → Poly
abbrev Mat := Fin 2 → Vec
abbrev Bits := I → Bool
abbrev Diversifier := Fin 16 → UInt8

def vec (a b : Poly) : Vec := fun i => if i.val = 0 then a else b
abbrev VecData := Vector Int 256 × Vector Int 256
def storeV (x : Vec) : VecData := (table (x 0), table (x 1))
def loadV (x : VecData) : Vec := vec x.1.get x.2.get

@[simp] theorem load_store (x : Vec) : loadV (storeV x) = x := by
  simp only [loadV,storeV,table_eq]
  funext i
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with h|h <;> subst i <;> rfl

def storeM (x : Mat) := (storeV (x 0), storeV (x 1))
def loadM (x : VecData × VecData) : Mat :=
  fun i => if i.val = 0 then loadV x.1 else loadV x.2

@[simp] theorem load_store_matrix (x : Mat) : loadM (storeM x) = x := by
  funext i
  simp only [loadM,storeM,load_store]
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with h|h <;> subst i <;> rfl

def dot (x y : Vec) := add (mul (x 0) (y 0)) (mul (x 1) (y 1))
def transpose (a : Mat) : Mat := fun i j => a j i
def mv (a : Mat) (x : Vec) : Vec := fun i => dot x (a i)
def plus (a b : Vec) : Vec := fun i => add (a i) (b i)
def canonical (a : Vec) := vec (reduce (a 0)) (reduce (a 1))

theorem transpose_lift (a : Mat) (r s : Vec) : dot s (mv (transpose a) r) = dot r (mv a s) := by
  simp only [mv, dot, transpose, Ring256.mul_add]
  rw [exchange (s 0) (r 0), exchange (s 0) (r 1), exchange (s 1) (r 0), exchange (s 1) (r 1)]
  funext k
  simp only [add]
  omega

theorem dot_reduce (x y : Vec) : reduce (dot x (canonical y)) = reduce (dot x y) := by
  have h (i : Fin 2) (k : I) :
      mul (x i) (reduce (y i)) k % q = mul (x i) (y i) k % q := by
    simpa only [reduce] using congrFun (mul_reduce (x i) (y i)) k
  funext k
  simp only [dot, add, reduce]
  change (mul (x 0) (reduce (y 0)) k + mul (x 1) (reduce (y 1)) k) % q = _
  rw [Int.add_emod, h, h, ← Int.add_emod]

theorem negacyclic_bilinear_transpose (a : Mat) (r s : Vec) :
    reduce (dot s (canonical (mv (transpose a) r))) = reduce (dot r (canonical (mv a s))) := by
  rw [dot_reduce, dot_reduce, transpose_lift]

theorem dot_plus (x y z : Vec) : dot x (plus y z) = add (dot x y) (dot x z) := by
  simp only [dot, plus, Ring256.mul_add]
  funext i
  simp only [add]
  omega

def Small (x : Poly) := ∀ i, -3 ≤ x i ∧ x i ≤ 3
def Short (x : Vec) := ∀ i, Small (x i)

theorem mul_small (x y : Poly) (hx : Small x) (hy : Small y) (k : I) :
    -2304 ≤ mul x y k ∧ mul x y k ≤ 2304 := by
  let f := fun i => x i * shift y i k
  have term (i : I) : -9 ≤ f i ∧ f i ≤ 9 := by
    have hs : -3 ≤ shift y i k ∧ shift y i k ≤ 3 := by
      unfold shift
      split
      · apply hy
      · rename_i h
        have := hy ⟨256+k.val-i.val, by omega⟩
        omega
    have := hx i
    unfold f
    have hi : x i = -3 ∨ x i = -2 ∨ x i = -1 ∨ x i = 0 ∨ x i = 1 ∨ x i = 2 ∨ x i = 3 := by omega
    rcases hi with h|h|h|h|h|h|h <;> rw [h] <;> omega
  have aux (l : List I) : -9 * (l.length : Int) ≤ total f l ∧ total f l ≤ 9 * (l.length : Int) := by
    induction l with
    | nil => simp [total]
    | cons i is ih =>
      have := term i
      rw [total_cons, List.length_cons]
      omega
  have h := aux (List.finRange 256)
  rw [List.length_finRange] at h
  change -2304 ≤ total f (List.finRange 256) ∧ total f (List.finRange 256) ≤ 2304
  omega

theorem dot_small {x y : Vec} (hx : Short x) (hy : Short y) (k : I) :
    -4608 ≤ dot x y k ∧ dot x y k ≤ 4608 := by
  have := mul_small _ _ (hx 0) (hy 0) k
  have := mul_small _ _ (hx 1) (hy 1) k
  unfold dot add
  omega

/-- For the odd P_LS, Euclidean division already discards the low bit. -/
def half : Int := q/2

theorem bit_scale : half = (q-1)/2 ∧ 2*half+1 = q ∧ half/2 = 536870812 := by decide
def encodeBit (b : Bool) : Int := if b then half else 0
def readBit (x : Int) : Bool := decide (half/2 < x % q ∧ x % q < q - half/2)

def publicT (a : Mat) (s e : Vec) := canonical (plus (mv a s) e)
def encU (a : Mat) (r e1 : Vec) := canonical (plus (mv (transpose a) r) e1)
def encV (t r : Vec) (e2 : Poly) (m : Bits) :=
  reduce (add (dot r t) (add e2 (fun k => encodeBit (m k))))
def recover (s u : Vec) (v : Poly) : Bits := fun i => readBit (v i - dot s u i)
def noise (s e r e1 : Vec) (e2 : Poly) (k : I) :=
  dot r e k - dot s e1 k + e2 k

theorem phase (a : Mat) (s e r e1 : Vec) (e2 : Poly) (m : Bits) (k : I) :
    (encV (publicT a s e) r e2 m k - dot s (encU a r e1) k) % q =
      (noise s e r e1 e2 k + encodeBit (m k)) % q := by
  have h (x y : Vec) : dot x (canonical y) k % q = dot x y k % q := by
    simpa only [reduce] using congrFun (dot_reduce x y) k
  unfold encV publicT encU noise
  simp only [reduce, add]
  rw [Int.sub_emod, Int.emod_emod, h, Int.add_emod, h, ← Int.add_emod, ← Int.sub_emod,
      dot_plus, dot_plus, transpose_lift]
  unfold add
  apply congrArg (fun z : Int => z % q)
  omega

theorem read_exact (b : Bool) (e : Int) (he : -9219 ≤ e ∧ e ≤ 9219) :
    readBit (e + encodeBit b) = b := by
  unfold readBit encodeBit half q P_LS
  cases b <;> simp <;> omega

/-- Each of the two rank-two products contributes up to 4608.
There is no statistical assumption in this deterministic bound. -/
theorem decrypt_noise_bound_and_bit_exact (a : Mat) (s e r e1 : Vec) (e2 : Poly) (m : Bits)
    (hs : Short s) (he : Short e) (hr : Short r) (h1 : Short e1) (h2 : Small e2) :
    (∀ k, -9219 ≤ noise s e r e1 e2 k ∧ noise s e r e1 e2 k ≤ 9219) ∧
    9219 < (q-1)/4 ∧
    recover s (encU a r e1) (encV (publicT a s e) r e2 m) = m := by
  have hb (k : I) : -9219 ≤ noise s e r e1 e2 k ∧ noise s e r e1 e2 k ≤ 9219 := by
    have := dot_small hr he k
    have := dot_small hs h1 k
    have := h2 k
    unfold noise
    omega
  refine ⟨hb, by decide, ?_⟩
  funext k
  unfold recover readBit
  rw [phase]
  exact read_exact _ _ (hb k)

theorem noise_bound_of_joint_budget (s e r e1 : Vec) (e2 : Poly)
    (h : ∀ k, (dot r e k).natAbs + (dot s e1 k).natAbs ≤ 4608) (h2 : Small e2) (k : I) :
    (noise s e r e1 e2 k).natAbs ≤ 4611 := by
  have := h k
  have := h2 k
  unfold noise
  omega

end Smashies.Stealth

namespace Smashies.Stealth
open Ring256 Spliff SpliffAbi

def packD (d : Diversifier) := ByteArray.mk (Array.ofFn d)
def validDiversifier (raw : ByteArray) := decide (raw.size = 16)

def packBits (m : Bits) := le (BitVec.ofBoolListLE (List.ofFn m)).toNat 32
def unpackBits (raw : ByteArray) : Bits :=
  fun i => raw[i.val/8]!.toNat.testBit (i.val%8)
def unpackD (raw : ByteArray) : Diversifier := fun i => raw[i.val]!

def packPoly (p : Poly) := frame (Array.ofFn fun i => le (p i).toNat 4)
def packVec (x : Vec) := frame #[packPoly (x 0), packPoly (x 1)]
def readPoly (b : ByteArray) (off : Nat) : Poly :=
  fun i => Int.ofNat (getLE b (off + i.val * 4) 4)
def readVec (b : ByteArray) (off : Nat) := vec (readPoly b off) (readPoly b (off + 1024))

/-- Independent SHA-256 counter streams. The small sampler uses two groups
of three low bits per coefficient. -/
def block (seed : ByteArray) (label : UInt8) (i : I) :=
  sha256 (frame #[tag TAG_STEALTH, tag label, seed, tag i.val.toUInt8])
def weight (x : Nat) : Int := (↑(x%2) : Int) + ↑(x/2%2) + ↑(x/4%2)
def sample (seed : ByteArray) (label : UInt8) : Poly :=
  fun i =>
    let n := (block seed label i)[0]!.toNat
    weight n - weight (n/8)
theorem sample_short (seed : ByteArray) (label : UInt8) : Small (sample seed label) := by
  intro i
  simp only [sample,weight]
  omega

def pair (seed : ByteArray) (a b : UInt8) := vec (sample seed a) (sample seed b)
theorem pair_short (seed : ByteArray) (a b : UInt8) : Short (pair seed a b) := by
  intro i
  unfold pair vec
  split <;> apply sample_short

def uniform (rho : ByteArray) (domain : UInt8) : Poly :=
  fun i => Int.ofNat (getLE (block rho domain i) 0 32 % P_LS)

def expandMatrix (rho : ByteArray) : Mat :=
  let x := vec (uniform rho 1) (uniform rho 2)
  let y := vec (uniform rho 3) (uniform rho 4)
  fun i => if i.val = 0 then x else y

structure ViewingKey where
  secret : Vec
  bounded : Short secret

def master (seed : ByteArray) : ViewingKey := ⟨loadV (storeV (pair seed 5 6)), by rw [load_store]; exact pair_short _ _ _⟩

def secretBytes (p : Poly) := ByteArray.mk (Array.ofFn fun i => (p i + 3).toNat.toUInt8)

theorem secretBytes_at (p : Poly) (i : I) :
    (secretBytes p).data[i.val]? = some (p i + 3).toNat.toUInt8 := by
  simp [secretBytes, i.isLt]

/-- Only the viewing polynomial is needed after key generation. Encode its
signed coefficients injectively with offset three. -/
def derive (sk : ViewingKey) (d : Diversifier) (purpose : UInt8) :=
  sha256 (frame #[tag TAG_STEALTH, tag purpose,secretBytes (sk.secret 0),secretBytes (sk.secret 1),packD d])

structure Address where
  d : Diversifier
  rho : ByteArray
  t : Vec

def address (sk : ViewingKey) (d : Diversifier) : Address :=
  let rho := ownerPk (derive sk d 7)
  let a := storeM (expandMatrix rho)
  let e := storeV (pair (derive sk d 8) 9 10)
  ⟨d,rho,loadV (storeV (publicT (loadM a) sk.secret (loadV e)))⟩

def Address.bytes (a : Address) := frame #[packD a.d,a.rho,packVec a.t]

def canonicalWords (b : ByteArray) (off count : Nat) : Bool :=
  (List.range count).all fun i => getLE b (off + 4*i) 4 < P_LS

def Address.parse (b : ByteArray) : Option Address := do
  guard (b.size == 2096 && canonicalWords b 48 512)
  return ⟨unpackD b,b.extract 16 48,readVec b 48⟩

private local instance finDecEq {n : Nat} {α : Type} [DecidableEq α] :
    DecidableEq (Fin n → α) := fun x y =>
  if h : Array.ofFn x = Array.ofFn y then
    isTrue (by
      funext i
      have e := congrArg (fun a : Array α => a[i.val]?) h
      simpa [i.isLt] using e)
  else isFalse fun e => h (congrArg Array.ofFn e)

structure Ciphertext where
  u : Vec
  v : Poly
  masked : Diversifier
  deriving DecidableEq

def Ciphertext.bytes (c : Ciphertext) := frame #[packVec c.u,packPoly c.v,packD c.masked]
def Ciphertext.parse (b : ByteArray) : Option Ciphertext := do
  guard (b.size == 3088 && canonicalWords b 0 768)
  return ⟨readVec b 0, readPoly b 2048, unpackD (b.extract 3072 3088)⟩

def mask (m : Bits) (d : Diversifier) : Diversifier :=
  let h := sha256 (packBits m)
  fun i => d i ^^^ h[i.val]!

theorem mask_twice (m : Bits) (d : Diversifier) : mask m (mask m d) = d := by
  funext i
  simp [mask,UInt8.xor_assoc]

def coins (a : Address) (m : Bits) := sha256 (frame #[packBits m,sha256 a.bytes])
def encapsulate (a : Address) (m : Bits) : Ciphertext :=
  let seed := coins a m
  let r := storeV (pair seed 11 12)
  let mat := storeM (expandMatrix a.rho)
  let u := storeV (encU (loadM mat) (loadV r) (pair seed 13 14))
  let v := table (encV a.t (loadV r) (sample seed 15) m)
  ⟨loadV u,v.get,mask m a.d⟩

def decode (sk : ViewingKey) (c : Ciphertext) : Bits := recover sk.secret c.u c.v

def decapsulate (sk : ViewingKey) (c : Ciphertext) : Option (Bits × Diversifier) :=
  let m := (table (decode sk c)).get
  let d := mask m c.masked
  if validDiversifier (packD d) && decide (encapsulate (address sk d) m = c) then some (m,d)
  else none

theorem recover_seal (sk : ViewingKey) (d : Diversifier) (m : Bits) :
    decode sk (encapsulate (address sk d) m) = m := by
  have aux := (decrypt_noise_bound_and_bit_exact (expandMatrix (address sk d).rho) sk.secret
    (pair (derive sk d 8) 9 10) (pair (coins (address sk d) m) 11 12)
    (pair (coins (address sk d) m) 13 14) (sample (coins (address sk d) m) 15)
    m sk.bounded (pair_short _ _ _) (pair_short _ _ _) (pair_short _ _ _) (sample_short _ _)).2.2
  simp only [decode,encapsulate,load_store,load_store_matrix,table_eq,address] at *
  exact aux

theorem roundtrip (sk : ViewingKey) (d : Diversifier) (m : Bits) :
    decapsulate sk (encapsulate (address sk d) m) = some (m,d) := by
  simp only [decapsulate, table_eq, recover_seal]
  have hm : (encapsulate (address sk d) m).masked = mask m d := rfl
  rw [hm, mask_twice]
  simp [validDiversifier,packD, ByteArray.size]

/-- A different *valid* delivery must still be accepted. Rejection is exact
for ciphertexts outside the image for this recipient. -/
theorem fo_reencrypt_rejects_tampered_ciphertext (sk : ViewingKey) (c : Ciphertext) :
    decapsulate sk c = none ↔ ∀ m d, encapsulate (address sk d) m ≠ c := by
  constructor
  · intro h m d he
    subst c
    rw [roundtrip] at h
    contradiction
  · intro h
    simp [decapsulate,h]

end Smashies.Stealth

namespace Smashies.Stealth
open Ring256 Spliff SpliffAbi

theorem matrix_order (rho : ByteArray) :
    expandMatrix rho 0 = vec (uniform rho 1) (uniform rho 2) ∧
    expandMatrix rho 1 = vec (uniform rho 3) (uniform rho 4) := ⟨rfl,rfl⟩

theorem address_fields (sk : ViewingKey) (d : Diversifier) :
    (address sk d).d = d ∧ (address sk d).rho = ownerPk (derive sk d 7) ∧
    (address sk d).t = publicT (expandMatrix (address sk d).rho) sk.secret
      (pair (derive sk d 8) 9 10) := by simp [address]

theorem mask_byte (m : Bits) (d : Diversifier) (i : Fin 16) :
    mask m d i = d i ^^^ (sha256 (packBits m))[i.val]! := rfl

def selfTest (testSeed : ByteArray) : Bool := Id.run do
  let sk := master (sha256 testSeed)
  let note := sha256 "note".toUTF8
  for n in [0,1,255] do
    let d := unpackD (le (n+2^120) 16)
    let a := address sk d
    let some parsed := Address.parse a.bytes | return false
    let c := encapsulate parsed (unpackBits note)
    let some ct := Ciphertext.parse c.bytes | return false
    let some (m,d') := decapsulate sk ct | return false
    if packBits m != note || packD d != packD d' then return false
    if (decapsulate (master (sha256 "foreign".toUTF8)) ct).isSome then return false
    for i in [0,2048,3087] do
      let b := c.bytes
      if ((Ciphertext.parse (b.set! i (b[i]! ^^^ 1))).bind (decapsulate sk)).isSome then return false
    if (Ciphertext.parse (c.bytes.push 0)).isSome then return false
  return true

end Smashies.Stealth
