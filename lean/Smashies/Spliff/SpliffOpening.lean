-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffKeys
import Smashies.Spliff.SpliffWitness

namespace Smashies.Spliff
open SpliffAbi

namespace Wire
def rootBytes := SPLIFF_NSIS*SPLIFF_ROOT_BITS/8
def u1 := 8
def u2 := u1 + rootBytes
def rounds := u2 + rootBytes
def terminal := rounds + 15*48
def mask := terminal + 48
def u3 := mask + 24
def outer := u3 + rootBytes
def post := outer + SPLIFF_OUTER_ROUNDS*48
def leaf0 := post + 72
def challenge := leaf0 + rootBytes
def response := challenge + 32
def size := response + SPLIFF_LEAF_SCALARS*SPLIFF_RESPONSE_BITS/8
def magic := header ++ le 0 3
theorem wire_bounds :
    u2 = 6952 ∧ rounds = 13896 ∧ terminal = 14616 ∧ mask = 14664 ∧
    u3 = 14688 ∧ outer = 21632 ∧ post = 22208 ∧
    leaf0 = 22280 ∧ challenge = 29224 ∧ response = 29256 ∧
    size = 40520 ∧ size ≤ SPLIFF_MAX_PROOF_BYTES ∧ (size+3699)/3700 = 11 ∧
    P_LS < 2^SPLIFF_ROOT_BITS ∧ 2*SPLIFF_RESP_LINF_MAX < 2^SPLIFF_RESPONSE_BITS := by decide
end Wire

/-- Little-endian bit stream. All four roots and the signed response
    have whole-byte lengths. No padding bits or alternative encodings. -/
def packBits (xs : Array Nat) (width : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (width*xs.size/8)
  let mut buf := 0
  let mut bits := 0
  for x in xs do
    buf := buf + (x <<< bits)
    bits := bits+width
    for _ in [:bits/8] do
      out := out.push buf.toUInt8
      buf := buf >>> 8
    bits := bits%8
  return out

def readBitsLE (p : ByteArray) (start width i : Nat) :=
  let bit := width*i
  (getLE p (start+bit/8) ((bit%8+width+7)/8) >>> (bit%8)) % (1 <<< width)

/-- The second packed residue spans a byte boundary at bit offset 7. -/
theorem packed_vector :
    readBitsLE ⟨#[9,8,7,6,5,4,3,2,1,0]⟩ 1 31 1 = 33818120 ∧
    readBitsLE ⟨#[9,8,7,6,5,4,3,2,1,0]⟩ 1 22 2 = 4128 ∧
    readBitsLE ⟨#[1,2,3,4,5,6,7,8,48,255,255,255,255]⟩ 1 31 2 = 2147483644 ∧
    readBitsLE ⟨#[1,2,3,4,5,6,7,8,255,255,255,255,255]⟩ 1 22 3 = 4194303 := by decide +kernel

def encodeRoot (xs : Array Nat) := packBits xs SPLIFF_ROOT_BITS
def rootAt (p : ByteArray) (start i : Nat) := readBitsLE p start SPLIFF_ROOT_BITS i

def residue (x : Int) : Nat := (x % (P_LS : Int)).toNat
def centered (x : Nat) : Int := if x ≤ P_LS/2 then x else Int.ofNat x - P_LS

def transform (x : Array Int) : Array Nat :=
  (Array.range (x.size/256)).flatMap fun i =>
    ntt ((x.extract (256*i) (256*i+256)).map residue)

/-- Ring boundaries preserve the order of concatenated openings. -/
theorem transform_pair (x : Array Int) (hx : x.size = 512) :
    transform x = ntt ((x.extract 0 256).map residue) ++
      ntt ((x.extract 256 512).map residue) := by
  rw [transform, hx, show Array.range (512/256) = #[0,1] by decide +kernel]
  simp [Array.flatMap]
  rfl

/-- Canonical coefficients fit in a UInt32. Four products and the
final sum of eight reduced groups plus a residue each fit in a UInt64. -/
theorem slot_mac_bounds :
    P_LS < 2^32 ∧ 4*(P_LS-1)^2 < 2^64 ∧ 9*(P_LS-1) < 2^64 := by decide

theorem coeff_roundtrip (x : Nat) (hx : x < P_LS) : x.toUInt32.toUInt64.toNat = x := by
  have := slot_mac_bounds.1
  simp
  omega

/-- Reducing independent groups of products before the final addition
preserves the resulting residue. -/
theorem reduced_chunks_eq (acc : Nat) (chunks : List Nat) :
    (acc + (chunks.map (· % P_LS)).sum) % P_LS = (acc + chunks.sum) % P_LS := by
  induction chunks generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons,← Nat.add_assoc,ih,
        ← Nat.mod_add_mod (acc + x % P_LS),Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]

/-- Hoist bounds checks out of each 32-term convolution. The offsets
are machine words at runtime. The two window extents are public. -/
@[inline] private def coeff64 (xs : Array UInt32) (start : Nat) (h : start+32 ≤ xs.size)
    (j : Nat) (hj : j < 32) : UInt64 :=
  (xs.uget (start.toUSize+j.toUSize) (by
    rw [USize.toNat_add]
    apply Nat.lt_of_le_of_lt (Nat.mod_le _ _)
    apply Nat.lt_of_le_of_lt (Nat.add_le_add (USize.toNat_ofNat_le (n := start))
      (USize.toNat_ofNat_le (n := j)))
    omega)).toUInt64

@[inline] private def mac4 (key t : Array UInt32) (k : Nat) (ha : 32 ≤ key.size)
    (hk : k+32 ≤ t.size) (j : Nat) (hj : j ≤ 28) : UInt64 :=
  (coeff64 key 0 ha j (by omega) * coeff64 t k hk (31-j) (by omega) +
    coeff64 key 0 ha (j+1) (by omega) * coeff64 t k hk (30-j) (by omega) +
    coeff64 key 0 ha (j+2) (by omega) * coeff64 t k hk (29-j) (by omega) +
    coeff64 key 0 ha (j+3) (by omega) * coeff64 t k hk (28-j) (by omega)) % P_LS.toUInt64

/-- One slot product of canonical residues. Duplicate the second factor with
    its wrapped coefficients scaled by zeta. Reduce eight independent groups
    of four products before adding them to the previous slot residue. -/
private def slotAcc (key v : Array Nat) (a b slot : Nat) (out : Array Nat) :
    Array Nat := Id.run do
  let prime := P_LS.toUInt64
  let tw := (slotRoot slot).toUInt64
  let mut t := Array.emptyWithCapacity 64
  for i in [:32] do t := t.push (tw*v[b+i]!.toUInt64%prime).toUInt32
  for i in [:32] do t := t.push v[b+i]!.toUInt32
  let mut r := out
  let digits := (key.extract a (a+32)).map Nat.toUInt32
  if ha : 32 ≤ digits.size then
    for i in [:32] do
      if hk : i+1+32 ≤ t.size then
        let acc := r[32*slot+i]!.toUInt64
        let r0 := mac4 digits t (i+1) ha hk 0 (by decide)
        let r4 := mac4 digits t (i+1) ha hk 4 (by decide)
        let r8 := mac4 digits t (i+1) ha hk 8 (by decide)
        let r12 := mac4 digits t (i+1) ha hk 12 (by decide)
        let r16 := mac4 digits t (i+1) ha hk 16 (by decide)
        let r20 := mac4 digits t (i+1) ha hk 20 (by decide)
        let r24 := mac4 digits t (i+1) ha hk 24 (by decide)
        let r28 := mac4 digits t (i+1) ha hk 28 (by decide)
        let acc := (acc + r0 + r4 + r8 + r12 + r16 + r20 + r24 + r28) % prime
        r := r.set! (32*slot+i) acc.toNat
  return r

def ringProduct (a b : Array Nat) : Array Nat :=
  if a.size != 256 || b.size != 256 then #[] else
  (List.range 8).foldl (fun r j => slotAcc a b (32*j) (32*j) j r) (Array.replicate 256 0)

theorem ringProduct_shape (a b : Array Nat) (h : a.size ≠ 256 ∨ b.size ≠ 256) :
    ringProduct a b = #[] := by
  rcases h with ha|hb
  · simp [ringProduct,ha]
  · simp [ringProduct,hb]

/-- In particular neither input can be read across a ring boundary. -/
theorem product_offsets (a b : Array Nat) (ha : a.size = 256) (hb : b.size = 256) :
    ringProduct a b =
      [(0,0),(32,1),(64,2),(96,3),(128,4),(160,5),(192,6),(224,7)].foldl
        (fun r (k,j) => slotAcc a b k k j r) (Array.replicate 256 0) := by
  simp only [ringProduct, ha, hb, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ite_false]
  rfl

/-- Only the caller's public layout determines which *whole* pad rings
    to omit. Blinding rings are always processed. -/
def matVec (key v : Array Nat) (padding : Nat × Nat := (0,0)) : Array Nat :=
  if key.size != SPLIFF_KAPPA*v.size || v.size%256 != 0 then #[] else
  (Array.range SPLIFF_KAPPA).flatMap fun row =>
    (List.range (v.size/256)).foldl (fun acc col =>
      if padding.1 ≤ col && col < padding.2 then acc else
      (List.range 8).foldl (fun r slot =>
        let k := col*256+32*slot
        slotAcc key v (row*v.size+k) k slot r) acc) (Array.replicate 256 0)

/-- Two-column matrix with a public zero first column. The surviving
    products use the second ring of every row, including its slot offset. -/
theorem matVec_padded_pair (a b : Array Nat) (ha : a.size = 3584) (hb : b.size = 512) :
    matVec a b (0,1) = (Array.range 7).flatMap fun row =>
      (List.range 8).foldl (fun r slot =>
        slotAcc a b (row*512+(256+32*slot)) (256+32*slot) slot r) (Array.replicate 256 0) := by
  simp only [matVec,ha,hb,SPLIFF_KAPPA,show (3584 != 7 * 512 || 512%256 != 0) = false by decide,
    Bool.false_eq_true,ite_false,show List.range (512/256) = [0,1] by decide,
    List.foldl_cons,List.foldl_nil, show (decide (0 ≤ 0) && decide (0 < 1)) = true by decide,
    show (decide (0 ≤ 1) && decide (1 < 1)) = false by decide,ite_true, Nat.one_mul]

theorem matVec_shape (a b : Array Nat) (h : a.size ≠ SPLIFF_KAPPA*b.size ∨ b.size%256 ≠ 0) :
    matVec a b = #[] := by
  rcases h with ha|hb
  · simp [matVec,ha]
  · simp [matVec,hb]

namespace Small

def blockLimit (count base : Nat) :=
  if base == 0 || base > 256 || count == 0 then 0 else max 128 count

/-- Rejection sampling from counter-indexed blocks. Stop at the first
    complete prefix and discard partial output on exhaustion. -/
def sample (block : Nat → ByteArray) (count base : Nat) : Array Int := Id.run do
  let limit := blockLimit count base
  let mut out := Array.emptyWithCapacity (min count limit)
  for ctr in [:limit] do
    for x in block ctr do
      if x.toNat < 256/base*base then out := out.push (Int.ofNat (x.toNat%base) - (base/2 : Nat))
      if out.size == count then return out
  return #[]

theorem limits :
    blockLimit 0 15 = 0 ∧ blockLimit 1 0 = 0 ∧ blockLimit 2 257 = 0 ∧
    blockLimit 1 256 = 128 ∧ blockLimit 1792 255 = 1792 := by decide

/-- Exercise both endpoints, the byte just outside the accepted range,
    a counter boundary and trailing bytes after the requested prefix. -/
theorem rejection_vectors :
    sample (fun j => if j = 0 then ⟨#[255,0,14]⟩ else ⟨#[15,254,7]⟩) 4 15 =
      #[-7,7,-7,7] ∧
    sample (fun _ => ⟨#[255,0,127,254,1]⟩) 3 255 = #[-127,0,127] ∧
    sample (fun _ => ⟨#[0,1,2,255]⟩) 3 3 = #[-1,0,1] ∧
    sample (fun _ => ⟨#[255,128,0]⟩) 3 256 = #[127,0,-128] := by decide +kernel

theorem discard_partial :
    sample (fun i => if i = 0 then ⟨#[0]⟩ else ⟨#[]⟩) 2 15 = #[] := by decide +kernel

end Small

def randomSmall (seed : ByteArray) (count base : Nat) : Array Int :=
  Small.sample (fun ctr => sha256 (putLE seed ctr 4)) count base

private theorem zero_coeff (i : Nat) : (Array.replicate 256 (0 : Nat))[i]! = 0 := by
  by_cases h : i < (Array.replicate 256 (0 : Nat)).size
  · rw [getElem!_pos (Array.replicate 256 (0 : Nat)) i h,Array.getElem_replicate]
  · rw [getElem!_neg (Array.replicate 256 (0 : Nat)) i h]
    rfl

private theorem zero_layer (t : Array Nat) (h : Nat) :
    butterflies t h (Array.replicate 256 0) = Array.replicate 256 0 := by
  apply Array.ext (by simp [butterflies,SPLIFF_RING_DEG])
  intro i hi hj
  simp only [butterflies,Array.getElem_map,Array.getElem_replicate,zero_coeff]
  split <;> simp

theorem ntt_zero_ring : ntt (Array.replicate 256 0) = Array.replicate 256 0 := by
  rw [ntt_forward _ (by simp)]
  simp only [zero_coeff,Nat.zero_mul,Nat.zero_mod]
  rw [show (Array.range 256).map (fun _ => (0 : Nat)) = Array.replicate 256 0 by
        apply Array.ext <;> simp, zero_layer,zero_layer,zero_layer]

/-- Only the public schedule can suppress a ring. Keep the original
matrix offsets and all six blinding rings, including on an empty block. -/
def blockTransform (x : Array Int) (firstPad : Nat) : Array Nat :=
  (Array.range (x.size/256)).flatMap fun i =>
    if firstPad ≤ i && i < SPLIFF_BLK_DATA_RINGS then Array.replicate 256 0
    else ntt ((x.extract (256*i) (256*i+256)).map residue)

/-- The scheduled pad branch ignores the contents of its input ring,
    even when testing it on a nonzero buffer. -/
theorem blockTransform_first_pad (x : Array Int) (hx : x.size = 256) :
    blockTransform x 0 = Array.replicate 256 0 := by
  rw [blockTransform,hx,show Array.range (256/256) = #[0] by decide +kernel]
  simp [Array.flatMap, SPLIFF_BLK_DATA_RINGS]
  rfl

def blockCommit (data : Array Int) (seed : ByteArray) (used := data.size) : Array Nat :=
  let pad := SPLIFF_BLK_DATA_RINGS * 256 - data.size
  let first := (used+255)/256
  matVec blockKey (blockTransform (data ++ Array.replicate pad 0 ++ randomSmall seed 1536 15) first)
    (first,SPLIFF_BLK_DATA_RINGS)

private theorem block_transform_eq (data blind : Array Int) (used : Nat)
    (padding : ∀ j, used ≤ j → ∀ h : j < data.size, data[j] = 0) :
    let x := data ++ Array.replicate (SPLIFF_BLK_DATA_RINGS * 256 - data.size) 0 ++ blind
    blockTransform x ((used+255)/256) = transform x := by
  intro x
  simp only [blockTransform,transform,Array.flatMap_def]
  apply congrArg Array.flatten
  apply Array.map_congr_left
  intro i hi
  split
  next skip =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,SPLIFF_BLK_DATA_RINGS] at skip
    have hip : i < 250 := of_decide_eq_true skip.2
    have hsz : 64000 ≤ (data ++ Array.replicate (SPLIFF_BLK_DATA_RINGS*256-data.size) 0).size := by
      simp only [Array.size_append,Array.size_replicate,SPLIFF_BLK_DATA_RINGS]
      omega
    have hs : 64000 ≤ x.size := by
      unfold x
      rw [Array.size_append]
      omega
    have hz : x.extract (256*i) (256*i+256) = Array.replicate 256 0 := by
      apply Array.ext (by rw [Array.size_extract,Array.size_replicate]; omega)
      intro j hj hk
      rw [Array.getElem_extract,Array.getElem_replicate]
      simp only [Array.size_replicate] at hk
      unfold x
      rw [Array.getElem_append_left (by omega)]
      by_cases h : 256*i+j < data.size
      · rw [Array.getElem_append_left h]
        exact padding _ (by omega) h
      · rw [Array.getElem_append_right (by omega),Array.getElem_replicate]
    rw [hz,Array.map_replicate,show residue 0 = 0 by rfl,ntt_zero_ring]
  next => rfl

/-- Equality with the original full-transform implementation. In particular
the hypothesis is automatic for used = data.size. A packed inactive suffix
must be zero from the stated public boundary, even in the partial ring. -/
theorem blockCommit_skip_zero_rings_eq (data : Array Int) (seed : ByteArray) (used : Nat)
    (padding : ∀ j, used ≤ j → ∀ h : j < data.size, data[j] = 0) :
    blockCommit data seed used =
      matVec blockKey (transform (data ++ Array.replicate (SPLIFF_BLK_DATA_RINGS*256-data.size) 0 ++
        randomSmall seed 1536 15)) ((used+255)/256,SPLIFF_BLK_DATA_RINGS) := by
  simp only [blockCommit]
  rw [block_transform_eq data _ used padding]

/-- Allocate an independent domain suffix without taking ownership of
    a seed that subsequent transcript draws will reuse. -/
def seedDomain (seed : ByteArray) (domain : UInt8) := frame #[seed,tag domain]

def bridgeHash (stmt pre : ByteArray) :=
  sha256 (tag TAG_FS_CASCADE ++ stmt ++ pre.extract 0 Wire.leaf0)

def target (h pre : ByteArray) (j : Nat) : Nat :=
  let x := Wire.terminal + 24*(j%2)
  (rootAt pre Wire.u1 h[j]!.toNat + rootAt pre Wire.u2 h[j+8]!.toNat + rootAt pre Wire.u3 h[j+16]!.toNat +
   getLE pre x 8 + 15*getLE pre (x+8) 8 + 225*getLE pre (x+16) 8 + getLE h (4*j) 4)%P_LS

/-- Each slot selects one of the two terminals. -/
theorem target_horner (h pre : ByteArray) (j : Nat) :
    target h pre j =
      let x := Wire.terminal + 24*(j%2)
      let u := rootAt pre Wire.u1 h[j]!.toNat + rootAt pre Wire.u2 h[j+8]!.toNat +
        rootAt pre Wire.u3 h[j+16]!.toNat
      (u + getLE pre x 8 + 15*(getLE pre (x+8) 8 + 15*getLE pre (x+16) 8) +
       getLE h (4*j) 4) % P_LS := by
  simp only [target, Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]

def bridgeEval (v : Array Nat) (idx : Nat) : Nat :=
  (List.range SPLIFF_LEAF_RINGS).foldr (fun i s => (15*s + v[i*256+idx]!)%P_LS) 0

/-- Read down a coefficient column, most significant digit first. -/
theorem bridge_order (v : Array Nat) (idx : Nat) :
    bridgeEval v idx =
      [3840,3584,3328,3072,2816,2560,2304,2048,1792,1536,1280,1024,768,512,256,0].foldl
        (fun s offset => (15*s + v[offset+idx]!)%P_LS) 0 := by rfl

def desired (h pre : ByteArray) (i : Nat) :=
  if i%32 == 0 then target h pre (i/32) else 0

/-- Fold 4096-entry columns, blind the final six rings and impose one
    polynomial identity across all slots. The radix correction is part of
    the leaf and still needs authentication against the three roots. -/
def foldStripes (digits : Array Int) (h pre seed : ByteArray) : Array Int := Id.run do
  let n := SPLIFF_LEAF_SCALARS
  let weights := randomSmall (seedDomain h 0) ((digits.size+n-1)/n) 3
  let mut v := Array.replicate (n-1536) (0 : Int) ++ randomSmall (seedDomain seed 0) 1536 15
  for i in [:digits.size] do
    let a := weights[i/n]!
    if a != 0 then v := v.set! (i%n) (v[i%n]! + a*digits[i]!)
  let vh := transform v
  let delta := (Array.range 256).map fun i =>
    (desired h pre i + P_LS - bridgeEval vh i)%P_LS
  let coeff := intt delta
  for k in [:256] do
    let ds := (digits15 (centered coeff[k]!) SPLIFF_PB_DIGITS).toArray
    for i in [:SPLIFF_PB_DIGITS] do
      v := v.set! (i*256+k) (v[i*256+k]!+ds[i]!)
  return v

/-- Insert one draw. A repeated position contributes neither a sign
    change nor an increment. A full challenge is absorbing. -/
def insertDraw (state : Array Int × Nat) (k sign : UInt8) : Array Int × Nat :=
  let (c,n) := state
  if n < SPLIFF_CHAL_WEIGHT && c[k.toNat]! == 0 then
    (c.set! k.toNat (if sign%2 == 0 then 1 else -1),n+1)
  else state

theorem draw_fresh (c : Array Int) (n : Nat) (k : UInt8)
    (h : n < SPLIFF_CHAL_WEIGHT) (hz : c[k.toNat]! = 0) :
    insertDraw (c,n) k 0 = (c.set! k.toNat 1,n+1) ∧
    insertDraw (c,n) k 1 = (c.set! k.toNat (-1),n+1) := by
  simp [insertDraw,h,hz]

theorem draw_skip (c : Array Int) (n : Nat) (k sign : UInt8)
    (h : SPLIFF_CHAL_WEIGHT ≤ n ∨ c[k.toNat]! ≠ 0) :
    insertDraw (c,n) k sign = (c,n) := by
  rcases h with hn|hz
  · simp [insertDraw,Nat.not_lt_of_le hn]
  · simp [insertDraw,hz]

def absorbDraws (state : Array Int × Nat) (bytes : ByteArray) :=
  (List.range 16).foldl (fun acc i => insertDraw acc bytes[2*i]! bytes[2*i+1]!) state

theorem absorb_offsets (state : Array Int × Nat) (b : ByteArray) :
    absorbDraws state b = [0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30].foldl
      (fun acc i => insertDraw acc b[i]! b[i+1]!) state := by rfl

def sparseBlock (seed : ByteArray) (j : Nat) (acc : Array Int × Nat) (ctr : Nat) :=
  if acc.2 == SPLIFF_CHAL_WEIGHT then acc
  else absorbDraws acc (sha256 (putLE (seed.push j.toUInt8) ctr 4))

theorem sparseBlock_next (seed : ByteArray) (j ctr : Nat) (c : Array Int) (n : Nat)
    (hn : n < SPLIFF_CHAL_WEIGHT) :
    sparseBlock seed j (c,n) ctr =
      absorbDraws (c,n) (sha256 (putLE (seed.push j.toUInt8) ctr 4)) := by
  simp [sparseBlock,Nat.ne_of_lt hn]

def sparse (seed : ByteArray) (j : Nat) : Array Int :=
  let (c,n) := (List.range 16).foldl (sparseBlock seed j) (Array.replicate 256 (0 : Int),0)
  if n == SPLIFF_CHAL_WEIGHT then c else #[]

/-- Once the requested weight is reached, no further block can change
    the returned challenge. -/
theorem sparse_complete (seed : ByteArray) (j : Nat) (c : Array Int) (more : List Nat) :
    more.foldl (sparseBlock seed j) (c,SPLIFF_CHAL_WEIGHT) = (c,SPLIFF_CHAL_WEIGHT) := by
  induction more with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,show sparseBlock seed j (c,SPLIFF_CHAL_WEIGHT) x =
       (c,SPLIFF_CHAL_WEIGHT) by simp [sparseBlock],ih]

theorem sparse_short (seed : ByteArray) (j : Nat) (c : Array Int) (n : Nat)
    (h : (List.range 16).foldl (sparseBlock seed j) (Array.replicate 256 (0 : Int),0) = (c,n))
    (hn : n < SPLIFF_CHAL_WEIGHT) : sparse seed j = #[] := by
  rw [sparse,h]
  simp [Nat.ne_of_lt hn]

theorem sparse_two_blocks (seed : ByteArray) (j : Nat) (c : Array Int)
    (h : (List.range 2).foldl (sparseBlock seed j) (Array.replicate 256 (0 : Int),0) =
      (c,SPLIFF_CHAL_WEIGHT)) : sparse seed j = c := by
  rw [sparse,show List.range 16 = List.range 2 ++ List.range' 2 14 by decide,
    List.foldl_append,h,sparse_complete]
  simp

def shiftBy (z v c : Array Int) : Array Int := Id.run do
  let mut out := z
  for k in [:256] do
    let a := c[k]!
    if a == 0 then continue
    for i in [:v.size] do
      let wrap := i%256+k ≥ 256
      let idx := if wrap then i+k-256 else i+k
      out := out.set! idx (out[idx]! + (if wrap then -a else a)*v[i]!)
  return out

def encodeZ (z : Array Int) :=
  packBits (z.map fun x => (x%2^SPLIFF_RESPONSE_BITS).toNat) SPLIFF_RESPONSE_BITS

def decodeZ (p : ByteArray) : Array Int :=
  (Array.range SPLIFF_LEAF_SCALARS).map fun i =>
    let x := readBitsLE p Wire.response SPLIFF_RESPONSE_BITS i
    if x < 2^(SPLIFF_RESPONSE_BITS-1) then Int.ofNat x else Int.ofNat x - 2^SPLIFF_RESPONSE_BITS

theorem decodeZ_get (p : ByteArray) (i : Nat) (hi : i < SPLIFF_LEAF_SCALARS) :
    (decodeZ p)[i]! =
      let x := readBitsLE p Wire.response 22 i
      if x < 2097152 then Int.ofNat x else Int.ofNat x - 4194304 := by
  rw [getElem!_pos _ _ (by simpa [decodeZ] using hi)]
  simp only [decodeZ,Array.getElem_map,Array.getElem_range]
  rfl

/-- One rank row in the first transaction, followed by three pairs.
    Unpacked residues are little-endian u32 throughout. -/
def rankDigest (t : Array Nat) : ByteArray :=
  let bytes := encodePLS t
  [0,1024,3072,5120].foldl (fun acc start =>
    sha256 (frame #[acc,bytes.extract start (start + if start == 0 then 1024 else 2048)])) zero32

def challengeSeed (stmt pre : ByteArray) (t d : Array Nat) :=
  sha256 (frame #[tag TAG_FS_GAUSS,stmt,pre,rankDigest t,encodePLS d])

def openLeaf (stmt pre master : ByteArray) (digits : Array Int) : IO ByteArray := do
  let h := bridgeHash stmt pre
  let a := foldStripes digits h pre (sha256 (seedDomain master 3))
  let aHat := transform a
  unless (Array.range 256).all (fun i => bridgeEval aHat i == desired h pre i) do
    throw (IO.userError "incorrect bridge evaluation")
  let head := pre ++ encodeRoot (matVec leafKey aHat)
  for attempt in [:128] do
    let some y := sampleLevel9 (stream (sha256 (putLE (seedDomain master 4) attempt 4)) (160*SPLIFF_LEAF_SCALARS)) SPLIFF_LEAF_SCALARS
      | throw (IO.userError "short mask read")
    let yHat := transform y
    let d := (Array.range 256).map (bridgeEval yHat)
    let challenge := challengeSeed stmt head (matVec leafKey yHat) d
    let c := sparse challenge 0
    if c.isEmpty then continue
    let z := shiftBy y a c
    if acceptShift y z (getLE (sha256 (putLE (seedDomain master 5) attempt 4)) 0 16) then
      return frame #[head,challenge,encodeZ z]
  throw (IO.userError "terminal rejection limit")

def canonicalRoots (p : ByteArray) : Bool :=
  [Wire.u1,Wire.u2,Wire.u3,Wire.leaf0].all fun start =>
    (List.range SPLIFF_NSIS).all fun i => rootAt p start i < P_LS

theorem canonicalRoots_iff (p : ByteArray) :
    canonicalRoots p = true ↔ ∀ start ∈ [Wire.u1,Wire.u2,Wire.u3,Wire.leaf0],
      ∀ i < SPLIFF_NSIS, rootAt p start i < P_LS := by
  simp only [canonicalRoots,List.all_eq_true,List.mem_range,decide_eq_true_eq]

def recoverT (p : ByteArray) (c v : Array Nat) : Array Nat :=
  let az := matVec leafKey v
  let products := (Array.range SPLIFF_KAPPA).map fun row =>
    ringProduct c ((Array.range 256).map fun i => rootAt p Wire.leaf0 (row*256+i))
  (Array.range SPLIFF_NSIS).map fun k =>
    (az[k]!+P_LS-products[k/256]![k%256]!)%P_LS

def recoverRing (stmt p : ByteArray) (c v : Array Nat) :=
  let h := bridgeHash stmt p
  (Array.range SPLIFF_RING_DEG).map fun i =>
    (bridgeEval v i + P_LS - (c[i]!*target h p (i/32))%P_LS)%P_LS

/-- Each reconstructed coefficient uses exactly the matching row and
    slot of the challenged leaf. -/
theorem recoverT_get (p : ByteArray) (c v : Array Nat) (i : Nat) (hi : i < SPLIFF_NSIS) :
    (recoverT p c v)[i]! =
      let row := i/256
      let leaf := (Array.range 256).map fun j => rootAt p Wire.leaf0 (row*256+j)
      ((matVec leafKey v)[i]!+P_LS-(ringProduct c leaf)[i%256]!)%P_LS := by
  have hr : i / 256 < SPLIFF_KAPPA := by
    simp [SPLIFF_NSIS,SPLIFF_RING_DEG] at hi
    omega
  rw [getElem!_pos _ _ (by simpa [recoverT] using hi)]
  simp only [recoverT,Array.getElem_map,Array.getElem_range]
  rw [getElem!_pos _ (i/256) (by simpa using hr)]
  simp only [Array.getElem_map,Array.getElem_range]

theorem recoverRing_get (stmt p : ByteArray) (c v : Array Nat) (i : Nat) (hi : i < SPLIFF_RING_DEG) :
    (recoverRing stmt p c v)[i]! =
      (bridgeEval v i + P_LS -
        (c[i]!*target (bridgeHash stmt p) p (i/32))%P_LS)%P_LS := by
  rw [getElem!_pos _ _ (by simpa [recoverRing] using hi)]
  simp only [recoverRing,Array.getElem_map,Array.getElem_range]

def verifyLeaf (stmt p : ByteArray) : Bool :=
  leafKey.size == SPLIFF_NSIS*SPLIFF_LEAF_RINGS && p.size == Wire.size && canonicalRoots p &&
    (let seed := p.extract Wire.challenge Wire.response
     let c := transform (sparse seed 0)
     let z := decodeZ p
     let v := transform z
     c.size == SPLIFF_RING_DEG && checkRespBounds z &&
       seed == challengeSeed stmt (p.extract 0 Wire.challenge) (recoverT p c v) (recoverRing stmt p c v))

end Smashies.Spliff
