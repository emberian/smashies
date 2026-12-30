-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Guest.Custody
import Smashies.Vm.Sound.Memory

namespace Smashies.GuestDsl
open Sbpf Stm Layout AccountWalk Custody StmSound

/-! Heap offsets are bytes. The verifier and append code share the low work
area at different times. The upper transforms and final window use the last
byte of the heap. No handler allocation borrows either work area. -/

def H_SCRATCH_BASE := pre + 5 * 8
def H_VERIFIER_HIGH := 13312
def H_SCRATCH_LIMIT := H_VERIFIER_HIGH
def H_VERIFIER_LOW := heapSchema.offsetOf "verifier"
def H_TRANSFORM_WINDOW := 30720

structure Region where
  base : Nat
  size : Nat

/-- Include the alignment gaps so that a shortened region cannot silently
satisfy the disjointness test by leaving a hole in the partition. -/
def heapRegions : List Region := [
  ⟨H_WALK_IDX.toNat,8⟩, ⟨H_WALK_PTR.toNat,8⟩,
  ⟨H_TMP_U64_A.toNat,8⟩, ⟨H_TMP_U64_B.toNat,8⟩, ⟨H_TMP_HASH1.toNat,32⟩,
  ⟨H_NUM_ACCTS.toNat,8⟩, ⟨H_IX_PTR.toNat,8⟩, ⟨H_IX_LEN.toNat,8⟩, ⟨H_PROG_ID_PTR.toNat,8⟩,
  ⟨H_CLOCK_BUF.toNat,40⟩, ⟨H_CLOCK_BUF.toNat+40,8⟩,
  ⟨H_SHA_DESCS.toNat,8*16⟩, ⟨H_PDA_SEEDS.toNat,4*16⟩,
  ⟨H_PDA_OUT.toNat,32⟩, ⟨H_PDA_BUMP.toNat,8⟩,
  ⟨authoritySeed,8⟩, ⟨oraclePrice,8⟩, ⟨oracleTime,8⟩, ⟨oracleConfidence,8⟩,
  ⟨oracleConfidence+8,8⟩, ⟨H_HASH_TMP.toNat,128⟩, ⟨H_HASH_TMP.toNat+128,32⟩,
  ⟨H_VERIFIER_LOW,H_VERIFIER_END-H_VERIFIER_LOW⟩,
  ⟨H_ACCT_PTRS.toNat,MAX_ACCOUNTS*8⟩,
  ⟨ci,40⟩, ⟨metas,4*16⟩, ⟨infos,4*56⟩, ⟨payload,56⟩, ⟨groups,16⟩, ⟨rent,24⟩, ⟨pre,40⟩,
  ⟨H_SCRATCH_BASE,H_SCRATCH_LIMIT-H_SCRATCH_BASE⟩,
  ⟨H_VERIFIER_HIGH,(SpliffAbi.SPLIFF_LEAF_RINGS+1)*1024⟩, ⟨H_TRANSFORM_WINDOW,2048⟩]

theorem heap_regions_disjoint :
    heapRegions.Pairwise (fun a b => a.base + a.size ≤ b.base) ∧
    (heapRegions.map Region.size).sum = HEAP_SIZE ∧
    (∀ r ∈ heapRegions, r.base + r.size ≤ HEAP_SIZE) ∧
    H_SCRATCH_BASE % 8 = 0 ∧ H_SCRATCH_BASE < H_SCRATCH_LIMIT ∧
    H_SCRATCH_LIMIT ≤ HEAP_SIZE ∧ HEAP_SIZE = 32768 := by decide

structure HeapWord where
  off : UInt16
  deriving DecidableEq, Repr

structure HeapBytes (n : Nat) where
  off : UInt16
  deriving DecidableEq, Repr

structure HeapShaDescs (k : Nat) where
  off : UInt16
  deriving DecidableEq, Repr

def HeapWord.get (x : HeapWord) : Expr := .loadHeap .b8 x.off
def HeapWord.set (x : HeapWord) (v : Expr) : Stm := .storeHeap .b8 x.off v
def HeapWord.addr (x : HeapWord) : Expr := .heapAddr x.off
def HeapWord.slice (x : HeapWord) := (x.addr,8)
def HeapBytes.addr {n : Nat} (b : HeapBytes n) : Expr := .heapAddr b.off
def HeapBytes.slice {n : Nat} (b : HeapBytes n) := (b.addr,n)
def HeapBytes.word {n : Nat} (b : HeapBytes n) (i : Nat) (_ : 8*(i+1) ≤ n := by decide) : HeapWord :=
  ⟨(b.off.toNat + 8*i).toUInt16⟩
def HeapBytes.clear {n : Nat} (b : HeapBytes n) : Stm :=
  .all ((List.range ((n+7)/8)).map fun i => save (b.off.toNat + 8*i) 0)

/-- The builder returns an ordinary syntax tree and its exclusive peak.
Only a scoped allocation advances the cursor. Siblings reuse the same base. -/
structure FrameM (α : Type) where
  private mk ::
  build : Nat → α × Nat

variable {α : Type}

instance : Monad FrameM where
  pure x := ⟨fun c => (x,c)⟩
  bind m k := ⟨fun c =>
    let (a,p) := m.build c
    let (b,q) := (k a).build c
    (b,max p q)⟩

instance : Coe Stm (FrameM Stm) := ⟨pure⟩

def FrameM.all (xs : List (FrameM Stm)) : FrameM Stm := ⟨fun c =>
  let ys := xs.map fun x => x.build c
  (Stm.all (ys.map Prod.fst), ys.foldl (fun p x => max p x.2) c)⟩

def FrameM.ite (t : Test) (a b : FrameM Stm) : FrameM Stm := do
  return .ite t (← a) (← b)

def FrameM.whileLoop (body : FrameM Stm) (t : Test) : FrameM Stm := do
  return .whileLoop (← body) t

def alignedSize (n : Nat) := (n+7)/8*8

def place (cursor n : Nat) : UInt16 × Nat :=
  (cursor.toUInt16, cursor + alignedSize n)

private def reserveSlot (n : Nat) (k : UInt16 → FrameM Stm) : FrameM Stm := ⟨fun c =>
  let (off,stop) := place c n
  let (s,peak) := (k off).build stop
  (s,max stop peak)⟩

def withWord (k : HeapWord → FrameM Stm) := reserveSlot 8 fun off => k ⟨off⟩
def withBytes (n : Nat) (k : HeapBytes n → FrameM Stm) := reserveSlot n fun off => k ⟨off⟩
def withShaDescs (n : Nat) (k : HeapShaDescs n → FrameM Stm) := reserveSlot (16*n) fun off => k ⟨off⟩

def highWater (m : FrameM α) := (m.build H_SCRATCH_BASE).2

/-- Fail closed before emitting any wrapped or out-of-arena offsets. -/
def runFrame (m : FrameM Stm) (bound : Nat := H_SCRATCH_LIMIT) : Stm :=
  let (s,peak) := m.build H_SCRATCH_BASE
  if peak ≤ min bound H_SCRATCH_LIMIT then s else check .eq 0 1

theorem place_aligned {cursor : Nat} (n : Nat) (h : cursor % 8 = 0) :
    (place cursor n).2 % 8 = 0 ∧ cursor+n ≤ (place cursor n).2 := by
  unfold place alignedSize
  dsimp
  omega

/-- A descendant may start immediately after the parent or after any
number of intervening frames. The bound prevents UInt16 wraparound. -/
theorem place_disjoint (cursor n child k : Nat)
    (nested : (place cursor n).2 ≤ child) (fits : (place child k).2 ≤ H_SCRATCH_LIMIT) :
    (place cursor n).1.toNat + alignedSize n ≤ (place child k).1.toNat := by
  simp only [place, H_SCRATCH_LIMIT, H_VERIFIER_HIGH, UInt16.toNat_ofNat'] at *
  omega

/-- The emitted syntax is the body instantiated with these two disjoint
handles. The premise bounds the actual builder peak, including the body. -/
theorem withBytes_disjoint (cursor n k : Nat) (body : HeapBytes n → HeapBytes k → FrameM Stm)
    (fits : ((withBytes n fun a => withBytes k (body a)).build cursor).2 ≤ H_SCRATCH_LIMIT) :
    ∃ (a : HeapBytes n) (b : HeapBytes k), a.off.toNat = cursor ∧ a.off.toNat + alignedSize n ≤ b.off.toNat ∧
      ((withBytes n fun x => withBytes k (body x)).build cursor).1 =
        ((body a b).build (cursor + alignedSize n + alignedSize k)).1 := by
  have bound : (place (place cursor n).2 k).2 ≤ H_SCRATCH_LIMIT :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) fits)
  refine ⟨⟨cursor.toUInt16⟩, ⟨(place cursor n).2.toUInt16⟩, ?_, place_disjoint cursor n _ k
    (Nat.le_refl _) bound, rfl⟩
  simp only [place, H_SCRATCH_LIMIT, H_VERIFIER_HIGH] at bound
  simp only [UInt16.toNat_ofNat']
  omega

theorem withWord_disjoint (cursor : Nat) (body : HeapWord → HeapWord → FrameM Stm)
    (fits : ((withWord fun a => withWord (body a)).build cursor).2 ≤ H_SCRATCH_LIMIT) :
    ∃ a b : HeapWord, a.off.toNat = cursor ∧ a.off.toNat + 8 ≤ b.off.toNat ∧
      ((withWord fun x => withWord (body x)).build cursor).1 =
        ((body a b).build (cursor + 8 + 8)).1 := by
  obtain ⟨a,b,hc,hd,he⟩ := withBytes_disjoint cursor 8 8 (fun a b => body ⟨a.off⟩ ⟨b.off⟩) fits
  exact ⟨⟨a.off⟩,⟨b.off⟩,hc,hd,he⟩

/-- Each descriptor occupies two words below the cursor passed to the
body. This also covers an empty slice list, which consumes no space. -/
theorem sha_descriptors_reserved (cursor k : Nat) (body : HeapShaDescs k → FrameM Stm)
    (fits : ((withShaDescs k body).build cursor).2 ≤ H_SCRATCH_LIMIT) :
    ∃ ds : HeapShaDescs k, ds.off.toNat = cursor ∧
      (∀ i < k, ds.off.toNat + 16*i + 16 ≤ cursor + 16*k) ∧
      ((withShaDescs k body).build cursor).1 = ((body ds).build (cursor + 16*k)).1 := by
  have bound : (place cursor (16*k)).2 ≤ H_SCRATCH_LIMIT := Nat.le_trans (Nat.le_max_left _ _) fits
  simp only [place, H_SCRATCH_LIMIT, H_VERIFIER_HIGH] at bound
  have addr : cursor.toUInt16.toNat = cursor := by rw [UInt16.toNat_ofNat']; omega
  refine ⟨⟨cursor.toUInt16⟩,addr,?_,?_⟩
  · intro i hi
    dsimp
    omega
  · have size : alignedSize (16*k) = 16*k := by unfold alignedSize; omega
    simp only [withShaDescs, reserveSlot, place, size]

/-- Any in-bounds store above the cursor preserves every complete read
below it, including unaligned subreads of byte buffers. -/
theorem write_above_cursor_preserves_slot {m m' : GuestMem} {cursor off pos : Nat}
    {w r : MemWidth} {v : UInt64} (regions : RegionsDisjoint m)
    (live : pos + r.bytes ≤ cursor) (above : cursor ≤ off) (fits : off + w.bytes ≤ m.heap.size)
    (store : m.storeWord? w (VADDR_HEAP + off.toUInt64) v = some m') :
    m'.loadWord? r (VADDR_HEAP + pos.toUInt64) = m.loadWord? r (VADDR_HEAP + pos.toUInt64) := by
  have limit : VADDR_HEAP.toNat + m.heap.size < 2^64 :=
    Nat.lt_of_le_of_lt regions.2.2 (by decide : VADDR_INPUT.toNat < 2^64)
  have addr : (VADDR_HEAP + off.toUInt64).toNat = VADDR_HEAP.toNat + off := by
    rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  unfold GuestMem.storeWord? at store
  obtain ⟨_,_,regions',sz,unchanged⟩ := storeBytes?_heap_preserves_input regions
    (by rw [addr]; omega) (by simp only [addr, List.length_map, List.length_range]; omega)
    (by simp only [addr, List.length_map, List.length_range]; omega) store
  have byteEq (k : UInt64) (hk : k.toNat < r.bytes) :
      m'.readByte? (VADDR_HEAP + pos.toUInt64 + k) =
        m.readByte? (VADDR_HEAP + pos.toUInt64 + k) := by
    have eq : pos.toUInt64 + k = (pos + k.toNat).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.add_assoc, eq,
        readByte?_heap_of_bounds _ _ regions' (by omega), readByte?_heap_of_bounds _ _ regions (by omega)]
    exact congrArg some (unchanged _ (Or.inl (by rw [addr]; omega)))
  have zero := byteEq 0 (by cases r <;> decide)
  rw [UInt64.add_zero] at zero
  cases r <;> dsimp only [GuestMem.loadWord?, GuestMem.loadU32?] <;> rw [zero]
  · rw [byteEq 1 (by decide)]
  · rw [byteEq 1 (by decide), byteEq 2 (by decide), byteEq 3 (by decide)]
  · rw [byteEq 1 (by decide), byteEq 2 (by decide), byteEq 3 (by decide),
        UInt64.add_assoc _ 4 1, UInt64.add_assoc _ 4 2, UInt64.add_assoc _ 4 3,
        byteEq (4+1) (by decide), byteEq (4+2) (by decide), byteEq (4+3) (by decide), byteEq 4 (by decide)]

def sha256Slices (fields : List (Expr × Nat)) (out : Expr) : FrameM Stm :=
  withShaDescs fields.length fun ds =>
    pure (.all [.all (fields.zipIdx.map fun ((p,n),i) => descriptor ds.off.toNat i p (num n)),
      .sha256 ds.off (num fields.length) out])

def taggedHash (tag : UInt8) (fields : List (Expr × Nat)) (out : Expr) : FrameM Stm :=
  withBytes 1 fun domain => .all [
    Stm.storeHeap .b1 domain.off (.lit tag.toUInt64), sha256Slices (domain.slice :: fields) out]

def hashDomainContext (vaultKey expected : Expr) (extra : List (Expr × Nat)) : FrameM Stm :=
  withBytes 32 fun out => .all [
    sha256Slices ([(progIdPtr,32),(vaultKey,32)] ++ extra) out.addr,
    equal out.addr expected 208]

/-- Keep all three seed slices alive through the optional creation CPI.
The fourth descriptor is reserved for the bump written by derive. -/
def derivePda (idx : Nat) (tag : UInt64) (len : Nat) (key : Expr) (last : Expr × Nat)
    (after : FrameM Stm := pure .nop) : FrameM Stm :=
  withWord fun domain => .all [
    domain.set (.lit tag), seed 0 domain.addr (num len), seed 1 key 32,
    seed 2 last.1 (num last.2), derive idx 3, after]

inductive Perm where
  | ro | rw
  deriving DecidableEq, Repr

/-- A handle is constructed together with the checks to emit on entry.
Read access does not require that the transaction mark an account immutable. -/
structure Acct (role : String) (perm : Perm) where
  private mk ::
  idx : Nat
  guards : List Stm

variable {role other : String} {perm : Perm}

def Acct.guard (a : Acct role perm) := Stm.all a.guards
def Acct.key (a : Acct role perm) := acctKeyAddr a.idx
def Acct.data (a : Acct role perm) (off := 0) := acctDataAddr a.idx off
def Acct.len (a : Acct role perm) := acctDataLen a.idx
def Acct.get (a : Acct role perm) (off : Nat) (w : MemWidth := .b8) := Custody.get a.idx off w
def Acct.put (a : Acct role .rw) (off : Nat) (x : Expr) (w : MemWidth := .b8) :=
  Stm.store w a.data off.toUInt16 x
def Acct.putIndexed (a : Acct role .rw) (off : Nat) (delta value : Expr) :=
  Stm.store .b8 (a.data off + delta) 0 value
def Acct.copy (a : Acct role .rw) (off : Nat) (src : Expr) := copy32 (a.data off) src
def Acct.copyWords (a : Acct role .rw) (off : Nat) (src n : Expr) := Stm.memcpyWords (a.data off) src n
def Acct.closeTo (a : Acct role .rw) (b : Acct other .rw) := closeAccountAndRefund b.idx a.idx

def typedAcctRo (role : String) (i len : Nat) (tag : UInt64) : Acct role .ro :=
  ⟨i,[typed i len tag]⟩
def typedAcctRw (role : String) (i len : Nat) (tag : UInt64) : Acct role .rw :=
  ⟨i,[requireWritable i, typed i len tag]⟩
def signerRw (i : Nat) : Acct "signer" .rw := ⟨i,[requireSigner i, requireWritable i]⟩
def vaultRw : Acct "vault" .rw := ⟨1,[vault,requireWritable 1]⟩
def vaultRo := typedAcctRo "vault" 1 VAULT_DATA_LEN MAGIC_VAULT_U64
def freshRw (role : String) (i len : Nat) : Acct role .rw := ⟨i,[fresh i len]⟩
def writable (role : String) (i : Nat) : Acct role .rw := ⟨i,[requireWritable i]⟩
def createdPda (role : String) (i sys len : Nat) : Acct role .rw := ⟨i,[createPda i sys len]⟩

/-- A typed write addresses the same account checked for ownership, size,
tag and writability. The caller emits the guard before using the handle. -/
theorem typed_write_target (name : String) (i len off : Nat) (tag : UInt64) (v : Expr) :
    let a := typedAcctRw name i len tag
    a.idx = i ∧ a.guards = requireWritable i :: (typedAcctRo name i len tag).guards ∧
    a.guard = .seq (requireWritable i) (typed i len tag) ∧
    a.put off v = .store .b8 (acctDataAddr i) off.toUInt16 v :=
  ⟨rfl,rfl,rfl,rfl⟩

end Smashies.GuestDsl
