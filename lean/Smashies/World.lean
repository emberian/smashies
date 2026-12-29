-- SPDX-License-Identifier: AGPL-3.0-only
/-
  Smashies.World
  GNU AGPL-3.0-only

  AgaveInputBuffer relates the input bytes to account metadata and World.
  Turn combines this layout, successful VM execution and RuntimeCommitsTurn.
  Life records program turns and permits interleaved steps satisfying Foreign.
-/

import Smashies.Sbpf
import Smashies.State

namespace Smashies.World

open Smashies.Sbpf

/-- 32-byte Solana address (`Pubkey`). -/
abbrev Pubkey := ByteArray

def tokenWords : List UInt64 := [10637895772709248262,12428223917890587609,
  10463932726783620124,12178014311288245306]
def tokenKey : Pubkey := tokenWords.foldl pushU64LE ByteArray.empty

/-- Global state of a single account on Solana. -/
structure AccountState where
  lamports   : UInt64
  data       : ByteArray
  owner      : Pubkey
  executable : Bool
  deriving Inhabited

/-- The entire Solana cluster's account map (`Pubkey → AccountState`). -/
abbrev World := Pubkey → AccountState

def AccountState.isEmpty (a : AccountState) : Bool :=
  a.lamports == 0 && a.data.size == 0

/-- Per-account metadata passed to an instruction (`AccountMeta`). -/
structure AccountMetaSpec where
  pubkey     : Pubkey
  isSigner   : Bool
  isWritable : Bool
  deriving DecidableEq

/-- Standard Solana BPF Loader `RuntimeAccount` field offsets from account record start `acctOff`. -/
def ACCT_DUP_OFF      : Nat := 0   -- `u8`: `0xFF` if non-duplicate, else index `< i` of aliased account!
def ACCT_SIGNER_OFF   : Nat := 1   -- `u8`: `1` if signer
def ACCT_WRITABLE_OFF : Nat := 2   -- `u8`: `1` if writable
def ACCT_EXEC_OFF     : Nat := 3   -- `u8`: `1` if executable
def ACCT_KEY_OFF      : Nat := 8   -- `32` bytes: account `Pubkey`
def ACCT_OWNER_OFF    : Nat := 40  -- `32` bytes: owner `Pubkey`
def ACCT_LAMPORTS_OFF : Nat := 72  -- `u64`: lamports
def ACCT_DATALEN_OFF  : Nat := 80  -- `u64`: data length
def ACCT_DATA_OFF     : Nat := 88  -- `<data_len>` bytes of account data
def ACCT_RESIZE_PAD   : Nat := 10240

/-- Next 8-byte aligned offset after `acctOff + 88 + dataLen + 10240`, plus `8` bytes for `rent_epoch`. -/
def nextAccountOffset (acctOff dataLen : Nat) : Nat :=
  let raw := acctOff + ACCT_DATA_OFF + dataLen + ACCT_RESIZE_PAD
  let aligned := ((raw + 7) / 8) * 8
  aligned + 8

def sliceBytes (b : ByteArray) (off len : Nat) : ByteArray :=
  b.extract off (off + len)

/-- Exact predicate characterizing a non-aliased (`dup == 0xFF`) account record at `acctOff` inside `buf`
    matching `W meta.pubkey`! -/
structure NonDupAccountSerializedAt (buf : ByteArray) (acctOff : Nat)
    (W : World) (m : AccountMetaSpec) : Prop where
  in_bounds   : acctOff + ACCT_DATA_OFF + (W m.pubkey).data.size + ACCT_RESIZE_PAD + 16 ≤ buf.size
  non_dup     : buf.get! (acctOff + ACCT_DUP_OFF) = 0xFF
  signer_eq   : (buf.get! (acctOff + ACCT_SIGNER_OFF) != 0) = m.isSigner
  writable_eq : (buf.get! (acctOff + ACCT_WRITABLE_OFF) != 0) = m.isWritable
  exec_eq     : (buf.get! (acctOff + ACCT_EXEC_OFF) != 0) = (W m.pubkey).executable
  key_eq      : sliceBytes buf (acctOff + ACCT_KEY_OFF) 32 = m.pubkey
  owner_eq    : sliceBytes buf (acctOff + ACCT_OWNER_OFF) 32 = (W m.pubkey).owner
  lamports_eq : readU64LE buf (acctOff + ACCT_LAMPORTS_OFF) = (W m.pubkey).lamports
  datalen_eq  : (readU64LE buf (acctOff + ACCT_DATALEN_OFF)).toNat = (W m.pubkey).data.size
  data_eq     : sliceBytes buf (acctOff + ACCT_DATA_OFF) (W m.pubkey).data.size = (W m.pubkey).data

instance  (buf : ByteArray) (acctOff : Nat)
    (W : World) (m : AccountMetaSpec) :
    Decidable (NonDupAccountSerializedAt buf acctOff W m) :=
  decidable_of_iff (
    (acctOff + ACCT_DATA_OFF + (W m.pubkey).data.size + ACCT_RESIZE_PAD + 16 ≤ buf.size) ∧
    (buf.get! (acctOff + ACCT_DUP_OFF) = 0xFF) ∧
    ((buf.get! (acctOff + ACCT_SIGNER_OFF) != 0) = m.isSigner) ∧
    ((buf.get! (acctOff + ACCT_WRITABLE_OFF) != 0) = m.isWritable) ∧
    ((buf.get! (acctOff + ACCT_EXEC_OFF) != 0) = (W m.pubkey).executable) ∧
    (sliceBytes buf (acctOff + ACCT_KEY_OFF) 32 = m.pubkey) ∧
    (sliceBytes buf (acctOff + ACCT_OWNER_OFF) 32 = (W m.pubkey).owner) ∧
    (readU64LE buf (acctOff + ACCT_LAMPORTS_OFF) = (W m.pubkey).lamports) ∧
    ((readU64LE buf (acctOff + ACCT_DATALEN_OFF)).toNat = (W m.pubkey).data.size) ∧
    (sliceBytes buf (acctOff + ACCT_DATA_OFF) (W m.pubkey).data.size = (W m.pubkey).data)) (by
      constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩)

/-- Assumed loader layout. A marker of 0xFF identifies a key's first occurrence.
    A duplicate occupies eight bytes and points to an earlier matching key. -/
structure AgaveInputBuffer (buf : ByteArray) (W : World)
    (metas : List AccountMetaSpec) (acctOffsets : List Nat)
    (ixOff : Nat) (ixData : ByteArray) (programId : Pubkey) : Prop where
  count_word  : 8 ≤ buf.size ∧ (readU64LE buf 0).toNat = metas.length
  offsets_len : acctOffsets.length = metas.length
  first_off   : metas ≠ [] → acctOffsets[0]? = some 8
  -- Agave duplicate vs non-duplicate encoding at every slot `i < metas.length`:
  slot_layout :
    ∀ (i : Nat) (hi : i < metas.length) (hoi : i < acctOffsets.length),
      let off_i := acctOffsets[i]
      let m_i   := metas[i]
      (∀ (j : Nat) (hj : j < i), (metas[j]'(Nat.lt_trans hj hi)).pubkey ≠ m_i.pubkey) →
        NonDupAccountSerializedAt buf off_i W m_i ∧
        (i + 1 < acctOffsets.length →
          acctOffsets[i + 1]? = some (nextAccountOffset off_i (W m_i.pubkey).data.size))
  dup_marker_iff :
    ∀ (i : Nat) (hi : i < metas.length) (hoi : i < acctOffsets.length),
      buf.get! acctOffsets[i] = 0xFF ↔
      (∀ (j : Nat) (hj : j < i), (metas[j]'(Nat.lt_trans hj hi)).pubkey ≠ metas[i].pubkey)
  dup_layout :
    ∀ i (hi : i < metas.length) (ho : i < acctOffsets.length),
      buf.get! acctOffsets[i] ≠ 0xff →
      let j := (buf.get! acctOffsets[i]).toNat
      ∃ hj : j < i, (metas[j]'(Nat.lt_trans hj hi)).pubkey = metas[i].pubkey ∧
        acctOffsets[i] + 8 = (acctOffsets[i+1]?).getD ixOff
  end_layout : (acctOffsets = [] → ixOff = 8) ∧
    ∀ i (hi : i < metas.length) (ho : i < acctOffsets.length),
      i+1 = metas.length → buf.get! acctOffsets[i] = 0xff →
      nextAccountOffset acctOffsets[i] (W metas[i].pubkey).data.size = ixOff
  -- Instruction data and program ID immediately after the accounts section:
  ix_layout   :
    ixOff + 8 + ixData.size + 32 ≤ buf.size ∧
    (readU64LE buf ixOff).toNat = ixData.size ∧
    sliceBytes buf (ixOff + 8) ixData.size = ixData ∧
    sliceBytes buf (ixOff + 8 + ixData.size) 32 = programId

instance  (buf : ByteArray) (W : World)
    (metas : List AccountMetaSpec) (acctOffsets : List Nat)
    (ixOff : Nat) (ixData : ByteArray) (programId : Pubkey) :
    Decidable (AgaveInputBuffer buf W metas acctOffsets ixOff ixData programId) :=
  decidable_of_iff (
    (8 ≤ buf.size ∧ (readU64LE buf 0).toNat = metas.length) ∧
    (acctOffsets.length = metas.length) ∧
    (metas ≠ [] → acctOffsets[0]? = some 8) ∧
    (∀ (i : Nat) (hi : i < metas.length) (hoi : i < acctOffsets.length),
      let off_i := acctOffsets[i]
      let m_i   := metas[i]
      (∀ (j : Nat) (hj : j < i), (metas[j]'(Nat.lt_trans hj hi)).pubkey ≠ m_i.pubkey) →
        NonDupAccountSerializedAt buf off_i W m_i ∧
        (i + 1 < acctOffsets.length →
          acctOffsets[i + 1]? = some (nextAccountOffset off_i (W m_i.pubkey).data.size))) ∧
    (∀ (i : Nat) (hi : i < metas.length) (hoi : i < acctOffsets.length),
      buf.get! acctOffsets[i] = 0xFF ↔
      (∀ (j : Nat) (hj : j < i), (metas[j]'(Nat.lt_trans hj hi)).pubkey ≠ metas[i].pubkey)) ∧
    (∀ i (hi : i < metas.length) (ho : i < acctOffsets.length),
      buf.get! acctOffsets[i] ≠ 0xff →
      let j := (buf.get! acctOffsets[i]).toNat
      ∃ hj : j < i, (metas[j]'(Nat.lt_trans hj hi)).pubkey = metas[i].pubkey ∧
        acctOffsets[i] + 8 = (acctOffsets[i+1]?).getD ixOff) ∧
    ((acctOffsets = [] → ixOff = 8) ∧
    ∀ i (hi : i < metas.length) (ho : i < acctOffsets.length),
      i+1 = metas.length → buf.get! acctOffsets[i] = 0xff →
      nextAccountOffset acctOffsets[i] (W metas[i].pubkey).data.size = ixOff) ∧
    (ixOff + 8 + ixData.size + 32 ≤ buf.size ∧
    (readU64LE buf ixOff).toNat = ixData.size ∧
    sliceBytes buf (ixOff + 8) ixData.size = ixData ∧
    sliceBytes buf (ixOff + 8 + ixData.size) 32 = programId)) (by
      constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩)

/-- [Mechanized] Under AgaveInputBuffer, a prefix with only 0xFF markers
    has pairwise distinct account keys. -/
theorem distinct_pubkeys_of_non_dup_markers
    {buf : ByteArray} {W : World} {metas : List AccountMetaSpec}
    {acctOffsets : List Nat} {ixOff : Nat} {ixData : ByteArray} {programId : Pubkey}
    (hbuf : AgaveInputBuffer buf W metas acctOffsets ixOff ixData programId)
    {n : Nat} (hn : n ≤ metas.length)
    (hchecked : ∀ (i : Nat) (hi : i < n),
      buf.get! (acctOffsets[i]'(by have := hbuf.offsets_len; omega)) = 0xFF) :
    ∀ (i j : Nat) (hi : i < n) (hj : j < n),
      i ≠ j →
      (metas[i]'(Nat.lt_of_lt_of_le hi hn)).pubkey ≠
      (metas[j]'(Nat.lt_of_lt_of_le hj hn)).pubkey := by
  intro i j hi hj hne
  have ho_len := hbuf.offsets_len
  by_cases hlt : j < i
  · have hi_m : i < metas.length := Nat.lt_of_lt_of_le hi hn
    have hi_o : i < acctOffsets.length := by omega
    have hff := hchecked i hi
    have hno_dup := (hbuf.dup_marker_iff i hi_m hi_o).mp hff
    intro heq
    exact hno_dup j hlt heq.symm
  · have hgt : i < j := by omega
    have hj_m : j < metas.length := Nat.lt_of_lt_of_le hj hn
    have hj_o : j < acctOffsets.length := by omega
    have hff := hchecked j hj
    have hno_dup := (hbuf.dup_marker_iff j hj_m hj_o).mp hff
    exact hno_dup i hgt

/-- Post-execution account state read back by Agave from `memOut.input` at `acctOff`. -/
def readPostAccount (bufOut : ByteArray) (acctOff : Nat) (execFlag : Bool) : AccountState :=
  let owner    := sliceBytes bufOut (acctOff + ACCT_OWNER_OFF) 32
  let lamports := readU64LE bufOut (acctOff + ACCT_LAMPORTS_OFF)
  let dlen     := (readU64LE bufOut (acctOff + ACCT_DATALEN_OFF)).toNat
  let data     := sliceBytes bufOut (acctOff + ACCT_DATA_OFF) dlen
  { lamports, data, owner, executable := execFlag }

/-- Solana Runtime Post-Instruction Commit Rules (`RuntimeCommitsTurn`):
    1. Every pairwise-distinct account `i` updates `W' (metas[i].pubkey)` to `readPostAccount memOut.input off_i`,
       except accounts zeroed to `0` lamports are garbage-collected by Solana (`isEmpty`),
    2. Non-writable accounts cannot modify `lamports`, `data`, or `owner`,
    3. Every account `k` NOT in `metas` is untouched (`W' k = W k`),
    4. Total lamports across the cluster are conserved! -/
structure RuntimeCommitsTurn (programId : Pubkey) (W W' : World)
    (metas : List AccountMetaSpec) (acctOffsets : List Nat) (bufOut : ByteArray) : Prop where
  offsets_len : acctOffsets.length = metas.length
  updated :
    ∀ (i : Nat) (hi : i < metas.length) (hoi : i < acctOffsets.length),
      let pk := metas[i].pubkey
      let post := readPostAccount bufOut acctOffsets[i] (W pk).executable
      W' pk = (if post.lamports == 0 then { lamports := 0, data := ByteArray.empty, owner := ByteArray.mk (Array.replicate 32 0), executable := false } else post)
  readonly_preserved :
    ∀ (i : Nat) (hi : i < metas.length),
      metas[i].isWritable = false → W' metas[i].pubkey = W metas[i].pubkey
  frame_untouched :
    ∀ (k : Pubkey), (∀ (i : Nat) (hi : i < metas.length), k ≠ metas[i].pubkey) → W' k = W k
  -- Individual ownership checks apply inside each invocation. In particular
  -- Token and System can change their own accounts during a signed CPI.
  owner_rule : ∀ k, (W k).owner ≠ programId → (W k).owner ≠ ByteArray.mk (Array.replicate 32 0) →
      (W k).owner ≠ tokenKey →
      (W' k).data = (W k).data ∧ (W' k).owner = (W k).owner ∧ (W' k).lamports ≥ (W k).lamports
  balanced : (metas.map fun m => (W m.pubkey).lamports.toNat).sum =
    (metas.map fun m => (W' m.pubkey).lamports.toNat).sum

abbrev Derive := List ByteArray → Pubkey → Pubkey × UInt8
abbrev Slots := Array (Option Insn)

structure Turn (id : Pubkey) (slots : Slots) (ro : ByteArray) (derive : Derive)
    (t : Nat) (W U : World) : Prop where
  execution : ∃ (env : HostEnv) (input : ByteArray) (out : GuestMem) (fuel left : Nat)
    (ms : List AccountMetaSpec) (os : List Nat) (d : Nat) (ix : ByteArray),
    env.clockSlot.toNat = t ∧ env.findPda = derive ∧
    AgaveInputBuffer input W ms os d ix id ∧ Accepts slots env fuel ro input out left ∧
    RuntimeCommitsTurn id W U ms os out.input

/-- Ownership and non-forgery contracts at instruction boundaries. The SPL
clause applies only to the admitted, delegate-free classic token profile.
Donations, creation of new zero accounts, and fee deductions from wallets
are permitted. -/
structure Foreign (id : Pubkey) (protectedAccount : AccountState → Prop) (W U : World) : Prop where
  owned : ∀ k, (W k).owner = id → (W k).lamports > 0 → (W k).data.size > 0 →
    (U k).owner = id ∧ (U k).data = (W k).data ∧ (U k).lamports ≥ (W k).lamports
  allocated : ∀ k, ¬ ((W k).owner = id ∧ (W k).lamports > 0 ∧ (W k).data.size > 0) →
    (U k).owner = id → (U k).lamports > 0 → ∀ i, i < (U k).data.size → (U k).data.get! i = 0
  token : ∀ k, protectedAccount (W k) →
    protectedAccount (U k) ∧
    sliceBytes (U k).data 0 64 = sliceBytes (W k).data 0 64 ∧
    (readU64LE (W k).data 64).toNat ≤ (readU64LE (U k).data 64).toNat

/-- The immutable executable and PDA oracle are fixed throughout a history.
Only successful program invocations enter the event list, newest first. -/
inductive Life (id : Pubkey) (slots : Slots) (ro : ByteArray)
    (derive : Derive) (protectedAccount : AccountState → Prop) :
    List (World × World) → Nat → World → Prop where
  | deployed {s : Nat} {W : World}
      (clean : ∀ k, (W k).owner = id → (W k).data.size = 0 ∨ (W k).data.get! 0 = 0) :
      Life id slots ro derive protectedAccount [] s W
  | ran {s t : Nat} {W U : World} {hist : List (World × World)}
      (prev : Life id slots ro derive protectedAccount hist s W)
      (mono : s ≤ t) (turn : Turn id slots ro derive t W U) :
      Life id slots ro derive protectedAccount ((W,U)::hist) t U
  | other {s t : Nat} {W U : World} {hist : List (World × World)}
      (prev : Life id slots ro derive protectedAccount hist s W)
      (mono : s ≤ t) (foreign : Foreign id protectedAccount W U) :
      Life id slots ro derive protectedAccount hist t U


/-- Serialize the loader's aligned input, preserving the first index of
    duplicate keys. Validate the resulting bytes before exposing offsets. -/
private def serializeRaw (W : World) (ms : List AccountMetaSpec) (ix id : ByteArray) :
    Option (ByteArray × List Nat × Nat) := do
  guard (ms.length ≤ 255 && id.size == 32)
  let mut b := pushU64LE .empty ms.length.toUInt64
  let mut os := #[]
  let mut seen : Array Pubkey := #[]
  for m in ms do
    let a := W m.pubkey
    guard (m.pubkey.size == 32 && a.owner.size == 32)
    let pos := b.size
    os := os.push pos
    if m.pubkey ∈ seen then
      b := pushU64LE b (seen.idxOf m.pubkey).toUInt64
    else
      b := pushU32LE (b.push 255 |>.push m.isSigner.toUInt8 |>.push m.isWritable.toUInt8
        |>.push a.executable.toUInt8) 0
      b := pushU64LE (a.owner.data.foldl ByteArray.push (m.pubkey.data.foldl ByteArray.push b)) a.lamports
      b := a.data.data.foldl ByteArray.push (pushU64LE b a.data.size.toUInt64)
      b := padZeroBytes (nextAccountOffset pos a.data.size - b.size) b
    seen := seen.push m.pubkey
  let d := b.size
  b := pushU64LE b ix.size.toUInt64 ++ ix ++ id
  return (b,os.toList,d)

def serializeAgaveInputBuffer (W : World) (ms : List AccountMetaSpec) (ix id : ByteArray) :
    Option (ByteArray × List Nat × Nat) :=
  match serializeRaw W ms ix id with
  | none => none
  | some (b,os,d) => if AgaveInputBuffer b W ms os d ix id then some (b,os,d) else none

theorem agaveInputBuffer_of_serialize {W : World} {ms : List AccountMetaSpec}
    {ix id b : ByteArray} {os : List Nat} {d : Nat}
    (h : serializeAgaveInputBuffer W ms ix id = some (b,os,d)) :
    AgaveInputBuffer b W ms os d ix id := by
  unfold serializeAgaveInputBuffer at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h) |>.imp_right Prod.mk.inj
  assumption

theorem NonDupAccountSerializedAt.readback {buf : ByteArray} {p : Nat} {W : World}
    {m : AccountMetaSpec} (a : NonDupAccountSerializedAt buf p W m) :
    readPostAccount buf p (buf.get! (p + ACCT_EXEC_OFF) != 0) = W m.pubkey ∧
    sliceBytes buf (p + ACCT_KEY_OFF) 32 = m.pubkey ∧
    (buf.get! (p + ACCT_SIGNER_OFF) != 0) = m.isSigner ∧
    (buf.get! (p + ACCT_WRITABLE_OFF) != 0) = m.isWritable ∧
    buf.get! p = 255 ∧ p + ACCT_DATA_OFF ≤ buf.size := by
  refine ⟨?_,a.key_eq,a.signer_eq,a.writable_eq,a.non_dup,?_⟩
  · simp only [readPostAccount,a.lamports_eq,a.owner_eq,a.datalen_eq,a.data_eq,a.exec_eq]
  · have := a.in_bounds; omega

theorem reflForeign (id : Pubkey) (prot : AccountState → Prop) (W : World) :
    Foreign id prot W W :=
  ⟨fun _ h _ _ => ⟨h,rfl,UInt64.le_refl _⟩,
   fun _ h o pos i hi => False.elim (h ⟨o,pos,Nat.lt_of_le_of_lt (Nat.zero_le i) hi⟩),
   fun _ h => ⟨h,rfl,Nat.le_refl _⟩⟩

theorem Turn.frame {id : Pubkey} {slots : Slots} {ro : ByteArray} {derive : Derive}
    {t : Nat} {W U : World} (turn : Turn id slots ro derive t W U) :
    ∃ ms : List AccountMetaSpec,
      (ms.map fun m => (W m.pubkey).lamports.toNat).sum =
        (ms.map fun m => (U m.pubkey).lamports.toNat).sum ∧
      ∀ k, W k ≠ U k → ∃ m ∈ ms, m.pubkey = k ∧ m.isWritable := by
  obtain ⟨_,_,_,_,_,ms,_,_,_,_,_,_,_,r⟩ := turn.execution
  refine ⟨ms,r.balanced,fun k h => ?_⟩
  apply Classical.byContradiction
  intro hn
  exact h (r.frame_untouched k (by
    intro i hi he
    subst k
    cases hw : ms[i].isWritable with
    | false => exact h (r.readonly_preserved i hi hw).symm
    | true => exact hn ⟨_,List.getElem_mem hi,rfl,hw⟩)).symm


theorem serialized_slot {W : World} {ms : List AccountMetaSpec} {ix id b : ByteArray}
    {os : List Nat} {d i : Nat} (h : serializeAgaveInputBuffer W ms ix id = some (b,os,d))
    (hi : i < ms.length) (ho : i < os.length) (first : b.get! os[i] = 255) :
    NonDupAccountSerializedAt b os[i] W ms[i] :=
  let a := agaveInputBuffer_of_serialize h
  (a.slot_layout i hi ho ((a.dup_marker_iff i hi ho).mp first)).1

theorem RuntimeCommitsTurn.read_live {id : Pubkey} {W U : World} {ms : List AccountMetaSpec}
    {os : List Nat} {b : ByteArray} (r : RuntimeCommitsTurn id W U ms os b)
    (i : Nat) (hi : i < ms.length) (hl : (U ms[i].pubkey).lamports ≠ 0) :
    ∃ ho : i < os.length,
      U ms[i].pubkey = readPostAccount b os[i] (W ms[i].pubkey).executable := by
  have ho : i < os.length := r.offsets_len.symm ▸ hi
  refine ⟨ho,?_⟩
  have hu := r.updated i hi ho
  dsimp only at hu
  split at hu
  · rw [hu] at hl; exact False.elim (hl rfl)
  · exact hu

theorem RuntimeCommitsTurn.debit_owner {id : Pubkey} {W U : World} {ms : List AccountMetaSpec}
    {os : List Nat} {b : ByteArray} (r : RuntimeCommitsTurn id W U ms os b)
    (k : Pubkey) (debit : (U k).lamports < (W k).lamports) :
    (W k).owner = id ∨ (W k).owner = ByteArray.mk (Array.replicate 32 0) ∨
    (W k).owner = tokenKey := by
  by_cases a : (W k).owner = id
  · exact .inl a
  by_cases z : (W k).owner = ByteArray.mk (Array.replicate 32 0)
  · exact .inr (.inl z)
  exact .inr (.inr (Classical.byContradiction fun h =>
    Nat.not_lt_of_ge (show (W k).lamports.toNat ≤ (U k).lamports.toNat from (r.owner_rule k a z h).2.2) debit))

theorem emptyCommit (id : Pubkey) (W : World) (out : ByteArray) :
    RuntimeCommitsTurn id W W [] [] out :=
  ⟨rfl,(fun _ h => by cases h),(fun _ h => by cases h),fun _ _ => rfl,
   fun _ _ _ _ => ⟨rfl,rfl,UInt64.le_refl _⟩,rfl⟩

def exitInput := ByteArray.mk (Array.replicate 48 0)
def testProgramId := ByteArray.mk (Array.replicate 32 0)

theorem exitTurn (W : World) (ro : ByteArray) (env : HostEnv) :
    Turn testProgramId #[some .exit] ro env.findPda env.clockSlot.toNat W W := by
  have bytes : AgaveInputBuffer exitInput W [] [] 8 .empty testProgramId := by
    refine ⟨?_,rfl,by simp,by simp,by simp,by simp,by simp,?_⟩ <;> decide +kernel
  refine ⟨env,exitInput,(mkEntryVm ro exitInput).mem,1,1399999,[],[],8,.empty,
    rfl,rfl,bytes,?_,emptyCommit ..⟩
  rfl

theorem Life.last {id : Pubkey} {slots : Slots} {ro : ByteArray} {derive : Derive}
    {prot : AccountState → Prop} {hist : List (World × World)} {t : Nat} {U : World}
    (life : Life id slots ro derive prot hist t U) :
    (hist = [] ∧ ∀ k, (U k).owner = id → (U k).data.size = 0 ∨ (U k).data.get! 0 = 0) ∨
    (∃ s W prior, hist = (W,U) :: prior ∧ s ≤ t ∧ Life id slots ro derive prot prior s W ∧
      Turn id slots ro derive t W U) ∨
    (∃ s W, s ≤ t ∧ Life id slots ro derive prot hist s W ∧ Foreign id prot W U) := by
  cases life with
  | deployed clean => exact .inl ⟨rfl,clean⟩
  | ran prev mono turn => exact .inr (.inl ⟨_,_,_,rfl,mono,prev,turn⟩)
  | other prev mono foreign => exact .inr (.inr ⟨_,_,mono,prev,foreign⟩)

end Smashies.World
