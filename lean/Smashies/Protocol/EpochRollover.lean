-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.System.ProgramProofs
import Smashies.Spliff.SpliffProofs
import Smashies.System.ProtocolProgress

/-! Permissionless epoch-tree rollover and immutable historical Merkle root anchors.
`V_OFF_LEAF_COUNT` bit-packs `(epochIdx <<< 34) ||| activeLeafCount` inside the
existing 8-byte word without altering `VAULT_DATA_LEN = 4488` or Epoch 0 values.
Once an active 16-level 4-ary tree reaches `4,294,967,296` leaves, anyone can invoke
`IX_ROLLOVER_TREE` to seal the completed root into an immutable `SPLFEPC1` PDA
and reset the active frontier for the next epoch. -/
namespace Smashies.EpochRollover

open Smashies.World Smashies.Sbpf Smashies.Layout Smashies.SpliffAbi
open Smashies.Spliff Smashies.ProgramProofs

/-! ## On-chain layout and permanent discriminator immutability -/

def MAX_EPOCH_IDX : Nat := 1073741823

def parameters : List (String × Nat) := [
  ("IX_ROLLOVER_TREE", IX_ROLLOVER_TREE),
  ("MAGIC_EPOCH_ROOT", MAGIC_EPOCH_ROOT.toNat),
  ("E_VAULT", E_VAULT),
  ("E_EPOCH", E_EPOCH),
  ("E_ROOT", E_ROOT),
  ("EPOCH_ROOT_LEN", EPOCH_ROOT_LEN)]

theorem epoch_parameters_exact :
    parameters = [
      ("IX_ROLLOVER_TREE", 26),
      ("MAGIC_EPOCH_ROOT", 0x31435045464c5053),
      ("E_VAULT", 8),
      ("E_EPOCH", 40),
      ("E_ROOT", 48),
      ("EPOCH_ROOT_LEN", 80)] := by decide

theorem epoch_root_layout_exact :
    IX_ROLLOVER_TREE = 26 ∧
    MAGIC_EPOCH_ROOT = 0x31435045464c5053 ∧
    E_VAULT = 8 ∧ E_VAULT + 32 = E_EPOCH ∧
    E_EPOCH + 8 = E_ROOT ∧ E_ROOT + 32 = EPOCH_ROOT_LEN ∧
    EPOCH_ROOT_LEN = 80 ∧ MAX_EPOCH_IDX = 1073741823 ∧
    MAGIC_EPOCH_ROOT ∉
      [0, MAGIC_VAULT_U64, MAGIC_ORDER_U64, MAGIC_NULLIFIER_U64,
       MAGIC_SCRATCH_U64, MAGIC_RECEIPT, MAGIC_POOL, MAGIC_MARKET,
       MAGIC_PROP, MAGIC_PERP, MAGIC_LEASE, MAGIC_KEEPER_NODE,
       MAGIC_DREGG_LEASE] := by decide

theorem epoch_root_immutable_forever :
    MAGIC_EPOCH_ROOT ∉ ProgramProofs.mutableTags := by decide

theorem rollover_handler_wired_in_program :
    Smashies.Program.handlers[IX_ROLLOVER_TREE - 1]? = some Smashies.Roots.rolloverTree ∧
    Smashies.SpliffVerifierAsm.appendIndex = 31 :=
  ⟨rfl, rfl⟩

/-! ## Sealed `SPLFEPC1` world projection and whole-chain persistence -/

def SealedEpochRoot (id : Pubkey) (W : World) (k vault : Pubkey)
    (epochIdx : UInt64) (merkleRoot : ByteArray) : Prop :=
  let data := record id (W k)
  tag data = MAGIC_EPOCH_ROOT ∧
  data.size = EPOCH_ROOT_LEN ∧
  sliceBytes data E_VAULT 32 = vault ∧
  readU64LE data E_EPOCH = epochIdx ∧
  sliceBytes data E_ROOT 32 = merkleRoot

def readEpochRoot (id : Pubkey) (W : World) (k : Pubkey) :
    Option (Pubkey × UInt64 × ByteArray) :=
  let data := record id (W k)
  if tag data == MAGIC_EPOCH_ROOT && data.size == EPOCH_ROOT_LEN then
    some (sliceBytes data E_VAULT 32, readU64LE data E_EPOCH, sliceBytes data E_ROOT 32)
  else
    none

theorem readEpochRoot_iff (id : Pubkey) (W : World) (k vault : Pubkey)
    (epochIdx : UInt64) (merkleRoot : ByteArray) :
    readEpochRoot id W k = some (vault, epochIdx, merkleRoot) ↔
    SealedEpochRoot id W k vault epochIdx merkleRoot := by
  unfold readEpochRoot SealedEpochRoot
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp only [Option.some.injEq, Prod.mk.injEq, h.1, h.2, true_and]
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, not_and] at h
    constructor
    · intro bad; contradiction
    · rintro ⟨ht, hs, _, _, _⟩
      exact False.elim (h ht hs)

theorem readEpochRoot_rejects_non_epoch_tag {id : Pubkey} {W : World} {k : Pubkey}
    (h : tag (record id (W k)) ≠ MAGIC_EPOCH_ROOT) :
    readEpochRoot id W k = none := by
  unfold readEpochRoot
  simp [h]

theorem readEpochRoot_rejects_bad_len {id : Pubkey} {W : World} {k : Pubkey}
    (h : (record id (W k)).size ≠ EPOCH_ROOT_LEN) :
    readEpochRoot id W k = none := by
  unfold readEpochRoot
  simp [h]

theorem sealed_epoch_root_step {id : Pubkey} {W U : World}
    (writes : WritableChange id W U) (k vault : Pubkey)
    (epochIdx : UInt64) (merkleRoot : ByteArray)
    (h : SealedEpochRoot id W k vault epochIdx merkleRoot) :
    SealedEpochRoot id U k vault epochIdx merkleRoot := by
  have eq : record id (U k) = record id (W k) := by
    apply Classical.byContradiction
    intro ne
    exact epoch_root_immutable_forever (h.1 ▸ writes k ne)
  unfold SealedEpochRoot
  rw [eq]
  exact h

theorem sealed_epoch_root_foreign {id : Pubkey} {prot : AccountState → Prop}
    {W U : World} (f : Foreign id prot W U) (k vault : Pubkey)
    (epochIdx : UInt64) (merkleRoot : ByteArray)
    (h : SealedEpochRoot id W k vault epochIdx merkleRoot) :
    SealedEpochRoot id U k vault epochIdx merkleRoot := by
  unfold SealedEpochRoot
  rw [foreign_record f]
  exact h

theorem epoch_root_irreversible_across_life
    {id : Pubkey} {code : Slots} {ro : ByteArray} {derive : Derive}
    {prot : AccountState → Prop} {hist : List (World × World)} {t : Nat} {W : World}
    (writes : WritesOnly id hist)
    (life : Life id code ro derive prot hist t W)
    (k vault : Pubkey) (epochIdx : UInt64) (merkleRoot : ByteArray) :
    ∀ e ∈ hist, SealedEpochRoot id e.2 k vault epochIdx merkleRoot →
      SealedEpochRoot id W k vault epochIdx merkleRoot := by
  induction life with
  | deployed => simp
  | ran _ _ _ ih =>
    intro e he h
    rcases List.mem_cons.mp he with rfl | he
    · exact h
    · exact sealed_epoch_root_step (writes _ (.head _)) k vault epochIdx merkleRoot
        (ih (fun _ hm => writes _ (.tail _ hm)) e he h)
  | other _ _ f ih =>
    intro e he h
    exact sealed_epoch_root_foreign f k vault epochIdx merkleRoot (ih writes e he h)

theorem epoch_root_unique_across_life
    {id : Pubkey} {code : Slots} {ro : ByteArray} {derive : Derive}
    {prot : AccountState → Prop} {hist : List (World × World)} {t : Nat} {W : World}
    (writes : WritesOnly id hist)
    (life : Life id code ro derive prot hist t W)
    {e₁ e₂ : World × World} (h₁ : e₁ ∈ hist) (h₂ : e₂ ∈ hist)
    {k v₁ v₂ : Pubkey} {ep₁ ep₂ : UInt64} {r₁ r₂ : ByteArray}
    (s₁ : SealedEpochRoot id e₁.2 k v₁ ep₁ r₁)
    (s₂ : SealedEpochRoot id e₂.2 k v₂ ep₂ r₂) :
    v₁ = v₂ ∧ ep₁ = ep₂ ∧ r₁ = r₂ := by
  have p₁ := epoch_root_irreversible_across_life writes life k v₁ ep₁ r₁ e₁ h₁ s₁
  have p₂ := epoch_root_irreversible_across_life writes life k v₂ ep₂ r₂ e₂ h₂ s₂
  exact ⟨p₁.2.2.1.symm.trans p₂.2.2.1, p₁.2.2.2.1.symm.trans p₂.2.2.2.1,
    p₁.2.2.2.2.symm.trans p₂.2.2.2.2⟩

/-! ## Exact 64-bit `(epochIdx <<< 34) ||| activeLeafCount` bit-packing algebra -/

def packEpochLeaf (epochIdx active : UInt64) : UInt64 :=
  (epochIdx <<< 34) ||| (active &&& 0x3ffffffff)

def unpackActiveLeaf (word : UInt64) : UInt64 :=
  word &&& 0x3ffffffff

def unpackEpochIdx (word : UInt64) : UInt64 :=
  word >>> 34

def totalNotesCommitted (word : UInt64) : Nat :=
  (unpackEpochIdx word).toNat * SPLIFF_TREE_CAPACITY + (unpackActiveLeaf word).toNat

def canAppendPair (word : UInt64) : Bool :=
  (word &&& 1) == 0 && unpackActiveLeaf word ≤ (SPLIFF_TREE_CAPACITY - 2).toUInt64

def canRollover (word : UInt64) : Bool :=
  unpackActiveLeaf word == SPLIFF_TREE_CAPACITY.toUInt64 &&
  unpackEpochIdx word < MAX_EPOCH_IDX.toUInt64

def rolloverWord (word : UInt64) : UInt64 :=
  (unpackEpochIdx word + 1) <<< 34

private theorem nat_and_17179869183 (n : Nat) : n &&& 17179869183 = n % 17179869184 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 34

private theorem nat_and_63 (n : Nat) : n &&& 63 = n % 64 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 6

private theorem nat_and_1 (n : Nat) : n &&& 1 = n % 2 := by
  simp

private theorem nat_shl_or_eq_add : ∀ (k x y : Nat), y < 2^k →
    (x * 2^k) ||| y = x * 2^k + y
  | 0, x, y, hy => by
    have : y = 0 := by simpa using hy
    subst y
    simp
  | k + 1, x, y, hy => by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have even : (x * 2^(k + 1)) % 2 = 0 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc]
        omega
      simp [Nat.testBit_zero, even]
      omega
    | succ i =>
      have ih := nat_shl_or_eq_add k x (y / 2) (by rw [Nat.pow_succ] at hy; omega)
      have hdivL : (x * 2^(k + 1)) / 2 = x * 2^k := by
        rw [Nat.pow_succ, ← Nat.mul_assoc]
        omega
      have hdivSum : (x * 2^(k + 1) + y) / 2 = x * 2^k + y / 2 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc]
        omega
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
        hdivL, hdivSum, ← ih, Nat.testBit_or]

private theorem unpackActiveLeaf_toNat (word : UInt64) :
    (unpackActiveLeaf word).toNat = word.toNat % 17179869184 := by
  change (word &&& 0x3ffffffff).toNat = word.toNat % 17179869184
  rw [UInt64.toNat_and]
  exact nat_and_17179869183 word.toNat

private theorem unpackEpochIdx_toNat (word : UInt64) :
    (unpackEpochIdx word).toNat = word.toNat / 17179869184 := by
  change (word >>> 34).toNat = word.toNat / 17179869184
  rw [UInt64.toNat_shiftRight]
  change word.toNat >>> 34 = word.toNat / 17179869184
  rw [Nat.shiftRight_eq_div_pow]

theorem canAppendPair_iff (word : UInt64) :
    canAppendPair word = true ↔
    word.toNat % 2 = 0 ∧ (unpackActiveLeaf word).toNat ≤ SPLIFF_TREE_CAPACITY - 2 := by
  unfold canAppendPair
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨heven, hle⟩
    have h0 := congrArg UInt64.toNat heven
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, nat_and_1] at h0
    exact ⟨h0, hle⟩
  · rintro ⟨heven, hle⟩
    refine ⟨?_, hle⟩
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, nat_and_1]
    exact heven

theorem canRollover_iff (word : UInt64) :
    canRollover word = true ↔
    (unpackActiveLeaf word).toNat = SPLIFF_TREE_CAPACITY ∧
    (unpackEpochIdx word).toNat < MAX_EPOCH_IDX := by
  unfold canRollover
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  have hcap : (SPLIFF_TREE_CAPACITY.toUInt64).toNat = SPLIFF_TREE_CAPACITY := by decide
  have hmax : (MAX_EPOCH_IDX.toUInt64).toNat = MAX_EPOCH_IDX := by decide
  constructor
  · rintro ⟨ha, he⟩
    refine ⟨(congrArg UInt64.toNat ha).trans hcap, ?_⟩
    change (unpackEpochIdx word).toNat < (MAX_EPOCH_IDX.toUInt64).toNat at he
    rwa [hmax] at he
  · rintro ⟨ha, he⟩
    refine ⟨UInt64.toNat_inj.mp (ha.trans hcap.symm), ?_⟩
    change (unpackEpochIdx word).toNat < (MAX_EPOCH_IDX.toUInt64).toNat
    rwa [hmax]

theorem canAppendPair_and_canRollover_disjoint (word : UInt64) :
    ¬ (canAppendPair word = true ∧ canRollover word = true) := by
  rintro ⟨ha, hr⟩
  have h₁ := (canAppendPair_iff word).mp ha
  have h₂ := (canRollover_iff word).mp hr
  simp only [SPLIFF_TREE_CAPACITY, SPLIFF_TREE_ARITY, SPLIFF_TREE_DEPTH] at h₁ h₂
  omega

theorem epoch_zero_backward_compatible (active : UInt64)
    (h : active.toNat ≤ SPLIFF_TREE_CAPACITY) :
    packEpochLeaf 0 active = active ∧
    unpackEpochIdx active = 0 ∧
    unpackActiveLeaf active = active ∧
    totalNotesCommitted active = active.toNat := by
  have hlt : active.toNat < 17179869184 := by
    simp only [SPLIFF_TREE_CAPACITY, SPLIFF_TREE_ARITY, SPLIFF_TREE_DEPTH] at h
    omega
  have ha : unpackActiveLeaf active = active := by
    apply UInt64.toNat_inj.mp
    rw [unpackActiveLeaf_toNat, Nat.mod_eq_of_lt hlt]
  have he : unpackEpochIdx active = 0 := by
    apply UInt64.toNat_inj.mp
    rw [unpackEpochIdx_toNat, Nat.div_eq_of_lt hlt]
    rfl
  have hp : packEpochLeaf 0 active = active := by
    change ((0 : UInt64) <<< 34) ||| unpackActiveLeaf active = active
    rw [ha]
    apply UInt64.toNat_inj.mp
    simp
  refine ⟨hp, he, ha, ?_⟩
  simp [totalNotesCommitted, he, ha]

theorem pack_unpack_roundtrip (epoch active : UInt64)
    (hep : epoch.toNat ≤ MAX_EPOCH_IDX) (hact : active.toNat < 17179869184) :
    unpackEpochIdx (packEpochLeaf epoch active) = epoch ∧
    unpackActiveLeaf (packEpochLeaf epoch active) = active := by
  have hpack : (packEpochLeaf epoch active).toNat = epoch.toNat * 17179869184 + active.toNat := by
    unfold packEpochLeaf
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and]
    change ((epoch.toNat <<< 34) % 2^64) ||| (active.toNat &&& 17179869183) = _
    rw [Nat.shiftLeft_eq, show (2 : Nat)^34 = 17179869184 from rfl,
      Nat.mod_eq_of_lt (by simp only [MAX_EPOCH_IDX] at hep; omega),
      nat_and_17179869183, Nat.mod_eq_of_lt hact]
    simpa using nat_shl_or_eq_add 34 epoch.toNat active.toNat hact
  constructor
  · apply UInt64.toNat_inj.mp
    rw [unpackEpochIdx_toNat, hpack]
    omega
  · apply UInt64.toNat_inj.mp
    rw [unpackActiveLeaf_toNat, hpack]
    omega

theorem packEpochLeaf_masks_active :
    packEpochLeaf 1 0x400000002 = 0x400000002 ∧
    unpackEpochIdx (packEpochLeaf 1 0x400000002) = 1 ∧
    unpackActiveLeaf (packEpochLeaf 1 0x400000002) = 2 := by decide

theorem packed_append_pair_step_exact (word : UInt64) (ok : canAppendPair word = true) :
    unpackEpochIdx (word + 2) = unpackEpochIdx word ∧
    unpackActiveLeaf (word + 2) = unpackActiveLeaf word + 2 ∧
    (unpackActiveLeaf (word + 2)).toNat ≤ SPLIFF_TREE_CAPACITY ∧
    (((word + 2) >>> 1) &&& (63 : UInt64)) = (((unpackActiveLeaf word + 2) >>> 1) &&& (63 : UInt64)) ∧
    totalNotesCommitted (word + 2) = totalNotesCommitted word + 2 := by
  obtain ⟨heven, hle⟩ := (canAppendPair_iff word).mp ok
  have hmod : word.toNat % 17179869184 ≤ 4294967294 := by
    simpa [unpackActiveLeaf_toNat, SPLIFF_TREE_CAPACITY, SPLIFF_TREE_ARITY, SPLIFF_TREE_DEPTH] using hle
  have hw := word.toNat_lt
  have hadd : (word + 2).toNat = word.toNat + 2 := by
    rw [UInt64.toNat_add]
    change (word.toNat + 2) % 2^64 = word.toNat + 2
    apply Nat.mod_eq_of_lt
    omega
  have hactAdd : (unpackActiveLeaf word + 2).toNat = word.toNat % 17179869184 + 2 := by
    rw [UInt64.toNat_add, unpackActiveLeaf_toNat]
    change (word.toNat % 17179869184 + 2) % 2^64 = word.toNat % 17179869184 + 2
    apply Nat.mod_eq_of_lt
    omega
  have hepEq : unpackEpochIdx (word + 2) = unpackEpochIdx word := by
    apply UInt64.toNat_inj.mp
    rw [unpackEpochIdx_toNat, unpackEpochIdx_toNat, hadd]
    omega
  have hactEq : unpackActiveLeaf (word + 2) = unpackActiveLeaf word + 2 := by
    apply UInt64.toNat_inj.mp
    rw [unpackActiveLeaf_toNat, hadd, hactAdd]
    omega
  have hringEq : (((word + 2) >>> 1) &&& (63 : UInt64)) = (((unpackActiveLeaf word + 2) >>> 1) &&& (63 : UInt64)) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight]
    change (((word + 2).toNat >>> 1) &&& 63) = (((unpackActiveLeaf word + 2).toNat >>> 1) &&& 63)
    rw [nat_and_63, nat_and_63, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      hadd, hactAdd]
    change ((word.toNat + 2) / 2) % 64 = ((word.toNat % 17179869184 + 2) / 2) % 64
    have hsplit : word.toNat = 17179869184 * (word.toNat / 17179869184) + word.toNat % 17179869184 :=
      (Nat.div_add_mod word.toNat 17179869184).symm
    omega
  refine ⟨hepEq, hactEq, ?_, hringEq, ?_⟩
  · rw [hactEq, hactAdd]
    simp only [SPLIFF_TREE_CAPACITY, SPLIFF_TREE_ARITY, SPLIFF_TREE_DEPTH]
    omega
  · simp only [totalNotesCommitted, hepEq, hactEq, hactAdd, unpackActiveLeaf_toNat]
    omega

theorem packed_rollover_step_exact (word : UInt64) (ok : canRollover word = true) :
    rolloverWord word = packEpochLeaf (unpackEpochIdx word + 1) 0 ∧
    (unpackEpochIdx (rolloverWord word)).toNat = (unpackEpochIdx word).toNat + 1 ∧
    unpackActiveLeaf (rolloverWord word) = 0 ∧
    canAppendPair (rolloverWord word) = true ∧
    canRollover (rolloverWord word) = false ∧
    totalNotesCommitted (rolloverWord word) = totalNotesCommitted word := by
  obtain ⟨hfull, hlt⟩ := (canRollover_iff word).mp ok
  have hep1 : (unpackEpochIdx word + 1).toNat = (unpackEpochIdx word).toNat + 1 := by
    rw [UInt64.toNat_add]
    change ((unpackEpochIdx word).toNat + 1) % 2^64 = _
    apply Nat.mod_eq_of_lt
    simp only [MAX_EPOCH_IDX] at hlt
    omega
  have hbound : (unpackEpochIdx word + 1).toNat ≤ MAX_EPOCH_IDX := by
    rw [hep1]; omega
  have hpackEq : rolloverWord word = packEpochLeaf (unpackEpochIdx word + 1) 0 := by
    unfold rolloverWord packEpochLeaf
    apply UInt64.toNat_inj.mp
    simp
  obtain ⟨hepOut, hactOut⟩ := pack_unpack_roundtrip (unpackEpochIdx word + 1) 0 hbound (by decide)
  rw [← hpackEq] at hepOut hactOut
  have hrollNat : (rolloverWord word).toNat = ((unpackEpochIdx word).toNat + 1) * 17179869184 := by
    unfold rolloverWord
    rw [UInt64.toNat_shiftLeft, hep1]
    change ((((unpackEpochIdx word).toNat + 1) <<< 34) % 2^64) = _
    rw [Nat.shiftLeft_eq, show (2 : Nat)^34 = 17179869184 from rfl]
    apply Nat.mod_eq_of_lt
    simp only [MAX_EPOCH_IDX] at hlt
    omega
  have happ : canAppendPair (rolloverWord word) = true := by
    rw [canAppendPair_iff, hrollNat, hactOut]
    exact ⟨by omega, by decide⟩
  have hnoRoll : canRollover (rolloverWord word) = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    exact canAppendPair_and_canRollover_disjoint _ ⟨happ, bad⟩
  refine ⟨hpackEq, by rw [hepOut, hep1], hactOut, happ, hnoRoll, ?_⟩
  have hz : (unpackActiveLeaf (rolloverWord word)).toNat = 0 := by rw [hactOut]; rfl
  simp only [totalNotesCommitted, hepOut, hep1, hz, hfull, Nat.add_mul, Nat.one_mul, Nat.add_zero]

theorem forest_capacity_u30 :
    (MAX_EPOCH_IDX + 1) * SPLIFF_TREE_CAPACITY = 4611686018427387904 ∧
    canRollover 4294967296 = true ∧
    rolloverWord 4294967296 = 17179869184 ∧
    canRollover (packEpochLeaf (MAX_EPOCH_IDX.toUInt64) 4294967296) = false := by
  decide +kernel

/-! ## Fresh empty-tree Merkle progression at `activeLeafCount = 0` -/

theorem ascend_zero_independent (level : Nat) (x : ByteArray) :
    ∀ (qs₁ qs₂ : List Tree.Quad), qs₁.length = qs₂.length →
      Tree.ascend level 0 x qs₁ = Tree.ascend level 0 x qs₂
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | q₁ :: qs₁, q₂ :: qs₂, h => by
    have hlen : qs₁.length = qs₂.length := Nat.succ.inj h
    have hins : Tree.insert q₁ 0 x (emptyRoot level) = Tree.insert q₂ 0 x (emptyRoot level) := rfl
    simp only [Tree.ascend, hins, show 0 / 4 = 0 from rfl,
      ascend_zero_independent (level + 1) _ qs₁ qs₂ hlen]

theorem appendPairPure_zero_ignores_stale_frontier
    (frontier : List Tree.Quad) (x y : ByteArray)
    (hlen : frontier.length = SPLIFF_TREE_DEPTH) :
    Tree.appendPairPure frontier 0 x y = Tree.appendPairPure Tree.emptyFrontier 0 x y := by
  have hempty : Tree.emptyFrontier.length = SPLIFF_TREE_DEPTH := by
    simp [Tree.emptyFrontier]
  cases hf : frontier with
  | nil =>
    rw [hf] at hlen
    simp [SPLIFF_TREE_DEPTH] at hlen
  | cons q₁ qs₁ =>
    have hqs : qs₁.length = SPLIFF_TREE_DEPTH - 1 := by
      rw [hf, List.length_cons] at hlen
      omega
    cases he : Tree.emptyFrontier with
    | nil =>
      rw [he] at hempty
      simp [SPLIFF_TREE_DEPTH] at hempty
    | cons q₂ qs₂ =>
      have hqs₂ : qs₂.length = SPLIFF_TREE_DEPTH - 1 := by
        rw [he, List.length_cons] at hempty
        omega
      have hpair : Tree.pairLevel q₁ 0 x y = Tree.pairLevel q₂ 0 x y := rfl
      have hasc := ascend_zero_independent 1 (Tree.pairLevel q₂ 0 x y).hash qs₁ qs₂
        (hqs.trans hqs₂.symm)
      rw [hf] at hlen
      rw [he] at hempty
      unfold Tree.appendPairPure
      simp only [hlen, hempty, beq_self_eq_true]
      by_cases hxy : (x.size == 32 && y.size == 32) = true
      · simp [hxy, guard, hpair, show 0 / 4 = 0 from rfl, hasc, SPLIFF_TREE_CAPACITY,
          SPLIFF_TREE_ARITY, SPLIFF_TREE_DEPTH]
      · simp [hxy, guard, SPLIFF_TREE_CAPACITY, SPLIFF_TREE_ARITY, SPLIFF_TREE_DEPTH]
        rfl

theorem post_rollover_first_pair_authenticates
    (staleFrontier : List Tree.Quad) (cm0 cm1 : ByteArray)
    (hlen : staleFrontier.length = SPLIFF_TREE_DEPTH)
    (h0 : cm0.size = 32) (h1 : cm1.size = 32) :
    ∃ root path,
      Tree.appendPairPure staleFrontier 0 cm0 cm1 = some (root, path) ∧
      Tree.appendPairPure Tree.emptyFrontier 0 cm0 cm1 = some (root, path) ∧
      Tree.authenticate cm0 0 path = root ∧
      Tree.authenticate cm1 1 path = root := by
  rw [appendPairPure_zero_ignores_stale_frontier staleFrontier cm0 cm1 hlen]
  have hne : Tree.emptyFrontier ≠ [] := by
    intro bad
    have hl : Tree.emptyFrontier.length = SPLIFF_TREE_DEPTH := by simp [Tree.emptyFrontier]
    rw [bad] at hl
    cases hl
  cases h : Tree.appendPairPure Tree.emptyFrontier 0 cm0 cm1 with
  | none =>
    exfalso
    cases he : Tree.emptyFrontier with
    | nil => exact hne he
    | cons q qs =>
      have hl : (q :: qs).length = SPLIFF_TREE_DEPTH := by
        rw [← he]
        simp [Tree.emptyFrontier]
      rw [he] at h
      simp [Tree.appendPairPure, hl, SPLIFF_TREE_CAPACITY, SPLIFF_TREE_ARITY,
        SPLIFF_TREE_DEPTH, h0, h1, guard] at h
  | some rp =>
    obtain ⟨auth0, auth1⟩ := Tree.append_pair_correct Tree.emptyFrontier 0 cm0 cm1 rp.1 rp.2 h
    exact ⟨rp.1, rp.2, rfl, rfl, auth0, auth1⟩

/-! ## Historical anchor resolution across active ring and sealed `SPLFEPC1` PDAs -/

def checkAnchorWithEpoch
    (ring : Fin SPLIFF_ROOT_HISTORY → ByteArray)
    (vaultKey : Pubkey) (curEpoch : UInt64)
    (epochAcct : Option (Pubkey × UInt64 × ByteArray))
    (anchor : ByteArray) : Bool :=
  (List.finRange SPLIFF_ROOT_HISTORY).any (fun i => ring i == anchor) ||
  match epochAcct with
  | some (v, ep, sealedRoot) => v == vaultKey && ep < curEpoch && sealedRoot == anchor
  | none => false

theorem checkAnchorWithEpoch_iff
    (ring : Fin SPLIFF_ROOT_HISTORY → ByteArray)
    (vaultKey : Pubkey) (curEpoch : UInt64)
    (epochAcct : Option (Pubkey × UInt64 × ByteArray))
    (anchor : ByteArray) :
    checkAnchorWithEpoch ring vaultKey curEpoch epochAcct anchor = true ↔
    (∃ i : Fin SPLIFF_ROOT_HISTORY, ring i = anchor) ∨
    (∃ ep : UInt64, ep < curEpoch ∧ epochAcct = some (vaultKey, ep, anchor)) := by
  unfold checkAnchorWithEpoch
  rw [Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro (⟨i, _, hi⟩ | he)
    · exact .inl ⟨i, beq_iff_eq.mp hi⟩
    · cases epochAcct with
      | none => cases he
      | some rec =>
        rcases rec with ⟨v, ep, r⟩
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
        obtain ⟨⟨rfl, hlt⟩, rfl⟩ := he
        exact .inr ⟨ep, hlt, rfl⟩
  · rintro (⟨i, hi⟩ | ⟨ep, hlt, rfl⟩)
    · exact .inl ⟨i, List.mem_finRange i, beq_iff_eq.mpr hi⟩
    · exact .inr (by simp [hlt])

theorem sealed_epoch_spendable_after_any_rollovers
    {id : Pubkey} {code : Slots} {ro : ByteArray} {derive : Derive}
    {prot : AccountState → Prop} {hist : List (World × World)} {t : Nat} {W : World}
    (writes : WritesOnly id hist)
    (life : Life id code ro derive prot hist t W)
    {e : World × World} (he : e ∈ hist)
    {k vaultKey : Pubkey} {sealedEpoch curEpoch : UInt64}
    {sealedRoot : ByteArray} (ring : Fin SPLIFF_ROOT_HISTORY → ByteArray)
    (sealed : SealedEpochRoot id e.2 k vaultKey sealedEpoch sealedRoot)
    (advanced : sealedEpoch < curEpoch)
    {s : SpliffStatement} {w : Witness}
    (valid : checkWitness s w = true) (anchored : s.anchor = sealedRoot) :
    SealedEpochRoot id W k vaultKey sealedEpoch sealedRoot ∧
    checkAnchorWithEpoch ring vaultKey curEpoch (readEpochRoot id W k) s.anchor = true ∧
    (0 < w.left.note.value →
      Tree.authenticate (w.left.note.cm w.domain) w.left.idx w.left.path = sealedRoot) ∧
    (0 < w.right.note.value →
      Tree.authenticate (w.right.note.cm w.domain) w.right.idx w.right.path = sealedRoot) := by
  have now := epoch_root_irreversible_across_life writes life k vaultKey sealedEpoch sealedRoot e he sealed
  have hread : readEpochRoot id W k = some (vaultKey, sealedEpoch, sealedRoot) :=
    (readEpochRoot_iff id W k vaultKey sealedEpoch sealedRoot).mpr now
  have hchk : checkAnchorWithEpoch ring vaultKey curEpoch (readEpochRoot id W k) s.anchor = true := by
    rw [checkAnchorWithEpoch_iff, hread, anchored]
    exact .inr ⟨sealedEpoch, advanced, rfl⟩
  obtain ⟨_, authL, authR, _⟩ := witness_authenticates s w valid
  exact ⟨now, hchk, fun pos => (authL pos).trans anchored, fun pos => (authR pos).trans anchored⟩

/-! ## Refinement bridge to `ProtocolProgress.ForestVault` and `forest_vault_never_terminal` -/

/-- Relates the on-chain bit-packed `V_OFF_LEAF_COUNT` word, active 64-root ring,
and immutable `SPLFEPC1` PDAs in `W` to a `ProtocolProgress.ForestVault` state. -/
structure GuestMatchesForestVault
    (id vaultKey : Pubkey) (W : World) (word : UInt64)
    (ring : Fin SPLIFF_ROOT_HISTORY → ByteArray)
    (epochPda : Nat → Pubkey) (s : ProtocolProgress.ForestVault) : Prop where
  epoch_eq : s.curEpoch = (unpackEpochIdx word).toNat
  active_eq : s.activeLeafCount = (unpackActiveLeaf word).toNat
  epoch_bound : s.curEpoch ≤ MAX_EPOCH_IDX
  active_ring : ring (ProtocolProgress.historyHead s.activeLeafCount) = s.activeRoot
  sealed_archive :
    ∀ (e : Nat) (r : ByteArray),
      s.archivedEpochRoots[e]? = some r →
      SealedEpochRoot id W (epochPda e) vaultKey e.toUInt64 r

theorem guest_forest_live_note_anchor_accepted
    {id vaultKey : Pubkey} {W : World} {word : UInt64}
    {ring : Fin SPLIFF_ROOT_HISTORY → ByteArray}
    {epochPda : Nat → Pubkey} {s : ProtocolProgress.ForestVault}
    (rel : GuestMatchesForestVault id vaultKey W word ring epochPda s)
    (inv : ProtocolProgress.ForestInv s)
    {n : ProtocolProgress.EpochNoteRecord} (mem : n ∈ s.liveNotes) :
    ProtocolProgress.Enabled ProtocolProgress.ForestVaultSys s ∧
    Coalgebra.Always ProtocolProgress.ForestVaultSys
      (ProtocolProgress.Enabled ProtocolProgress.ForestVaultSys) s ∧
    ∃ root, s.anchorFor n.epoch = some root ∧
      ProtocolProgress.Opens s.domain root n ∧
      checkAnchorWithEpoch ring vaultKey (unpackEpochIdx word)
        (if n.epoch < s.curEpoch then readEpochRoot id W (epochPda n.epoch) else none)
        root = true := by
  have en := ProtocolProgress.forest_vault_never_terminal s inv
  have alw := ProtocolProgress.forest_always_enabled s inv
  obtain ⟨hle, _, root, hanch, hopens⟩ := ProtocolProgress.live_note_authenticates s inv n mem
  refine ⟨en, alw, root, hanch, hopens, ?_⟩
  by_cases hlt : n.epoch < s.curEpoch
  · rw [ite_eq_left hlt]
    have harch : s.archivedEpochRoots[n.epoch]? = some root := by
      rwa [(s.anchor_for_epoch n.epoch).2 hlt] at hanch
    have hseal := rel.sealed_archive n.epoch root harch
    have hread : readEpochRoot id W (epochPda n.epoch) =
        some (vaultKey, n.epoch.toUInt64, root) :=
      (readEpochRoot_iff id W (epochPda n.epoch) vaultKey n.epoch.toUInt64 root).mpr hseal
    have hepLt : n.epoch.toUInt64 < unpackEpochIdx word := by
      change (n.epoch.toUInt64).toNat < (unpackEpochIdx word).toNat
      have hbound := rel.epoch_bound
      have hnep : (n.epoch.toUInt64).toNat = n.epoch := by
        change n.epoch % 2^64 = n.epoch
        apply Nat.mod_eq_of_lt
        simp only [MAX_EPOCH_IDX] at hbound
        omega
      rw [hnep, ← rel.epoch_eq]
      exact hlt
    rw [checkAnchorWithEpoch_iff, hread]
    exact .inr ⟨n.epoch.toUInt64, hepLt, rfl⟩
  · have heq : n.epoch = s.curEpoch := by omega
    rw [ite_eq_right hlt]
    have hcur : root = s.activeRoot := by
      rw [heq, (s.anchor_for_epoch s.curEpoch).1] at hanch
      exact (Option.some.inj hanch).symm
    rw [checkAnchorWithEpoch_iff, hcur]
    exact .inl ⟨ProtocolProgress.historyHead s.activeLeafCount, rel.active_ring⟩

theorem guest_rollover_step_matches_forest
    {id vaultKey : Pubkey} {W U : World} {word : UInt64}
    {ring nextRing : Fin SPLIFF_ROOT_HISTORY → ByteArray}
    {epochPda : Nat → Pubkey} {s : ProtocolProgress.ForestVault}
    (rel : GuestMatchesForestVault id vaultKey W word ring epochPda s)
    (inv : ProtocolProgress.ForestInv s)
    (ok : canRollover word = true)
    (preservesOld : ∀ e < s.curEpoch, ∀ r,
      SealedEpochRoot id W (epochPda e) vaultKey e.toUInt64 r →
      SealedEpochRoot id U (epochPda e) vaultKey e.toUInt64 r)
    (sealsCurrent :
      SealedEpochRoot id U (epochPda s.curEpoch) vaultKey s.curEpoch.toUInt64 s.activeRoot)
    (resetsRing0 : nextRing ⟨0, by decide⟩ =
      ProtocolProgress.currentTreeRoot #[] SPLIFF_TREE_DEPTH) :
    let nextWord := rolloverWord word
    let nextVault := ProtocolProgress.rolloverEpoch s
    ProtocolProgress.ForestVaultSys.step () s .rolloverEpoch none nextVault ∧
    ProtocolProgress.ForestInv nextVault ∧
    canAppendPair nextWord = true ∧
    GuestMatchesForestVault id vaultKey U nextWord nextRing epochPda nextVault := by
  obtain ⟨hfull, hlt⟩ := (canRollover_iff word).mp ok
  obtain ⟨_, hepNext, hactNext, happNext, _, _⟩ := packed_rollover_step_exact word ok
  obtain ⟨invNext, _⟩ := ProtocolProgress.rollover_preserves_notes s inv
  have sFull : s.activeLeafCount = SPLIFF_TREE_CAPACITY := rel.active_eq.trans hfull
  refine ⟨.inr ⟨rfl, sFull, rfl, rfl⟩, invNext, happNext, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change s.curEpoch + 1 = (unpackEpochIdx (rolloverWord word)).toNat
    rw [hepNext, rel.epoch_eq]
  · change 0 = (unpackActiveLeaf (rolloverWord word)).toNat
    rw [hactNext]; rfl
  · change s.curEpoch + 1 ≤ MAX_EPOCH_IDX
    rw [rel.epoch_eq]; omega
  · change nextRing (ProtocolProgress.historyHead 0) =
      ProtocolProgress.currentTreeRoot #[] SPLIFF_TREE_DEPTH
    exact resetsRing0
  · intro e r hget
    unfold ProtocolProgress.rolloverEpoch at hget
    dsimp only at hget
    by_cases he : e < s.archivedEpochRoots.length
    · rw [List.getElem?_append_left he] at hget
      have hltCur : e < s.curEpoch := inv.archive ▸ he
      exact preservesOld e hltCur r (rel.sealed_archive e r hget)
    · by_cases heq : e = s.archivedEpochRoots.length
      · subst e
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hget
        subst r
        rw [inv.archive]
        exact sealsCurrent
      · have hgt : s.archivedEpochRoots.length + 1 ≤ e := by omega
        rw [List.getElem?_eq_none (by simp; omega)] at hget
        cases hget

/-- Genesis producer constructing `GuestMatchesForestVault` on an empty Epoch-0
vault (`word = 0`, `archivedEpochRoots = []`) without any prior record assumption. -/
theorem init_guest_matches_empty_forest
    (id vaultKey : Pubkey) (W : World) (domain : ByteArray)
    (epochPda : Nat → Pubkey) (reserveA reserveB : Nat) :
    let emptyVault : ProtocolProgress.ForestVault :=
      ⟨domain, 0, #[], [], [], [], reserveA, reserveB⟩
    let ring : Fin SPLIFF_ROOT_HISTORY → ByteArray := fun i =>
      if i = ProtocolProgress.historyHead 0 then emptyVault.activeRoot else zero32
    GuestMatchesForestVault id vaultKey W 0 ring epochPda emptyVault := by
  refine ⟨rfl, rfl, Nat.zero_le _, by simp [ProtocolProgress.ForestVault.activeLeafCount], ?_⟩
  intro e r hget
  cases hget

/-- Producer constructing `GuestMatchesForestVault` for an arbitrary active
Epoch-0 tree (`word = leaves.size.toUInt64 ≤ 4,294,967,296`) whose latest root is at
`ProtocolProgress.historyHead leaves.size`. -/
theorem epoch_zero_guest_matches_forest
    (id vaultKey : Pubkey) (W : World) (epochPda : Nat → Pubkey)
    (s : ProtocolProgress.ForestVault)
    (hepoch : s.curEpoch = 0)
    (harch : s.archivedEpochRoots = [])
    (hbound : s.activeLeafCount ≤ SPLIFF_TREE_CAPACITY) :
    let word := s.activeLeafCount.toUInt64
    let ring : Fin SPLIFF_ROOT_HISTORY → ByteArray := fun i =>
      if i = ProtocolProgress.historyHead s.activeLeafCount then s.activeRoot else zero32
    GuestMatchesForestVault id vaultKey W word ring epochPda s := by
  have hwNat : (s.activeLeafCount.toUInt64).toNat = s.activeLeafCount := by
    change s.activeLeafCount % 2^64 = s.activeLeafCount
    apply Nat.mod_eq_of_lt
    simp only [SPLIFF_TREE_CAPACITY, SPLIFF_TREE_ARITY, SPLIFF_TREE_DEPTH] at hbound
    omega
  have h0 := epoch_zero_backward_compatible s.activeLeafCount.toUInt64
    (by rw [hwNat]; exact hbound)
  refine ⟨?_, ?_, by rw [hepoch]; exact Nat.zero_le _, by simp, ?_⟩
  · rw [hepoch, h0.2.1]; rfl
  · rw [h0.2.2.1, hwNat]
  · intro e r hget
    rw [harch] at hget
    cases hget

private def sampleId : Pubkey := ⟨Array.replicate 32 0x11⟩
private def sampleVault : Pubkey := ⟨Array.replicate 32 0x22⟩
private def samplePda0 : Pubkey := ⟨Array.replicate 32 0x33⟩
private def samplePre : ByteArray :=
  pushU64LE .empty MAGIC_EPOCH_ROOT ++ sampleVault ++ pushU64LE .empty 0

private def mkSealedWorld (root : ByteArray) : World := fun k =>
  if k == samplePda0 then ⟨1, samplePre ++ root, sampleId, false⟩
  else ⟨0, .empty, zero32, false⟩

private theorem getBang_append_left (a b : ByteArray) (j : Nat) (hj : j < a.size) :
    (a ++ b).get! j = a.get! j := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      have ha : j < da.size := hj
      have hab : j < (da ++ db).size := by rw [Array.size_append]; omega
      have hmk : (ByteArray.mk da ++ ByteArray.mk db) = ByteArray.mk (da ++ db) :=
        ByteArray.ext ByteArray.data_append
      rw [hmk]
      unfold ByteArray.get!
      dsimp only
      rw [getElem!_pos (da ++ db) j hab, getElem!_pos da j ha]
      exact Array.getElem_append_left ha

private theorem sample_sealed_epoch_zero (root : ByteArray) (hr : root.size = 32) :
    SealedEpochRoot sampleId (mkSealedWorld root) samplePda0 sampleVault 0 root := by
  have hpreSz : samplePre.size = 48 := by decide +kernel
  have hsz : (samplePre ++ root).size = EPOCH_ROOT_LEN := by
    rw [ByteArray.size_append, hpreSz, hr]; rfl
  have h0 : (samplePre ++ root).get! 0 = samplePre.get! 0 :=
    getBang_append_left samplePre root 0 (by rw [hpreSz]; decide)
  have hne0 : (samplePre.get! 0 != 0) = true := by decide +kernel
  have hrec : record sampleId (mkSealedWorld root samplePda0) = samplePre ++ root := by
    have hcond : ((mkSealedWorld root samplePda0).owner == sampleId &&
        decide ((mkSealedWorld root samplePda0).lamports > 0) &&
        decide ((mkSealedWorld root samplePda0).data.size > 0) &&
        ((mkSealedWorld root samplePda0).data.get! 0 != 0)) = true := by
      simp [mkSealedWorld, h0, hne0, hr]
    unfold record
    rw [ite_eq_left hcond]
    simp [mkSealedWorld]
  have hb (j : Nat) (hj : j < 48) : (samplePre ++ root).get! j = samplePre.get! j :=
    getBang_append_left samplePre root j (by rw [hpreSz]; exact hj)
  have hword0 : readU64LE (samplePre ++ root) 0 = readU64LE samplePre 0 := by
    simp only [readU64LE, readU32LE, hb 0 (by decide), hb 1 (by decide),
      hb 2 (by decide), hb 3 (by decide), hb 4 (by decide), hb 5 (by decide),
      hb 6 (by decide), hb 7 (by decide)]
  have hword40 : readU64LE (samplePre ++ root) E_EPOCH = readU64LE samplePre E_EPOCH := by
    simp only [E_EPOCH, readU64LE, readU32LE, hb 40 (by decide), hb 41 (by decide),
      hb 42 (by decide), hb 43 (by decide), hb 44 (by decide), hb 45 (by decide),
      hb 46 (by decide), hb 47 (by decide)]
  refine ⟨?_, by rw [hrec, hsz], ?_, ?_, ?_⟩
  · rw [hrec, tag_word (by rw [hsz]; decide), hword0]
    decide +kernel
  · rw [hrec]
    unfold sliceBytes E_VAULT
    have hvPre : samplePre.extract 8 40 = sampleVault := by decide +kernel
    rw [← hvPre]
    apply ByteArray.ext_getElem
    · rw [ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_append, hpreSz, hr]
      rfl
    · intro i hi₁ hi₂
      rw [ByteArray.getElem_extract, ByteArray.getElem_extract,
        ByteArray.getElem_append_left (by rw [hpreSz]; rw [ByteArray.size_extract] at hi₂; omega)]
  · rw [hrec, hword40]
    decide +kernel
  · rw [hrec]
    unfold sliceBytes E_ROOT
    apply ByteArray.ext_getElem
    · rw [ByteArray.size_extract, ByteArray.size_append, hpreSz, hr]
      omega
    · intro i hi₁ hi₂
      rw [ByteArray.getElem_extract,
        ByteArray.getElem_append_right (by rw [hpreSz]; omega)]
      simp [hpreSz]

/-- Closed non-vacuity certificate exercising bit-packing at Epoch 0 and Epoch 1,
fresh-frontier Merkle progression, immutable `SPLFEPC1` decoding and refusals,
`GuestMatchesForestVault` construction and rollover, and the two-step rollover
withdrawal boundary in `ProtocolProgress`. -/
theorem epoch_rollover_nonvacuity_example :
    (packEpochLeaf 0 4 = 4 ∧ unpackEpochIdx 4 = 0 ∧ unpackActiveLeaf 4 = 4) ∧
    (unpackEpochIdx (packEpochLeaf 7 4294967294 + 2) = 7 ∧
     unpackActiveLeaf (packEpochLeaf 7 4294967294 + 2) = 4294967296 ∧
     canRollover (packEpochLeaf 7 4294967294 + 2) = true ∧
     canAppendPair (rolloverWord (packEpochLeaf 7 4294967294 + 2)) = true) ∧
    (∃ root path,
      Tree.appendPairPure Tree.emptyFrontier 0 zero32 zero32 = some (root, path) ∧
      Tree.authenticate zero32 0 path = root ∧
      Tree.authenticate zero32 1 path = root) ∧
    (∃ (U : World) (s : ProtocolProgress.FixedTreeVault)
       (n : ProtocolProgress.LiveNoteRecord) (t : ProtocolProgress.ForestVault),
      s.leafCount = 4294967296 ∧
      ProtocolProgress.Terminal ProtocolProgress.FixedTreeVaultSys s ∧
      SealedEpochRoot sampleId U samplePda0 sampleVault 0 s.activeRoot ∧
      (let nextRing : Fin SPLIFF_ROOT_HISTORY → ByteArray := fun _ =>
        ProtocolProgress.currentTreeRoot #[] SPLIFF_TREE_DEPTH
       GuestMatchesForestVault sampleId sampleVault U (rolloverWord 4294967296) nextRing
         (fun _ => samplePda0) (ProtocolProgress.rolloverEpoch s.toForestVault)) ∧
      ProtocolProgress.ForestVaultSys.step () (ProtocolProgress.rolloverEpoch s.toForestVault)
        (.withdraw n) (some (ASSET_MINT_A, 1)) t ∧
      t.liveNotes = []) := by
  have h0 := epoch_zero_backward_compatible 4 (by decide)
  have w7 : canAppendPair (packEpochLeaf 7 4294967294) = true := by decide
  have hstep := packed_append_pair_step_exact (packEpochLeaf 7 4294967294) w7
  have hep7 := (pack_unpack_roundtrip 7 4294967294 (by decide) (by decide)).1
  have hact7 := (pack_unpack_roundtrip 7 4294967294 (by decide) (by decide)).2
  have hrollOk : canRollover (packEpochLeaf 7 4294967294 + 2) = true := by decide
  have hroll := packed_rollover_step_exact (packEpochLeaf 7 4294967294 + 2) hrollOk
  obtain ⟨root, path, _, hpure, ha0, ha1⟩ :=
    post_rollover_first_pair_authenticates Tree.emptyFrontier zero32 zero32
      (by simp [Tree.emptyFrontier]) rfl rfl
  obtain ⟨n, s, t, _, _, _, hmem, hfull, hterm, _, _, _, hwd, _, _, hempty⟩ :=
    ProtocolProgress.rollover_boundary_withdrawal
  let fv := s.toForestVault
  have hrootSz : fv.activeRoot.size = 32 := by
    have haux (r : ProtocolProgress.Row) (d : Nat) (h0 : (r 0).size = 32) :
        (ProtocolProgress.rootAt r d).size = 32 := by
      induction d generalizing r with
      | zero => exact h0
      | succ d ih =>
        rw [ProtocolProgress.rootAt]
        refine ih (ProtocolProgress.parents r) ?_
        unfold ProtocolProgress.parents ProtocolProgress.children Tree.Quad.hash merkleParent4
        exact sha256_size _
    refine haux (ProtocolProgress.bottom fv.leaves) SPLIFF_TREE_DEPTH ?_
    unfold ProtocolProgress.bottom
    cases hg : fv.leaves[0]? with
    | none => rfl
    | some x =>
      obtain ⟨hj, rfl⟩ := Array.getElem?_eq_some_iff.mp hg
      exact s.inv.widths _ (Array.getElem_mem hj)
  have hseal0 : SealedEpochRoot sampleId (mkSealedWorld fv.activeRoot) samplePda0 sampleVault 0 fv.activeRoot :=
    sample_sealed_epoch_zero fv.activeRoot hrootSz
  have harchEmpty : fv.archivedEpochRoots = [] :=
    List.eq_nil_of_length_eq_zero (s.inv.archive.trans s.first)
  have hrelRaw := epoch_zero_guest_matches_forest sampleId sampleVault (mkSealedWorld fv.activeRoot)
    (fun _ => samplePda0) fv s.first harchEmpty s.inv.bound
  have hfvFull : fv.activeLeafCount = 4294967296 := hfull
  have hrel0 : GuestMatchesForestVault sampleId sampleVault (mkSealedWorld fv.activeRoot)
      4294967296 (fun i => if i = ProtocolProgress.historyHead fv.activeLeafCount
        then fv.activeRoot else zero32) (fun _ => samplePda0) fv := by
    refine ⟨hrelRaw.epoch_eq.trans ?_, hrelRaw.active_eq.trans ?_,
      hrelRaw.epoch_bound, hrelRaw.active_ring, hrelRaw.sealed_archive⟩
    · rw [hfvFull]; rfl
    · rw [hfvFull]; rfl
  have hcurU64 : fv.curEpoch.toUInt64 = 0 := by
    change s.curEpoch.toUInt64 = 0
    rw [s.first]; rfl
  have hsealCur : SealedEpochRoot sampleId (mkSealedWorld fv.activeRoot) samplePda0 sampleVault
      fv.curEpoch.toUInt64 fv.activeRoot := by
    rw [hcurU64]
    exact hseal0
  have hcan4294967296 : canRollover 4294967296 = true := by decide
  have hconst {α β : Type} (x : β) (a : α) : (fun _ => x) a = x := rfl
  have hringReset := hconst (ProtocolProgress.currentTreeRoot #[] SPLIFF_TREE_DEPTH)
    (⟨0, by decide⟩ : Fin SPLIFF_ROOT_HISTORY)
  have hrollStep := @guest_rollover_step_matches_forest sampleId sampleVault
    (mkSealedWorld fv.activeRoot) (mkSealedWorld fv.activeRoot) 4294967296
    (fun i => if i = ProtocolProgress.historyHead fv.activeLeafCount then fv.activeRoot else zero32)
    (fun _ => ProtocolProgress.currentTreeRoot #[] SPLIFF_TREE_DEPTH)
    (fun _ => samplePda0) fv hrel0 s.inv hcan4294967296
    (fun e he => by change e < s.curEpoch at he; rw [s.first] at he; cases he)
    hsealCur hringReset
  have _ := guest_forest_live_note_anchor_accepted hrollStep.2.2.2 hrollStep.2.1
    (show n ∈ (ProtocolProgress.rolloverEpoch fv).liveNotes from hmem)
  exact ⟨⟨h0.1, h0.2.1, h0.2.2.1⟩,
    ⟨hstep.1.trans hep7, hstep.2.1.trans (by rw [hact7]; rfl), hrollOk, hroll.2.2.2.1⟩,
    ⟨root, path, hpure, ha0, ha1⟩,
    ⟨mkSealedWorld fv.activeRoot, s, n, t, hfull, hterm, hseal0, hrollStep.2.2.2, hwd, hempty⟩⟩

end Smashies.EpochRollover
