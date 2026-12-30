-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Guest.Program
import Smashies.Protocol.Perps
import Smashies.Vm.WalkEval

namespace Smashies.ProgramProofs

open Smashies.World Smashies.Sbpf Smashies.Layout

/-! Walk the loader buffer from its count word. In particular the caller of
walk_non_dup_distinct need not provide any postulated list of checked markers. -/

def walkEnd (b : ByteArray) : Nat → Nat → Option Nat
  | 0, p => some p
  | n+1, p =>
    let len := (readU64LE b (p + ACCT_DATALEN_OFF)).toNat
    if b.get! p = 0xff ∧ len ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN then walkEnd b n (nextAccountOffset p len) else none

def walk (b : ByteArray) : Option Nat :=
  let n := (readU64LE b 0).toNat
  if n ≤ MAX_ACCOUNTS then walkEnd b n 8 else none

variable {b ix id : ByteArray} {W U : World} {ms : List AccountMetaSpec}
  {os : List Nat} {d stop : Nat}

private theorem walkedSuffix (buf : AgaveInputBuffer b W ms os d ix id) (n i p : Nat)
    (len : i + n = ms.length)
    (atp : (os[i]?).getD d = p) (run : walkEnd b n p = some stop) :
    stop = d ∧ ∀ j, i ≤ j → ∀ h : j < os.length, b.get! os[j] = 0xff := by
  have hl := buf.offsets_len
  induction n generalizing i p with
  | zero =>
    rw [List.getElem?_eq_none (by omega)] at atp
    simp [walkEnd] at run
    exact ⟨run.symm.trans atp.symm, fun j hj h => by omega⟩
  | succ n ih =>
    have hi : i < ms.length := by omega
    have ho : i < os.length := by omega
    rw [List.getElem?_eq_getElem ho] at atp
    change os[i] = p at atp
    subst p
    simp only [walkEnd] at run
    split at run
    · rename_i h
      obtain ⟨record, next⟩ := buf.slot_layout i hi ho ((buf.dup_marker_iff i hi ho).mp h.1)
      rw [record.datalen_eq] at run
      have hp : (os[i+1]?).getD d = nextAccountOffset os[i] (W ms[i].pubkey).data.size := by
        by_cases hn : i + 1 < os.length
        · rw [next hn]; rfl
        · rw [List.getElem?_eq_none (by omega)]
          exact (buf.end_layout.2 i hi ho (by omega) h.1).symm
      obtain ⟨hend, rest⟩ := ih (i+1) _ (by omega) hp run
      refine ⟨hend, fun j hj hj' => ?_⟩
      by_cases he : i = j
      · subst j; exact h.1
      · exact rest j (by omega) hj'
    · cases run

def Shapes (ms : List AccountMetaSpec) : Prop :=
  ∀ i j (hi : i < ms.length) (hj : j < ms.length), i ≠ j → ms[i].pubkey ≠ ms[j].pubkey

theorem walk_non_dup_distinct (buf : AgaveInputBuffer b W ms os d ix id)
    (accept : walk b = some stop) : stop = d ∧ Shapes ms := by
  unfold walk at accept
  rw [buf.count_word.2] at accept
  dsimp only at accept
  split at accept
  · have start : (os[0]?).getD d = 8 := by
      by_cases hm : ms = []
      · have he : os = [] := List.eq_nil_of_length_eq_zero (buf.offsets_len.trans (by rw [hm]; rfl))
        rw [he]; exact buf.end_layout.1 he
      · rw [buf.first_off hm]; rfl
    have h := walkedSuffix buf ms.length 0 8 (by omega) start accept
    exact ⟨h.1, distinct_pubkeys_of_non_dup_markers buf (Nat.le_refl ms.length)
      fun i _ => h.2 i (Nat.zero_le _) _⟩
  · cases accept

/-! World projections. A new program-owned allocation has zero data. A
closed account cannot contribute to the census even before garbage collection. -/

def live (id : Pubkey) (a : AccountState) : Prop :=
  a.owner = id ∧ a.lamports > 0 ∧ a.data.size > 0

def record (id : Pubkey) (a : AccountState) : ByteArray :=
  if a.owner == id && a.lamports > 0 && a.data.size > 0 && a.data.get! 0 != 0
  then a.data else ByteArray.empty

variable {protectedAccount : AccountState → Prop}

theorem foreign_record (f : Foreign id protectedAccount W U) (k : Pubkey) :
    record id (U k) = record id (W k) := by
  unfold record
  by_cases h : live id (W k)
  · obtain ⟨own,bal,n⟩ := h
    obtain ⟨own',eq,le⟩ := f.owned k own bal n
    have pos : (U k).lamports > 0 := UInt64.lt_of_lt_of_le bal le
    simp [own, own', pos, bal, eq]
  · have left : ¬ ((U k).owner = id ∧ (U k).lamports > 0 ∧
        (U k).data.size > 0 ∧ (U k).data.get! 0 ≠ 0) :=
      fun ⟨o,pos,n,ne⟩ => ne (f.allocated k h o pos 0 n)
    unfold live at h
    simp [and_assoc, left, show ¬ ((W k).owner = id ∧ (W k).lamports > 0 ∧
        (W k).data.size > 0 ∧ (W k).data.get! 0 ≠ 0) from fun ⟨o,b,n,_⟩ => h ⟨o,b,n⟩]

def tag (data : ByteArray) : UInt64 := if data.size < 8 then 0 else readU64LE data 0

theorem tag_short {b : ByteArray} (h : b.size < 8) : tag b = 0 := by simp [tag,h]
theorem tag_word {b : ByteArray} (h : 8 ≤ b.size) : tag b = readU64LE b 0 := by
  simp [tag,Nat.not_lt.mpr h]

def Spent (id : Pubkey) (W : World) (k : Pubkey) : Prop :=
  let data := record id (W k)
  tag data = MAGIC_NULLIFIER_U64 ∧ data.size = NULLIFIER_DATA_LEN ∧ readU64LE data N_OFF_SPENT = 1

def mutableTags : List UInt64 := [0, MAGIC_VAULT_U64, MAGIC_ORDER_U64,
  MAGIC_POOL, MAGIC_MARKET, MAGIC_PROP, MAGIC_PERP, MAGIC_LEASE, MAGIC_RECEIPT, MAGIC_SCRATCH_U64,
  MAGIC_KEEPER_NODE, MAGIC_DREGG_LEASE, MAGIC_TACHYON]

theorem spent_tag_is_final : MAGIC_NULLIFIER_U64 ∉ mutableTags := by decide

variable {code : Slots} {ro : ByteArray} {derive : Derive} {t : Nat}
  {hist : List (World × World)}

/-- Local obligation on each committed invocation in the supplied history.
It permits creation, normal mutation and closure of the listed record types. -/
def WritableChange (id : Pubkey) (W U : World) : Prop :=
  ∀ k, record id (U k) ≠ record id (W k) → tag (record id (W k)) ∈ mutableTags

def WritesOnly (id : Pubkey) (hist : List (World × World)) : Prop :=
  ∀ e ∈ hist, WritableChange id e.1 e.2

private theorem spent_step (writes : WritableChange id W U)
    (k : Pubkey) (h : Spent id W k) : Spent id U k := by
  have eq : record id (U k) = record id (W k) := by
    apply Classical.byContradiction
    intro ne
    exact spent_tag_is_final (h.1 ▸ writes k ne)
  unfold Spent
  rw [eq]
  exact h

def Burns (id k : Pubkey) (e : World × World) := ¬ Spent id e.1 k ∧ Spent id e.2 k

theorem nullifier_spent_irreversible (writes : WritesOnly id hist)
    (life : Life id code ro derive protectedAccount hist t W)
    (k : Pubkey) : ∀ e ∈ hist, Spent id e.2 k → Spent id W k := by
  induction life with
  | deployed => simp
  | ran _ _ r ih =>
    intro e he h
    rcases List.mem_cons.mp he with rfl | he
    · exact h
    · exact spent_step (writes _ (.head _)) k (ih (fun _ hm => writes _ (.tail _ hm)) e he h)
  | other _ _ f ih =>
    intro e he h
    unfold Spent
    rw [foreign_record f]
    exact ih writes e he h

theorem nullifier_once (writes : WritesOnly id hist)
    (life : Life id code ro derive protectedAccount hist t W) (k : Pubkey) :
    hist.Pairwise (fun later earlier => Burns id k earlier → ¬ Burns id k later) := by
  induction life with
  | deployed => exact .nil
  | other _ _ _ ih => exact ih writes
  | ran prev _ _ ih =>
    have tail : WritesOnly id _ := fun _ hm => writes _ (.tail _ hm)
    exact .cons (fun e he early late =>
      late.1 (nullifier_spent_irreversible tail prev k e he early.2)) (ih tail)

/-! Per-mint liabilities are read from the actual account bytes, using the
same offsets as the program. An asset is identified by (vault, mint slot).
The two mints are distinct by the walk and InitVault. Outcome and LP units
are claims on their hoard or pool, never counted as additional token units. -/

structure Asset where
  vault : Pubkey
  second : Bool

def Asset.idx (a : Asset) := a.second.toNat

def nativeBacking (a : AccountState) : Bool :=
  readU32LE a.data 109 == 0 ||
    (readU32LE a.data 109 == 1 &&
     sliceBytes a.data SPL_OFF_MINT 32 == Custody.nativeMintWords.foldl pushU64LE ByteArray.empty &&
     (readU64LE a.data 113).toNat + (readU64LE a.data SPL_OFF_AMOUNT).toNat ≤ a.lamports.toNat)

/-- Match the two unsigned guards in Custody.tokenState, including
    the rent floor before subtracting it from the lamport balance. -/
theorem nativeBacking_iff (a : AccountState) :
    nativeBacking a = true ↔ readU32LE a.data 109 = 0 ∨
      (readU32LE a.data 109 = 1 ∧
       sliceBytes a.data SPL_OFF_MINT 32 = Custody.nativeMintWords.foldl pushU64LE ByteArray.empty ∧
       readU64LE a.data 113 ≤ a.lamports ∧
       readU64LE a.data SPL_OFF_AMOUNT ≤ a.lamports - readU64LE a.data 113) := by
  have split (rent bal amount : UInt64) :
      rent.toNat + amount.toNat ≤ bal.toNat ↔ rent ≤ bal ∧ amount ≤ bal - rent := by
    by_cases h : rent ≤ bal
    · rw [and_iff_right h, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h]
      rw [UInt64.le_iff_toNat_le] at h
      omega
    · simp only [h, false_and, iff_false]
      rw [UInt64.le_iff_toNat_le] at h
      omega
  simp only [nativeBacking, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    and_assoc, split]

def tokenProfile (a : AccountState) : Bool :=
  a.owner == tokenKey && a.data.size == SPL_TOKEN_DATA_LEN &&
  a.data.get! SPL_OFF_STATE == 1 && readU32LE a.data 72 == 0 &&
  nativeBacking a && readU32LE a.data 129 == 0

theorem tokenProfile_iff (a : AccountState) :
    tokenProfile a = true ↔ a.owner = tokenKey ∧ a.data.size = SPL_TOKEN_DATA_LEN ∧
    a.data.get! SPL_OFF_STATE = 1 ∧ readU32LE a.data 72 = 0 ∧
    nativeBacking a ∧ readU32LE a.data 129 = 0 := by
  simp only [tokenProfile, Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem tokenProfile_rejects_non_token_owner {a : AccountState} (h : a.owner ≠ tokenKey) :
    tokenProfile a = false := by
  exact Bool.eq_false_iff.mpr (fun ok => h ((tokenProfile_iff a).mp ok).1)

theorem tokenProfile_rejects_bad_len {a : AccountState} (h : a.data.size ≠ SPL_TOKEN_DATA_LEN) :
    tokenProfile a = false := by
  exact Bool.eq_false_iff.mpr (fun ok => h ((tokenProfile_iff a).mp ok).2.1)

theorem tokenProfile_rejects_uninitialized {a : AccountState} (h : a.data.get! SPL_OFF_STATE ≠ 1) :
    tokenProfile a = false := by
  exact Bool.eq_false_iff.mpr (fun ok => h ((tokenProfile_iff a).mp ok).2.2.1)

theorem tokenProfile_rejects_delegate {a : AccountState} (h : readU32LE a.data 72 ≠ 0) :
    tokenProfile a = false := by
  exact Bool.eq_false_iff.mpr (fun ok => h ((tokenProfile_iff a).mp ok).2.2.2.1)

theorem tokenProfile_rejects_unbacked_native {a : AccountState} (h : ¬ nativeBacking a) :
    tokenProfile a = false := by
  exact Bool.eq_false_iff.mpr (fun ok => h ((tokenProfile_iff a).mp ok).2.2.2.2.1)

theorem tokenProfile_rejects_close_authority {a : AccountState} (h : readU32LE a.data 129 ≠ 0) :
    tokenProfile a = false := by
  exact Bool.eq_false_iff.mpr (fun ok => h ((tokenProfile_iff a).mp ok).2.2.2.2.2)

def protectedToken (id : Pubkey) (derive : Derive) (a : AccountState) : Prop :=
  tokenProfile a ∧ ∃ v mint : Pubkey, v.size = 32 ∧ mint.size = 32 ∧
    sliceBytes a.data 0 64 = mint ++ (derive ["smash-va".toUTF8,v] id).1

def backing (id : Pubkey) (derive : Derive) (W : World) (k v mint : Pubkey) :=
  if tokenProfile (W k) = true ∧ v.size = 32 ∧ mint.size = 32 ∧
      sliceBytes (W k).data 0 64 = mint ++ (derive ["smash-va".toUTF8,v] id).1
  then (readU64LE (W k).data SPL_OFF_AMOUNT).toNat else 0

def reserveOf (id : Pubkey) (derive : Derive) (v : ByteArray)
    (a : Asset) (W : World) : Nat :=
  if tag v = MAGIC_VAULT_U64 ∧ v.size = VAULT_DATA_LEN then
    let r := sliceBytes v (if a.second then V_RESERVE_B else V_OFF_RESERVE_ATA) 32
    let mint := sliceBytes v (if a.second then V_MINT_B else V_MINT_A) 32
    backing id derive W r a.vault mint
  else 0

def vault_spl_reserve (id : Pubkey) (derive : Derive) (a : Asset) (W : World) :=
  reserveOf id derive (record id (W a.vault)) a W

theorem foreign_reserve (a : Asset) (f : Foreign id (protectedToken id derive) W U) :
    vault_spl_reserve id derive a W ≤ vault_spl_reserve id derive a U := by
  have grow (k v m : Pubkey) : backing id derive W k v m ≤ backing id derive U k v m := by
    unfold backing
    split
    · rename_i h
      obtain ⟨safe,same,more⟩ := f.token k ⟨h.1, v, m, h.2⟩
      rw [ite_eq_left ⟨safe.1, h.2.1, h.2.2.1, same.trans h.2.2.2⟩]
      exact more
    · exact Nat.zero_le _
  unfold vault_spl_reserve
  rw [foreign_record f]
  unfold reserveOf
  split
  · exact grow _ _ _
  · exact Nat.le_refl _

/-- A finite census, never a caller-selected subset of the liabilities. -/
def Census (id : Pubkey) (W : World) (keys : List Pubkey) : Prop :=
  keys.Nodup ∧ ∀ k, record id (W k) ≠ ByteArray.empty → k ∈ keys

/-- The components are private witness quantities. Only their sum can be
    checked from a public vault snapshot. -/
structure ShieldedBook where
  notes : Nat
  escrow : Nat
  amm : Nat
  partition : Nat
  /-- Gross perps cash includes locked collateral and gain reserves.
      Position notes and LP shares do not count again as cash. -/
  perps : Nat := 0
  /-- Cash in PropVault on this mint, excluding the LP claim itself. -/
  prop : Nat := 0
  deriving DecidableEq, Repr

def ShieldedBook.total (x : ShieldedBook) := x.notes + x.escrow + x.amm + x.partition + x.perps + x.prop

/-- One side of a funded LP or trading transition, in external mint units. -/
theorem prop_post_conserves (x : ShieldedBook) (paid received : Nat)
    (funded : paid ≤ x.notes) (liquid : received ≤ x.prop) :
    ({x with notes := x.notes-paid+received, prop := x.prop-received+paid} : ShieldedBook).total =
      x.total := by
  simp only [ShieldedBook.total]
  omega

def ShieldedBook.fundPerp (x : ShieldedBook) (cash : Nat) :=
  {x with notes := x.notes - cash, perps := x.perps + cash}

def ShieldedBook.payPerp (x : ShieldedBook) (cash : Nat) :=
  {x with notes := x.notes + cash, perps := x.perps - cash}

theorem perp_fund_conserves (x : ShieldedBook) (cash : Nat) (funded : cash ≤ x.notes) :
    (x.fundPerp cash).total = x.total := by
  simp only [ShieldedBook.fundPerp, ShieldedBook.total]
  omega

theorem perp_cash_conserves (x : ShieldedBook) (cash : Nat) (funded : cash ≤ x.perps) :
    (x.payPerp cash).total = x.total := by
  simp only [ShieldedBook.payPerp, ShieldedBook.total]
  omega

theorem perp_settlement_backed (x : ShieldedBook) (reserved C G : Nat) (pnl : Int)
    (backed : reserved ≤ x.perps) (locked : C + G ≤ reserved) :
    let out := x.payPerp (Perp.traderEquity C G pnl)
    out.total = x.total ∧ reserved - (C+G) ≤ out.perps ∧
    out.notes + out.perps = x.notes + x.perps := by
  obtain ⟨paid,remaining,_⟩ := Perp.zero_bad_debt_all_prices pnl backed locked
  exact ⟨perp_cash_conserves x _ paid, remaining, by simp only [ShieldedBook.payPerp]; omega⟩

def liability (v : ByteArray) (a : Asset) : Nat :=
  if tag v = MAGIC_VAULT_U64 ∧ v.size = VAULT_DATA_LEN then
    (readU64LE v (V_OFF_POOL_BAL + 8*a.idx)).toNat
  else 0

theorem liability_mints (b : ByteArray) (v : Pubkey) (t : tag b = MAGIC_VAULT_U64)
    (n : b.size = VAULT_DATA_LEN) :
    liability b ⟨v,false⟩ = (readU64LE b 144).toNat ∧
    liability b ⟨v,true⟩ = (readU64LE b 152).toNat := by
  simp only [liability,ite_eq_left (And.intro t n)]
  exact ⟨rfl,rfl⟩

theorem liability_malformed (b : ByteArray) (a : Asset)
    (bad : tag b ≠ MAGIC_VAULT_U64 ∨ b.size ≠ VAULT_DATA_LEN) : liability b a = 0 := by
  unfold liability; split <;> grind

def readBook (id : Pubkey) (W : World) (a : Asset) (keys : List Pubkey) : Nat :=
  if a.vault ∈ keys then liability (record id (W a.vault)) a else 0

theorem census_value {keys : List Pubkey} (a : Asset) (h : Census id W keys) :
    readBook id W a keys = liability (record id (W a.vault)) a := by
  unfold readBook
  split
  · rfl
  · rename_i no
    have eq : record id (W a.vault) = ByteArray.empty := Classical.byContradiction (fun n => no (h.2 _ n))
    rw [eq]
    rfl

theorem census_book {ks ls : List Pubkey} (a : Asset)
    (left : Census id W ks) (right : Census id W ls) :
    readBook id W a ks = readBook id W a ls :=
  (census_value a left).trans (census_value a right).symm

theorem foreign_book (a : Asset) (keys : List Pubkey) (f : Foreign id protectedAccount W U) :
    readBook id U a keys = readBook id W a keys := by
  simp only [readBook, foreign_record f]

/-- Checked changes must match the exact external delta. An unchanged
    liability also allows an unsolicited donation. -/
def Posting (x r y s : Nat) : Prop := x + s = y + r ∨ (x = y ∧ r ≤ s)

/-- Per asset. An escrow is consumed in full, with any remainder returned
once as the successor escrow. Opposite-side proceeds move out of PropVault. -/
theorem cross_mini_prop_posting (reserve locked sold remainder received pool nextPool : Nat)
    (escrow : locked = sold + remainder) (trade : pool + sold = nextPool + received) :
    Posting (locked + pool) reserve (received + remainder + nextPool) reserve ∧
    locked + pool = received + remainder + nextPool := by
  unfold Posting
  omega

theorem Posting.backed {x y r s : Nat} (p : Posting x r y s) (h : x ≤ r) : y ≤ s := by
  unfold Posting at p
  omega

theorem shielded_backing {x y : ShieldedBook} {a : Asset} {keys : List Pubkey}
    (prior : x.total ≤ vault_spl_reserve id derive a W)
    (post : Posting x.total (vault_spl_reserve id derive a W)
      (readBook id U a keys) (vault_spl_reserve id derive a U))
    (opening : y.total = readBook id U a keys) :
    y.notes + y.escrow + y.amm + y.partition + y.perps + y.prop ≤ vault_spl_reserve id derive a U :=
  Nat.le_trans (Nat.le_of_eq opening) (post.backed prior)

/-- The local refinement obligation for the recorded calls. The ledger
and reserve of each asset are decoded from the two actual account maps. -/
def Posts (id : Pubkey) (derive : Derive) (hist : List (World × World)) : Prop :=
  ∀ e ∈ hist, ∀ keys, Census id e.1 keys →
    ∃ next, Census id e.2 next ∧ ∀ a,
      Posting (readBook id e.1 a keys) (vault_spl_reserve id derive a e.1)
        (readBook id e.2 a next) (vault_spl_reserve id derive a e.2)

theorem life_per_mint_solvency (posts : Posts id derive hist)
    (life : Life id code ro derive (protectedToken id derive) hist t W) :
    ∃ keys, Census id W keys ∧ ∀ a, readBook id W a keys ≤ vault_spl_reserve id derive a W := by
  induction life with
  | deployed clean =>
    refine ⟨[], ⟨.nil, fun k h => ?_⟩, fun a => ?_⟩
    · apply False.elim
      apply h
      unfold record
      split
      · rename_i e
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at e
        rcases clean k e.1.1.1 with z | z
        · exact False.elim (Nat.ne_of_gt e.1.2 z)
        · exact False.elim (e.2 z)
      · rfl
    · simp [readBook]
  | ran _ _ turn ih =>
    obtain ⟨ks,valid,bound⟩ := ih (fun _ hm => posts _ (.tail _ hm))
    obtain ⟨ks',valid',p⟩ := posts _ (.head _) ks valid
    exact ⟨ks',valid',fun a => (p a).backed (bound a)⟩
  | other _ _ f ih =>
    obtain ⟨ks,valid,bound⟩ := ih posts
    refine ⟨ks,⟨valid.1,fun k h => valid.2 k ?_⟩,fun a => ?_⟩
    · rwa [foreign_record f] at h
    · rw [foreign_book a ks f]
      exact Nat.le_trans (bound a) (foreign_reserve a f)

open Smashies.WalkEval Smashies.AccountWalk

private theorem loop_scan (n : Nat) {h k : Heap}
    (run : Eval b (.whileLoop walkBody walkMore) h k)
    (remaining : h H_WALK_IDX + (n+1) = h H_NUM_ACCTS) :
    walkEnd b (n+1) (h H_WALK_PTR) = some (k H_WALK_PTR) := by
  induction n generalizing h with
  | zero =>
    cases run with
    | done body _ =>
      obtain ⟨m,l,_,_,eq⟩ := step body
      rw [walkEnd,ite_eq_left ⟨m,l⟩,walkEnd,eq]
    | more body yes rest =>
      rename_i m
      obtain ⟨_,_,count,idx,_⟩ := step body
      change m H_WALK_IDX < m H_NUM_ACCTS at yes
      rw [count,idx] at yes
      omega
  | succ n ih =>
    cases run with
    | done body no =>
      obtain ⟨_,_,count,idx,_⟩ := step body
      apply False.elim
      apply no
      change k H_WALK_IDX < k H_NUM_ACCTS
      omega
    | more body _ rest =>
      obtain ⟨m,l,count,idx,eq⟩ := step body
      rw [walkEnd,ite_eq_left ⟨m,l⟩,← eq]
      exact ih rest (by omega)

private theorem read_ix_sound {cursor k : Heap} (buf : AgaveInputBuffer b W ms os d ix id)
    (endp : cursor H_WALK_PTR = d) (run : Eval b readIxStm cursor k) :
    k H_IX_PTR = d+8 ∧ k H_IX_LEN = ix.size ∧ k H_PROG_ID_PTR = d+8+ix.size := by
  unfold readIxStm at run
  simp only [Smashies.Stm.Stm.all, List.reverse_cons, List.reverse_nil, List.cons_append,
    List.nil_append, List.foldl_cons, List.foldl_nil] at run
  obtain ⟨_,l,run⟩ := splitSeq run
  cases l
  obtain ⟨_,g,run⟩ := splitSeq run
  cases g
  obtain ⟨_,g,run⟩ := splitSeq run
  cases g
  obtain ⟨_,x,y⟩ := splitSeq run
  cases x
  cases y
  refine ⟨?_,?_,?_⟩
  · exact congrArg (· + 8) endp
  · change (readU64LE b (cursor H_WALK_PTR + 0)).toNat = _
    simp only [Nat.add_zero,endp,buf.ix_layout.2.1]
  · change cursor H_WALK_PTR + 8 + (readU64LE b (cursor H_WALK_PTR + 0)).toNat = _
    simp only [Nat.add_zero,endp,buf.ix_layout.2.1]

/-- Soundness of the actual statement tree for successful account walks.
The result uses the input-relative heap projection in WalkEval. -/
theorem stm_eval_sound {h k : Heap} (buf : AgaveInputBuffer b W ms os d ix id)
    (run : Eval b walkAccountsStm h k) :
    Shapes ms ∧ k H_IX_PTR = d+8 ∧ k H_IX_LEN = ix.size ∧ k H_PROG_ID_PTR = d+8+ix.size := by
  unfold walkAccountsStm at run
  simp only [Smashies.Stm.Stm.all, List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil] at run
  obtain ⟨_,store,run⟩ := splitSeq run
  cases store
  obtain ⟨_,guard,run⟩ := splitSeq run
  obtain ⟨maxN,rfl⟩ := splitGuard guard
  change (readU64LE b 0).toNat ≤ MAX_ACCOUNTS at maxN
  obtain ⟨_,i,run⟩ := splitSeq run
  cases i
  obtain ⟨_,p,run⟩ := splitSeq run
  cases p
  obtain ⟨cursor,branch,run⟩ := splitSeq run
  have w : walk b = some (cursor H_WALK_PTR) := by
    simp only [walk,ite_eq_left maxN]
    cases branch with
    | yes pos loop =>
      change 0 < (readU64LE b 0).toNat at pos
      generalize he : (readU64LE b 0).toNat = n
      cases n with
      | zero => omega
      | succ n => exact loop_scan n loop (by change 0 + (n+1) = (readU64LE b 0).toNat; omega)
    | no neg skip =>
      change ¬ 0 < (readU64LE b 0).toNat at neg
      cases skip
      rw [show (readU64LE b 0).toNat = 0 by omega]
      rfl
  obtain ⟨endp,shapes⟩ := walk_non_dup_distinct buf w
  exact ⟨shapes,read_ix_sound buf endp run⟩

/-! Local conservation laws. A crossing moves liabilities in opposite
directions. Neither the two input amounts nor their mints are identified. -/

/-- Private openings of two opposing orders. These are abstract amounts,
    never read from the 256-byte commitments. -/
structure Leg where
  sold : Nat
  received : Nat
  minimum : Nat
  side : Bool
  owner : Pubkey
  recipient : Pubkey

structure Cross (a b : Leg) : Prop where
  opposite : a.side ≠ b.side
  paidA : a.received = b.sold
  paidB : b.received = a.sold
  minimumA : a.minimum ≤ a.received
  minimumB : b.minimum ≤ b.received
  deliveryA : a.recipient = a.owner
  deliveryB : b.recipient = b.owner

def checkCross? (a b : Leg) : Option (PLift (Cross a b)) :=
  if h : a.side ≠ b.side ∧ a.received = b.sold ∧ b.received = a.sold ∧
      a.minimum ≤ a.received ∧ b.minimum ≤ b.received ∧
      a.recipient = a.owner ∧ b.recipient = b.owner then
    some ⟨by obtain ⟨i,j,k,l,m,n,o⟩ := h; exact ⟨i,j,k,l,m,n,o⟩⟩
  else none

theorem cross_of_check {a b : Leg} (h : (checkCross? a b).isSome) : Cross a b :=
  ((checkCross? a b).get h).down

theorem checkCross_complete {a b : Leg} (h : Cross a b) :
    checkCross? a b = some ⟨h⟩ := by
  unfold checkCross?
  rw [dite_eq_left ⟨h.opposite,h.paidA,h.paidB,h.minimumA,h.minimumB,h.deliveryA,h.deliveryB⟩]

theorem checkCross_rejects_same_side {a b : Leg} (same : a.side = b.side) :
    checkCross? a b = none := by simp [checkCross?,same]

theorem checkCross_paid (u v : Pubkey) :
    (checkCross? ⟨10,20,19,false,u,u⟩ ⟨20,10,9,true,v,v⟩).isSome := by
  rw [checkCross_complete ⟨by simp,rfl,rfl,by simp,by simp,rfl,rfl⟩]
  rfl

theorem cow_cross_zero_rug_conservation {a b : Leg} (c : Cross a b) :
    a.side ≠ b.side ∧ a.minimum ≤ b.sold ∧ b.minimum ≤ a.sold ∧
    a.recipient = a.owner ∧ b.recipient = b.owner ∧
    a.received + b.received = a.sold + b.sold := by
  refine ⟨c.opposite,c.paidA ▸ c.minimumA,c.paidB ▸ c.minimumB,c.deliveryA,c.deliveryB,?_⟩
  rw [c.paidA,c.paidB,Nat.add_comm]

/-- A partition is backed once, even though two contingent balances are
issued. Only the chosen side is spendable after resolution. -/
inductive PartitionLife (supply : Nat) : Nat → Nat → Nat → Nat → Option Bool → Prop where
  | init : PartitionLife supply supply 0 0 0 none
  | split {cash h y n q} :
      PartitionLife supply (cash+q) h y n none →
      PartitionLife supply cash (h+q) (y+q) (n+q) none
  | resolve {cash h y n} (winner : Bool) :
      PartitionLife supply cash h y n none → PartitionLife supply cash h y n (some winner)
  | yes {cash h y n q} :
      PartitionLife supply cash (h+q) (y+q) n (some true) →
      PartitionLife supply (cash+q) h y n (some true)
  | no {cash h y n q} :
      PartitionLife supply cash (h+q) y (n+q) (some false) →
      PartitionLife supply (cash+q) h y n (some false)

theorem partition_predecessor {s c h y n : Nat} {w : Option Bool}
    (history : PartitionLife s c h y n w) :
    (c = s ∧ h = 0 ∧ y = 0 ∧ n = 0 ∧ w = none) ∨
    (∃ q, w = none ∧ PartitionLife s (c+q) (h-q) (y-q) (n-q) none) ∨
    (∃ winner, w = some winner ∧ PartitionLife s c h y n none) ∨
    (∃ q, w = some true ∧ PartitionLife s (c-q) (h+q) (y+q) n w) ∨
    (∃ q, w = some false ∧ PartitionLife s (c-q) (h+q) y (n+q) w) := by
  cases history with
  | init => exact .inl ⟨rfl,rfl,rfl,rfl,rfl⟩
  | @split _ _ _ _ q prev => exact .inr (.inl ⟨q,rfl,by simpa using prev⟩)
  | resolve winner prev => exact .inr (.inr (.inl ⟨winner,rfl,prev⟩))
  | @yes _ _ _ _ q prev => exact .inr (.inr (.inr (.inl ⟨q,rfl,by simpa using prev⟩)))
  | @no _ _ _ _ q prev => exact .inr (.inr (.inr (.inr ⟨q,rfl,by simpa using prev⟩)))

theorem partition_split_redeem_conservation {s c h y n : Nat} {w : Option Bool}
    (history : PartitionLife s c h y n w) :
    c + h = s ∧ (w ≠ some false → y = h) ∧ (w ≠ some true → n = h) := by
  induction history with
  | init => simp
  | split _ ih => simp at ih ⊢; omega
  | resolve winner _ ih => simp at ih; cases winner <;> simp [ih]
  | yes _ ih => simp at ih ⊢; omega
  | no _ ih => simp at ih ⊢; omega

/-- The machine checks the wrapped successor slot strictly exceeds the
current slot. This suffices to lift both machine operations to naturals. -/
theorem dca_rollover_conservation {locked slice slot interval : UInt64}
    (positive : slice > 0) (partialFill : slice < locked)
    (later : slot + interval > slot) :
    (locked - slice).toNat + slice.toNat = locked.toNat ∧
    0 < (locked - slice).toNat ∧ (locked - slice).toNat < locked.toNat ∧
    (slot + interval).toNat = slot.toNat + interval.toNat := by
  change 0 < slice.toNat at positive
  change slice.toNat < locked.toNat at partialFill
  change slot.toNat < (slot + interval).toNat at later
  have := interval.toNat_lt
  rw [UInt64.toNat_add] at later ⊢
  rw [UInt64.toNat_sub_of_le locked slice (Nat.le_of_lt partialFill)]
  omega


/-- The floor-rounded output formula used by exchange leaves the pool
product nondecreasing, including when there is a division remainder. -/
theorem amm_swap_product (x y dx : Nat) :
    x*y ≤ (x+dx) * (y - y*dx / (x+dx)) := by
  have h := Nat.div_mul_le_self (y*dx) (x+dx)
  rw [Nat.mul_sub, Nat.add_mul, Nat.mul_comm (x+dx), Nat.mul_comm dx]
  omega

/-- The checked decreases and increases on the two SPL account records
correspond to the same *natural* quantity, including at the u64 boundary. -/
theorem measured_transfer_balanced {src dst afterSrc afterDst q : UInt64}
    (debit : afterSrc ≤ src) (left : src - afterSrc = q)
    (credit : dst ≤ afterDst) (right : afterDst - dst = q) :
    src.toNat = afterSrc.toNat + q.toNat ∧ afterDst.toNat = dst.toNat + q.toNat ∧
    src.toNat + dst.toNat = afterSrc.toNat + afterDst.toNat := by
  have x := congrArg UInt64.toNat left
  have y := congrArg UInt64.toNat right
  rw [UInt64.toNat_sub_of_le _ _ debit] at x
  rw [UInt64.toNat_sub_of_le _ _ credit] at y
  change afterSrc.toNat ≤ src.toNat at debit
  change dst.toNat ≤ afterDst.toNat at credit
  omega

def closedWorld (W : World) (s k : Pubkey) : World := fun p =>
  if p == s then { lamports := 0, data := ByteArray.empty, owner := ByteArray.mk (Array.replicate 32 0), executable := false }
  else if p == k then { W k with lamports := (W k).lamports + (W s).lamports }
  else W p

theorem scratch_close_lamport_balanced (W : World) (s k : Pubkey) (distinct : k ≠ s)
    (ok : (W k).lamports + (W s).lamports ≥ (W k).lamports) :
    let U := closedWorld W s k
    (U s).data.size = 0 ∧ (U s).lamports = 0 ∧
    (U k).lamports.toNat = (W k).lamports.toNat + (W s).lamports.toNat ∧
    ∀ p, p ≠ s → p ≠ k → U p = W p := by
  change (W k).lamports.toNat ≤ ((W k).lamports + (W s).lamports).toNat at ok
  have := (W s).lamports.toNat_lt
  rw [UInt64.toNat_add] at ok
  refine ⟨?_,?_,?_,?_⟩
  · simp [closedWorld]
  · simp [closedWorld]
  · simp [closedWorld,distinct,UInt64.toNat_add]; omega
  · intro p ps pk; simp [closedWorld,ps,pk]

end Smashies.ProgramProofs
