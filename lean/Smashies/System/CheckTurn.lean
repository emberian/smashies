-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.System.ProgramProofs
import Smashies.Protocol.PerpProofs

/-! Replay account snapshots from the LiteSVM harness using the same ledger
and local transition relation as the history proofs. The harness supplies
the census of its test vault and its PDA derived by the Solana SDK. -/
namespace Smashies.CheckTurn
open Smashies.World Smashies.ProgramProofs Smashies.Layout Smashies.Sbpf

def certify (x r y s : Nat) : Option (PLift (Posting x r y s)) :=
  if h : x+s = y+r ∨ x = y ∧ r ≤ s then some ⟨h⟩ else none

theorem certify_iff (x r y s : Nat) :
    (certify x r y s).isSome = true ↔ x+s = y+r ∨ x = y ∧ r ≤ s := by
  unfold certify; split <;> simp_all

theorem certify_incoming (x r n : Nat) : (certify x r (x+n) (r+n)).isSome := by
  rw [certify_iff]; omega

theorem certify_outgoing (x r n : Nat) : (certify (x+n) (r+n) x r).isSome := by
  rw [certify_iff]; omega

theorem certify_donation (x r n : Nat) : (certify x r x (r+n)).isSome := by
  rw [certify_iff]; omega

theorem certify_refuses_unbacked {x r y s : Nat} (h : x+s < y+r) :
    certify x r y s = none := by
  simp only [certify]; split <;> first | omega | rfl

theorem certify_refuses_wrong_delta {x r y s : Nat} (changed : x ≠ y) (h : x+s ≠ y+r) :
    certify x r y s = none := by
  simp [certify,changed,h]

theorem certified_backing {x y r s : Nat}
    (accepted : (certify x r y s).isSome) (prior : x ≤ r) : y ≤ s :=
  ((certify x r y s).get accepted).down.backed prior

/-- Accounts absent from a snapshot are empty on both sides. -/
def project (keys : List Pubkey) (W : World) : World := fun k =>
  if k ∈ keys then W k else default

def writable (id : Pubkey) (keys : List Pubkey) (W U : World) : Bool :=
  keys.all fun k => decide (record id (U k) = record id (W k) ∨ tag (record id (W k)) ∈ mutableTags)

theorem writable_sound {id : Pubkey} {keys : List Pubkey} {W U : World}
    (ok : writable id keys W U) : WritableChange id (project keys W) (project keys U) := by
  intro k h
  by_cases hk : k ∈ keys
  · simp only [project, ite_eq_left hk] at h ⊢
    exact (of_decide_eq_true (List.all_eq_true.mp ok k hk)).resolve_left h
  · simp [project, hk] at h


def postingCheck (id : Pubkey) (derive : Derive) (a : Asset) (keys : List Pubkey)
    (W U : World) : Bool :=
  (certify (readBook id W a keys) (vault_spl_reserve id derive a W)
    (readBook id U a keys) (vault_spl_reserve id derive a U)).isSome

/-- Check both external legs in the account census. Compare natural
    amounts so a wrapped difference cannot represent a valid transfer. -/
def dexDeltas (id : Pubkey) (derive : Derive) (v : Pubkey) (keys : List Pubkey)
    (W U : World) (side : Bool) (sold received : Nat) : Bool :=
  let x : Asset := ⟨v,side⟩
  let y : Asset := ⟨v,!side⟩
  let debt := fun w a => readBook id w a keys
  let reserve := fun w a => vault_spl_reserve id derive a w
  decide (0 < sold ∧ 0 < received ∧
    debt U x + sold = debt W x ∧ reserve U x + sold = reserve W x ∧
    debt U y = debt W y + received ∧ reserve U y = reserve W y + received)

theorem dexDeltas_posting {id v : Pubkey} {derive : Derive} {keys : List Pubkey}
    {W U : World} {side : Bool} {sold received : Nat}
    (ok : dexDeltas id derive v keys W U side sold received) :
    ∀ second, let a : Asset := ⟨v,second⟩
      Posting (readBook id W a keys) (vault_spl_reserve id derive a W)
        (readBook id U a keys) (vault_spl_reserve id derive a U) ∧
      readBook id W a keys ≠ readBook id U a keys := by
  simp only [dexDeltas, decide_eq_true_eq] at ok
  intro second
  cases side <;> cases second <;> simp only [Posting, Bool.not_true, Bool.not_false] at * <;> omega

/-- Evidence needed from the account snapshot reader for each committed
call. Both sides can use the union of the live keys. -/
def Checked (id : Pubkey) (derive : Derive) (hist : List (World × World)) : Prop :=
  ∀ e ∈ hist, ∃ keys, Census id e.1 keys ∧ Census id e.2 keys ∧
    writable id keys e.1 e.2 ∧ ∀ a, postingCheck id derive a keys e.1 e.2

theorem checked_refines {id : Pubkey} {derive : Derive} {hist : List (World × World)}
    (ok : Checked id derive hist) : Posts id derive hist ∧ WritesOnly id hist := by
  constructor
  · intro e he ks prior
    obtain ⟨ls,old,new,_,ps⟩ := ok e he
    refine ⟨ls,new,fun a => ?_⟩
    rw [census_book a prior old]
    exact ((certify _ _ _ _).get (ps a)).down
  · intro e he k changed
    obtain ⟨ls,old,new,wr,_⟩ := ok e he
    by_cases hk : k ∈ ls
    · have h := writable_sound wr k
      simp only [project, ite_eq_left hk] at h
      exact h changed
    · have eq : record id (e.1 k) = ByteArray.empty := Classical.byContradiction (fun n => hk (old.2 k n))
      have eq' : record id (e.2 k) = ByteArray.empty := Classical.byContradiction (fun n => hk (new.2 k n))
      exact False.elim (changed (eq'.trans eq.symm))

/-- Conditional link to the history theorem for mint A. The opening of
    the shielded book and the complete census are explicit premises. -/
theorem checked_perp_payout {id v : Pubkey} {derive : Derive} {hist : List (World × World)}
    {code : Slots} {ro : ByteArray} {t : Nat} {W : World} {keys : List Pubkey}
    (life : Life id code ro derive (protectedToken id derive) hist t W)
    (ok : Checked id derive hist) (complete : Census id W keys)
    (x : ShieldedBook) (opening : x.total = readBook id W ⟨v,false⟩ keys)
    (reserved C G : Nat) (pnl : Int) (backed : reserved ≤ x.perps) (locked : C + G ≤ reserved) :
    let out := x.payPerp (Perp.traderEquity C G pnl)
    out.total ≤ vault_spl_reserve id derive ⟨v,false⟩ W ∧ reserved - (C+G) ≤ out.perps := by
  obtain ⟨ks,census,safe⟩ := life_per_mint_solvency (checked_refines ok).1 life
  obtain ⟨balanced,remaining,_⟩ := perp_settlement_backed x reserved C G pnl backed locked
  refine ⟨?_,remaining⟩
  rw [balanced,opening,census_book _ complete census]
  exact safe _

/-- A successful local settlement witness, the corresponding pre-state
    book openings and a checked history suffice to cover its exact cash
    output. No extraction of that witness from the receipt is assumed here. -/
theorem checked_perp_witness {id v : Pubkey} {derive : Derive} {hist : List (World × World)}
    {code : Slots} {ro : ByteArray} {t : Nat} {W : World} {keys : List Pubkey}
    (life : Life id code ro derive (protectedToken id derive) hist t W)
    (ok : Checked id derive hist) (complete : Census id W keys)
    (x : ShieldedBook) (opening : x.total = readBook id W ⟨v,false⟩ keys)
    {s : Spliff.SpliffStatement} {w : Spliff.Witness}
    (valid : Spliff.checkWitness s w)
    (act : s.action = SpliffAbi.ACT_PERP_SETTLE ∨ s.action = SpliffAbi.ACT_PERP_EXPIRE)
    (cash : s.branch = 0)
    (market : x.perps = (Perp.PerpMarketState.read w.reserves 0).lpTotal) :
    let new := Perp.PerpMarketState.read w.reserves 80
    let out := x.payPerp w.out0.value
    out.total ≤ vault_spl_reserve id derive ⟨v,false⟩ W ∧ out.perps = new.lpTotal ∧
    new.reservedCap ≤ out.perps ∧ w.out0.pk = w.context.extract 160 192 := by
  intro new out
  obtain ⟨ks,census,safe⟩ := life_per_mint_solvency (checked_refines ok).1 life
  obtain ⟨_,_,pk,_,balance,_,backed⟩ := Perp.witness_cash_payout valid act cash
  have paid : new.lpTotal + w.out0.value = x.perps := balance.trans market.symm
  have funded : w.out0.value ≤ x.perps := by omega
  have exactCash : out.perps = new.lpTotal := by
    change x.perps - w.out0.value = new.lpTotal
    omega
  refine ⟨?_,exactCash,exactCash.symm ▸ backed,pk⟩
  unfold out
  rw [perp_cash_conserves x _ funded,opening,census_book _ complete census]
  exact safe _

theorem checked_elf_life {fs : List Code} {ro elf : ByteArray}
    (built : assembleChecked fs ro = .ok elf) :
    ∃ img : LoadedElf, parseSbpfV3Elf elf = .ok img ∧ img.entryPc = 0 ∧
      img.rodata = padZeroBytes ((8 - ro.size % 8) % 8) ro ∧
      decodeSlots img.text = .ok (assembleSlots fs) ∧
      ∀ {id : Pubkey} {derive : Derive} {hist : List (World × World)} {t : Nat} {W : World},
        Life id (assembleSlots fs) img.rodata derive
          (protectedToken id derive) hist t W →
        Checked id derive hist →
        (∀ keys, Census id W keys → ∀ a,
          readBook id W a keys ≤ vault_spl_reserve id derive a W) ∧
        (∀ k, ∀ e ∈ hist, Spent id e.2 k → Spent id W k) ∧
        ∀ k, hist.Pairwise (fun later earlier => Burns id k earlier → ¬ Burns id k later) := by
  obtain ⟨img,parse,entry,roeq,decode⟩ := (assemble_checked_sound
    (fs := fs) (ro := ro) built).2.2
  refine ⟨img,parse,entry,roeq,decode,?_⟩
  intro id derive hist t W life checked
  obtain ⟨posts,writes⟩ := checked_refines checked
  refine ⟨?_,nullifier_spent_irreversible writes life,nullifier_once writes life⟩
  obtain ⟨keys,valid,safe⟩ := life_per_mint_solvency posts life
  intro ls complete a
  rw [census_book a complete valid]
  exact safe a

/-- Specialize the conditional history result to the image returned by the
production emitter. The checker discharges the accounting and write-set
obligations for supplied snapshots. A proof that every accepted instruction
passes these checks is a separate machine refinement obligation. -/
theorem checked_program_life {elf : ByteArray} (built : Smashies.Program.build = .ok elf) :
    ∃ img : LoadedElf, parseSbpfV3Elf elf = .ok img ∧ img.entryPc = 0 ∧
      img.rodata = padZeroBytes ((8 - SpliffPages.rodata.size % 8) % 8) SpliffPages.rodata ∧
      decodeSlots img.text = .ok (assembleSlots Smashies.Program.functions) ∧
      ∀ {id : Pubkey} {derive : Derive} {hist : List (World × World)} {t : Nat} {W : World},
        Life id (assembleSlots Smashies.Program.functions) img.rodata derive
          (protectedToken id derive) hist t W →
        Checked id derive hist →
        (∀ keys, Census id W keys → ∀ a,
          readBook id W a keys ≤ vault_spl_reserve id derive a W) ∧
        (∀ k, ∀ e ∈ hist, Spent id e.2 k → Spent id W k) ∧
        ∀ k, hist.Pairwise (fun later earlier => Burns id k earlier → ¬ Burns id k later) :=
  checked_elf_life (fs := Smashies.Program.functions) (ro := SpliffPages.rodata) built

/- A concrete successful checked assembly, actual VM turn, and checked
   history. This example exercises the loader with a padded data segment.
   The large deployment is checked independently by the emitter. -/
private def tinyCode : List Code := [.ops []]
private def tinyData := ByteArray.mk #[1,2,3]
private def tinyImage := writeSbpfV3Elf (ByteArray.mk #[0x95,0,0,0,0,0,0,0]) tinyData
private def emptyWorld : World := fun _ => ⟨0,.empty,.empty,false⟩
private def testHost : HostEnv := ⟨Smashies.sha256,0,0,fun _ _ => default,6960,
  0x3ff0000000000000,fun _ _ _ _ _ _ => none⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem tiny_checked : assembleChecked tinyCode tinyData = .ok tinyImage := by
  have ok : (assembleChecked tinyCode tinyData).toOption = some tinyImage := by decide +kernel
  cases h : assembleChecked tinyCode tinyData <;> simp [h, Except.toOption] at ok ⊢
  exact ok

theorem checked_elf_life_example :
    ∃ img, parseSbpfV3Elf tinyImage = .ok img ∧ img.entryPc = 0 ∧
      img.rodata = ByteArray.mk #[1,2,3,0,0,0,0,0] ∧
      decodeSlots img.text = .ok #[some .exit] ∧
      ∀ keys, Census testProgramId emptyWorld keys → ∀ a,
        readBook testProgramId emptyWorld a keys ≤
          vault_spl_reserve testProgramId testHost.findPda a emptyWorld := by
  obtain ⟨img,parsed,entry,ro,decoded,applyLife⟩ := checked_elf_life tiny_checked
  have slots : assembleSlots tinyCode = #[some .exit] := by decide +kernel
  rw [slots] at decoded applyLife
  have life : Life testProgramId #[some .exit] img.rodata testHost.findPda
      (protectedToken testProgramId testHost.findPda) [(emptyWorld,emptyWorld)] 0 emptyWorld :=
    .ran (.deployed (s := 0) (fun _ _ => .inl rfl)) (Nat.le_refl 0) (exitTurn _ _ testHost)
  have valid : Census testProgramId emptyWorld [] :=
    ⟨.nil,fun _ h => False.elim (h rfl)⟩
  have ok : Checked testProgramId testHost.findPda [(emptyWorld,emptyWorld)] := by
    intro e he
    obtain rfl := List.mem_singleton.mp he
    refine ⟨[],valid,valid,rfl,fun a => ?_⟩
    exact (certify_iff _ _ _ _).mpr (.inr ⟨rfl,Nat.le_refl _⟩)
  exact ⟨img,parsed,entry,ro.trans (by decide +kernel),decoded,(applyLife life ok).1⟩

/-- Inspect only public lease and market fields. A consumed lease cannot
    be reset, transferred to a different beneficiary or silently deleted. -/
def perpRecords (id v : Pubkey) (keys : List Pubkey) (old post : World) : Bool := Id.run do
  let prev := record id (old v)
  let vault := record id (post v)
  let market := vault.extract V_PERP (V_PERP+32)
  let blank := ByteArray.mk (Array.replicate 32 0)
  if prev.size == VAULT_DATA_LEN then
    let registered := prev.extract V_PERP (V_PERP+32)
    if registered != blank && registered != market then return false
  if market != blank then
    let data := record id (post market)
    if data.size == PUBLIC_PERP_LEN then
      let state := Perp.PerpMarketState.read (data.extract P_AGGREGATES PUBLIC_PERP_LEN ++ blank) 0
      if readU64LE data P_PUBLIC != 1 || state.reservedCap > state.lpTotal ||
          Perp.perpStateCommit v state != data.extract VENUE_STATE PERP_LEN then return false
    else if data.size != PERP_LEN then return false
    if !keys.contains market || tag data != MAGIC_PERP ||
        data.extract 8 VENUE_STATE != v || data.extract VENUE_STATE PERP_LEN == blank then return false
  for k in keys do
    let a := record id (old k)
    let b := record id (post k)
    if tag a == MAGIC_PERP || tag b == MAGIC_PERP then
      if market == blank || k != market then return false
      if tag a == MAGIC_PERP && a.size != b.size then return false
    if tag a != MAGIC_LEASE && tag b != MAGIC_LEASE then continue
    if b.size != LEASE_LEN || tag b != MAGIC_LEASE || market == blank ||
        b.extract L_VAULT L_MARKET != v || b.extract L_MARKET L_ID != market ||
        b.extract L_ID L_POSITION != k || b.extract L_POSITION L_BENEFICIARY == blank ||
        b.extract L_BENEFICIARY L_MATURITY == blank || readU64LE b L_MATURITY == 0 then return false
    let status := readU64LE b L_STATUS
    if status != 1 && status != 2 then return false
    if a == b then continue
    if a.isEmpty then
      if status != 1 then return false
    else
      if a.size != LEASE_LEN || readU64LE a L_STATUS != 1 ||
          a.extract 0 L_POSITION != b.extract 0 L_POSITION ||
          a.extract L_BENEFICIARY L_MATURITY != b.extract L_BENEFICIARY L_MATURITY then return false
      if status == 2 then
        if a.extract 0 L_STATUS != b.extract 0 L_STATUS then return false
      else if readU64LE b L_MATURITY < readU64LE a L_MATURITY ||
          a.extract L_POSITION L_BENEFICIARY == b.extract L_POSITION L_BENEFICIARY then return false
  return true

private def account (bytes : ByteArray) (i : Nat) : Except String (AccountState × Nat) := do
  if i + 49 > bytes.size then throw "truncated account"
  let endPos := i + 49 + (readU64LE bytes (i+41)).toNat
  if endPos > bytes.size then throw "truncated data"
  return (⟨readU64LE bytes (i+32), bytes.extract (i+49) endPos, bytes.extract i (i+32),
    bytes.get! (i+40) != 0⟩, endPos)

/-- One test-vault snapshot, supplied as id, vault, authority, count, then
key and two records per entry. Each record has owner, lamports, executable,
data length and raw data. -/
def check (bytes : ByteArray) (fill : Option (Bool × Nat × Nat) := none) : Except String Unit := do
  if bytes.size < 104 then throw "truncated snapshot"
  let id := bytes.extract 0 32
  let v := bytes.extract 32 64
  let auth := bytes.extract 64 96
  let count := (readU64LE bytes 96).toNat
  let mut cursor := 104
  let mut keys := []
  let mut old : World := fun _ => default
  let mut post : World := fun _ => default
  for _ in [:count] do
    let k := bytes.extract cursor (cursor+32)
    if k ∈ keys then throw "duplicate key in census"
    let (x, p) ← account bytes (cursor+32)
    let (y, q) ← account bytes p
    old := fun t => if t == k then x else old t
    post := fun t => if t == k then y else post t
    keys := k :: keys
    cursor := q
  if cursor != bytes.size || !keys.contains v then throw "invalid census"
  if !writable id keys old post then throw "immutable account changed"
  let vault := record id (post v)
  if tag vault != MAGIC_VAULT_U64 || vault.size != VAULT_DATA_LEN ||
      sliceBytes vault V_OFF_AUTHORITY 32 != auth then throw "incorrect vault binding"
  if !perpRecords id v keys old post then throw "invalid perps record transition"
  let derive : Derive := fun seeds program =>
    if seeds == ["smash-va".toUTF8,v] && program == id then (auth, 0) else default
  if let some (side,sold,received) := fill then
    unless dexDeltas id derive v keys old post side sold received do throw "incorrect external deltas"
  for second in [false,true] do
    let a : Asset := ⟨v,second⟩
    let x := readBook id old a keys
    let y := readBook id post a keys
    let r := vault_spl_reserve id derive a old
    let s := vault_spl_reserve id derive a post
    if !postingCheck id derive a keys old post || x > r || y > s then
      throw s!"invalid posting for mint {a.idx}: {repr x} ({r}) → {repr y} ({s})"

end Smashies.CheckTurn
