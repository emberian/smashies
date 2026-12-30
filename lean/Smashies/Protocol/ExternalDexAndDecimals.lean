-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.System.ProgramProofs
import Smashies.System.FinancialCoalgebra
import Smashies.System.ChainedProtocolLife

/-!
The general model below permits solver rebates and aggregate netting.
Mini.fillExternalDex enforces exact deltas for one order. Its receipt
also binds the router, decimals, raw quote and expiry. CheckTurn.dexDeltas
replays both ledger legs on measured snapshots.
-/
namespace Smashies.ExternalDexAndDecimals

open World Sbpf Layout SpliffAbi Spliff ProgramProofs Coalgebra

structure DecimalPair where
  decA : Nat
  decB : Nat
  supported : decA ≤ 18 ∧ decB ≤ 18
  gap : max decA decB - min decA decB ≤ 12

def scaleA (dA dB : Nat) := 10 ^ (dB - min dA dB)
def scaleB (dA dB : Nat) := 10 ^ (dA - min dA dB)

theorem decimal_scale_coprime_and_exact_ratio (d : DecimalPair) (valA priceE6 valB : Nat) :
    let a := scaleA d.decA d.decB
    let b := scaleB d.decA d.decB
    Nat.gcd a b = 1 ∧ max a b ≤ 10^12 ∧ 10^12 < 2^40 ∧
      (valA * priceE6 * 10^d.decB = valB * 10^6 * 10^d.decA ↔
       valA * priceE6 * a = valB * 10^6 * b) := by
  dsimp [scaleA, scaleB]
  have gap := d.gap
  have pow (i : Nat) (h : i ≤ 12) : 10^i ≤ 10^12 := Nat.pow_le_pow_right (by decide) h
  refine ⟨?_, Nat.max_le.mpr ⟨pow _ (by omega), pow _ (by omega)⟩, by decide, ?_⟩
  · rcases Nat.le_total d.decA d.decB with h | h
    · rw [Nat.min_eq_left h, Nat.sub_self, Nat.pow_zero, Nat.gcd_one_right]
    · rw [Nat.min_eq_right h, Nat.sub_self, Nat.pow_zero, Nat.gcd_one_left]
  · let k := min d.decA d.decB
    have splitPow (n : Nat) (hn : k ≤ n) : 10^n = 10^(n-k) * 10^k := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hn]
    rw [splitPow d.decB (Nat.min_le_right _ _), splitPow d.decA (Nat.min_le_left _ _),
        ← Nat.mul_assoc, ← Nat.mul_assoc (valB * 1000000)]
    exact ⟨Nat.mul_right_cancel (Nat.pow_pos (by decide)), fun h => congrArg (· * 10^k) h⟩

/-- Compare the two legs in the same units, including inverse trades.
The common factor in Policy.slippage cancels before machine arithmetic. -/
def valueA (d : DecimalPair) (a p : Nat) := a * p * scaleA d.decA d.decB
def valueB (d : DecimalPair) (b : Nat) := b * 1000000 * scaleB d.decA d.decB

theorem normalized_slippage (offered paid bps : Nat) :
    Policy.slippage 1000000 offered paid bps = true ↔
      bps ≤ 10000 ∧ offered * (10000 - bps) ≤ paid * 10000 := by
  simp only [Policy.slippage, Bool.and_eq_true, decide_eq_true_eq]
  rw [Nat.mul_right_comm offered 1000000, Nat.mul_right_comm paid 1000000]
  omega

def wsolUsdc : DecimalPair := ⟨9,6,by decide,by decide⟩

theorem wsol_usdc_9_6_canonical_lots_and_slippage_no_overflow
    (a b priceE6 bps : Nat) (ha : a < 2^64) (hb : b < 2^64) (hp : priceE6 < 2^40) :
    scaleA 9 6 = 1 ∧ scaleB 9 6 = 1000 ∧
    (valueA wsolUsdc (10^9) 165000000 = valueB wsolUsdc b ↔ b = 165 * 10^6) ∧
    (Policy.slippage 1000000 (valueA wsolUsdc a priceE6) (valueB wsolUsdc b) bps = true ↔
      bps ≤ 10000 ∧ a * priceE6 * 10^6 * (10000 - bps) ≤ b * 10^6 * 10^9 * 10000) ∧
    valueA wsolUsdc a priceE6 * 10000 < 2^128 ∧ valueB wsolUsdc b * 10000 < 2^128 := by
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · change 165000000000000000 = b * 1000000 * 1000 ↔ _
    omega
  · rw [normalized_slippage]
    change (bps ≤ 10000 ∧ a * priceE6 * 1 * _ ≤ b * 1000000 * 1000 * _) ↔ _
    rw [Nat.mul_one, Nat.mul_right_comm (a * priceE6) (10^6)]
    omega
  · change a * priceE6 * 1 * 10000 < _
    have := Nat.mul_lt_mul_of_lt_of_lt ha hp
    omega
  · change b * 1000000 * 1000 * 10000 < _
    omega

abbrev MAX_STAGING_SLOTS := Layout.MAX_STAGING_SLOTS

def validStagingObservation (stmtSlot clockSlot maxSkew : Nat)
    (pubTs nowTs maxAgeSec : Int) : Bool :=
  decide (stmtSlot ≤ clockSlot ∧ clockSlot ≤ stmtSlot + maxSkew ∧
    0 ≤ nowTs - pubTs ∧ nowTs - pubTs ≤ maxAgeSec)

theorem staging_window_exact (s t : Nat) (pub now : Int) :
    validStagingObservation s t MAX_STAGING_SLOTS pub now 30 = true ↔
    s ≤ t ∧ t ≤ s + 20 ∧ pub ≤ now ∧ now ≤ pub + 30 := by
  unfold validStagingObservation MAX_STAGING_SLOTS Layout.MAX_STAGING_SLOTS
  rw [decide_eq_true_eq]
  omega

/-- For a fixed authenticated price and confidence, every staging slot
passes the time gate if the entire pipeline fits both clocks. -/
theorem staging_window_admits_multislot_25tx_pipeline (s delta : Nat)
    (slot : Fin 25 → Nat) (pub : Int) (now : Fin 25 → Int)
    (fits : delta ≤ MAX_STAGING_SLOTS)
    (span : ∀ i, s ≤ slot i ∧ slot i ≤ s + delta)
    (age : ∀ i, pub ≤ now i ∧ now i ≤ pub + 30) :
    ∀ i, validStagingObservation s (slot i) MAX_STAGING_SLOTS pub (now i) 30 = true := by
  intro i
  exact (staging_window_exact ..).mpr
    ⟨(span i).1, Nat.le_trans (span i).2 (Nat.add_le_add_left fits s), age i⟩


structure Venue where
  id : Pubkey
  derive : Derive
  vault : Pubkey
  decimals : DecimalPair
  associatedTokenProgram : Pubkey

abbrev Venue.asset (v : Venue) (side : Bool) : Asset := ⟨v.vault, side⟩
abbrev Venue.reserve (v : Venue) (W : World) (side : Bool) :=
  vault_spl_reserve v.id v.derive (v.asset side) W
abbrev Venue.debt (v : Venue) (W : World) (side : Bool) :=
  liability (record v.id (W v.vault)) (v.asset side)

structure ExternalDexFillSpec where
  order : Pubkey
  scratch : Pubkey
  receipt : Pubkey
  solver : Pubkey
  sell : Bool
  s : SpliffStatement
  w : Witness
  clockSlot : Nat
  pubTs : Int
  nowTs : Int

abbrev spentKey (v : Venue) (nf : ByteArray) :=
  (v.derive ["spent".toUTF8,v.vault,nf] v.id).1

abbrev legValue (d : DecimalPair) (second : Bool) (qty p : Nat) :=
  if second then valueB d qty else valueA d qty p

theorem normalized_fill_limits (d : DecimalPair) (side : Bool) (sold received price bps : Nat) :
    Policy.slippage 1000000 (legValue d side sold price)
      (legValue d (!side) received price) bps = true ↔
    bps ≤ 10000 ∧
      (if side then
        sold * 1000000 * scaleB d.decA d.decB * (10000-bps) ≤
          received * price * scaleA d.decA d.decB * 10000
       else
        sold * price * scaleA d.decA d.decB * (10000-bps) ≤
          received * 1000000 * scaleB d.decA d.decB * 10000) := by
  rw [normalized_slippage]
  cases side <;> rfl

/-- The external witness replaces the funded pool tail. It binds amounts,
direction and scales through the order and the public vault configuration. -/
structure OrderOpening (v : Venue) (f : ExternalDexFillSpec) (W : World) : Prop where
  statement : f.s.valid
  action : f.s.action = ACT_FILL_ORDER
  side : f.s.asset = f.sell.toNat
  pool : f.w.pool = v.id ++ v.vault
  context : f.w.context = f.order ++ sliceBytes (record v.id (W f.order)) O_ESCROW 48 ++
    sha256 (f.w.lot f.s.asset)
  domain : f.s.domain = sha256 (frame #[f.w.pool, f.w.context])
  policy : f.s.policyCommit = f.w.terms.commit f.w.opening
  covenants : f.w.covenantsOK f.s
  left : f.w.left.valid f.w.domain f.s.anchor f.w.covenants.1
  right : f.w.right.valid f.w.domain f.s.anchor f.w.covenants.2
  nf0 : f.s.nf0 = f.w.left.nf f.w.domain
  nf1 : f.s.nf1 = f.w.right.nf f.w.domain
  escrow : sliceBytes (record v.id (W f.order)) O_ESCROW 32 = f.w.left.note.cm f.w.domain
  inputs : f.w.left.note.asset = f.s.asset ∧ f.w.right.note.value = 0 ∧ f.w.right.note.salt ≠ zero32
  outputs : f.w.out0.valid ∧ f.w.out1.valid
  cm0 : f.s.cm0 = f.w.out0.cm f.w.domain
  cm1 : f.s.cm1 = f.w.out1.cm f.w.domain
  delivery : f.w.out0.pk = f.w.terms.inbox ∧ f.w.out0.asset = 1 - f.s.asset ∧
    f.w.out0.value = f.w.received
  change : f.w.out1.asset = f.s.asset ∧ f.w.out1.value + f.w.sold = f.w.left.note.value
  schedule : f.w.orderState ∧ f.w.earliest ≤ f.s.slot ∧ 0 < f.w.sold ∧
    (if f.w.terms.kind = 2 then f.w.sold = f.w.terms.slice ∧
      f.w.left.note.value % f.w.sold = 0 ∧
      f.s.branch = (if f.w.out1.value > 0 then 128 else 0)
     else f.w.sold = f.w.terms.locked ∧ f.s.branch ≤ 1 ∧ f.w.out1.value = 0)
  cadence : f.w.terms.kind = 2 → 0 < getLE (record v.id (W f.order)) O_GENERATION 8 →
    getLE (record v.id (W f.order)) O_LAST_SLOT 8 + f.w.terms.interval ≤ f.w.earliest
  limits : f.w.terms.permits (f.s.branch % 128) f.s.priceE6 f.s.confE6 f.s.slot ∧
    f.clockSlot ≤ f.w.terms.expiry ∧ f.w.terms.minOut ≤ f.w.received ∧
    Policy.slippage 1000000 (legValue v.decimals f.sell f.w.sold f.s.priceE6)
      (legValue v.decimals (!f.sell) f.w.received f.s.priceE6) f.w.terms.slipBps

/-- All router code runs between released and returned. No vault signing
authority is delegated. Fronting the input corresponds to a zero release. -/
structure UntrustedDexCpi (v : Venue) (f : ExternalDexFillSpec)
    (W released returned : World) : Prop where
  records : ∀ k, record v.id (released k) = record v.id (W k)
  release : v.reserve released f.sell ≤ v.reserve W f.sell ∧
    v.reserve W f.sell ≤ v.reserve released f.sell + f.w.sold
  buy : v.reserve released (!f.sell) = v.reserve W (!f.sell)
  router : Foreign v.id (protectedToken v.id v.derive) released returned

structure DexState where
  world : World
  book : Bool → ShieldedBook

def Backed (v : Venue) (x : DexState) : Prop :=
  ∀ m, (x.book m).total = v.debt x.world m ∧ v.debt x.world m ≤ v.reserve x.world m

structure Burn (v : Venue) (W U : World) (nf : ByteArray) : Prop where
  fresh : ProgramProofs.tag (record v.id (W (spentKey v nf))) = 0
  spent : Spent v.id U (spentKey v nf)
  bound : sliceBytes (record v.id (U (spentKey v nf))) N_OFF_NULLIFIER 32 = nf

def frontier (b : ByteArray) : List Tree.Quad :=
  (List.range SPLIFF_TREE_DEPTH).map fun i =>
    let p := V_FRONTIER + 128*i
    ⟨sliceBytes b p 32, sliceBytes b (p+32) 32, sliceBytes b (p+64) 32, sliceBytes b (p+96) 32⟩

/-- Each path level occupies four 32-byte children in the vault record. -/
theorem frontier_level_layout (b : ByteArray) (i : Nat) (hi : i < SPLIFF_TREE_DEPTH) :
    let base := V_FRONTIER + 128*i
    (frontier b)[i]? = some ⟨b.extract base (base+32),b.extract (base+32) (base+64),
      b.extract (base+64) (base+96),b.extract (base+96) (base+128)⟩ := by
  intro base
  rw [List.getElem?_eq_getElem (by simpa [frontier] using hi)]
  simp only [frontier,List.getElem_map,List.getElem_range,sliceBytes,base,Nat.add_assoc]

/-- The highest quad ends exactly where the root history begins. -/
theorem frontier_history_boundary (b : ByteArray) :
    let last := SPLIFF_TREE_DEPTH - 1
    let p := V_FRONTIER + 128*last
    p + 128 = V_HISTORY ∧
    (frontier b)[last]? = some ⟨b.extract p (p+32),b.extract (p+32) (p+64),
      b.extract (p+64) (p+96),b.extract (p+96) V_HISTORY⟩ ∧
    (frontier b)[SPLIFF_TREE_DEPTH]? = none := by
  intro last p
  have boundary : p + 128 = V_HISTORY := by decide +revert
  refine ⟨boundary, ?_, List.getElem?_eq_none (by simp [frontier])⟩
  rw [← boundary]
  exact frontier_level_layout b _ (by decide +revert)

structure Append (s : SpliffStatement) (old new : ByteArray) : Prop where
  anchored : ∃ i, i < SPLIFF_ROOT_HISTORY ∧ s.anchor = sliceBytes old (V_HISTORY + 32*i) 32
  count : getLE new V_OFF_LEAF_COUNT 8 = getLE old V_OFF_LEAF_COUNT 8 + 2
  pair : Tree.appendPairPure (frontier old) (getLE old V_OFF_LEAF_COUNT 8 % 17179869184) s.cm0 s.cm1 =
    some (sliceBytes new V_OFF_MERKLE_ROOT 32, frontier new)
  history : sliceBytes new (V_HISTORY + 32*((getLE new V_OFF_LEAF_COUNT 8 / 2) %
    SPLIFF_ROOT_HISTORY)) 32 = sliceBytes new V_OFF_MERKLE_ROOT 32

structure OrderUpdate (v : Venue) (f : ExternalDexFillSpec) (old new : ByteArray) : Prop where
  active : ProgramProofs.tag old = MAGIC_ORDER_U64 ∧ old.size = ORDER_DATA_LEN ∧
    getLE old O_OFF_STATUS 8 = ORDER_STATUS_ACTIVE
  bound : sliceBytes old O_OFF_VAULT 32 = v.vault ∧ sliceBytes old O_ID 32 = f.order ∧
    sliceBytes old O_OFF_POLICY_ROOT 32 = f.s.policyCommit
  preserve : ProgramProofs.tag new = MAGIC_ORDER_U64 ∧ new.size = ORDER_DATA_LEN ∧
    sliceBytes new O_OFF_VAULT 96 = sliceBytes old O_OFF_VAULT 96
  generation : getLE new O_GENERATION 8 = getLE old O_GENERATION 8 + 1
  time : getLE new O_LAST_SLOT 8 = f.clockSlot
  finish : if f.s.branch = 128 then getLE new O_OFF_STATUS 8 = ORDER_STATUS_ACTIVE ∧
    sliceBytes new O_ESCROW 32 = f.s.cm1 else getLE new O_OFF_STATUS 8 = ORDER_STATUS_SMASHED

def SolverCredit (v : Venue) (owner : Pubkey) (before after : World)
    (side : Bool) (amount : Nat) : Prop :=
  let vault := record v.id (before v.vault)
  let mint := sliceBytes vault (if side then V_MINT_B else V_MINT_A) 32
  let k := (v.derive [owner,tokenKey,mint] v.associatedTokenProgram).1
  owner.size = 32 ∧ mint.size = 32 ∧ tokenProfile (before k) ∧ tokenProfile (after k) ∧
  sliceBytes (before k).data 0 64 = mint ++ owner ∧
  sliceBytes (after k).data 0 64 = mint ++ owner ∧
  (readU64LE (after k).data SPL_OFF_AMOUNT).toNat =
    (readU64LE (before k).data SPL_OFF_AMOUNT).toNat + amount

/-- A committed transition. The caller performs all guards atomically.
For exact Posting, return any unused input and price improvement to
the solver. Retention is represented by a subsequent donation. -/
structure SettlementEffects (v : Venue) (f : ExternalDexFillSpec)
    (x : DexState) (released returned : World) (y : DexState) : Prop where
  opened : OrderOpening v f x.world
  time : validStagingObservation f.s.slot f.clockSlot MAX_STAGING_SLOTS f.pubTs f.nowTs 30
  ready : Settled v.id (x.world,y.world) f.receipt
  statement : receiptStmt v.id (x.world,y.world) f.receipt = f.s.encode
  digest : sliceBytes (record v.id (x.world f.receipt)) RC_DIGEST 32 = sha256 f.s.encode
  page : ProgramProofs.tag (record v.id (x.world f.scratch)) = MAGIC_SCRATCH_U64 ∧
    readU64LE (record v.id (x.world f.scratch)) PAGE_SEALED = 2 ∧
    sliceBytes (record v.id (x.world f.receipt)) RC_SCRATCH 32 = f.scratch ∧
    sliceBytes (record v.id (x.world f.receipt)) RC_PROOF_HASH 32 =
      sliceBytes (record v.id (x.world f.scratch)) PAGE_HASH 32
  close : (y.world f.receipt).isEmpty ∧ (y.world f.scratch).isEmpty
  active : OrderUpdate v f (record v.id (x.world f.order)) (record v.id (y.world f.order))
  burn0 : Burn v x.world y.world f.s.nf0
  burn1 : Burn v x.world y.world f.s.nf1
  vault : ProgramProofs.tag (record v.id (x.world v.vault)) = MAGIC_VAULT_U64 ∧
    (record v.id (x.world v.vault)).size = VAULT_DATA_LEN ∧
    ProgramProofs.tag (record v.id (y.world v.vault)) = MAGIC_VAULT_U64 ∧
    (record v.id (y.world v.vault)).size = VAULT_DATA_LEN
  pins : sliceBytes (record v.id (y.world v.vault)) 8 96 =
      sliceBytes (record v.id (x.world v.vault)) 8 96 ∧
    sliceBytes (record v.id (y.world v.vault)) V_MINT_A (V_FRONTIER - V_MINT_A) =
      sliceBytes (record v.id (x.world v.vault)) V_MINT_A (V_FRONTIER - V_MINT_A)
  tree : Append f.s (record v.id (x.world v.vault)) (record v.id (y.world v.vault))
  frame : ∀ k, k ∉ [v.vault, f.order, f.receipt, f.scratch, spentKey v f.s.nf0, spentKey v f.s.nf1] →
    record v.id (y.world k) = record v.id (returned k)
  swap : UntrustedDexCpi v f x.world released returned
  credit : v.reserve x.world (!f.sell) + f.w.received ≤ v.reserve returned (!f.sell)
  refund : v.reserve y.world f.sell +
    (v.reserve returned f.sell + f.w.sold - v.reserve x.world f.sell) = v.reserve returned f.sell
  reward : v.reserve y.world (!f.sell) +
    (v.reserve returned (!f.sell) - v.reserve x.world (!f.sell) - f.w.received) =
    v.reserve returned (!f.sell)
  pay : ∀ m, SolverCredit v f.solver returned y.world m
    (v.reserve returned m - v.reserve y.world m)
  debitLiability : v.debt y.world f.sell + f.w.sold = v.debt x.world f.sell
  creditLiability : v.debt y.world (!f.sell) = v.debt x.world (!f.sell) + f.w.received
  covered : f.w.left.note.value ≤ (x.book f.sell).escrow
  sellBook : y.book f.sell = {x.book f.sell with
    escrow := (x.book f.sell).escrow - f.w.left.note.value + f.w.out1.value}
  buyBook : y.book (!f.sell) = {x.book (!f.sell) with notes := (x.book (!f.sell)).notes + f.w.out0.value}

/-- Hide the intermediate release account map from the caller. Only the
returned balances and the committed state are externally observable. -/
def execExternalDexOrderFill (v : Venue) (f : ExternalDexFillSpec) (x : DexState)
    (returned : World) (y : DexState) : Prop :=
  ∃ released, SettlementEffects v f x released returned y

variable {v : Venue} {f : ExternalDexFillSpec} {x y : DexState} {u : World}

theorem external_dex_cpi_balance_sandwich (e : execExternalDexOrderFill v f x u y) :
    v.reserve x.world f.sell ≤ v.reserve u f.sell + f.w.sold ∧
    v.reserve y.world f.sell + f.w.sold = v.reserve x.world f.sell ∧
    v.reserve y.world (!f.sell) = v.reserve x.world (!f.sell) + f.w.received ∧
    v.reserve u (!f.sell) = v.reserve y.world (!f.sell) +
      (v.reserve u (!f.sell) - v.reserve x.world (!f.sell) - f.w.received) := by
  obtain ⟨r,e⟩ := e
  have grows : v.reserve r f.sell ≤ v.reserve u f.sell := foreign_reserve _ e.swap.router
  have released := e.swap.release.2
  have refund := e.refund
  have credit := e.credit
  have reward := e.reward
  omega

theorem external_dex_cpi_preserves_posting_both_mints
    (e : execExternalDexOrderFill v f x u y) :
    Posting (v.debt x.world f.sell) (v.reserve x.world f.sell)
      (v.debt y.world f.sell) (v.reserve y.world f.sell) ∧
    Posting (v.debt x.world (!f.sell)) (v.reserve x.world (!f.sell))
      (v.debt y.world (!f.sell)) (v.reserve y.world (!f.sell)) ∧
    WritableChange v.id x.world y.world := by
  obtain ⟨_, hs, hb, _⟩ := external_dex_cpi_balance_sandwich e
  obtain ⟨_,e⟩ := e
  have ds := e.debitLiability
  have db := e.creditLiability
  refine ⟨.inl (by omega), .inl (by omega), ?_⟩
  intro k ne
  have mem : k ∈ [v.vault,f.order,f.receipt,f.scratch,spentKey v f.s.nf0,spentKey v f.s.nf1] :=
    Classical.byContradiction fun h => ne ((e.frame k h).trans
      ((foreign_record e.swap.router k).trans (e.swap.records k)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [e.vault.1]; decide
  · rw [e.active.active.1]; decide
  · rw [e.ready.1]; decide
  · rw [e.page.1]; decide
  · rw [e.burn0.fresh]; decide
  · rw [e.burn1.fresh]; decide

theorem external_dex_solver_paid_only_excess (h : execExternalDexOrderFill v f x u y) :
    let unused := v.reserve u f.sell + f.w.sold - v.reserve x.world f.sell
    let surplus := v.reserve u (!f.sell) - v.reserve x.world (!f.sell) - f.w.received
    SolverCredit v f.solver u y.world f.sell unused ∧
    SolverCredit v f.solver u y.world (!f.sell) surplus ∧
    v.reserve u (!f.sell) = v.reserve x.world (!f.sell) + f.w.received + surplus := by
  intro unused surplus
  obtain ⟨_,_,buy,gain⟩ := external_dex_cpi_balance_sandwich h
  obtain ⟨_,e⟩ := h
  have input : v.reserve u f.sell - v.reserve y.world f.sell = unused := by
    have refund := e.refund
    unfold unused; omega
  have output : v.reserve u (!f.sell) - v.reserve y.world (!f.sell) = surplus := by
    unfold surplus; omega
  exact ⟨input ▸ e.pay f.sell, output ▸ e.pay (!f.sell), by rw [buy] at gain; exact gain⟩


theorem decimal_units_fit_word (d : DecimalPair) :
    10^d.decA < 2^64 ∧ 10^d.decB < 2^64 := by
  have fits (n : Nat) (h : n ≤ 18) : 10^n < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (n := 10) (by decide) h) (by decide)
  exact ⟨fits _ d.supported.1, fits _ d.supported.2⟩

/-- The receipt authenticates the two delivered commitments at the new
root. Its nullifiers are the ones derived from the two input spends. -/
theorem external_dex_authenticated_delivery (h : execExternalDexOrderFill v f x u y) :
    let old := record v.id (x.world v.vault)
    let new := record v.id (y.world v.vault)
    let i := getLE old V_OFF_LEAF_COUNT 8 % 17179869184
    let root := sliceBytes new V_OFF_MERKLE_ROOT 32
    let d := f.w.domain
    (∃ j, j < SPLIFF_ROOT_HISTORY ∧ f.s.anchor = sliceBytes old (V_HISTORY + 32*j) 32) ∧
    getLE new V_OFF_LEAF_COUNT 8 = getLE old V_OFF_LEAF_COUNT 8 + 2 ∧
    sliceBytes new (V_HISTORY + 32*((getLE new V_OFF_LEAF_COUNT 8 / 2) % SPLIFF_ROOT_HISTORY)) 32 = root ∧
    f.w.out0.valid ∧ f.w.out1.valid ∧
    Tree.authenticate (f.w.out0.cm d) i (frontier new) = root ∧
    Tree.authenticate (f.w.out1.cm d) (i+1) (frontier new) = root ∧
    f.w.left.valid d f.s.anchor f.w.covenants.1 ∧ f.w.right.valid d f.s.anchor f.w.covenants.2 ∧
    f.w.covenantsOK f.s ∧ f.w.left.note.asset = f.sell.toNat ∧ f.w.right.note.value = 0 ∧
    f.w.right.note.salt ≠ zero32 ∧
    (∀ nf ∈ [f.w.left.nf d, f.w.right.nf d], Spent v.id y.world (spentKey v nf) ∧
       sliceBytes (record v.id (y.world (spentKey v nf))) N_OFF_NULLIFIER 32 = nf) := by
  obtain ⟨_,e⟩ := h
  have a := e.opened
  obtain ⟨l,r⟩ := Tree.append_pair_correct _ _ _ _ _ _ e.tree.pair
  rw [a.cm0] at l
  rw [a.cm1] at r
  refine ⟨e.tree.anchored,e.tree.count,e.tree.history,a.outputs.1,a.outputs.2,l,r,
    a.left,a.right,a.covenants,a.inputs.1.trans a.side,a.inputs.2.1,a.inputs.2.2,?_⟩
  rw [← a.nf0, ← a.nf1]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro nf (rfl | rfl)
  · exact ⟨e.burn0.spent,e.burn0.bound⟩
  · exact ⟨e.burn1.spent,e.burn1.bound⟩

theorem external_dex_order_binding (h : execExternalDexOrderFill v f x u y) :
    let old := record v.id (x.world f.order)
    let new := record v.id (y.world f.order)
    let b := record v.id (x.world f.receipt)
    f.s.valid ∧ f.s.action = ACT_FILL_ORDER ∧
    sha256 (receiptStmt v.id (x.world,y.world) f.receipt) = sliceBytes b RC_DIGEST 32 ∧
    (y.world f.receipt).isEmpty ∧ (y.world f.scratch).isEmpty ∧
    f.s.domain = sha256 (frame #[v.id ++ v.vault,
      f.order ++ sliceBytes old O_ESCROW 48 ++ sha256 (f.w.lot f.s.asset)]) ∧
    sliceBytes old O_OFF_POLICY_ROOT 32 = f.w.terms.commit f.w.opening ∧
    sliceBytes old O_ESCROW 32 = f.w.left.note.cm f.w.domain ∧
    sliceBytes new O_OFF_VAULT 96 = sliceBytes old O_OFF_VAULT 96 ∧
    getLE new O_GENERATION 8 = getLE old O_GENERATION 8 + 1 ∧
    getLE new O_LAST_SLOT 8 = f.clockSlot ∧
    (if f.s.branch = 128 then getLE new O_OFF_STATUS 8 = ORDER_STATUS_ACTIVE ∧
      sliceBytes new O_ESCROW 32 = f.w.out1.cm f.w.domain
     else getLE new O_OFF_STATUS 8 = ORDER_STATUS_SMASHED) ∧
    sliceBytes (record v.id (y.world v.vault)) V_MINT_A (V_FRONTIER - V_MINT_A) =
      sliceBytes (record v.id (x.world v.vault)) V_MINT_A (V_FRONTIER - V_MINT_A) ∧
    (∃ released, UntrustedDexCpi v f x.world released u ∧
      v.reserve released (!f.sell) + f.w.received ≤ v.reserve u (!f.sell)) := by
  obtain ⟨r,e⟩ := h
  have a := e.opened
  refine ⟨a.statement,a.action,(congrArg sha256 e.statement).trans e.digest.symm,
    e.close.1,e.close.2,?_,e.active.bound.2.2.trans a.policy,a.escrow,
    e.active.preserve.2.2,e.active.generation,e.active.time,?_,e.pins.2,r,e.swap,?_⟩
  · rw [a.domain,a.pool,a.context]
  · rw [← a.cm1]; exact e.active.finish
  · rw [e.swap.buy]; exact e.credit

/-- Retaining improvement is an unchanged-liability transfer after the
exact posting. Donations and interleaved foreign invocations may occur
between any two orders, in either direction. -/
def DexSys (v : Venue) : OpenSystem World ExternalDexFillSpec Unit DexState :=
  ⟨fun u x f _ y => execExternalDexOrderFill v f x u y ∨
    (Foreign v.id (protectedToken v.id v.derive) x.world y.world ∧ y.book = x.book)⟩

theorem dex_step_backed (prior : Backed v x) (step : (DexSys v).step u x f () y) :
    Backed v y := by
  rcases step with h | ⟨foreign, same⟩
  · obtain ⟨ps,pb,_⟩ := external_dex_cpi_preserves_posting_both_mints h
    obtain ⟨_,e⟩ := h
    intro m
    have sides : m = f.sell ∨ m = (!f.sell) := by cases m <;> cases f.sell <;> decide
    rcases sides with rfl | rfl
    · refine ⟨?_,ps.backed (prior _).2⟩
      have eq := (prior f.sell).1
      have paid := e.opened.change.2
      have funded := e.covered
      have post := e.debitLiability
      rw [e.sellBook]
      simp only [ShieldedBook.total] at eq ⊢
      omega
    · refine ⟨?_,pb.backed (prior _).2⟩
      rw [e.buyBook,e.creditLiability,← (prior _).1,e.opened.delivery.2.2]
      simp only [ShieldedBook.total]
      omega
  · intro m
    have stable : v.debt y.world m = v.debt x.world m := by
      unfold Venue.debt
      rw [foreign_record foreign]
    rw [same,stable]
    exact ⟨(prior m).1,Nat.le_trans (prior m).2 (foreign_reserve _ foreign)⟩

theorem external_dex_cpi_zero_rug_and_book_backed
    (prior : Backed v x) (h : execExternalDexOrderFill v f x u y) :
    f.w.out0.pk = f.w.terms.inbox ∧ f.w.out0.asset = 1 - f.s.asset ∧
    f.w.out0.value = f.w.received ∧ f.w.terms.minOut ≤ f.w.out0.value ∧
    f.w.terms.permits (f.s.branch % 128) f.s.priceE6 f.s.confE6 f.s.slot ∧
    Policy.slippage 1000000 (legValue v.decimals f.sell f.w.sold f.s.priceE6)
      (legValue v.decimals (!f.sell) f.w.out0.value f.s.priceE6) f.w.terms.slipBps ∧
    f.w.out1.value = f.w.left.note.value - f.w.sold ∧
    v.debt x.world f.sell - f.w.sold ≤ v.reserve u f.sell ∧
    (∀ m, v.reserve x.world m - v.debt x.world m ≤ v.reserve y.world m - v.debt y.world m) ∧
    Always (DexSys v) (Backed v) y := by
  have start := dex_step_backed (v := v) (u := u) (f := f) (y := y) prior (.inl h)
  obtain ⟨hs,rs,rb,_⟩ := external_dex_cpi_balance_sandwich h
  obtain ⟨_,e⟩ := h
  obtain ⟨pk,asset,amount⟩ := e.opened.delivery
  obtain ⟨ok,_,floor,slip⟩ := e.opened.limits
  refine ⟨pk,asset,amount,amount.symm ▸ floor,ok,?_,?_,?_,?_,?_⟩
  · rw [amount]; exact slip
  · have := e.opened.change.2; omega
  · have := (prior f.sell).2; omega
  · intro m
    have sides : m = f.sell ∨ m = (!f.sell) := by cases m <;> cases f.sell <;> decide
    rcases sides with rfl | rfl
    · have := e.debitLiability; omega
    · have := e.creditLiability; omega
  · exact always_coinduct (X := Backed v)
      (fun _ inv => ⟨inv,fun _ _ _ _ st => dex_step_backed inv st⟩) start

/-- The stored last slot is the actual settlement clock. Recording the
statement slot instead would allow a late first fill to shorten cadence. -/
theorem staging_window_blocks_stale_replay_and_preserves_dca_cadence
    (h : execExternalDexOrderFill v f x u y) :
    (∀ t, f.s.slot + 20 < t →
      validStagingObservation f.s.slot t MAX_STAGING_SLOTS f.pubTs f.nowTs 30 = false) ∧
    Always (DexSys v) (fun z => Spent v.id z.world (spentKey v f.s.nf0)) y ∧
    (∀ g u' z, execExternalDexOrderFill v g y u' z → g.s.nf0 ≠ f.s.nf0 ∧
      (g.order = f.order → g.w.terms.kind = 2 →
        f.clockSlot + g.w.terms.interval ≤ g.clockSlot)) := by
  obtain ⟨_,e⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro t late
    exact Bool.eq_false_iff.mpr fun yes => Nat.not_le.mpr late ((staging_window_exact ..).mp yes).2.1
  · let key := spentKey v f.s.nf0
    refine ⟨fun z => Spent v.id z.world key, ?_, e.burn0.spent⟩
    intro a spent
    refine ⟨spent,?_⟩
    intro r g _ b st
    have same : record v.id (b.world key) = record v.id (a.world key) := by
      rcases st with fill | other
      · apply Classical.byContradiction
        intro ne
        have tagOk := (external_dex_cpi_preserves_posting_both_mints fill).2.2 key ne
        exact spent_tag_is_final (spent.1 ▸ tagOk)
      · exact foreign_record other.1 _
    change Spent v.id b.world key
    unfold Spent
    rw [same]
    exact spent
  · rintro g u' z ⟨_,next⟩
    constructor
    · intro eq
      have fresh := next.burn0.fresh
      rw [eq,e.burn0.spent.1] at fresh
      exact (by decide : MAGIC_NULLIFIER_U64 ≠ 0) fresh
    · intro same dca
      have gen := e.active.generation
      have pos : 0 < getLE (record v.id (y.world g.order)) O_GENERATION 8 := by
        rw [same,gen]; omega
      have due := next.opened.cadence dca pos
      rw [same,e.active.time] at due
      exact Nat.le_trans due (Nat.le_trans next.opened.schedule.2.1
        ((staging_window_exact ..).mp next.time).1)


/-! An order is an integer number of common (A,B) lots. The router must
cover the net midpoint obligations or settlement fails atomically. -/

structure MidpointOrder where
  lots : Nat
  terms : Terms
  salt : ByteArray

def midpointNote (o : MidpointOrder) (asset unit : Nat) : Note :=
  ⟨asset, o.lots * unit, o.terms.inbox, o.salt⟩

def EligibleAt (unit : Nat) (o : MidpointOrder) : Prop :=
  o.terms.minOut ≤ o.lots * unit ∧ o.terms.slipBps ≤ 10000

def PaidAt (asset unit : Nat) (o : MidpointOrder) : Prop :=
  let n := midpointNote o asset unit
  n.pk = o.terms.inbox ∧ n.asset = asset ∧ n.salt = o.salt ∧
  o.terms.minOut ≤ n.value ∧ n.value = o.lots * unit

theorem midpoint_slippage_both_directions (d : DecimalPair) (a b p : Nat)
    (lot : valueA d a p = valueB d b) (o : MidpointOrder) (bps : o.terms.slipBps ≤ 10000) :
    let x := valueA d (midpointNote o 0 a).value p
    let y := valueB d (midpointNote o 1 b).value
    Policy.slippage 1000000 x y o.terms.slipBps ∧
    Policy.slippage 1000000 y x o.terms.slipBps := by
  intro x y
  have same : x = y := by
    simpa only [x,y,midpointNote,valueA,valueB,Nat.mul_assoc] using congrArg (o.lots * ·) lot
  rw [same, normalized_slippage]
  have bound := Nat.mul_le_mul_left y (Nat.sub_le 10000 o.terms.slipBps)
  exact ⟨⟨bps,bound⟩,⟨bps,bound⟩⟩

def lotCount (orders : List MidpointOrder) := (orders.map MidpointOrder.lots).sum

theorem midpoint_total (orders : List MidpointOrder) (asset unit : Nat) :
    (orders.map fun o => (midpointNote o asset unit).value).sum = lotCount orders * unit := by
  induction orders with
  | nil => simp [lotCount]
  | cons o os ih =>
    simp only [lotCount, List.map_cons, List.sum_cons, Nat.add_mul] at ih ⊢
    rw [ih]
    rfl

/-- Volume is measured in A atoms. A per-atom fee has proportional
savings. Nonlinear market impact requires a venue-specific cost model. -/
theorem batch_net_residual_crossing_minimizes_external_dex_volume
    (d : DecimalPair) (a b p : Nat) (lot : valueA d a p = valueB d b)
    (buys sells : List MidpointOrder)
    (buyers : ∀ o ∈ buys, EligibleAt a o) (sellers : ∀ o ∈ sells, EligibleAt b o) :
    let B := lotCount buys * a
    let S := lotCount sells * a
    let crossed := min B S
    let external := (B-S) + (S-B)
    (∀ o ∈ buys, PaidAt 0 a o ∧ Policy.slippage 1000000 (valueB d (o.lots*b))
      (valueA d (midpointNote o 0 a).value p) o.terms.slipBps) ∧
    (∀ o ∈ sells, PaidAt 1 b o ∧ Policy.slippage 1000000 (valueA d (o.lots*a) p)
      (valueB d (midpointNote o 1 b).value) o.terms.slipBps) ∧
    (buys.map fun o => (midpointNote o 0 a).value).sum = crossed + (B-S) ∧
    (sells.map fun o => (midpointNote o 1 b).value).sum =
      min (lotCount buys) (lotCount sells) * b + (lotCount sells - lotCount buys) * b ∧
    (B-S = 0 ∨ S-B = 0) ∧
    external + 2 * crossed = B + S ∧
    (∀ x y, B + y = S + x → external ≤ x + y) ∧
    (∀ rate, external * rate + 2 * crossed * rate = (B + S) * rate) := by
  intro B S crossed external
  have volume : external + 2 * crossed = B + S := by unfold external crossed; omega
  refine ⟨?_,?_,?_,?_,by omega,volume,?_,?_⟩
  · intro o mem
    exact ⟨⟨rfl,rfl,rfl,(buyers o mem).1,rfl⟩,
      (midpoint_slippage_both_directions d a b p lot o (buyers o mem).2).2⟩
  · intro o mem
    exact ⟨⟨rfl,rfl,rfl,(sellers o mem).1,rfl⟩,
      (midpoint_slippage_both_directions d a b p lot o (sellers o mem).2).1⟩
  · rw [midpoint_total]; change B = _; unfold crossed; omega
  · rw [midpoint_total, ← Nat.add_mul]
    exact congrArg (· * b) (by omega)
  · intro x y net; unfold external; omega
  · intro rate; rw [← Nat.add_mul, volume]


/-! Public aggregate market. The list of live positions is ghost state
for the solvency proof. Only the owner supplies a position to the builder.
This is a new SPLFPRP1 layout with the 80-byte market payload at offset 40.
Wallet authorization, proof creation and network inclusion are separate. -/

open Perp

structure PublicAggregatePerpState where
  lpTotal : Nat
  reservedCap : Nat
  lpSupply : Nat
  cumFundLong : Int
  cumFundShort : Int
  lastSlot : Nat

def aggregate (m : PerpMarketState) : PublicAggregatePerpState :=
  ⟨m.lpTotal,m.reservedCap,m.lpSupply,m.cumFundLong,m.cumFundShort,m.lastSlot⟩

def PublicAggregatePerpState.market (a : PublicAggregatePerpState) : PerpMarketState :=
  ⟨a.lpTotal,a.reservedCap,a.lpSupply,a.cumFundLong,a.cumFundShort,a.lastSlot,zero32⟩

def publicMarketBytes (v : Pubkey) (data : ByteArray) (b : PerpBook) : Prop :=
  ProgramProofs.tag data = MAGIC_PERP ∧ sliceBytes data 8 32 = v ∧ data.size = VENUE_STATE + 80 ∧
  PerpMarketState.read data VENUE_STATE = b.market ∧ b.market.stateSalt = zero32

theorem aggregate_from_public_words {v data : ByteArray} {b : PerpBook}
    (wire : publicMarketBytes v data b) :
    let a := aggregate b.market
    a.lpTotal = getLE data 40 8 ∧ a.reservedCap = getLE data 48 8 ∧
    a.lpSupply = getLE data 56 8 ∧ a.cumFundLong = signed data 64 ∧
    a.cumFundShort = signed data 72 ∧ a.lastSlot = getLE data 80 8 ∧
    data.extract 88 120 = zero32 := by
  obtain ⟨_,_,_,read,salt⟩ := wire
  rw [← read] at salt ⊢
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,salt⟩

def localInput (b : PerpBook) (p : Position) : PerpAct → Prop
  | .heartbeatLease i | .closeLease i | .expireLease i => (i,p) ∈ b.leases
  | .openLease _ q => p = q
  | .lpMint _ | .lpRedeem _ => p = absent

/-- Only protocol inputs and public data enter the new market and payout.
The owner computes the heartbeat position separately with roll. -/
def buildPerp (a : PublicAggregatePerpState) (o : MarketObs) (p : Position)
    (act : PerpAct) : PerpMarketState × Nat :=
  let m := o.mark a.market
  match act with
  | .lpMint cash =>
    ({m with
      lpTotal := m.lpTotal + cash,
      lpSupply := m.lpSupply + mintShares m.lpTotal m.lpSupply cash},0)
  | .lpRedeem q =>
    let pay := redeemCash m.lpTotal m.lpSupply q
    ({m with lpTotal := m.lpTotal - pay, lpSupply := m.lpSupply - q},pay)
  | .openLease _ pos =>
    ({m with lpTotal := m.lpTotal + pos.collateral, reservedCap := m.reservedCap + pos.claim},0)
  | .heartbeatLease _ => (m,0)
  | .closeLease _ | .expireLease _ =>
    let pay := payout m o.priceE6 p
    ({m with lpTotal := m.lpTotal - pay, reservedCap := m.reservedCap - p.claim},pay)

def ServerlessPerpSys : OpenSystem MarketObs (PerpAct × Position) Nat PerpBook :=
  ⟨fun o b act cash t => PerpBookSys.step o b act.1 cash t ∧ localInput b act.2 act.1 ∧
    buildPerp (aggregate b.market) o act.2 act.1 = (t.market,cash)⟩

private theorem rebuild_market {m : PerpMarketState} (h : m.stateSalt = zero32) :
    (aggregate m).market = m := by
  cases m
  simp only [aggregate, PublicAggregatePerpState.market] at *
  rw [h]

theorem serverless_lift {o : MarketObs} {b t : PerpBook} {a : PerpAct} {cash : Nat}
    (salt : b.market.stateSalt = zero32) (step : PerpBookSys.step o b a cash t) :
    ∃ p, ServerlessPerpSys.step o b (a,p) cash t := by
  have same := rebuild_market salt
  suffices ∃ p, localInput b p a ∧ buildPerp (aggregate b.market) o p a = (t.market,cash) by
    obtain ⟨p,proof⟩ := this
    exact ⟨p,step,proof⟩
  cases step.2 with
  | mint => exact ⟨absent,rfl,by simp only [buildPerp,same,MarketObs.mark]⟩
  | redeem => exact ⟨absent,rfl,by simp only [buildPerp,same,MarketObs.mark]⟩
  | enter _ p => exact ⟨p,rfl,by simp only [buildPerp,same,MarketObs.mark]⟩
  | heartbeat _ p live => exact ⟨p,live,by simp only [buildPerp,same]⟩
  | settle i p live =>
    split <;> exact ⟨p,live,by simp only [buildPerp,same,closeBook]⟩

theorem serverless_from_l1 {o : MarketObs} {b t : PerpBook} {a : PerpAct} {cash : Nat}
    {vault bytes : ByteArray} (wire : publicMarketBytes vault bytes b)
    (step : PerpBookSys.step o b a cash t) :
    ChainedProtocolLife.CanonicalPerpMarket b.market ∧
    ∃ p, ServerlessPerpSys.step o b (a,p) cash t ∧
      buildPerp (aggregate (PerpMarketState.read bytes VENUE_STATE)) o p a = (t.market,cash) := by
  obtain ⟨_,_,len,read,salt⟩ := wire
  obtain ⟨p,ok⟩ := serverless_lift salt step
  have canonical := ChainedProtocolLife.perpMarket_read_canonical bytes VENUE_STATE (Nat.le_of_eq len.symm)
  rw [read] at canonical ⊢
  exact ⟨canonical,p,ok,ok.2.2⟩

theorem serverless_heartbeat_note (o : MarketObs) (b : PerpBook) (i : Nat) (p : Position)
    (live : (i,p) ∈ b.leases) :
    (i,roll o p) ∈ refresh o i b.leases ∧ (roll o p).claim = p.claim := by
  refine ⟨List.mem_map.mpr ⟨(i,p),live,by simp⟩,?_⟩
  exact heartbeat_preserves_total_claim _ _ _

/-- The economic book erases private randomness on renewal. The owner
can re-salt its output without changing claim, mark or future PnL. -/
theorem serverless_private_renewal (o : MarketObs) (p : Position) (id salt : ByteArray)
    (positive : 0 < p.claim) (width : salt.size = 32) (nonzero : salt ≠ zero32)
    (fresh : salt ≠ p.posSalt) :
    let q := {roll o p with posSalt := salt}
    q.posSalt.size = 32 ∧ q.posSalt ≠ p.posSalt ∧ q.claim = p.claim ∧
    q.matches id (q.note id) ∧
    q.atMark (o.mark genesis) o.priceE6 o.slot q.maturitySlot ∧
    ∀ m price, q.pnl m price = (roll o p).pnl m price := by
  intro q
  have claim : q.claim = p.claim := heartbeat_preserves_total_claim _ _ _
  have enough : q.claim > 0 := claim.symm ▸ positive
  have nz : q.posSalt ≠ zero32 := nonzero
  exact ⟨width,fresh,claim,by simp [Position.matches,Position.note,enough,nz],
    by simp [Position.atMark,q,roll,atObservation,MarketObs.mark],fun _ _ => rfl⟩

private theorem step_salt {o : MarketObs} {b t : PerpBook} {a : PerpAct} {cash : Nat}
    (salt : b.market.stateSalt = zero32) (step : PerpBookSys.step o b a cash t) :
    t.market.stateSalt = zero32 := by
  cases step.2 <;> exact salt

def CommutingCloses (b : PerpBook) : Prop :=
  ∀ (o : MarketObs) (i j : Nat) (p q : Position), o.admitted b.market → i ≠ j →
    (i,p) ∈ b.leases → (j,q) ∈ b.leases → o.slot ≤ p.maturitySlot → o.slot ≤ q.maturitySlot →
    let x := payout (o.mark b.market) o.priceE6 p
    let y := payout (o.mark b.market) o.priceE6 q
    let l := closeBook o b i p
    let r := closeBook o b j q
    ∃ final, ServerlessPerpSys.step o b (.closeLease i,p) x l ∧
      ServerlessPerpSys.step o l (.closeLease j,q) y final ∧
      ServerlessPerpSys.step o b (.closeLease j,q) y r ∧
      ServerlessPerpSys.step o r (.closeLease i,p) x final

private theorem commute (b : PerpBook) (solvent : Always PerpBookSys PerpBookInv b)
    (salt : b.market.stateSalt = zero32) : CommutingCloses b := by
  intro o i j p q admitted ne left right ep eq x y l r
  obtain ⟨final,bl,lf,br,rf⟩ := perp_concurrent_closes_commute admitted ne left right ep eq
  have post : ∀ {s t : PerpBook} {k : Nat} {z : Position} {amt : Nat},
      s.market.stateSalt = zero32 → PerpBookSys.step o s (.closeLease k) amt t →
      (k,z) ∈ s.leases → (s.leases.map Prod.fst).Nodup →
      ServerlessPerpSys.step o s (.closeLease k,z) amt t := by
    intro s t k z amt h step mem nd
    obtain ⟨p',ok⟩ := serverless_lift h step
    have mem' : (k,p') ∈ s.leases := ok.2.1
    obtain ⟨i,hi,eqi⟩ := List.getElem_of_mem mem'
    obtain ⟨j,hj,eqj⟩ := List.getElem_of_mem mem
    have eqij : i = j := by
      apply (nd.getElem_inj (hi := by simpa using hi) (hj := by simpa using hj)).mp
      simp only [List.getElem_map,eqi,eqj]
    subst j
    have same : p' = z := (Prod.mk.inj (eqi.symm.trans eqj)).2
    subst z
    exact ok
  have safe := always_unfold_iff.mp solvent
  have nd := safe.1.1
  have tail {a y t} (step : PerpBookSys.step o b a y t) :=
    (always_unfold_iff.mp (safe.2 _ _ _ _ step)).1.1
  exact ⟨final, post salt bl left nd,
    post (step_salt salt bl) lf (by simp [l,closeBook,removeLease,right,Ne.symm ne]) (tail bl),
    post salt br right nd,
    post (step_salt salt br) rf (by simp [r,closeBook,removeLease,left,ne]) (tail br)⟩

theorem serverless_perp_no_operator_salt_needed_and_always_solvent :
    Always ServerlessPerpSys (fun b =>
      totalLeaseClaims b.leases = b.market.reservedCap ∧ b.market.reservedCap ≤ b.market.lpTotal ∧
      b.market.stateSalt = zero32 ∧ CommutingCloses b ∧
      ∀ o a cash t, PerpBookSys.step o b a cash t →
        ∃ p, ServerlessPerpSys.step o b (a,p) cash t) genesisPerpBook := by
  refine ⟨fun b => Always PerpBookSys PerpBookInv b ∧ b.market.stateSalt = zero32,
    ?_,perp_book_always_solvent,rfl⟩
  rintro b ⟨safe,salt⟩
  obtain ⟨inv,next⟩ := always_unfold_iff.mp safe
  refine ⟨⟨inv.2.1,inv.2.2,salt,commute b safe salt,fun _ _ _ _ => serverless_lift salt⟩,?_⟩
  intro o act cash t step
  exact ⟨next _ _ _ _ step.1, step_salt salt step.1⟩

def openDelta (p : Position) := (p.collateral, p.claim)

theorem opening_public_delta (a : PublicAggregatePerpState) (o : MarketObs)
    (p : Position) (id : Nat) :
    let next := (buildPerp a o p (.openLease id p)).1
    (next.lpTotal - a.lpTotal,next.reservedCap - a.reservedCap) = openDelta p ∧
    next.lpSupply = a.lpSupply ∧ next.cumFundLong = o.nextFundLong ∧
    next.cumFundShort = o.nextFundShort ∧ next.lastSlot = o.slot ∧ next.stateSalt = zero32 := by
  simp [buildPerp,PublicAggregatePerpState.market,MarketObs.mark,openDelta]

/-- Public changes reveal C and C+G, hence G too. Equal claims with
different collateral are distinguishable. This statement concerns the
aggregate, excluding commitments, traffic analysis and later payouts. -/
theorem open_delta_equivalence (p q : Position) :
    openDelta p = openDelta q ↔ p.collateral = q.collateral ∧ p.maxGain = q.maxGain := by
  simp only [openDelta,Position.claim,Prod.mk.injEq]
  omega

def OnePreimage (delta : Nat × Nat) : Prop :=
  ∀ p q : Position, openDelta p = delta → openDelta q = delta → p = q

open Coalgebra.Example in
def examplePosition (l s : Nat) : Position :=
  {atObservation tick l s (10,5) with posSalt := ByteArray.mk (Array.replicate 32 7)}

open Coalgebra.Example in
def SameOpening (p : Position) : Prop :=
  ServerlessPerpSys.step tick funded (.openLease 1 p,p) 0 ⟨first.market,[(1,p)]⟩ ∧
    openDelta p = (10,15)

/-- At unit price and collateral 10, gross exposures are 10, 200 and
100. All three opens are admissible and produce the same public market. -/
theorem serverless_perp_hides_direction_and_leverage :
    SameOpening (examplePosition 10 0) ∧ SameOpening (examplePosition 0 200) ∧
    SameOpening (examplePosition 50 50) ∧ ¬ OnePreimage (10,15) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact ⟨⟨⟨by unfold MarketObs.admitted; decide,
      .enter 1 (examplePosition 10 0) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) rfl (by decide)⟩,rfl,rfl⟩,rfl⟩
  · exact ⟨⟨⟨by unfold MarketObs.admitted; decide,
      .enter 1 (examplePosition 0 200) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) rfl (by decide)⟩,rfl,rfl⟩,rfl⟩
  · exact ⟨⟨⟨by unfold MarketObs.admitted; decide,
      .enter 1 (examplePosition 50 50) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) rfl (by decide)⟩,rfl,rfl⟩,rfl⟩
  · intro unique
    have bad := congrArg Position.longSize
      (unique (examplePosition 10 0) (examplePosition 0 200) rfl rfl)
    exact (by decide : (10 : Nat) ≠ 0) bad

end Smashies.ExternalDexAndDecimals
