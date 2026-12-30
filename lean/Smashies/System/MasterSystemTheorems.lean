-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Vm.SbpfDecode
import Smashies.Vm.StmSound
import Smashies.Guest.GuestRefinement
import Smashies.Guest.CompactScratch
import Smashies.Spliff.SpliffCoreBridge
import Smashies.System.CheckTurn
import Smashies.System.FinancialCoalgebra
import Smashies.System.ChainedProtocolLife
import Smashies.Protocol.CancelAndUnwind
import Smashies.Protocol.CrossVenueAndDiscovery
import Smashies.Protocol.ExternalDexAndDecimals
import Smashies.Protocol.Paymaster
import Smashies.Protocol.EpochRollover
import Smashies.System.ProtocolProgress
import Smashies.System.UnilateralExit
import Smashies.Guest.DreggLease

/-! Auditable interfaces for checked histories, constructive exits and
finite privacy experiments. All machine and model premises remain explicit. -/
namespace Smashies.MasterSystemTheorems
open World Sbpf ProgramProofs Smashies.Spliff SpliffAbi Coalgebra ChainedProtocolLife
open SpliffCoreBridge Located
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Charge each fill against the updated cumulative flow. -/
def splitCostAcc (flow paid : Nat) : List Nat → Nat
  | [] => paid
  | q :: qs => splitCostAcc (flow+q) (paid + PropAmm.impact flow q) qs

def splitCost (flow : Nat) := splitCostAcc flow 0

theorem split_cost_example : splitCost 3 [4,2,5] = 187 := by decide +kernel

theorem split_cost_acc_exact (flow paid : Nat) (qs : List Nat) :
    splitCostAcc flow paid qs = paid + PropAmm.impact flow qs.sum := by
  induction qs generalizing flow paid with
  | nil => simp [splitCostAcc, PropAmm.impact]
  | cons q qs ih =>
    rw [splitCostAcc,ih,Nat.add_assoc,PropAmm.split_order_exact_impact_invariance,List.sum_cons]
    simp only [PropAmm.impact,Nat.add_assoc]

theorem split_cost_exact (flow : Nat) (qs : List Nat) :
    splitCost flow qs = PropAmm.impact flow qs.sum := by
  rw [splitCost,split_cost_acc_exact,Nat.zero_add]

def Commutes (b : PerpBook) : Prop :=
  ∀ (i j : Nat) (p q : Perp.Position) (o : MarketObs),
    o.admitted b.market → i ≠ j → (i,p) ∈ b.leases → (j,q) ∈ b.leases →
    o.slot ≤ p.maturitySlot → o.slot ≤ q.maturitySlot →
    let x := payout (o.mark b.market) o.priceE6 p
    let y := payout (o.mark b.market) o.priceE6 q
    let l := closeBook o b i p
    let r := closeBook o b j q
    ∃ final, PerpBookSys.step o b (.closeLease i) x l ∧
      PerpBookSys.step o l (.closeLease j) y final ∧
      PerpBookSys.step o b (.closeLease j) y r ∧
      PerpBookSys.step o r (.closeLease i) x final

def Markets : Prop :=
  (∀ pool steps final, ChainedPerpSteps pool genesisOnChainPerp steps final →
    Collision (perpHistoryPreimages pool steps) (perpHistoryPreimages pool steps) ∨
    ∃ b : PerpBook, PerpBookInv b ∧ b.leases.length = final.activeLeases.length ∧
      (∀ marks, massPayout b.market marks b.leases ≤ b.market.reservedCap ∧
        massPayout b.market marks b.leases ≤ b.market.lpTotal) ∧ Commutes b) ∧
  (∀ steps c, ChainedPropSteps zero32 steps c →
    Collision (propHistoryPreimages steps) (propHistoryPreimages steps) ∨
      ExecPropVaultInv (replayPropVault execGenesisPropVault steps)) ∧
  Always PropVaultSys PropVaultInv genesisVault ∧
  (∀ f qs, splitCost f qs = PropAmm.impact f qs.sum) ∧
  ∀ base conf stale age extra, PropAmm.spreadCenti base conf stale age ≤
    PropAmm.spreadCenti base conf stale (age+extra)

theorem market_histories : Markets := by
  refine ⟨?_,?_,prop_vault_always_per_share_drawdown_safe,split_cost_exact,
    fun _ _ _ _ _ => (PropAmm.staleness_widens_maker_protection ..).2⟩
  · intro pool steps final chain
    rcases chained_perp_market_and_leases_sound chain with bad | ⟨b,inv,len,pay,_⟩
    · exact .inl bad
    exact .inr ⟨b,inv,len,pay,fun _ _ _ _ _ => perp_concurrent_closes_commute⟩
  · intro steps c chain
    exact (chained_prop_vault_history_sound chain).imp_right And.left

open CancelAndUnwind
def Orders : Prop :=
  (∀ (s : SpliffStatement) (w : Witness) fills final,
    s.action = ACT_CREATE_ORDER → s.asset = 0 → w.terms.kind = 2 → checkWitness s w →
    ChainedDcaFills w.pool (initOnChainDcaOrder s) fills final → final.status = Layout.ORDER_STATUS_SMASHED →
    Collision (dcaHistoryPreimages w.pool w fills) (dcaHistoryPreimages w.pool w fills) ∨
    (fills.length = w.terms.locked / w.terms.slice ∧
      (fills.map fun p => p.2.sold).sum = w.terms.locked ∧
      fills.length * w.terms.minOut ≤ (fills.map fun p => p.2.out0.value).sum)) ∧
  (∀ s t opening salt cap oid e a b g, checkDelegatedCancel s t opening salt cap oid e a b g →
    a.pk = t.inbox ∧ a.asset = e.asset ∧ a.value = e.value ∧ b.value = 0 ∧
      e.salt = delegatedSalt salt cap oid) ∧
  (∀ o p, delegatedAccept o p → CustodySafe p) ∧
  ∀ principal pool paid book t n next,
    DreggLease.DreggLeaseLife principal pool paid book → DreggLease.claimStep book t n next →
    next.parkedPrincipal = principal ∧ next.escrowBalance = principal + next.bountyRemaining ∧
    paid + n + next.bountyRemaining = pool ∧ n ≤ book.bountyRemaining

theorem order_histories : Orders := by
  refine ⟨?_,?_,fun _ _ => compromised_tee_cannot_break_covenant_or_zero_rug,?_⟩
  · intro s w fills final act side kind ok chain done
    apply Classical.or_iff_not_imp_left.mpr
    intro clean
    obtain ⟨count,paid,minimum⟩ := chained_dca_history_exact_slices act side kind ok rfl chain done clean
    exact ⟨count,paid,by rw [count]; exact minimum⟩
  · intro s t opening salt cap oid e a b g ok
    obtain ⟨pk,asset,amount,_,zero,_,_,_,_,bound⟩ := delegated_cancel_fixes_refund_to_maker_inbox ok
    exact ⟨pk,asset,amount,zero,bound⟩
  · intro principal pool paid book t n next life claim
    obtain ⟨p,b,h⟩ := DreggLease.history_balance (.claimed t life claim)
    exact ⟨p,b,h,(DreggLease.keeper_claim_preserves_parked_principal_exact claim).2.1⟩

open ExternalDexAndDecimals
def RoutingSafety : Prop :=
  (∀ v f x u y, Backed v x → execExternalDexOrderFill v f x u y →
    WritableChange v.id x.world y.world ∧
    (∀ m, Posting (v.debt x.world m) (v.reserve x.world m)
      (v.debt y.world m) (v.reserve y.world m)) ∧
    f.w.out0.pk = f.w.terms.inbox ∧ f.w.out0.value = f.w.received ∧
    f.w.terms.minOut ≤ f.w.out0.value ∧ Always (DexSys v) (Backed v) y) ∧
  (∀ W M U k q amt debt, Paymaster.Split W M U k q amt → amt.toNat ≤ debt →
    Posting debt (Paymaster.tokenBalance W k) (debt - amt.toNat) (Paymaster.tokenBalance U k) ∧
    Paymaster.tokenBalance U q.recipientAta.val =
      Paymaster.tokenBalance W q.recipientAta.val + (amt.toNat - q.relayerFee.toNat)) ∧
  ∀ m x steps y, m < 2 → ChainedBookSteps m x steps y →
    y.total + netExternalOut m steps = x.total + netExternalIn m steps

theorem routing_safety : RoutingSafety := by
  refine ⟨?_,?_,fun _ _ _ _ hm chain => (chained_shielded_book_history_backed hm chain).1⟩
  · intro v f x u y prior step
    obtain ⟨sell,buy,writes⟩ := external_dex_cpi_preserves_posting_both_mints step
    obtain ⟨pk,_,recv,minOut,_,_,_,_,_,safe⟩ := external_dex_cpi_zero_rug_and_book_backed prior step
    refine ⟨writes,?_,pk,recv,minOut,safe⟩
    intro m
    by_cases h : m = f.sell
    · exact h.symm ▸ sell
    · have he : m = !f.sell := by cases m <;> cases e : f.sell <;> simp_all
      rw [he]
      exact buy
  · intro W M U k q amt debt split covered
    have h := Paymaster.paymaster_split_transfer_balanced split covered
    exact ⟨h.2.2.2.2.1,h.2.1⟩

open Tachyon in
def IndexSafety : Prop :=
  Simulates (observeStep pdaStep) (observeStep indexStep) Represents ∧
  Simulates (observeStep indexStep) (observeStep pdaStep) (fun i xs => Represents xs i) ∧
  ∀ xs i, Represents xs i → ∀ n, InRange n → n ∈ xs →
    ∀ a b d, verifyBoth i.state n a b d → TreeCollision i.active a ∨ TreeCollision i.history b

/-- Relate the first fork response to the bytes of a consumed receipt.
Producing a rewind and linking the opening to the private layout are inputs. -/
def Evidence (id : Pubkey) (e : World × World) (k : Pubkey) : Prop :=
  ∃ proof s, ∃ (g : Game) (f : Fork),
    BoundReceipt id e k proof ∧ SpliffStatement.decode (receiptStmt id e k) = some s ∧
    f.z₀ = decodeZ proof ∧ f.c₀ = sparse (proof.extract Wire.challenge Wire.response) 0 ∧
    f.Valid ∧ g.Valid ∧ RowBounds Cone.template.2 ∧
    (∀ b < 256, ConeSemantics.DataWire SPLIFF_M Cone.template.1.digest[b]!) ∧
    g.Heavy (descriptor Cone.template.2) ∧ Linked g f s

def Settlement (id : Pubkey) (e : World × World) (k : Pubkey) : Prop :=
  ∃ proof s, BoundReceipt id e k proof ∧ SpliffStatement.decode (receiptStmt id e k) = some s ∧
    proof.size = Wire.size ∧
    (∃ rs ts, checkFirst (receiptStmt id e k) proof = some rs ∧
      checkOuter (receiptStmt id e k) proof rs = some ts) ∧
    ((∃ w, checkWitness s w ∧ FinancialValidity s w) ∨
      ∃ (g : Game) (f : Fork), ∃ z, g.Valid ∧ g.Heavy (descriptor Cone.template.2) ∧
        Linked g f s ∧ f.Opens ∧ f.z₀ = decodeZ proof ∧
        f.c₀ = sparse (proof.extract Wire.challenge Wire.response) 0 ∧ g.Short z)

theorem settlement_of_evidence {id e k} (h : Evidence id e k) : Settlement id e k := by
  obtain ⟨proof,s,g,f,bound,decode,z,c,fork,valid,widths,ports,heavy,link⟩ := h
  refine ⟨proof,s,bound,decode,(accepted_opening _ _ bound.2.2).1,
    accepted_outer _ _ bound.2.2,?_⟩
  obtain ⟨opened,result⟩ := cone_dag_lowers_to_spliff_system_relation g s f fork valid widths ports heavy link
  rcases result with ⟨W,_,_,w,ok,_⟩ | ⟨v,short⟩
  · exact .inl ⟨w,ok,witness_all_actions_balance_book ok⟩
  · exact .inr ⟨g,f,v,valid,heavy,link,opened,z,c,short⟩

open StmSound

/-- Evidence for a single execution, beginning after the two entry instructions.
At least one CU must remain after the two return instructions. -/
def Body (code : Slots) (ro : ByteArray) (id : Pubkey) (d : Derive) (t : Nat) (W U : World) : Prop :=
  ∃ (env : HostEnv) (input : ByteArray) (ms : List AccountMetaSpec) (os : List Nat)
    (off : Nat) (ix : ByteArray) (n : Nat) (st : VmState),
    env.clockSlot.toNat = t ∧ env.findPda = d ∧ AgaveInputBuffer input W ms os off ix id ∧
    ro.size ≤ VADDR_STACK.toNat ∧ code[0]? = some (some (.alu64Reg .mov r8 r1)) ∧
    code[1]? = some (some (.lddw r9 VADDR_HEAP)) ∧
    runSteps code env n { (mkEntryVm ro input) with
      regs := ((mkEntryVm ro input).regs.set! 8 VADDR_INPUT).set! 9 VADDR_HEAP
      pc := 3, cuLeft := 1400000-2 } = some st ∧
    st.frames = [] ∧ st.regs.size = 11 ∧ 2 < st.cuLeft ∧
    code[st.pc]? = some (some (.alu64Imm .mov r0 0)) ∧ code[st.pc+1]? = some (some .exit) ∧
    RuntimeCommitsTurn id W U ms os st.mem.input

theorem body_turn {code ro id d t W U} (body : Body code ro id d t W U) :
    Turn id code ro d t W U ∧ ∃ env fuel input mem left,
      Accepts code env fuel ro input mem left ∧ 1400000 - left < Layout.MAX_CU := by
  obtain ⟨env,input,ms,os,off,ix,n,st,time,pda,buffer,small,start,heap,run,frames,regs,cu,
    done,exit,commit⟩ := body
  have h := (compileEntryFunction_accepts_of_body_steps code env ro input n st small start heap
    run frames regs (by omega) done exit).1
  exact ⟨⟨⟨env,input,_,_,_,ms,os,off,ix,time,pda,buffer,h,commit⟩⟩,
    env,_,input,_,_,h,by unfold Layout.MAX_CU; omega⟩

def HistorySafety (id : Pubkey) (d : Derive) (hist : List (World × World)) (W : World) : Prop :=
  WritesOnly id hist ∧ Posts id d hist ∧
  (∀ keys, Census id W keys → ∀ a, readBook id W a keys ≤ vault_spl_reserve id d a W) ∧
  (∀ k, ∀ e ∈ hist, Spent id e.2 k → Spent id W k) ∧
  (∀ k, hist.Pairwise (fun later earlier => Burns id k earlier → ¬ Burns id k later)) ∧
  (∀ k v ep root, ∀ e ∈ hist, EpochRollover.SealedEpochRoot id e.2 k v ep root →
    EpochRollover.SealedEpochRoot id W k v ep root) ∧
  (∀ e ∈ hist, ∀ k, ProgramProofs.tag (record id (e.1 k)) = Layout.MAGIC_EXIT →
    record id (e.2 k) = record id (e.1 k)) ∧
  (∀ e ∈ hist, ∀ v keys side sold received, CheckTurn.dexDeltas id d v keys e.1 e.2 side sold received →
    ∀ m, let a : Asset := ⟨v,m⟩
         readBook id e.1 a keys + vault_spl_reserve id d a e.2 =
           readBook id e.2 a keys + vault_spl_reserve id d a e.1) ∧
  ∀ e ∈ hist, ∀ k, Settled id e k → Evidence id e k → Settlement id e k

def Safety (elf : ByteArray) : Prop :=
  (∃ img : LoadedElf, parseSbpfV3Elf elf = .ok img ∧ img.entryPc = 0 ∧
    decodeSlots img.text = .ok (assembleSlots Program.functions) ∧
    ∀ id d hist t W, Life id (assembleSlots Program.functions) img.rodata d (protectedToken id d)
      hist t W → CheckTurn.Checked id d hist → HistorySafety id d hist W) ∧
  (∀ id d t W U, Body (assembleSlots Program.functions)
    (padZeroBytes ((8 - SpliffPages.rodata.size % 8) % 8) SpliffPages.rodata) id d t W U →
    Turn id (assembleSlots Program.functions)
      (padZeroBytes ((8 - SpliffPages.rodata.size % 8) % 8) SpliffPages.rodata) d t W U) ∧
  (∀ h ∈ Program.handlers, (GuestRefinement.checkGuardedWrites h 0).isSome = true) ∧
  IndexSafety ∧ Markets ∧ Orders ∧ RoutingSafety

theorem master_theorem_I_elf_safety_and_financial_refinement {elf : ByteArray}
    (built : Program.build = .ok elf) : Safety elf := by
  obtain ⟨img,parse,entry,_,decode,safe⟩ := CheckTurn.checked_program_life built
  obtain ⟨_,forward,backward,opening⟩ := Tachyon.tachyon_four_word_state_bisimulates_pda_nullifier_set
  refine ⟨⟨img,parse,entry,decode,?_⟩,fun _ _ _ _ _ b => (body_turn b).1,
    List.all_eq_true.mp GuestRefinement.allHandlersGuarded_true,
    ⟨forward,backward,fun xs i rel n hn => (opening xs i rel n hn).2⟩,
    market_histories,order_histories,routing_safety⟩
  intro id d hist t W life checked
  obtain ⟨post,write⟩ := CheckTurn.checked_refines checked
  obtain ⟨backing,spent,once⟩ := safe life checked
  refine ⟨write,post,backing,spent,once,EpochRollover.epoch_root_irreversible_across_life write life,
    fun e he _ => GuestRefinement.exit_ticket_persistence (write e he),?_,
    fun _ _ _ _ => settlement_of_evidence⟩
  intro e _ v keys side sold received measured m
  obtain ⟨p,changed⟩ := CheckTurn.dexDeltas_posting measured m
  exact p.resolve_right (fun same => changed same.1)

open ProtocolProgress UnilateralExit

def Drains (s : ForestVault) : Prop :=
  ∃ t steps, Runs ForestVaultSys s steps t ∧ IsDrain steps s.liveNotes ∧
    steps.length ≤ 2 * s.liveNotes.length ∧ ForestInv t ∧ t.liveNotes = [] ∧
    t.totalLiabilityA = 0 ∧ t.totalLiabilityB = 0 ∧
    ∀ (e : Nat) r, s.archivedEpochRoots[e]? = some r → t.archivedEpochRoots[e]? = some r

theorem drain_preserves_archive (s : ForestVault) (inv : ForestInv s) : Drains s := by
  obtain ⟨t,steps,run,paid,final,empty,len⟩ := drain_trace s inv
  refine ⟨t,steps,run,paid,len,final,empty,?_,?_,archived_epoch_roots_never_expire s t ⟨steps,run⟩⟩
  · simp [ForestVault.totalLiabilityA,empty,sumLiveMints]
  · simp [ForestVault.totalLiabilityB,empty,sumLiveMints]

def ProgressAt (s : ForestVault) : Prop :=
  Enabled ForestVaultSys s ∧ Drains s ∧
  ∀ n ∈ s.liveNotes, ∃ t u, (t = s ∨ ForestVaultSys.step () s .rolloverEpoch none t) ∧
    Exit t n u ∧ Drains u

theorem continuous_progress (s : ForestVault) (inv : ForestInv s) :
    Always ForestVaultSys ProgressAt s := by
  apply always_coinduct (X := ForestInv) _ inv
  intro x h
  refine ⟨⟨forest_vault_never_terminal x h,drain_preserves_archive x h,?_⟩,
    fun _ a y t step => forest_step_preserves_inv x t h a y step⟩
  intro n mem
  rcases historical_note_two_step_withdraw_progress x h n mem with
    ⟨_,u,exit⟩ | ⟨_,roll,_,u,exit⟩
  · exact ⟨x,u,.inl rfl,exit,drain_preserves_archive u exit.2.1⟩
  · exact ⟨_,u,.inr roll,exit,drain_preserves_archive u exit.2.1⟩

def CancelExit : Prop :=
  ∀ (ord : OnChainDcaOrder) oid opening salt cap (s : SpliffStatement) t (e a b : Note),
    ord.status = Layout.ORDER_STATUS_ACTIVE → ord.generation + 1 < 2^64 →
    ord.policyRoot = s.policyCommit → ord.escrowCm = e.cm s.domain →
    checkDelegatedCancel s t opening salt cap oid e a b ord.generation →
    ∃ closed, execDelegatedCancel ord oid s t opening salt cap e a b = some closed ∧
      a.pk = t.inbox ∧ a.value = e.value ∧ b.value = 0 ∧
      closed.status = Layout.ORDER_STATUS_CANCELLED ∧
      (∀ pool f w next, ¬ DcaOnChainStep pool closed f w next) ∧
      ∀ last, DreggLease.claimAllowed ⟨Layout.MAGIC_ORDER_U64,closed.status,closed.generation⟩ last = false

theorem cancel_exit : CancelExit := by
  intro ord oid opening salt cap s t e a b active space policy escrow ok
  have receipt := delegated_cancel_complete active space policy escrow ok
  obtain ⟨status,_,blocked,stopped⟩ := delegated_cancel_and_fill_mutually_exclusive_on_order_status receipt
  obtain ⟨pk,_,paid,_,empty,_⟩ := delegated_cancel_fixes_refund_to_maker_inbox ok
  exact ⟨_,receipt,pk,paid,empty,status,blocked,stopped⟩

def LeaseExits : Prop :=
  (∀ principal pool paid b, DreggLease.DreggLeaseLife principal pool paid b →
    ∃ refund, DreggLease.ownerClose b.owner b = some refund ∧ refund = b.escrowBalance ∧
      refund = principal + b.bountyRemaining ∧ paid + refund = principal + pool) ∧
  ∀ (m : Perp.PerpMarketState) (ls : List LeaseClaim), m.reservedCap ≤ m.lpTotal →
    (ls.map LeaseClaim.claim).sum = m.reservedCap →
    ∃ fin, settleLeaseBatch (PerpUnwindState.ofMarket m) ls = some fin ∧
      fin.reservedCap = 0 ∧ fin.totalPaid = (ls.map LeaseClaim.payout).sum ∧
      fin.lpTotal + fin.totalPaid = m.lpTotal

theorem clean_lease_exits : LeaseExits := by
  constructor
  · intro principal pool paid b life
    obtain ⟨refund,close,cash,_⟩ := DreggLease.owner_close_recovers_full_principal_and_unspent_bounty life
    obtain ⟨_,balance,bounty⟩ := DreggLease.history_balance life
    exact ⟨refund,close,by omega,by omega,cash⟩
  · intro m ls solvent full
    obtain ⟨fin,run,_,paid,released,_,cap,total,reserved,_⟩ :=
      unilateral_perp_unwind_solvent m ls solvent (Nat.le_of_eq full)
    exact ⟨fin,run,by omega,paid,by omega⟩

/-- The public unwind model requires disclosure of the committed state.
The grace period is strict, so the first eligible slot is request + 151. -/
def VaultExit : Prop :=
  ∀ (v : VenueEscapeShell PropAmm.PropState) request slot (p : PropAmm.PropState) burns,
    v.mode = .normal → ByteArray.size request = 32 → request ≠ zero32 →
    p.commit = v.stateCommit → 0 < p.lpSupply → (∀ n ∈ burns, 0 < n) → List.sum burns = p.lpSupply →
    ∃ pending frozen opened fin,
      stepEscape PropAmm.PropState.commit v
        (.postTicket (mkTicket v.nextTicketId request slot) slot) = some pending ∧
      stepEscape PropAmm.PropState.commit pending (.triggerFreeze (slot+151)) = some frozen ∧
      stepEscape PropAmm.PropState.commit frozen (.revealAnchor p) = some opened ∧
      opened.mode = .publicUnwind p ∧
      burnPropSharesBatch (PropUnwindState.ofPropState p) burns = some fin ∧
      fin.remSupply = 0 ∧ fin.remA = 0 ∧ fin.remB = 0 ∧
      fin.totalPaidA = p.reserveA ∧ fin.totalPaidB = p.reserveB

theorem clean_vault_exit : VaultExit := by
  intro v request slot p burns normal size nz anchor pos each full
  obtain ⟨pending,frozen,opened,post,_,freeze,_,reveal,mode,_⟩ :=
    dead_keeper_allows_unilateral_unwind PropAmm.PropState.commit v v.nextTicketId slot
      (slot+151) request p normal rfl size nz (by unfold ESCAPE_GRACE_SLOTS; omega) anchor
  obtain ⟨fin,run,_,_,_,_,_,drain⟩ :=
    unilateral_prop_lp_unwind_exhaustive_and_fair p burns pos each (Nat.le_of_eq full)
  exact ⟨pending,frozen,opened,fin,post,freeze,reveal,mode,run,drain full⟩

open Paymaster in
def SponsoredExit : Prop :=
  (∀ (p : Inputs) (a b : Recipient) (ctx : ByteArray),
    ctx.size = 72 → sha256 (frame #[p.pool,ctx]) ≠ zero32 → OutputsFresh p a b 0 0 →
    ∃ s w, s.action = ACT_SHIELD_WITHDRAW ∧ s.amountOut = p.left.note.value ∧
      s.anchor = p.anchor ∧ w.out0.value = 0 ∧ w.out1.value = 0 ∧ checkWitness s w) ∧
  ∀ W M F payer scratch receipt reserve owner q amt costs (writable : List Pubkey),
    Split W M F reserve q amt → q.relayerFee < amt →
    Fronted W F payer scratch receipt costs → tokenOwner W q.recipientAta.val = owner →
    tokenOwner W q.relayerFeeAta.val = payer → tokenBalance W q.recipientAta.val = 0 →
    (W owner).lamports = 0 → owner ∉ writable → (∀ k ∈ [payer,scratch,receipt], k ∈ writable) →
    (∀ k, k ∉ writable → F k = W k) →
    (∀ k ∈ [q.recipientAta.val,q.relayerFeeAta.val,reserve], k ≠ payer ∧ k ≠ scratch ∧ k ≠ receipt) →
    let U := refundPair F payer scratch receipt
    (U owner).lamports = 0 ∧ owner ≠ payer ∧ 0 < tokenBalance U q.recipientAta.val ∧
    Posting amt.toNat (tokenBalance W reserve) 0 (tokenBalance U reserve) ∧
    (U scratch).lamports = 0 ∧ (U receipt).lamports = 0

theorem sponsored_exit : SponsoredExit := by
  constructor
  · intro p a b ctx width domain fresh
    obtain ⟨s,w,act,amt,anchor,_,out,zero,ok⟩ := sponsored_withdraw_witness_always_enabled
      p a b _ p.positive (Nat.le_refl _) ctx width domain (by simpa using fresh)
    exact ⟨s,w,act,amt,anchor,by simpa using out,zero,ok⟩
  · intro W M F payer scratch receipt reserve owner q amt costs writable split net front
      owned operator empty virgin absent writes frame keep
    obtain ⟨free,ne,_,_,_,paid,_,_,post,_⟩ :=
      Paymaster.virgin_wallet_zero_sol_unboarding_sound (otherSigners := []) 0 0 split
        (Nat.le_refl _) net front owned operator empty virgin (by simp) absent writes frame keep
    obtain ⟨a,b,_⟩ := Paymaster.pair_refund_exact front
    exact ⟨free,ne,paid,by simpa only [Nat.sub_self] using post,a,b⟩

def Progress : Prop :=
  (∀ s, ForestInv s → Always ForestVaultSys ProgressAt s) ∧
  SPLIFF_TREE_CAPACITY = 4294967296 ∧
  Program.handlers[Layout.IX_ROLLOVER_TREE-1]? = some Roots.rolloverTree ∧
  Program.handlers[Layout.IX_FILL_EXTERNAL_DEX-1]? = some Mini.fillExternalDex ∧
  Program.handlers[Layout.IX_DELEGATED_CANCEL-1]? = some Mini.delegatedCancel ∧
  Program.handlers[Layout.IX_REQUEST_EXIT-1]? = some Venues.requestExit ∧
  Program.handlers[Layout.IX_FORCE_EXIT-1]? = some Venues.forceExit ∧
  CancelExit ∧ LeaseExits ∧ VaultExit ∧ SponsoredExit ∧
  (∀ row ∈ PlsUnitsAndDerived.limitPlan, row.2 ≤ Layout.V1_PACKET_BYTES) ∧
  SpliffPages.scratchLen = 42664 ∧
  CompactScratch.solanaRentExemptLamports SpliffPages.scratchLen = 297832320 ∧
  CompactScratch.solanaRentExemptLamports SpliffPages.scratchLen < 300000000

theorem master_theorem_II_universal_progress_and_drainability : Progress := by
  obtain ⟨_,_,_,size,rent,lt,_⟩ := CompactScratch.compact_scratch_rent_strictly_below_0_30_sol
  obtain ⟨dex,cancel,request,force,_⟩ := GuestRefinement.settlement_dispatch
  have plan := PlsUnitsAndDerived.staged_verification_scratch_and_v1_packet_plan_exact
  exact ⟨continuous_progress,by decide,EpochRollover.rollover_handler_wired_in_program.1,
    dex,cancel,request,force,cancel_exit,clean_lease_exits,clean_vault_exit,sponsored_exit,plan.2.2.2.2.1,size,rent,lt⟩

open PositiveConeGram.Gadgets _root_.Spliff.ZK Ring256

/-- The input is a uniform rotated mask in the query hybrid. The encrypted
mask and a joint batch of repeated queries are outside this experiment. -/
abbrev QueryPad := I → Residue q

def paddedQuery (err : Poly) (idx : I) (u : QueryPad) : QueryPad :=
  fun j => padResidue (by decide : 0 < q) (err j + EpochPir.selector idx j) (u j)

theorem query_example :
    let pad : QueryPad := fun _ => residue (by decide : 0 < q) 7
    let request := paddedQuery (fun _ => 2) 1 pad
    (request 0).val = 9 ∧ (request 1).val = EpochPir.delta + 9 := by decide +kernel

theorem uniform_query (err : Poly) (idx : I) :
    OnePreimage (paddedQuery err idx) ∧
    ∀ mask k j, (paddedQuery err idx (fun i => residue (by decide : 0 < q) (shift mask k i)) j).val =
      EpochPir.query mask err k idx j := by
  constructor
  · let A : PositiveConeGram.SchwartzZippel.Mat :=
      fun i _ => if h : i < 256 then err ⟨i,h⟩ + EpochPir.selector idx ⟨i,h⟩ else 0
    have bij := mlwe_uniform_pad_bijection (by decide : 0 < q) 256 1 A (fun _ => 1)
    unfold paddedQuery QueryPad I
    simpa only [A,PositiveConeGram.SchwartzZippel.ip,PositiveConeGram.SchwartzZippel.sumR,
      Fin.isLt,dite_true,Int.mul_one,Int.zero_add] using bij
  · intro mask k j
    change ((err j + EpochPir.selector idx j) + shift mask k j % q) % q =
      (shift mask k j + err j + EpochPir.selector idx j) % q
    rw [Int.add_assoc (shift mask k j), Int.add_comm (shift mask k j),
      Int.add_emod,Int.emod_emod,← Int.add_emod]

open BlindRendezvous
def MatcherPrivacy : Prop :=
  ∀ (s : SpliffStatement) (w₀ w₁ : Witness) base budget l side b₀ b₁ conf start₀ start₁ r₀ r₁ ttl,
    w₀.covenantsOK s → w₁.covenantsOK s → ruleCount w₀ ≤ budget → ruleCount w₁ ≤ budget →
    qualifies w₀.terms l side b₀ conf start₀ r₀ ttl → qualifies w₁.terms l side b₁ conf start₁ r₁ ttl →
    ∀ id receipt seq,
    (work s w₀ base budget, (submit w₀.terms l side id receipt b₀ conf start₀ r₀ ttl seq).map
      ReadyCrossTicket.bytes) =
    (work s w₁ base budget, (submit w₁.terms l side id receipt b₁ conf start₁ r₁ ttl seq).map
      ReadyCrossTicket.bytes)

theorem matcher_privacy : MatcherPrivacy := by
  intro s w₀ w₁ base budget l side b₀ b₁ conf start₀ start₁ r₀ r₁ ttl ok₀ ok₁ fit₀ fit₁ q₀ q₁ id recpt seq
  have pair := modeB_matcher_zero_policy_leakage_bijection _ _ _ _ _ _ _ _ _ _ _ _ q₀ q₁ id recpt seq
  rw [schedule_public s w₀ base budget ok₀ fit₀,schedule_public s w₁ base budget ok₁ fit₁]
  exact Prod.ext rfl pair.2.1

def Privacy : Prop :=
  (∀ x : ExperimentData, x.Valid → Hiding x ∧
    ∀ s w base budget, w.covenantsOK s → ruleCount w ≤ budget →
    ∀ D : Nat → ZView → Bool,
      (x.coins.filter (fun c => D (work s w base budget) (x.hybrid c))).length =
      (x.coins.filter (fun c => D (scheduledColumns s.priceE6 base budget) (x.sim c))).length) ∧
  MatcherPrivacy ∧
  (∀ err idx, OnePreimage (paddedQuery err idx) ∧
    ∀ mask k j, (paddedQuery err idx (fun i => residue (by decide : 0 < q) (shift mask k i)) j).val =
      EpochPir.query mask err k idx j) ∧
  (∀ shard idx path (tree : EpochPir.HonestTree),
    EpochPir.verifyRetrievedShard shard idx path tree.root = true →
    shard = tree.get idx ∨ Collision (trace EpochPir.nodeTag shard path)
      (trace EpochPir.nodeTag (tree.get idx) (tree.path idx))) ∧
  ∀ sk c, Stealth.decapsulate sk c = none ↔ ∀ m d, Stealth.encapsulate (Stealth.address sk d) m ≠ c

theorem master_theorem_III_hvzk_and_public_schedule_privacy : Privacy :=
  ⟨smashies_hvzk_simulator_and_mlwe_hiding,matcher_privacy,uniform_query,
    fun shard idx path tree ok => EpochPir.vpir_merkle_sound_or_located_collision
      shard idx path tree.root tree ok rfl, Stealth.fo_reencrypt_rejects_tampered_ciphertext⟩

/-- Two committed guest calls may have a foreign invocation in between. -/
theorem two_calls_with_foreign {elf : ByteArray} (built : Program.build = .ok elf)
    {id : Pubkey} {d : Derive} {W U V F : World} {t u : Nat}
    (clean : ∀ k, (W k).owner = id → (W k).data.size = 0 ∨ (W k).data.get! 0 = 0)
    (clock : t ≤ u)
    (first : Body (assembleSlots Program.functions)
      (padZeroBytes ((8 - SpliffPages.rodata.size % 8) % 8) SpliffPages.rodata) id d t W U)
    (foreign : Foreign id (protectedToken id d) U V)
    (second : Body (assembleSlots Program.functions)
      (padZeroBytes ((8 - SpliffPages.rodata.size % 8) % 8) SpliffPages.rodata) id d u V F)
    (checked : CheckTurn.Checked id d [(V,F),(W,U)]) :
    HistorySafety id d [(V,F),(W,U)] F := by
  have safety := master_theorem_I_elf_safety_and_financial_refinement built
  obtain ⟨img,parse,_,_,safe⟩ := safety.1
  obtain ⟨img',parse',_,ro,_⟩ := (assemble_checked_sound
    (fs := Program.functions) (ro := SpliffPages.rodata) built).2.2
  have eq := Except.ok.inj (parse'.symm.trans parse)
  subst img'
  apply safe id d _ u F _ checked
  rw [ro]
  exact .ran (.other (.ran (.deployed (s := t) clean) (Nat.le_refl _) (safety.2.1 _ _ _ _ _ first))
    clock foreign) (Nat.le_refl _) (safety.2.1 _ _ _ _ _ second)

/-- Two actual bounty payments, followed by recovery of all remaining escrow. -/
theorem paid_lease_example :
    ∃ b, DreggLease.DreggLeaseLife 100 10 6 b ∧ b.parkedPrincipal = 100 ∧
      DreggLease.ownerClose b.owner b = some 104 := by
  let a : DreggLease.Book := ⟨zero32,zero32,100,10,3,0,110⟩
  let b := {a with bountyRemaining := 7, lastProgress := 1, escrowBalance := 107}
  let c := {b with bountyRemaining := 4, lastProgress := 2, escrowBalance := 104}
  have init : DreggLease.DreggLeaseLife 100 10 0 a := .opened _ _ _ _
  have ab : DreggLease.claimStep a ⟨Layout.MAGIC_ORDER_U64,1,1⟩ 3 b := ⟨rfl,rfl⟩
  have bc : DreggLease.claimStep b ⟨Layout.MAGIC_ORDER_U64,2,2⟩ 3 c := ⟨rfl,rfl⟩
  exact ⟨c,.claimed _ (.claimed _ init ab) bc,rfl,rfl⟩

/-- Two transfers between initially funded wallets, in a world without
program records. Foreign invocations do not populate the guest receipt log. -/
private def walletKey (n : UInt8) := ByteArray.mk (Array.replicate 32 n)

private def wallets (a b : UInt64) : World := fun k =>
  ⟨if k == walletKey 1 then a else if k == walletKey 2 then b else 0,.empty,zero32,false⟩

private theorem wallet_balances (a b : UInt64) :
    (wallets a b (walletKey 1)).lamports = a ∧ (wallets a b (walletKey 2)).lamports = b ∧
    (wallets a b zero32).lamports = 0 ∧ ∀ k, (wallets a b k).executable = false :=
  ⟨rfl,rfl,rfl,fun _ => rfl⟩

private theorem wallet_frame (a b c d : UInt64) (derive : Derive) :
    Foreign testProgramId (protectedToken testProgramId derive) (wallets a b) (wallets c d) := by
  constructor
  · intro k _ _ nonempty
    exact False.elim (Nat.lt_irrefl 0 nonempty)
  · intro k _ _ _ i hi
    exact False.elim (Nat.not_lt_zero i hi)
  · intro k h
    have bad := ((tokenProfile_iff _).mp h.1).2.1
    exact False.elim ((by decide : (0 : Nat) ≠ Layout.SPL_TOKEN_DATA_LEN) bad)

def ForeignExample (elf : ByteArray) : Prop :=
  ∃ (img : LoadedElf) (d : Derive),
    parseSbpfV3Elf elf = .ok img ∧ decodeSlots img.text = .ok (assembleSlots Program.functions) ∧
    Life testProgramId (assembleSlots Program.functions) img.rodata d
      (protectedToken testProgramId d) [] 1 (wallets 8 2) ∧
    Life testProgramId (assembleSlots Program.functions) img.rodata d
      (protectedToken testProgramId d) [] 2 (wallets 5 5) ∧
    (wallets 8 2 (walletKey 1)).lamports ≠ (wallets 5 5 (walletKey 1)).lamports ∧
    HistorySafety testProgramId d [] (wallets 5 5)

theorem foreign_example {elf : ByteArray} (safety : Safety elf) : ForeignExample elf := by
  obtain ⟨img,parsed,_,decoded,safe⟩ := safety.1
  let d : Derive := fun _ _ => (zero32,0)
  let live := Life testProgramId (assembleSlots Program.functions) img.rodata d
    (protectedToken testProgramId d) []
  have initial : live 0 (wallets 10 0) := .deployed (fun _ _ => .inl rfl)
  have paid : live 1 (wallets 8 2) := .other initial (by decide) (wallet_frame _ _ _ _ _)
  have final : live 2 (wallets 5 5) := .other paid (by decide) (wallet_frame _ _ _ _ _)
  exact ⟨img,d,parsed,decoded,paid,final,by rw [(wallet_balances 8 2).1,(wallet_balances 5 5).1]; decide,
    safe _ _ _ _ _ final (by intro e he; cases he)⟩

/-- An actual rollover at capacity, then an archived one-unit withdrawal.
The ELF premise is kept visible. The forest and bounty witnesses are
model runs and do not supply the body executions in two_calls_with_foreign. -/
theorem master_theorems_nonvacuous_on_production_elf {elf : ByteArray}
    (built : Program.build = .ok elf) :
    Safety elf ∧ Progress ∧ Privacy ∧ ForeignExample elf ∧
    (∃ s n t, ForestInv s ∧ n ∈ s.liveNotes ∧ s.activeLeafCount = 4294967296 ∧
      ForestVaultSys.step () s .rolloverEpoch none (rolloverEpoch s) ∧
      ForestVaultSys.step () (rolloverEpoch s) (.withdraw n) (some (ASSET_MINT_A,1)) t ∧
      ForestInv t ∧ t.liveNotes = [] ∧ ProgressAt t) ∧
    (∃ b, DreggLease.DreggLeaseLife 100 10 6 b ∧ b.parkedPrincipal = 100 ∧
      DreggLease.ownerClose b.owner b = some 104) := by
  obtain ⟨n,s,t,_,_,_,mem,full,_,roll,_,_,withdraw,inv,_,empty⟩ := rollover_boundary_withdrawal
  have safe := master_theorem_I_elf_safety_and_financial_refinement built
  exact ⟨safe,
    master_theorem_II_universal_progress_and_drainability,
    master_theorem_III_hvzk_and_public_schedule_privacy,foreign_example safe,
    ⟨s.toForestVault,n,t,s.inv,mem,full,roll,withdraw,inv,empty,
      (always_unfold_iff.mp (continuous_progress t inv)).1⟩,paid_lease_example⟩

end
end Smashies.MasterSystemTheorems
