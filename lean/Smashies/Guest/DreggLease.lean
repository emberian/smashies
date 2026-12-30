-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Lang.GuestDsl

/-! Optional keeper bonds and job escrows. The registry commits to a
measurement, address binding and endpoint. Quote verification is external. -/
namespace Smashies.DreggLease
open GuestDsl Sbpf Stm Layout AccountWalk Custody SpliffAbi

def dreggMint : ByteArray := dreggMintWords.foldl pushU64LE ByteArray.empty

theorem dregg_mint_words_exact : dreggMint.data.toList =
    [0x07,0xe0,0xc6,0x56,0x63,0xf8,0xa2,0x65,0x1c,0xd2,0x49,0xdf,0x49,0x34,0x2c,0x8d,
     0xd5,0xff,0x9d,0x94,0x6f,0x1b,0x21,0x2f,0x3d,0xc4,0x84,0x98,0x0a,0xf7,0x98,0x0f] := by decide

theorem attestation_stealth_binding_domain_separated :
    TAG_TEE_ATTEST = 0x3c ∧ TAG_TEE_ATTEST ∉
      [TAG_MERKLE_NODE,TAG_NOTE_COMMIT,TAG_OWNER_PK,TAG_NULLIFIER,TAG_DUMMY_NF,
       TAG_COVENANT,TAG_COV_SPEC,TAG_ORDER_POL,TAG_FILL_SALT,TAG_CANCEL_PK,TAG_CROSS_LOT,
       TAG_AMM_STATE,TAG_PERP_POS,TAG_PERP_STATE,TAG_PROP_STATE,TAG_STEALTH,TAG_TACHYON,
       TAG_EPOCH_PIR,TAG_FS_U1,TAG_FS_U2,TAG_FS_ALPHA,TAG_FS_SUMCHECK,TAG_FS_CASCADE,
       TAG_FS_GAUSS] ∧ TAG_TEE_ATTEST.toNat > 0x3b := by decide

theorem tier_slots_monotone_and_positive {parkedPrincipal minParkDregg : Nat}
    (funded : parkedPrincipal ≥ minParkDregg) (positive : minParkDregg > 0) :
    1 ≤ parkedPrincipal / minParkDregg ∧
    ∀ more, parkedPrincipal ≤ more → parkedPrincipal / minParkDregg ≤ more / minParkDregg :=
  ⟨(Nat.le_div_iff_mul_le positive).mpr (by simpa using funded),
   fun _ h => Nat.div_le_div_right h⟩

def dreggTransfer (withdraw : Bool)
    (recordIdx userAtaIdx escrowAtaIdx mintIdx authIdx tokenProgIdx : Nat) (amt : Expr) : Stm :=
  checkedTransfer withdraw userAtaIdx escrowAtaIdx mintIdx authIdx tokenProgIdx amt
    (.all [fixedKey (acctKeyAddr mintIdx) dreggMintWords, check .eq (get mintIdx 44 .b1) 6,
      dreggAuthority recordIdx authIdx])

private def signerAccounts (n : Nat) := Stm.all (count n :: (signerRw 0).guards)

private def nodeRo := typedAcctRo "node" 1 KEEPER_NODE_LEN MAGIC_KEEPER_NODE
private def activeNode := Stm.all [nodeRo.guard, check .eq (nodeRo.get K_STATUS) 1]
private def activeLease (lease : Acct "lease" .rw) (escrow : Nat) := Stm.all [
  lease.guard, check .eq (lease.get D_STATUS) 1, equal (lease.data D_ESCROW) (acctKeyAddr escrow)]

def keeperRegister : Stm :=
  let node := freshRw "node" 1 KEEPER_NODE_LEN
  let join := Stm.all [
    size 146, node.guard,
    check .ge (ix 2) (num MIN_KEEPER_BOND_DREGG), check .gt (ix 10) 0,
    check .ge (ix 26) 1, check .le (ix 26) 3,
    check .ne (.bin .or (orWords (ixPtr 34)) (.bin .or (ix 66) (ix 74))) 0,
    check .ne (orWords (ixPtr 82)) 0, check .ne (orWords (ixPtr 114)) 0,
    requireDataLenGe 3 SPL_TOKEN_DATA_LEN, check .eq (get 3 SPL_OFF_AMOUNT) 0,
    dreggTransfer false 1 2 3 4 5 6 (ix 2),
    node.put 0 (.lit MAGIC_KEEPER_NODE), node.copy K_OPERATOR (acctKeyAddr 0),
    node.copy K_BOND_ATA (acctKeyAddr 3),
    node.copyWords K_BONDED (ixPtr 2) 18, node.put K_STATUS 1]
  let current := writable "node" 1
  let retire := Stm.all [
    size 2, check .eq (byte 1) 1, current.guard, activeNode,
    equal (current.data K_OPERATOR) (acctKeyAddr 0),
    equal (current.data K_BOND_ATA) (acctKeyAddr 3),
    dreggTransfer true 1 2 3 4 5 6 (current.get K_BONDED),
    current.put K_BONDED 0, current.put K_STATUS 2]
  .all [signerAccounts 7, check .ge ixLen 2, .ite (test .eq (byte 1) 0) join retire]

/-- Open observes only live targets. A final perp settlement advances the
watermark once beyond maturity. A cancelled order never earns a bounty. -/
def readTargetProgress (dest : HeapWord) (targetIdx : Nat) (claim := false) : Stm :=
  let status := get targetIdx L_STATUS
  let maturity := get targetIdx L_MATURITY
  let order := Stm.all [
    check .eq (acctDataLen targetIdx) (num ORDER_DATA_LEN),
    check .ge (get targetIdx O_OFF_STATUS) (num ORDER_STATUS_ACTIVE),
    check .le (get targetIdx O_OFF_STATUS)
      (num (if claim then ORDER_STATUS_SMASHED else ORDER_STATUS_ACTIVE)) ERR_ORDER_NOT_ACTIVE,
    dest.set (get targetIdx O_GENERATION)]
  let perp := Stm.all [
    check .eq (get targetIdx 0) (.lit MAGIC_LEASE),
    check .eq (acctDataLen targetIdx) (num LEASE_LEN),
    check .ge status 1, check .le status (if claim then 2 else 1) ERR_ORDER_NOT_ACTIVE,
    dest.set maturity,
    if claim then .ite (test .eq status 2)
      (.all [check .lt maturity 0xffffffffffffffff ERR_FEE_OVERFLOW,
        dest.set (maturity + 1)]) .nop else .nop]
  .all [requireOwnedByProgram targetIdx, requireDataLenGe targetIdx 8,
    .ite (test .eq (get targetIdx 0) (.lit MAGIC_ORDER_U64)) order perp]

def keeperLeaseOpenFrame : FrameM Stm := withWord fun progress =>
  let lease := freshRw "lease" 2 DREGG_LEASE_LEN
  let total := ix 1 + ix 9
  pure <| .all [
    signerAccounts 9, size 57, activeNode, lease.guard,
    check .ge (ix 1) (get 1 K_MIN_PARK), check .ge (ix 17) (get 1 K_MIN_BOUNTY),
    check .ge total (ix 1) ERR_FEE_OVERFLOW, check .ne (orWords (ixPtr 25)) 0,
    readTargetProgress progress 3, requireDataLenGe 5 SPL_TOKEN_DATA_LEN, check .eq (get 5 SPL_OFF_AMOUNT) 0,
    dreggTransfer false 2 4 5 6 7 8 total,
    lease.put 0 (.lit MAGIC_DREGG_LEASE), lease.copy D_OWNER (acctKeyAddr 0),
    lease.copy D_NODE (acctKeyAddr 1), lease.copy D_ESCROW (acctKeyAddr 5),
    lease.copy D_TARGET (acctKeyAddr 3), lease.copy D_JOB (ixPtr 25),
    lease.copyWords D_PRINCIPAL (ixPtr 1) 3,
    lease.put D_PROGRESS progress.get, lease.put D_STATUS 1]

def keeperLeaseOpen := runFrame keeperLeaseOpenFrame

def keeperLeaseClaimFrame : FrameM Stm :=
  withWord fun current => withWord fun countSteps => withWord fun due =>
  let lease := typedAcctRw "lease" 2 DREGG_LEASE_LEN MAGIC_DREGG_LEASE
  let progress := current.get
  let last := lease.get D_PROGRESS
  let pool := lease.get D_REMAINING
  let rate := lease.get D_RATE
  let steps := countSteps.get
  let amount := due.get
  let principal := lease.get D_PRINCIPAL
  let backed := Stm.all [check .ge (principal + pool) principal ERR_FEE_OVERFLOW,
    check .ge (get 5 SPL_OFF_AMOUNT) (principal + pool) ERR_RESERVE_UNDERFLOW]
  pure <| .all [
    signerAccounts 9, size 1, nodeRo.guard, activeLease lease 5,
    equal (lease.data D_NODE) (acctKeyAddr 1), equal (acctDataAddr 1 K_OPERATOR) (acctKeyAddr 0),
    equal (lease.data D_TARGET) (acctKeyAddr 3), readTargetProgress current 3 true,
    check .gt progress last, check .gt pool 0, check .gt rate 0,
    .ite (test .eq (get 3 0) (.lit MAGIC_ORDER_U64))
      (countSteps.set (progress - last)) (countSteps.set 1),
    check .le steps (.bin .div 0xffffffffffffffff rate) ERR_FEE_OVERFLOW,
    due.set (steps * rate), .ite (test .gt amount pool) (due.set pool) .nop,
    check .gt amount 0, requireDataLenGe 5 SPL_TOKEN_DATA_LEN, backed,
    dreggTransfer true 2 4 5 6 7 8 amount,
    lease.put D_REMAINING (pool - amount), lease.put D_PROGRESS progress, backed]

def keeperLeaseClaim := runFrame keeperLeaseClaimFrame

def keeperLeaseClose : Stm :=
  let lease := typedAcctRw "lease" 1 DREGG_LEASE_LEN MAGIC_DREGG_LEASE
  let principal := lease.get D_PRINCIPAL
  let refund := principal + lease.get D_REMAINING
  .all [
    signerAccounts 7, size 1, activeLease lease 3, equal (lease.data D_OWNER) (acctKeyAddr 0),
    check .ge refund principal ERR_FEE_OVERFLOW,
    .ite (test .gt refund 0) (dreggTransfer true 1 2 3 4 5 6 refund) .nop,
    lease.put D_PRINCIPAL 0, lease.put D_REMAINING 0, lease.put D_STATUS 2]

/-- Drop commands along the right spine of a `Stm.all` sequence. -/
private def commandTail : Nat → Stm → Stm
  | 0, s => s
  | n+1, .seq _ b => commandTail n b
  | _+1, _ => .nop

private def commandAt (n : Nat) (s : Stm) : Stm :=
  match commandTail n s with
  | .seq a _ => a
  | other => other

/-- These certificates constrain the guest statement tree before compilation.
    They do not assume successful execution or discharge the VM refinement. -/
theorem registry_bond_directions :
    match commandAt 2 keeperRegister with
    | .ite mode join retire =>
      mode = test .eq (byte 1) 0 ∧
      commandAt 11 join = dreggTransfer false 1 2 3 4 5 6 (ix 2) ∧
      commandAt 6 retire = dreggTransfer true 1 2 3 4 5 6 (get 1 K_BONDED)
    | _ => False := by
  exact And.intro rfl (And.intro rfl rfl)

-- Independent coordinates for the command certificates and execution proof.
def progressSlot : HeapWord := ⟨(place H_SCRATCH_BASE 8).1⟩

/-- Pin the live and final status bounds independently of the callers, including
the checked increment that makes the final settlement claimable once. -/
theorem target_progress_modes (dest : HeapWord) (i : Nat) :
    match commandAt 2 (readTargetProgress dest i false), commandAt 2 (readTargetProgress dest i true) with
    | .ite _ openOrd openPerp, .ite _ claimOrd claimPerp =>
      commandAt 2 openOrd = check .le (get i O_OFF_STATUS) (num ORDER_STATUS_ACTIVE) ERR_ORDER_NOT_ACTIVE ∧
      commandAt 2 claimOrd = check .le (get i O_OFF_STATUS) (num ORDER_STATUS_SMASHED) ERR_ORDER_NOT_ACTIVE ∧
      commandAt 3 openPerp = check .le (get i L_STATUS) 1 ERR_ORDER_NOT_ACTIVE ∧
      commandAt 3 claimPerp = check .le (get i L_STATUS) 2 ERR_ORDER_NOT_ACTIVE ∧
      commandAt 4 openPerp = dest.set (get i L_MATURITY) ∧ commandTail 5 openPerp = .nop ∧
      commandAt 4 claimPerp = dest.set (get i L_MATURITY) ∧
      commandTail 5 claimPerp = .ite (test .eq (get i L_STATUS) 2)
        (.all [check .lt (get i L_MATURITY) 0xffffffffffffffff ERR_FEE_OVERFLOW,
          dest.set (get i L_MATURITY + 1)]) .nop
    | _, _ => False := by
  repeat' first | apply And.intro | rfl

theorem lease_open_funds_principal_and_pool :
    commandAt 6 keeperLeaseOpen = check .ge (ix 1 + ix 9) (ix 1) ERR_FEE_OVERFLOW ∧
    commandAt 8 keeperLeaseOpen = readTargetProgress progressSlot 3 false ∧
    commandAt 11 keeperLeaseOpen = dreggTransfer false 2 4 5 6 7 8 (ix 1 + ix 9) ∧
    commandAt 18 keeperLeaseOpen = .memcpyWords (acctDataAddr 2 D_PRINCIPAL) (ixPtr 1) 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem lease_claim_debits_only_bounty :
    let principal := get 2 D_PRINCIPAL
    let pool := get 2 D_REMAINING
    let steps : HeapWord := ⟨(place (place H_SCRATCH_BASE 8).2 8).1⟩
    let amount : HeapWord := ⟨(place (place (place H_SCRATCH_BASE 8).2 8).2 8).1⟩
    let progress := progressSlot.get
    let due := amount.get
    let coverage := Stm.all [check .ge (principal + pool) principal ERR_FEE_OVERFLOW,
      check .ge (get 5 SPL_OFF_AMOUNT) (principal + pool) ERR_RESERVE_UNDERFLOW]
    commandAt 7 keeperLeaseClaim = readTargetProgress progressSlot 3 true ∧
    commandAt 11 keeperLeaseClaim = .ite (test .eq (get 3 0) (.lit MAGIC_ORDER_U64))
      (steps.set (progress - get 2 D_PROGRESS)) (steps.set 1) ∧
    commandAt 13 keeperLeaseClaim = amount.set (steps.get * get 2 D_RATE) ∧
    commandAt 14 keeperLeaseClaim = .ite (test .gt due pool) (amount.set pool) .nop ∧
    commandAt 17 keeperLeaseClaim = coverage ∧
    commandAt 18 keeperLeaseClaim = dreggTransfer true 2 4 5 6 7 8 due ∧
    commandAt 19 keeperLeaseClaim = put 2 D_REMAINING (pool - due) ∧
    commandAt 20 keeperLeaseClaim = put 2 D_PROGRESS progress ∧
    commandTail 21 keeperLeaseClaim = coverage :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lease_close_refunds_and_clears :
    let refund := get 1 D_PRINCIPAL + get 1 D_REMAINING
    commandAt 4 keeperLeaseClose = check .ge refund (get 1 D_PRINCIPAL) ERR_FEE_OVERFLOW ∧
    commandAt 5 keeperLeaseClose = .ite (test .gt refund 0)
      (dreggTransfer true 1 2 3 4 5 6 refund) .nop ∧
    commandAt 6 keeperLeaseClose = put 1 D_PRINCIPAL 0 ∧
    commandAt 7 keeperLeaseClose = put 1 D_REMAINING 0 ∧
    commandAt 8 keeperLeaseClose = put 1 D_STATUS 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! Natural-number accounting for successful transfers, starting with an
empty escrow. External donations are outside this equality model. The
guest accepts surplus backing and refunds only the recorded liability. -/
structure Target where
  tag : UInt64
  status : Nat
  counter : Nat

def Target.current (t : Target) : Nat :=
  if t.tag == MAGIC_LEASE && t.status == 2 then t.counter + 1 else t.counter

def claimAllowed (t : Target) (last : Nat) : Bool :=
  ((t.tag == MAGIC_ORDER_U64 && t.status ≥ ORDER_STATUS_ACTIVE && t.status ≤ ORDER_STATUS_SMASHED) ||
   (t.tag == MAGIC_LEASE && t.status ≥ 1 && t.status ≤ 2)) &&
    last < t.current && t.current < 2^64

theorem cancelled_order_pays_zero_keeper_bounty (generation last : Nat) :
    claimAllowed ⟨MAGIC_ORDER_U64, ORDER_STATUS_CANCELLED, generation + 1⟩ last = false := by
  simp [claimAllowed, ORDER_STATUS_CANCELLED, ORDER_STATUS_SMASHED]

structure Book where
  owner : World.Pubkey
  escrowAta : World.Pubkey
  parkedPrincipal : Nat
  bountyRemaining : Nat
  bountyPerExec : Nat
  lastProgress : Nat
  escrowBalance : Nat

def earnedBounty (b : Book) (t : Target) : Nat :=
  let steps := if t.tag == MAGIC_ORDER_U64 then t.current - b.lastProgress else 1
  steps * b.bountyPerExec

theorem order_bounty (b : Book) (t : Target) (order : t.tag = MAGIC_ORDER_U64) :
    t.current = t.counter ∧
    earnedBounty b t = (t.counter - b.lastProgress) * b.bountyPerExec := by
  have diff : MAGIC_ORDER_U64 ≠ MAGIC_LEASE := by decide
  simp [Target.current,earnedBounty,order,diff]

theorem perp_bounty (b : Book) (t : Target) (perp : t.tag = MAGIC_LEASE) :
    t.current = (if t.status = 2 then t.counter + 1 else t.counter) ∧
    earnedBounty b t = b.bountyPerExec := by
  have diff : MAGIC_LEASE ≠ MAGIC_ORDER_U64 := by decide
  simp [Target.current,earnedBounty,perp,diff]

def payableBounty (b : Book) (t : Target) : Option Nat :=
  let earned := earnedBounty b t
  let amount := min b.bountyRemaining earned
  if claimAllowed t b.lastProgress && earned < 2^64 && amount > 0 &&
      b.parkedPrincipal + b.bountyRemaining ≤ b.escrowBalance then some amount
  else none

def claimStep (b : Book) (t : Target) (amount : Nat) (next : Book) : Prop :=
  payableBounty b t = some amount ∧ next = {b with
    bountyRemaining := b.bountyRemaining - amount
    lastProgress := t.current
    escrowBalance := b.escrowBalance - amount}

/-- The history ends immediately before owner close. Each edge records
the amount actually paid and the target observed by the claim. -/
inductive DreggLeaseLife (principal pool : Nat) : Nat → Book → Prop where
  | opened (owner escrow : World.Pubkey) (rate initial : Nat) :
      DreggLeaseLife principal pool 0 ⟨owner,escrow,principal,pool,rate,initial,principal+pool⟩
  | claimed {total b amount next} (t : Target) :
      DreggLeaseLife principal pool total b → claimStep b t amount next →
      DreggLeaseLife principal pool (total+amount) next

variable {principal pool total amount : Nat} {b next : Book} {t : Target}

theorem keeper_claim_preserves_parked_principal_exact (step : claimStep b t amount next) :
    next.parkedPrincipal = b.parkedPrincipal ∧ amount ≤ b.bountyRemaining ∧
    0 < amount ∧ b.lastProgress < next.lastProgress ∧ next.lastProgress = t.current ∧
    next.bountyRemaining + amount = b.bountyRemaining ∧
    next.escrowBalance + amount = b.escrowBalance ∧ next.owner = b.owner ∧
    next.escrowAta = b.escrowAta ∧ amount = min b.bountyRemaining (earnedBounty b t) ∧
    (b.escrowBalance = b.parkedPrincipal + b.bountyRemaining →
      next.escrowBalance = b.parkedPrincipal + next.bountyRemaining) := by
  obtain ⟨pay,rfl⟩ := step
  simp only [payableBounty] at pay
  split at pay
  · rename_i ok
    simp only [claimAllowed, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain rfl := Option.some.inj pay
    dsimp
    have le := Nat.min_le_left b.bountyRemaining (earnedBounty b t)
    refine ⟨rfl,le,ok.1.2,ok.1.1.1.1.2,rfl,Nat.sub_add_cancel le,
      Nat.sub_add_cancel (by omega),rfl,rfl,rfl,?_⟩
    omega
  · contradiction

theorem previous_claim (life : DreggLeaseLife principal pool total b) (paid : total > 0) :
    ∃ prev before target amt, DreggLeaseLife principal pool prev before ∧
      claimStep before target amt b ∧ total = prev + amt ∧ before.lastProgress < b.lastProgress := by
  cases life with
  | opened => contradiction
  | claimed target prior step =>
    exact ⟨_,_,target,_,prior,step,rfl,(keeper_claim_preserves_parked_principal_exact step).2.2.2.1⟩

theorem history_balance (life : DreggLeaseLife principal pool total b) :
    b.parkedPrincipal = principal ∧ b.escrowBalance = principal + b.bountyRemaining ∧
    total + b.bountyRemaining = pool := by
  induction life with
  | opened => simp
  | claimed _ _ step ih =>
    obtain ⟨_,_,_,_,_,_,_,_⟩ := keeper_claim_preserves_parked_principal_exact step
    omega

def ownerClose (signer : World.Pubkey) (b : Book) : Option Nat :=
  let refund := b.parkedPrincipal + b.bountyRemaining
  if signer == b.owner && refund ≤ b.escrowBalance then some refund else none

theorem owner_close_recovers_full_principal_and_unspent_bounty
    (life : DreggLeaseLife principal pool total b) :
    ∃ refund, ownerClose b.owner b = some refund ∧
      total + refund = principal + pool ∧ principal ≤ refund := by
  obtain ⟨hp,hb,ht⟩ := history_balance life
  refine ⟨b.escrowBalance, ?_, by omega, by omega⟩
  simp [ownerClose,hp,hb]

structure Node where
  operator : World.Pubkey
  bondAta : World.Pubkey
  bondedDregg : Nat
  status : Nat

/-- Retirement debits only the bond account and credits the operator's
token account. The lease record is read independently of node status. -/
def retireNode (n : Node) (wallet : World.Pubkey) (balances : World.Pubkey → Nat) :=
  ({n with status := 2, bondedDregg := 0}, fun k =>
    if k == n.bondAta then balances k - n.bondedDregg
    else if k == wallet then balances k + n.bondedDregg else balances k)

theorem retired_keeper_cannot_strand_existing_lease (n : Node) (wallet : World.Pubkey)
    (balances : World.Pubkey → Nat) (separate : wallet ≠ n.bondAta)
    (backed : n.bondedDregg ≤ balances n.bondAta) :
    let (retired,after) := retireNode n wallet balances
    retired.status = 2 ∧ retired.bondedDregg = 0 ∧ retired.operator = n.operator ∧
    after wallet = balances wallet + n.bondedDregg ∧
    after n.bondAta + n.bondedDregg = balances n.bondAta ∧
    ∀ {p q paid book}, DreggLeaseLife p q paid book →
      book.escrowAta ≠ n.bondAta → book.escrowAta ≠ wallet →
      balances book.escrowAta = book.escrowBalance →
      after book.escrowAta = book.escrowBalance ∧
      ownerClose book.owner {book with escrowBalance := after book.escrowAta} =
        some (p + book.bountyRemaining) := by
  dsimp only [retireNode]
  refine ⟨rfl, rfl, rfl, by simp [separate], by simp [Nat.sub_add_cancel backed], ?_⟩
  intro p q paid book life hb hw bal
  obtain ⟨hp,he,_⟩ := history_balance life
  simp [hb,hw,bal,ownerClose,hp,he]

end Smashies.DreggLease
