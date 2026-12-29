-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.EpochPir
import Smashies.FinancialCoalgebra

/-! Sponsored withdrawals and separately funded execution tips.
The receipt domain binds token account **addresses**. The wallet must
authenticate the destination and its SPL owner before authorizing a quote.
All accounting below is conditional on the stated runtime observations. -/
namespace Smashies.Paymaster

open World Layout Sbpf SpliffAbi Spliff ProgramProofs

abbrev Key := EpochPir.Digest

structure PaymasterQuote where
  recipientAta : Key
  relayerFeeAta : Key
  relayerFee : UInt64

def paymasterContext (q : PaymasterQuote) : ByteArray :=
  q.recipientAta.val ++ (q.relayerFeeAta.val ++ le q.relayerFee.toNat 8)

inductive PaymasterContext where
  | legacy (payer : Key)
  | sponsored (quote : PaymasterQuote)

def PaymasterContext.bytes : PaymasterContext → ByteArray
  | .legacy payer => payer.val
  | .sponsored q => paymasterContext q

def PaymasterContext.fee : PaymasterContext → UInt64
  | .legacy _ => 0
  | .sponsored q => q.relayerFee

def IX_WITHDRAW := IX_SETTLE_BASE + ACT_SHIELD_WITHDRAW

def PaymasterContext.instruction : PaymasterContext → ByteArray
  | .legacy _ => Spliff.tag IX_WITHDRAW.toUInt8
  | .sponsored q => putLE (Spliff.tag IX_WITHDRAW.toUInt8) q.relayerFee.toNat 8

def preimage (program vault : Key) (ctx : PaymasterContext) :=
  (program.val ++ vault.val) ++ ctx.bytes

private theorem fee_bytes (x : UInt64) :
    let b := fun i : Nat => (x.toNat >>> i).toUInt8
    (le x.toNat 8).data.toList = [b 0,b 8,b 16,b 24,b 32,b 40,b 48,b 56] := by
  simp only [le,putLE,Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

theorem withdrawal_wire_formats (payer program vault : Key) (q : PaymasterQuote) :
    IX_WITHDRAW = 9 ∧
    (PaymasterContext.legacy payer).instruction.data.toList = [9] ∧
    (PaymasterContext.legacy payer).fee = 0 ∧
    (PaymasterContext.legacy payer).bytes = payer.val ∧
    (PaymasterContext.legacy payer).bytes.size = 32 ∧
    (PaymasterContext.sponsored q).instruction = Spliff.tag 9 ++ le q.relayerFee.toNat 8 ∧
    (PaymasterContext.sponsored q).instruction.size = 9 ∧
    (PaymasterContext.sponsored q).fee = q.relayerFee ∧
    (PaymasterContext.sponsored q).bytes.size = 72 ∧
    (preimage program vault (.legacy payer)).size = 96 ∧
    (preimage program vault (.sponsored q)).size = 136 := by
  have h : (le q.relayerFee.toNat 8).size = 8 := by
    simpa using congrArg List.length (fee_bytes q.relayerFee)
  have wire : (PaymasterContext.sponsored q).instruction = Spliff.tag 9 ++ le q.relayerFee.toNat 8 := by
    simp only [PaymasterContext.instruction,le,putLE,Std.Legacy.Range.forIn_eq_forIn_range']
    rfl
  refine ⟨rfl,rfl,rfl,rfl,payer.property,wire,?_,rfl,?_⟩
  · rw [wire,ByteArray.size_append,h]
    rfl
  simp [preimage, PaymasterContext.bytes, paymasterContext, h, program.property,
    vault.property, payer.property, q.recipientAta.property, q.relayerFeeAta.property]

theorem withdrawal_contexts_disjoint (payer program vault : Key) (q : PaymasterQuote) :
    payer.val ≠ paymasterContext q ∧
    preimage program vault (.legacy payer) ≠ preimage program vault (.sponsored q) := by
  obtain ⟨_,_,_,_,a,_,_,_,b,c,d⟩ := withdrawal_wire_formats payer program vault q
  refine ⟨fun e => ?_, fun e => ?_⟩
  · change (paymasterContext q).size = 72 at b
    rw [← e, payer.property] at b
    contradiction
  · rw [e,d] at c
    contradiction

theorem withdrawal_mode_from_length (ctx : PaymasterContext) :
    (ctx.instruction.size = 1 ∧ ctx.bytes.size = 32 ∧ ctx.fee = 0) ∨
    (ctx.instruction.size = 9 ∧ ctx.bytes.size = 72 ∧
      ctx.instruction = Spliff.tag 9 ++ le ctx.fee.toNat 8) := by
  cases ctx with
  | legacy p => exact .inl ⟨rfl,p.property,rfl⟩
  | sponsored q =>
    obtain ⟨_,_,_,_,_,e,n,_,k,_⟩ := withdrawal_wire_formats
      q.recipientAta q.recipientAta q.relayerFeeAta q
    exact .inr ⟨n,k,e⟩

private theorem fee_injective {x y : UInt64} (e : le x.toNat 8 = le y.toNat 8) : x = y := by
  have h := congrArg (fun b : ByteArray => b.data.toList) e
  rw [fee_bytes, fee_bytes] at h
  have byte (n : Nat) : n.toUInt8.toNat = n % 256 := rfl
  simp [← UInt8.toNat_inj, byte, Nat.shiftRight_eq_div_pow] at h
  apply UInt64.toNat_inj.mp
  have := x.toNat_lt
  have := y.toNat_lt
  omega

theorem paymaster_domain_binds_recipient_and_fee_or_collision
    (program vault : Key) (s : SpliffStatement) (quoted submitted : PaymasterQuote)
    (authorized : s.domain = sha256 (preimage program vault (.sponsored quoted)))
    (matched : s.domain = sha256 (preimage program vault (.sponsored submitted))) :
    (submitted.recipientAta = quoted.recipientAta ∧
     submitted.relayerFeeAta = quoted.relayerFeeAta ∧ submitted.relayerFee = quoted.relayerFee) ∨
    Located.Collision [preimage program vault (.sponsored submitted)]
      [preimage program vault (.sponsored quoted)] := by
  by_cases e : preimage program vault (.sponsored submitted) =
      preimage program vault (.sponsored quoted)
  · have ctx := (Located.separate e rfl).2
    change paymasterContext submitted = paymasterContext quoted at ctx
    obtain ⟨r,tail⟩ := Located.separate ctx
      (submitted.recipientAta.property.trans quoted.recipientAta.property.symm)
    obtain ⟨f,fee⟩ := Located.separate tail
      (submitted.relayerFeeAta.property.trans quoted.relayerFeeAta.property.symm)
    exact .inl ⟨Subtype.ext r, Subtype.ext f, fee_injective fee⟩
  · exact .inr ⟨_,.head _,_,.head _,e,matched.symm.trans authorized⟩

/-- Integration boundary of the current private witness checker. -/
theorem current_withdrawal_context_width (s : SpliffStatement) (w : Witness)
    (h : checkWitness s w) (act : s.action = ACT_SHIELD_WITHDRAW) :
    w.context.size = 32 := by
  simp only [checkWitness, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  have width := h.2.2.2.2.1
  rw [act] at width
  exact width

/-! ## Exact SPL accounting -/

def tokenWord (W : World) (key : Pubkey) := readU64LE (W key).data SPL_OFF_AMOUNT
def tokenBalance (W : World) (key : Pubkey) := (tokenWord W key).toNat
def tokenOwner (W : World) (key : Pubkey) := sliceBytes (W key).data SPL_OFF_OWNER 32

/-- The guard on the vault liability is essential, even with excess reserves. -/
theorem paymaster_u64_split_exact
    {beforeRes afterRes beforeRec afterRec beforeRel afterRel amountOut relayerFee : UInt64}
    {priorLiability : Nat}
    (cap : relayerFee ≤ amountOut) (covered : amountOut.toNat ≤ priorLiability)
    (debit : afterRes ≤ beforeRes) (gross : beforeRes - afterRes = amountOut)
    (credit : beforeRec ≤ afterRec) (net : afterRec - beforeRec = amountOut - relayerFee)
    (earned : beforeRel ≤ afterRel) (fee : afterRel - beforeRel = relayerFee) :
    beforeRes.toNat = afterRes.toNat + amountOut.toNat ∧
    afterRec.toNat = beforeRec.toNat + (amountOut.toNat - relayerFee.toNat) ∧
    afterRel.toNat = beforeRel.toNat + relayerFee.toNat ∧
    beforeRes.toNat + beforeRec.toNat + beforeRel.toNat =
      afterRes.toNat + afterRec.toNat + afterRel.toNat ∧
    Posting priorLiability beforeRes.toNat (priorLiability - amountOut.toNat) afterRes.toNat := by
  have d := congrArg UInt64.toNat gross
  have n := congrArg UInt64.toNat net
  have f := congrArg UInt64.toNat fee
  rw [UInt64.toNat_sub_of_le _ _ debit] at d
  rw [UInt64.toNat_sub_of_le _ _ credit, UInt64.toNat_sub_of_le _ _ cap] at n
  rw [UInt64.toNat_sub_of_le _ _ earned] at f
  change afterRes.toNat ≤ beforeRes.toNat at debit
  change beforeRec.toNat ≤ afterRec.toNat at credit
  change beforeRel.toNat ≤ afterRel.toNat at earned
  change relayerFee.toNat ≤ amountOut.toNat at cap
  unfold Posting
  omega

def Initialized (W : World) (k : Pubkey) : Prop :=
  (W k).owner = tokenKey ∧ (W k).data.size = SPL_TOKEN_DATA_LEN ∧
  (W k).data.get! SPL_OFF_STATE = 1 ∧ readU32LE (W k).data 109 = 0

/-- Measurements at a single TransferChecked boundary. Only the two
writable accounts in that CPI can change their token words. -/
structure MeasuredLeg (W U : World) (src dst : Pubkey) (amount : UInt64) : Prop where
  debit : tokenWord U src ≤ tokenWord W src
  left : tokenWord W src - tokenWord U src = amount
  credit : tokenWord W dst ≤ tokenWord U dst
  right : tokenWord U dst - tokenWord W dst = amount
  owner : tokenOwner U dst = tokenOwner W dst
  token : (U dst).owner = tokenKey
  frame : ∀ k, k ≠ src → k ≠ dst → (W k).owner = tokenKey → U k = W k

structure Split (W M U : World) (reserve : Pubkey) (q : PaymasterQuote)
    (amountOut : UInt64) : Prop where
  reserveRecipient : reserve ≠ q.recipientAta.val
  reserveFee : reserve ≠ q.relayerFeeAta.val
  destinations : q.recipientAta.val ≠ q.relayerFeeAta.val
  cap : q.relayerFee ≤ amountOut
  recipient : Initialized W q.recipientAta.val
  feeAccount : Initialized W q.relayerFeeAta.val
  first : MeasuredLeg W M reserve q.recipientAta.val (amountOut - q.relayerFee)
  second : MeasuredLeg M U reserve q.relayerFeeAta.val q.relayerFee

theorem paymaster_split_transfer_balanced {W M U : World} {reserve : Pubkey}
    {q : PaymasterQuote} {amountOut : UInt64} {priorLiability : Nat}
    (split : Split W M U reserve q amountOut) (covered : amountOut.toNat ≤ priorLiability) :
    tokenBalance W reserve = tokenBalance U reserve + amountOut.toNat ∧
    tokenBalance U q.recipientAta.val = tokenBalance W q.recipientAta.val +
      (amountOut.toNat - q.relayerFee.toNat) ∧
    tokenBalance U q.relayerFeeAta.val = tokenBalance W q.relayerFeeAta.val + q.relayerFee.toNat ∧
    tokenBalance W reserve + tokenBalance W q.recipientAta.val + tokenBalance W q.relayerFeeAta.val =
      tokenBalance U reserve + tokenBalance U q.recipientAta.val + tokenBalance U q.relayerFeeAta.val ∧
    Posting priorLiability (tokenBalance W reserve)
      (priorLiability - amountOut.toNat) (tokenBalance U reserve) ∧
    tokenOwner U q.recipientAta.val = tokenOwner W q.recipientAta.val ∧
    tokenOwner U q.relayerFeeAta.val = tokenOwner W q.relayerFeeAta.val ∧
    Initialized W q.recipientAta.val := by
  have a := split.first
  have b := split.second
  have recFrame := b.frame _ split.reserveRecipient.symm split.destinations a.token
  have feeFrame := a.frame _ split.reserveFee.symm split.destinations.symm split.feeAccount.1
  have ra := (measured_transfer_balanced a.debit a.left a.credit a.right).1
  have rb := (measured_transfer_balanced b.debit b.left b.credit b.right).1
  rw [UInt64.toNat_sub_of_le _ _ split.cap] at ra
  have cap : q.relayerFee.toNat ≤ amountOut.toNat := split.cap
  have dec : tokenWord U reserve ≤ tokenWord W reserve := UInt64.le_trans b.debit a.debit
  have gross : tokenWord W reserve - tokenWord U reserve = amountOut := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ dec]
    omega
  have credit := a.credit
  have net := a.right
  let read := fun a : AccountState => readU64LE a.data SPL_OFF_AMOUNT
  have recWord : tokenWord U q.recipientAta.val = tokenWord M q.recipientAta.val :=
    congrArg read recFrame
  have feeWord : tokenWord M q.relayerFeeAta.val = tokenWord W q.relayerFeeAta.val :=
    congrArg read feeFrame
  rw [← recWord] at credit net
  have earned := b.credit
  have fee := b.right
  rw [feeWord] at earned fee
  obtain ⟨d,n,f,sum,post⟩ := paymaster_u64_split_exact split.cap covered dec gross credit net earned fee
  refine ⟨d,n,f,sum,post,?_,?_,split.recipient⟩
  · rw [← a.owner]
    unfold tokenOwner
    rw [recFrame]
  · rw [b.owner]
    unfold tokenOwner
    rw [feeFrame]

/-- A snapshot bridge for the affected asset. Other assets and other
invocations still need their ordinary posting and census evidence. -/
def SponsoredPost (W U : World) (x r y s : Nat) : Prop :=
  ∃ M reserve q amount, Split W M U reserve q amount ∧ amount.toNat ≤ x ∧
    y = x - amount.toNat ∧ r = tokenBalance W reserve ∧ s = tokenBalance U reserve

theorem paymaster_life_per_mint_solvency
    {id : Pubkey} {derive : Derive} {hist : List (World × World)}
    {code : Slots} {ro : ByteArray} {t : Nat} {W : World}
    (mixed : ∀ e ∈ hist, ∀ ks, Census id e.1 ks →
      ∃ next, Census id e.2 next ∧ ∀ a,
        let x := readBook id e.1 a ks
        let r := vault_spl_reserve id derive a e.1
        let y := readBook id e.2 a next
        let s := vault_spl_reserve id derive a e.2
        Posting x r y s ∨ SponsoredPost e.1 e.2 x r y s)
    (life : Life id code ro derive (protectedToken id derive) hist t W) :
    ∃ ks, Census id W ks ∧ ∀ a, readBook id W a ks ≤ vault_spl_reserve id derive a W := by
  apply life_per_mint_solvency _ life
  intro e he ks census
  obtain ⟨next, valid, steps⟩ := mixed e he ks census
  refine ⟨next,valid,fun a => ?_⟩
  rcases steps a with ordinary | ⟨_,_,_,_,split,covered,y,r,s⟩
  · exact ordinary
  · rw [y,r,s]
    exact (paymaster_split_transfer_balanced split covered).2.2.2.2.1

theorem split_at_u64_limit :
    Posting 100 18446744073709551615 0 18446744073709551515 ∧
    (97 : UInt64).toNat = (0 : UInt64).toNat + (100 - 3) ∧
    (18446744073709551615 : UInt64).toNat = (18446744073709551612 : UInt64).toNat + 3 := by
  obtain ⟨_,recPaid,feePaid,_,post⟩ := paymaster_u64_split_exact
    (beforeRes := 18446744073709551615) (afterRes := 18446744073709551515)
    (beforeRec := 0) (afterRec := 97) (beforeRel := 18446744073709551612)
    (afterRel := 18446744073709551615) (amountOut := 100) (relayerFee := 3)
    (priorLiability := 100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨post,recPaid,feePaid⟩

/-! ## Payer, rent and settlement -/

structure Costs where
  scratchLamports : Nat
  receiptLamports : Nat
  nullifierRentLamports : Nat
  txFeeLamports : Nat

def Costs.front (c : Costs) :=
  c.scratchLamports + c.receiptLamports + c.nullifierRentLamports + c.txFeeLamports

/-- The signer and owner checks are from ready and token 3 5 0. The
positive outlay is a funding premise on the *initial* world. A signer
bit alone cannot prove that account 0 paid the transaction fee. -/
theorem self_withdraw_requires_payer_sol_and_links_owner
    {W : World} {payer recipientAta : Pubkey} {txSigners : List Pubkey} {cost : Costs}
    (authorized : payer ∈ txSigners) (owner : tokenOwner W recipientAta = payer)
    (funded : cost.front ≤ (W payer).lamports.toNat) (fee : 0 < cost.txFeeLamports) :
    tokenOwner W recipientAta ∈ txSigners ∧ 0 < (W payer).lamports ∧
    (W (tokenOwner W recipientAta)).lamports ≠ 0 := by
  unfold Costs.front at funded
  have pos : 0 < (W payer).lamports.toNat := by omega
  rw [owner]
  exact ⟨authorized,pos,fun eq => by rw [eq] at pos; exact Nat.lt_irrefl 0 pos⟩

/-- Signed micro-USD change. Prices are scaled per token atom and per
lamport, with the same denominator. No rounding at the break-even point. -/
def relayerDelta (beforeSol afterSol beforeTokens afterTokens tokenPriceE6 solPriceE6 : Nat) : Int :=
  ((afterTokens : Int) - beforeTokens) * tokenPriceE6 +
    ((afterSol : Int) - beforeSol) * solPriceE6

theorem relayer_profitable_iff
    {beforeSol afterSol beforeTokens afterTokens fee rent txFee : Nat}
    (tokenPriceE6 solPriceE6 : Nat)
    (sol : beforeSol = afterSol + (rent + txFee))
    (tokens : afterTokens = beforeTokens + fee) :
    0 < relayerDelta beforeSol afterSol beforeTokens afterTokens tokenPriceE6 solPriceE6 ↔
    fee * tokenPriceE6 > (rent + txFee) * solPriceE6 := by
  rw [relayerDelta,
    show (afterTokens : Int) - beforeTokens = (fee : Int) by omega,
    show (afterSol : Int) - beforeSol = -((rent + txFee : Nat) : Int) by omega,
    Int.neg_mul, ← Int.natCast_mul, ← Int.natCast_mul]
  omega

theorem cost_and_price_examples :
    (Costs.mk 7 11 5 2).front = 25 ∧
    relayerDelta 90 83 10 14 6 2 = 10 ∧
    relayerDelta 90 83 10 14 7 4 = 0 ∧
    relayerDelta 90 83 10 14 3 2 = -2 := by decide

/-- F is the funded state after the split and nullifier creation, just
before the scratch and receipt closes. The two shortfalls paid to create
the nullifier accounts are aggregated into nullifierRentLamports. -/
structure Fronted (W F : World) (payer scratch receipt : Pubkey) (c : Costs) : Prop where
  paid : (W payer).lamports.toNat = (F payer).lamports.toNat + c.front
  scratchPaid : (F scratch).lamports.toNat = c.scratchLamports
  receiptPaid : (F receipt).lamports.toNat = c.receiptLamports
  separateScratch : payer ≠ scratch
  separateReceipt : payer ≠ receipt
  distinct : receipt ≠ scratch
  firstSafe : (F payer).lamports + (F scratch).lamports ≥ (F payer).lamports
  secondSafe : let G := closedWorld F scratch payer
               (G payer).lamports + (G receipt).lamports ≥ (G payer).lamports

def refundPair (F : World) (payer scratch receipt : Pubkey) :=
  closedWorld (closedWorld F scratch payer) receipt payer

theorem pair_refund_exact {W F : World} {payer scratch receipt : Pubkey} {c : Costs}
    (front : Fronted W F payer scratch receipt c) :
    let U := refundPair F payer scratch receipt
    (U scratch).lamports = 0 ∧ (U receipt).lamports = 0 ∧
    (U payer).lamports.toNat =
      (F payer).lamports.toNat + c.scratchLamports + c.receiptLamports ∧
    (W payer).lamports.toNat =
      (U payer).lamports.toNat + (c.nullifierRentLamports + c.txFeeLamports) ∧
    ∀ k, k ≠ payer → k ≠ scratch → k ≠ receipt → U k = F k := by
  let G := closedWorld F scratch payer
  obtain ⟨_,s,one,first⟩ := scratch_close_lamport_balanced F scratch payer
    front.separateScratch front.firstSafe
  obtain ⟨_,r,two,second⟩ := scratch_close_lamport_balanced G receipt payer
    front.separateReceipt front.secondSafe
  have same : G receipt = F receipt := first receipt front.distinct front.separateReceipt.symm
  rw [same, show (G payer).lamports.toNat = _ from one, front.scratchPaid,front.receiptPaid] at two
  refine ⟨?_,r,two,?_,fun k p s r => (second k r p).trans (first k s p)⟩
  · exact (congrArg AccountState.lamports
      (second scratch front.distinct.symm front.separateScratch.symm)).trans s
  · rw [front.paid,show (refundPair F payer scratch receipt payer).lamports.toNat = _ from two]
    simp [Costs.front,Nat.add_assoc]

/-- Only the submitter signs the withdrawal. Setup can have other
signers. The wallet key is absent from the writable accounts, while
its initialized token account is writable. -/
theorem virgin_wallet_zero_sol_unboarding_sound
    {W M F : World} {payer scratch receipt reserve virginOwner : Pubkey}
    {q : PaymasterQuote} {amountOut : UInt64} {priorLiability : Nat} {c : Costs}
    {otherSigners writable : List Pubkey} (tokenPriceE6 solPriceE6 : Nat)
    (split : Split W M F reserve q amountOut)
    (covered : amountOut.toNat ≤ priorLiability) (net : q.relayerFee < amountOut)
    (front : Fronted W F payer scratch receipt c)
    (owner : tokenOwner W q.recipientAta.val = virginOwner)
    (operator : tokenOwner W q.relayerFeeAta.val = payer)
    (empty : tokenBalance W q.recipientAta.val = 0)
    (virgin : (W virginOwner).lamports = 0)
    (unsigned : virginOwner ∉ otherSigners)
    (absent : virginOwner ∉ writable)
    (writes : ∀ k ∈ [payer,scratch,receipt], k ∈ writable)
    (frame : ∀ k, k ∉ writable → F k = W k)
    (keep : ∀ k ∈ [q.recipientAta.val,q.relayerFeeAta.val,reserve],
       k ≠ payer ∧ k ≠ scratch ∧ k ≠ receipt) :
    let U := refundPair F payer scratch receipt
    let txSigners := payer :: otherSigners
    (U virginOwner).lamports = 0 ∧ virginOwner ≠ payer ∧ virginOwner ∉ txSigners ∧
    tokenOwner U q.recipientAta.val = virginOwner ∧
    tokenBalance U q.recipientAta.val = amountOut.toNat - q.relayerFee.toNat ∧
    0 < tokenBalance U q.recipientAta.val ∧
    tokenOwner U q.relayerFeeAta.val = payer ∧
    tokenBalance U q.relayerFeeAta.val = tokenBalance W q.relayerFeeAta.val + q.relayerFee.toNat ∧
    Posting priorLiability (tokenBalance W reserve) (priorLiability - amountOut.toNat)
      (tokenBalance U reserve) ∧
    (U payer).lamports.toNat = (F payer).lamports.toNat + c.scratchLamports + c.receiptLamports ∧
    (W payer).lamports.toNat = (U payer).lamports.toNat + (c.nullifierRentLamports + c.txFeeLamports) ∧
    (0 < relayerDelta (W payer).lamports.toNat (U payer).lamports.toNat
      (tokenBalance W q.relayerFeeAta.val) (tokenBalance U q.relayerFeeAta.val) tokenPriceE6 solPriceE6 ↔
      q.relayerFee.toNat * tokenPriceE6 > (c.nullifierRentLamports + c.txFeeLamports) * solPriceE6) := by
  intro U txSigners
  obtain ⟨_,_,refund,cost,unchanged⟩ := pair_refund_exact front
  obtain ⟨_,recPaid,feePaid,_,post,toRecipient,toRelayer,_⟩ :=
    paymaster_split_transfer_balanced split covered
  have outside : virginOwner ∉ [payer,scratch,receipt] := fun h => absent (writes _ h)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
  obtain ⟨p,s,r⟩ := outside
  have stable : U virginOwner = W virginOwner :=
    (unchanged _ p s r).trans (frame _ absent)
  have fixed (k) (hk : k ∈ [q.recipientAta.val,q.relayerFeeAta.val,reserve]) : U k = F k :=
    unchanged k (keep k hk).1 (keep k hk).2.1 (keep k hk).2.2
  have a := fixed _ (.head _)
  have b := fixed _ (.tail _ (.head _))
  have d := fixed _ (.tail _ (.tail _ (.head _)))
  have eqPaid : tokenBalance U q.relayerFeeAta.val =
      tokenBalance W q.relayerFeeAta.val + q.relayerFee.toNat := by
    unfold tokenBalance tokenWord
    rw [b]
    exact feePaid
  refine ⟨by rw [stable,virgin],p,by simp [txSigners,p,unsigned],?_,?_,?_,?_,eqPaid,?_,
    refund,cost,relayer_profitable_iff _ _ cost eqPaid⟩
  · unfold tokenOwner
    rw [a]
    exact toRecipient.trans owner
  · rw [empty,Nat.zero_add] at recPaid
    unfold tokenBalance tokenWord
    rw [a]
    exact recPaid
  · have pos : q.relayerFee.toNat < amountOut.toNat := net
    have h : 0 < tokenBalance F q.recipientAta.val := by omega
    unfold tokenBalance tokenWord
    rw [a]
    exact h
  · unfold tokenOwner
    rw [b]
    exact toRelayer.trans operator
  · unfold tokenBalance tokenWord
    rw [d]
    exact post

/-! ## Withdraw handler

Account indices 0 through 11 are unchanged. In the nine-byte mode,
12 is the writable fee account and 13 is the optional observation.
Program.dispatch runs walkAccountsStm before calling a handler, so the
three SPL keys are distinct by ProgramProofs.stm_eval_sound. -/
section Guest
open Stm AccountWalk Custody Roots

/-- Like Custody.token, with the recipient's key bound by Roots.context
instead of requiring the SPL owner to be account 0. -/
private def recipientToken : Stm := .all [
  requireWritable 3, fixedKey (acctOwnerAddr 3) tokenId,
  check .eq (acctDataLen 3) (num SPL_TOKEN_DATA_LEN),
  equal (acctDataAddr 3 SPL_OFF_MINT) (acctKeyAddr 5),
  check .eq (get 3 SPL_OFF_STATE .b1) 1, check .eq (get 3 109 .b4) 0]

/-- The same validated vault signer and three seeds serve both CPIs.
Rebuild all four descriptors and reload both balances for each leg. -/
private def withdrawLeg (dst : Nat) (amount : Expr) : Stm :=
  let srcBal := get 4 SPL_OFF_AMOUNT
  let dstBal := get dst SPL_OFF_AMOUNT
  .all [
    save pre srcBal, save (pre+8) dstBal, check .ge srcBal amount ERR_RESERVE_UNDERFLOW,
    cAccount 0 4 true false, cAccount 1 5 false false, cAccount 2 dst true false,
    cAccount 3 6 false true,
    .storeHeap .b1 payload.toUInt16 12, save (payload+1) amount,
    .storeHeap .b1 (payload+9).toUInt16 (get 5 44 .b1),
    invoke 7 4 10 3,
    check .le srcBal (tmp pre) ERR_RESERVE_UNDERFLOW,
    check .eq (tmp pre - srcBal) amount ERR_RESERVE_UNDERFLOW,
    check .ge dstBal (tmp (pre+8)) ERR_RESERVE_UNDERFLOW,
    check .eq (dstBal - tmp (pre+8)) amount ERR_RESERVE_UNDERFLOW]

/-- Per-leg checks plus a final measurement against all three initial
balances. The aggregate snapshots follow Custody.pre and precede the PDA tag. -/
def paymasterTransfer (amountOut relayerFee : Expr) : Stm :=
  let net := amountOut - relayerFee
  let res := get 4 SPL_OFF_AMOUNT
  let recBal := get 3 SPL_OFF_AMOUNT
  let feeBal := get 12 SPL_OFF_AMOUNT
  .all [
    check .le relayerFee amountOut ERR_FEE_OVERFLOW,
    requireWritable 4, requireWritable 12, fixedKey (acctKeyAddr 7) tokenId,
    mint 5, recipientToken, token 12 5 0, reserve 4 5 6,
    authority 6, equal (acctKeyAddr 6) (acctDataAddr 1 V_OFF_AUTHORITY),
    check .ge res amountOut ERR_RESERVE_UNDERFLOW,
    save (pre+16) res, save (pre+24) recBal, save (pre+32) feeBal,
    withdrawLeg 3 net, withdrawLeg 12 relayerFee,
    check .le res (tmp (pre+16)) ERR_RESERVE_UNDERFLOW,
    check .eq (tmp (pre+16) - res) amountOut ERR_RESERVE_UNDERFLOW,
    check .ge recBal (tmp (pre+24)) ERR_RESERVE_UNDERFLOW,
    check .eq (recBal - tmp (pre+24)) net ERR_RESERVE_UNDERFLOW,
    check .ge feeBal (tmp (pre+32)) ERR_RESERVE_UNDERFLOW,
    check .eq (feeBal - tmp (pre+32)) relayerFee ERR_RESERVE_UNDERFLOW]

def fundedWithPaymaster : Stm :=
  let asset := rd (statement 2) S_ASSET .b1
  let amountOut := rd (statement 2) S_OUT
  let liabilityPtr := acctDataAddr 1 V_OFF_POOL_BAL + asset * 8
  .all [
    size 9, requireCountGe 13, ready ACT_SHIELD_WITHDRAW 0 2 8, optionalObservation 13,
    context 2 [(acctKeyAddr 3,32),(acctKeyAddr 12,32),(ixPtr 1,8)],
    check .le asset 1, check .gt amountOut 0,
    .ite (test .eq asset 0)
      (.all [equal (acctKeyAddr 4) (acctDataAddr 1 V_OFF_RESERVE_ATA),
             equal (acctKeyAddr 5) (acctDataAddr 1 V_MINT_A)])
      (.all [equal (acctKeyAddr 4) (acctDataAddr 1 V_RESERVE_B),
             equal (acctKeyAddr 5) (acctDataAddr 1 V_MINT_B)]),
    check .ge (rd liabilityPtr) amountOut ERR_RESERVE_UNDERFLOW,
    paymasterTransfer amountOut (ix 1),
    .store .b8 liabilityPtr 0 (rd liabilityPtr - amountOut),
    check .ge (get 4 SPL_OFF_AMOUNT) (rd liabilityPtr) ERR_RESERVE_UNDERFLOW,
    settle 0 2 8 9 11]

/-- Drop-in replacement for the IX_WITHDRAW slot of Program.handlers.
The alternate branch checks size 9 before reading any fee bytes. -/
def paymasterWithdrawStm : Stm :=
  .ite (test .eq ixLen 1) (funded true) fundedWithPaymaster

theorem paymaster_layout_fits :
    pre + 40 ≤ 13056 ∧ H_SHA_DESCS.toNat + 5 * 16 ≤ H_PDA_SEEDS.toNat ∧
    14 ≤ MAX_ACCOUNTS ∧ IX_WITHDRAW = 9 := by decide

end Guest


/-! ## Single-use crank reward

A public record attached to the live order or lease funds the tip
separately. Consuming that record and executing the checked action must
commit together. The current order and lease formats have no such record. -/

structure PermissionlessCrankTip where
  target : Key
  crankTip : UInt64
  maxTip : UInt64

/-- Debit the dedicated escrow and credit the token account of signer 0.
The arithmetic is deliberately independent of maker and LP cash. -/
def PermissionlessCrankTip.pay (t : PermissionlessCrankTip)
    (account0 owner : Pubkey) (escrow balance : UInt64) : Option (UInt64 × UInt64) :=
  if owner = account0 ∧ t.crankTip ≤ t.maxTip ∧ t.crankTip ≤ escrow ∧
      balance ≤ balance + t.crankTip then
    some (escrow - t.crankTip, balance + t.crankTip)
  else none

theorem crank_payment_iff (t : PermissionlessCrankTip) (account0 owner : Pubkey)
    (escrow balance remaining paid : UInt64) :
    t.pay account0 owner escrow balance = some (remaining,paid) ↔
      owner = account0 ∧ t.crankTip ≤ t.maxTip ∧
      remaining.toNat + t.crankTip.toNat = escrow.toNat ∧
      paid.toNat = balance.toNat + t.crankTip.toNat := by
  unfold PermissionlessCrankTip.pay
  constructor
  · intro h
    split at h
    · rename_i ok
      obtain ⟨eq,cap,backed,safe⟩ := ok
      obtain ⟨r,p⟩ := Prod.mk.inj (Option.some.inj h)
      rw [← r,← p,UInt64.toNat_sub_of_le _ _ backed,UInt64.toNat_add]
      change balance.toNat ≤ (balance + t.crankTip).toNat at safe
      rw [UInt64.toNat_add] at safe
      change t.crankTip.toNat ≤ escrow.toNat at backed
      have := t.crankTip.toNat_lt
      exact ⟨eq,cap,by omega,by omega⟩
    · contradiction
  · rintro ⟨eq,cap,r,p⟩
    have funded : t.crankTip.toNat ≤ escrow.toNat := by omega
    have tot : (balance + t.crankTip).toNat = paid.toNat := by
      rw [UInt64.toNat_add,← p,Nat.mod_eq_of_lt paid.toNat_lt]
    have safe : balance.toNat ≤ (balance + t.crankTip).toNat := by omega
    have rem : escrow - t.crankTip = remaining := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ funded]
      omega
    rw [ite_eq_left ⟨eq,cap,funded,safe⟩,rem,UInt64.toNat_inj.mp tot]

/-- The caller provides the authenticated, unspent public record. Its
target is O_ID on a fill and L_ID on expiry. Cash settlement uses the
existing beneficiary and reserve proof, including at extreme PnL. -/
theorem permissionless_crank_tip_zero_rug
    {s : SpliffStatement} {w : Witness} {t : PermissionlessCrankTip}
    {account0 owner : Pubkey} {escrow balance remaining paid : UInt64}
    (valid : checkWitness s w)
    (target : (s.action = ACT_FILL_ORDER ∧ t.target.val = w.context.extract 0 32) ∨
      (s.action = ACT_PERP_EXPIRE ∧ s.branch = 0 ∧ t.target.val = w.context.extract 96 128))
    (payment : t.pay account0 owner escrow balance = some (remaining,paid)) :
    owner = account0 ∧ t.crankTip ≤ t.maxTip ∧
    paid.toNat = balance.toNat + t.crankTip.toNat ∧
    remaining.toNat + paid.toNat = escrow.toNat + balance.toNat ∧
    ((s.action = ACT_FILL_ORDER ∧ t.target.val = w.context.extract 0 32 ∧
        w.out0.pk = w.terms.inbox ∧ w.terms.minOut ≤ w.out0.value) ∨
     (s.action = ACT_PERP_EXPIRE ∧ t.target.val = w.context.extract 96 128 ∧
        w.out0.pk = w.context.extract 160 192 ∧
        let new := Perp.PerpMarketState.read w.reserves 80
        new.reservedCap ≤ new.lpTotal ∧
        new.lpTotal + w.out0.value = (Perp.PerpMarketState.read w.reserves 0).lpTotal)) := by
  obtain ⟨own,limit,debit,credit⟩ := (crank_payment_iff _ _ _ _ _ _ _).mp payment
  refine ⟨own,limit,credit,by omega,?_⟩
  rcases target with ⟨fill,key⟩ | ⟨expire,cash,key⟩
  · have maker := (Coalgebra.witness_all_actions_balance_book valid).2.2.2.2.1
    exact .inl ⟨fill,key,maker (.inl fill)⟩
  · obtain ⟨_,_,pk,_,gross,_,backed⟩ := Perp.witness_cash_payout valid (.inr expire) cash
    exact .inr ⟨expire,key,pk,backed,gross⟩

theorem crank_payment_boundary (target : Key) :
    let t : PermissionlessCrankTip := ⟨target,3,3⟩
    t.pay target.val target.val 3 0 = some (0,3) ∧
    t.pay target.val target.val 2 0 = none ∧
    t.pay target.val target.val 3 18446744073709551613 = none ∧
    ({t with maxTip := 2}).pay target.val target.val 3 0 = none := by
  simp [PermissionlessCrankTip.pay]

/-- A full instance of the accounting model. The three SPL records
contain a mint, owner, little-endian balance and initialized state.
The payer fronts 35 lamports, receives 30 back and earns three atoms. -/
theorem sponsored_withdrawal_example :
    ∃ (W M F : World) (payer scratch receipt reserve wallet : Pubkey) (q : PaymasterQuote),
      Split W M F reserve q 100 ∧ Fronted W F payer scratch receipt ⟨10,20,4,1⟩ ∧
      let U := refundPair F payer scratch receipt
      (W wallet).lamports = 0 ∧ (U wallet).lamports = 0 ∧ wallet ∉ [payer] ∧
      tokenOwner U q.recipientAta.val = wallet ∧ tokenBalance U q.recipientAta.val = 97 ∧
      tokenOwner U q.relayerFeeAta.val = payer ∧ tokenBalance U q.relayerFeeAta.val = 3 ∧
      (U payer).lamports = 95 ∧
      0 < relayerDelta (W payer).lamports.toNat (U payer).lamports.toNat
        (tokenBalance W q.relayerFeeAta.val) (tokenBalance U q.relayerFeeAta.val) 2 1 := by
  let key := fun n : UInt8 => (⟨⟨Array.replicate 32 n⟩, by
    change (Array.replicate 32 n).size = 32
    exact Array.size_replicate⟩ : Key)
  let payer := (key 1).val
  let scratch := (key 2).val
  let receipt := (key 3).val
  let reserve := (key 4).val
  let wallet := (key 5).val
  let q : PaymasterQuote := ⟨key 6,key 7,3⟩
  let spl := fun (owner : Pubkey) (n : UInt8) =>
    -- All sample amounts fit the low byte. The other seven bytes are zero.
    let data := (key 8).val.data ++ owner.data ++ #[n] ++
      Array.replicate (SPL_OFF_STATE - SPL_OFF_AMOUNT - 1) 0 ++ #[1] ++
      Array.replicate (SPL_TOKEN_DATA_LEN - SPL_OFF_STATE - 1) 0
    AccountState.mk 1 ⟨data⟩ tokenKey false
  let cash := fun n => AccountState.mk n .empty (key 0).val false
  let snap := fun (res recBal fee : UInt8) (sol page rc : UInt64) (k : Pubkey) =>
    if k = reserve then spl (key 9).val res
    else if k = q.recipientAta.val then spl wallet recBal
    else if k = q.relayerFeeAta.val then spl payer fee
    else if k = payer then cash sol
    else if k = scratch then cash page
    else if k = receipt then cash rc
    else cash 0
  let W := snap 200 0 0 100 0 0
  let M := snap 103 97 0 65 10 20
  let F := snap 100 97 3 65 10 20
  have observations :
      tokenWord W reserve = 200 ∧ tokenWord M reserve = 103 ∧ tokenWord F reserve = 100 ∧
      tokenWord W q.recipientAta.val = 0 ∧ tokenWord M q.recipientAta.val = 97 ∧
      tokenWord W q.relayerFeeAta.val = 0 ∧ tokenWord M q.relayerFeeAta.val = 0 ∧
      tokenWord F q.relayerFeeAta.val = 3 ∧
      tokenOwner W q.recipientAta.val = wallet ∧ tokenOwner M q.recipientAta.val = wallet ∧
      tokenOwner W q.relayerFeeAta.val = payer ∧ tokenOwner M q.relayerFeeAta.val = payer ∧
      tokenOwner F q.relayerFeeAta.val = payer ∧
      (M q.recipientAta.val).owner = tokenKey ∧ (F q.relayerFeeAta.val).owner = tokenKey ∧
      Initialized W q.recipientAta.val ∧ Initialized W q.relayerFeeAta.val := by
    unfold Initialized
    decide +kernel
  obtain ⟨s₀,s₁,s₂,r₀,r₁,f₀,f₁,f₂,o₀,o₁,p₀,p₁,p₂,tr,tf,ir,if'⟩ := observations
  have split : Split W M F reserve q 100 := by
    refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      ir,if',?_,?_⟩
    · refine ⟨by rw [s₀,s₁]; decide,by rw [s₀,s₁]; decide +kernel,
        by rw [r₀,r₁]; decide,by rw [r₀,r₁]; decide +kernel,o₁.trans o₀.symm,tr,?_⟩
      intro k hr hd token
      simp only [W,M,snap,hr,hd,ite_false] at token ⊢
      have nonToken : (key 0).val ≠ tokenKey := by decide +kernel
      split
      · rfl
      · rename_i hf
        rw [ite_eq_right hf] at token
        repeat' first | split at token | exact False.elim (nonToken token)
    · refine ⟨by rw [s₁,s₂]; decide,by rw [s₁,s₂]; decide +kernel,
        by rw [f₁,f₂]; decide,by rw [f₁,f₂]; decide +kernel,p₂.trans p₁.symm,tf,?_⟩
      intro k hr hd _
      simp only [M,F,snap,hr,hd,ite_false]
  have front : Fronted W F payer scratch receipt ⟨10,20,4,1⟩ := by
    constructor <;> decide +kernel
  let keys := [payer,scratch,receipt,reserve,q.recipientAta.val,q.relayerFeeAta.val]
  have frame (k : Pubkey) (h : k ∉ keys) : F k = W k := by
    simp [keys] at h
    simp [F,W,snap,h]
  have writes : ∀ k ∈ [payer,scratch,receipt], k ∈ keys := by
    intro k h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl <;> simp [keys]
  have keep : ∀ k ∈ [q.recipientAta.val,q.relayerFeeAta.val,reserve],
      k ≠ payer ∧ k ≠ scratch ∧ k ≠ receipt := by
    intro k h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
  obtain ⟨sol,_,absent,owner,net,_,op,earned,_,_,_,profitable⟩ :=
    virgin_wallet_zero_sol_unboarding_sound (virginOwner := wallet) (priorLiability := 150)
      (otherSigners := []) 2 1 split (by decide) (by decide +kernel) front
      o₀ p₀ (congrArg UInt64.toNat r₀) (by decide +kernel)
      (by simp) (by decide +kernel) writes frame keep
  exact ⟨W,M,F,payer,scratch,receipt,reserve,wallet,q,split,front,by decide +kernel,sol,
    absent,owner,net,op,earned.trans (by unfold tokenBalance; rw [f₀]; rfl),
    by decide +kernel,profitable.mpr (by decide +kernel)⟩

end Smashies.Paymaster
