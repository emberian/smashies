-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.System.UnilateralExit
import Smashies.System.FinancialCoalgebra
import Smashies.System.ProgramProofs
import Smashies.System.ChainedProtocolLife

namespace Smashies
open Spliff SpliffAbi ChainedProtocolLife Layout

namespace CancelAndUnwind

def cancelKey (sk inbox : ByteArray) : ByteArray :=
  sha256 (frame #[tag TAG_CANCEL_PK, sk, inbox])

def cancelAuthCommit (cancelPk orderId : ByteArray) : ByteArray :=
  sha256 (frame #[tag TAG_CANCEL_PK, cancelPk, orderId])

/-- The escrow creator binds the bearer capability to the order inside
the note salt. Keep the spend owner separate. A partial fill must retain
this binding on its successor escrow. -/
def delegatedSalt (escrowSalt cancelPk orderId : ByteArray) :=
  sha256 (frame #[tag TAG_CANCEL_PK, escrowSalt, cancelAuthCommit cancelPk orderId])

def checkDelegatedCancel (s : SpliffStatement) (t : Terms)
    (opening escrowSalt cancelPk orderId : ByteArray)
    (escrowBefore out0 out1 : Note) (generation : Nat) : Bool :=
  s.action == ACT_CANCEL_ORDER && s.branch == 0 && t.valid && s.policyCommit == t.commit opening &&
  [opening,escrowSalt,cancelPk,orderId].all (·.size == 32) &&
  escrowBefore.valid && out0.valid && out1.valid &&
  escrowBefore.salt == delegatedSalt escrowSalt cancelPk orderId &&
  escrowBefore.asset == s.asset && escrowBefore.value > 0 &&
  (if t.kind == 2 then generation * t.slice + escrowBefore.value == t.locked
   else generation == 0 && escrowBefore.value == t.locked) &&
  out0.pk == t.inbox && out0.asset == s.asset && out0.value == escrowBefore.value &&
  out1.value == 0 && s.cm0 == out0.cm s.domain && s.cm1 == out1.cm s.domain

theorem delegated_cancel_fixes_refund_to_maker_inbox
    {s : SpliffStatement} {t : Terms} {opening salt cap oid : ByteArray}
    {e a b : Note} {g : Nat} (ok : checkDelegatedCancel s t opening salt cap oid e a b g) :
    a.pk = t.inbox ∧ a.asset = e.asset ∧ a.value = e.value ∧
    a.value = t.locked - g*t.slice ∧ b.value = 0 ∧
    (∀ n ∈ [a,b], n.pk ≠ t.inbox → n.value = 0) ∧
    Amounts.balanced [e] [a,b] ∧ s.cm0 = a.cm s.domain ∧ s.cm1 = b.cm s.domain ∧
    e.salt = delegatedSalt salt cap oid := by
  simp only [checkDelegatedCancel, Bool.and_eq_true, beq_iff_eq, and_assoc] at ok
  obtain ⟨_,_,_,_,_,_,_,_,auth,asset,_,rem,pk,aa,v,z,ca,cb⟩ := ok
  refine ⟨pk,aa.trans asset.symm,v,?_,z,?_,?_,ca,cb,auth⟩
  · split at rem
    · simp only [beq_iff_eq] at rem
      omega
    · simp only [Bool.and_eq_true,beq_iff_eq] at rem
      simp [v,rem.1,rem.2]
  · intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl
    · exact fun ne => False.elim (ne pk)
    · exact fun _ => z
  · simp [Amounts.balanced,Amounts.total,asset,aa,v,z]

/-- Only an active order can be consumed. The order account fixes the
identifier, commitment and generation independently of the delegate. -/
def execDelegatedCancel (ord : OnChainDcaOrder) (oid : ByteArray)
    (s : SpliffStatement) (t : Terms) (opening salt cap : ByteArray)
    (e a b : Note) : Option OnChainDcaOrder :=
  if ord.status == ORDER_STATUS_ACTIVE && ord.generation + 1 < 2^64 &&
      ord.policyRoot == s.policyCommit && ord.escrowCm == e.cm s.domain &&
      checkDelegatedCancel s t opening salt cap oid e a b ord.generation then
    some {ord with status := ORDER_STATUS_CANCELLED, generation := ord.generation+1, lastSlot := s.slot}
  else none

theorem delegated_cancel_complete {ord : OnChainDcaOrder} {oid opening salt cap : ByteArray}
    {s : SpliffStatement} {t : Terms} {e a b : Note}
    (active : ord.status = ORDER_STATUS_ACTIVE) (space : ord.generation+1 < 2^64)
    (policy : ord.policyRoot = s.policyCommit) (escrow : ord.escrowCm = e.cm s.domain)
    (ok : checkDelegatedCancel s t opening salt cap oid e a b ord.generation) :
    execDelegatedCancel ord oid s t opening salt cap e a b =
      some {ord with status := ORDER_STATUS_CANCELLED, generation := ord.generation+1, lastSlot := s.slot} := by
  simp only [execDelegatedCancel,active,space,policy,escrow,ok,beq_self_eq_true,decide_true,
    Bool.and_self,ite_true]

theorem delegated_cancel_and_fill_mutually_exclusive_on_order_status
    {ord closed : OnChainDcaOrder} {oid opening salt cap : ByteArray}
    {s : SpliffStatement} {t : Terms} {e a b : Note}
    (ok : execDelegatedCancel ord oid s t opening salt cap e a b = some closed) :
    closed.status = 3 ∧ closed.generation = ord.generation + 1 ∧
    (∀ pool f w next, ¬ DcaOnChainStep pool closed f w next) ∧
    (∀ last, DreggLease.claimAllowed ⟨MAGIC_ORDER_U64,closed.status,closed.generation⟩ last = false) := by
  unfold execDelegatedCancel at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨rfl,rfl,fun _ _ _ _ h => (by decide : ORDER_STATUS_CANCELLED ≠ ORDER_STATUS_ACTIVE) h.1,
    DreggLease.cancelled_order_pays_zero_keeper_bounty _⟩

theorem delegated_cancel_key_domain_disjoint_from_spend_owner_and_nullifier
    (sk inbox other domain cm : ByteArray) (idx : Nat) (dummy : Bool) :
    TAG_CANCEL_PK ≠ TAG_OWNER_PK ∧ TAG_CANCEL_PK ≠ TAG_NULLIFIER ∧ TAG_CANCEL_PK ≠ TAG_COVENANT ∧
    frame #[tag TAG_CANCEL_PK,sk,inbox] ≠ frame #[tag TAG_OWNER_PK,other] ∧
    frame #[tag TAG_CANCEL_PK,sk,inbox] ≠ nfMessage domain other cm idx dummy := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩ <;> intro h <;>
    simp [nfMessage,frame_eq_list_foldl,ByteArray.append_assoc] at h
  · exact (by decide : TAG_CANCEL_PK ≠ TAG_OWNER_PK) (tag_inj (Located.separate h rfl).1)
  · have he := tag_inj (Located.separate h rfl).1
    cases dummy <;> contradiction

end CancelAndUnwind

namespace PropAmm
open Coalgebra

def checkImpactWidth (flow qty : Nat) := decide (2*flow+qty < 2^64)

theorem prop_window_flow_no_u64_wrap (flow qty reserveBefore : Nat)
    (bound : (flow+qty ≤ reserveBefore ∧ reserveBefore < 2^63) ∨ checkImpactWidth flow qty) :
    (2*flow+qty)%2^64 = 2*flow+qty ∧
    ((2*flow+qty)%2^64 * (qty%2^64))%2^128 = impact flow qty := by
  simp only [checkImpactWidth,decide_eq_true_eq] at bound
  have width : 2*flow+qty < 2^64 := by omega
  have q : qty < 2^64 := by omega
  rw [Nat.mod_eq_of_lt width,Nat.mod_eq_of_lt q,Amounts.mul64x64_no_wrap width q]
  exact ⟨rfl,rfl⟩

/-- Reconstruct the four base-65536 digits with the final carry. -/
theorem impact_four_columns (flow qty : Nat) (width : checkImpactWidth flow qty) :
    let x := (2*flow+qty)%2^64
    let p0 := x % 65536 * qty
    let p1 := p0/65536 + x/65536%65536 * qty
    let p2 := p1/65536 + x/2^32%65536 * qty
    let p3 := p2/65536 + x/2^48%65536 * qty
    p0%65536 + p1%65536*65536 + p2%65536*2^32 + p3*2^48 = impact flow qty := by
  intro x p0 p1 p2 p3
  have hx : x = 2*flow+qty := (prop_window_flow_no_u64_wrap flow qty 0 (.inr width)).1
  have decomp : x = x%65536 + x/65536%65536*65536 + x/2^32%65536*2^32 +
      x/2^48%65536*2^48 := by
    have := Nat.mod_lt (2*flow+qty) (by decide : 0 < 2^64)
    unfold x
    omega
  unfold impact
  rw [← hx,congrArg (· * qty) decomp]
  simp only [Nat.add_mul, Nat.mul_right_comm _ 65536 qty, Nat.mul_right_comm _ (2^32) qty,
    Nat.mul_right_comm _ (2^48) qty]
  dsimp only [p3,p2,p1,p0]
  omega

theorem prop_quote_implies_nav_nondecreasing (a : PropState) (asset x y slot p f c r age : Nat)
    (curve : Curve) (salt : ByteArray) (heavy : Bool)
    (liquid : y ≤ if asset = 0 then a.reserveB else a.reserveA)
    (ok : quote curve f y (if asset = 0 then 1000000 else p)
      (x * if asset = 0 then p else 1000000) p c r age heavy) :
    let b := a.next 1 asset x y 0 slot p curve salt
    let i := x * if asset = 0 then p else 1000000
    let o := y * if asset = 0 then 1000000 else p
    o ≤ i ∧ nav a.reserveA a.reserveB p ≤ nav b.reserveA b.reserveB p ∧
    nav b.reserveA b.reserveB p - nav a.reserveA a.reserveB p = i-o := by
  intro b i o
  have profit : o ≤ i := by
    have h : (if asset = 0 then 1000000 else p)*(y*1000000) ≤ i*1000000 :=
      Nat.le_trans (Nat.mul_le_mul_left _
        (Nat.le_trans (Nat.mul_le_mul_left y (Nat.le_add_right 1000000 _))
          (Nat.le_add_right _ _))) ((quote_floor ..).mp ok)
    rw [← Nat.mul_assoc,Nat.mul_comm _ y] at h
    exact Nat.le_of_mul_le_mul_right h (by decide : 0 < 1000000)
  refine ⟨profit,?_⟩
  obtain ⟨ha,hb,_,_⟩ := fill_balances a asset x y slot p curve salt
  unfold b nav
  rw [ha,hb]
  by_cases h : asset = 0 <;>
    simp only [i,o,h,ite_true,ite_false,Nat.sub_mul,Nat.add_mul] at profit liquid ⊢
  · omega
  · have := Nat.mul_le_mul_right p liquid
    omega

def nextStrictPeak (a : PropState) (asset sold received slot p : Nat)
    (curve : Curve) (salt : ByteArray) : PropState :=
  let b := a.next 1 asset sold received 0 slot p curve salt
  {b with highWaterNavE6 := max b.highWaterNavE6 (nav b.reserveA b.reserveB p)}

theorem prop_post_fill_peak_captured_at_next_step (a : PropState) (asset x y slot p : Nat)
    (c : Curve) (salt : ByteArray) (nextAsset u v nextSlot : Nat) (d : Curve) (fresh : ByteArray) :
    let b := a.next 1 asset x y 0 slot p c salt
    let after := nav b.reserveA b.reserveB p
    (b.next 1 nextAsset u v 0 nextSlot p d fresh).highWaterNavE6 =
      max (max a.highWaterNavE6 (nav a.reserveA a.reserveB p)) after ∧
    (b.next 1 nextAsset u v 0 nextSlot p d fresh).highWaterNavE6 =
      (nextStrictPeak a asset x y slot p c salt).highWaterNavE6 := by
  simp only [nextStrictPeak,PropState.next,beq_self_eq_true,ite_true]
  simp

theorem nextStrictPeak_refines_coalgebra_immediately (v : PropVault) (o : VaultObs)
    (dir : Bool) (x y : Nat) (price : o.conf < o.price) (time : v.pool.windowSlot ≤ o.slot)
    (ok : tradeAllowed o v.pool dir x y) :
    ∃ u, PropVaultSys.step o v (.fillTrade dir x y) () u ∧
      ∀ salt, nextStrictPeak v.pool (if dir then 0 else 1) x y o.slot o.price o.curve salt =
        {u.pool with stateSalt := salt} :=
  ⟨recordMarks v o (tradePool o v.pool dir x y) true, ⟨price,time,.fill dir x y ok⟩, by
    intro salt
    simp only [recordMarks,markedNav,nextStrictPeak,tradePool,PropState.next]⟩

end PropAmm

namespace CancelAndUnwind
open World Sbpf UnilateralExit PropAmm
open ProgramProofs hiding tag

private theorem joinWord (a b n k : Nat) (lo : a < 2^n) (hi : b * 2^n < 2^k) :
    a ||| ((b <<< n) % 2^k) = a + b * 2^n := by
  rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt hi,Nat.or_comm,Nat.add_comm,
      Nat.mul_comm b,← Nat.two_pow_add_eq_or_of_lt lo]

private theorem read32 (b : ByteArray) (i : Nat) :
    (readU32LE b i).toNat = (b.get! i).toNat + (b.get! (i+1)).toNat * 2^8 +
      (b.get! (i+2)).toNat * 2^16 + (b.get! (i+3)).toNat * 2^24 := by
  simp only [readU32LE, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    UInt32.reduceToNat,Nat.reduceMod]
  have h0 := (b.get! i).toNat_lt
  have h1 := (b.get! (i+1)).toNat_lt
  have h2 := (b.get! (i+2)).toNat_lt
  have h3 := (b.get! (i+3)).toNat_lt
  rw [joinWord _ _ 8 32 (by omega) (by omega),joinWord _ _ 16 32 (by omega) (by omega),
    joinWord _ _ 24 32 (by omega) (by omega)]

private theorem read64 (b : ByteArray) (i : Nat) :
    (readU64LE b i).toNat = (readU32LE b i).toNat + (readU32LE b (i+4)).toNat * 2^32 := by
  simp only [readU64LE,UInt64.toNat_or,UInt64.toNat_shiftLeft,UInt32.toNat_toUInt64,
    UInt64.reduceToNat,Nat.reduceMod]
  have h0 := (readU32LE b i).toNat_lt
  have h1 := (readU32LE b (i+4)).toNat_lt
  exact joinWord _ _ 32 64 (by omega) (by omega)

private theorem leByte (a b : ByteArray) (i n j : Nat) (pos : a.size = i) (h : j < 8) :
    ((a ++ (le n 8 ++ b)).get! (i+j)).toNat = n / 2^(8*j) % 256 := by
  have inside : i+j < (a ++ (le n 8 ++ b)).size := by simp [le_size,pos]; omega
  have get (d : ByteArray) (k : Nat) (hk : k < d.size) : d.get! k = d[k] := by
    exact getElem!_pos d.data k hk
  rw [get _ _ inside,ByteArray.getElem_append_right (by omega),
    ByteArray.getElem_append_left (by rw [le_size]; omega),ByteArray.getElem_eq_getElem_data]
  simp [le_data,Nat.shiftRight_eq_div_pow,pos]

theorem read_le_at (a b : ByteArray) (i n : Nat) (pos : a.size = i) (hn : n < 2^64) :
    (readU64LE (a ++ (le n 8 ++ b)) i).toNat = n := by
  rw [read64,read32,read32]
  have first := leByte a b i n 0 pos (by decide)
  simp only [Nat.add_zero] at first
  simp only [first,Nat.add_assoc,leByte a b i n _ pos (by decide : 1 < 8),
    leByte a b i n 2 pos (by decide),leByte a b i n 3 pos (by decide),
    leByte a b i n 4 pos (by decide),leByte a b i n (4+1) pos (by decide),
    leByte a b i n (4+2) pos (by decide),leByte a b i n (4+3) pos (by decide)]
  omega

def MAGIC_ESCAPE_TICKET := strToU64LE "SPLFEXT1"

/-- Append-only ticket. Changing the phase rewrites only the venue, so
this discriminator need never be added to the mutable account types. -/
structure EscapeShell where
  vault : Pubkey
  venue : Pubkey
  stateCommit : ByteArray
  ticket : ForceExitTicket
  deriving DecidableEq

def EscapeShell.valid (s : EscapeShell) : Prop :=
  s.vault.size = 32 ∧ s.venue.size = 32 ∧ s.stateCommit.size = 32 ∧
  s.ticket.requesterCommit.size = 32 ∧ s.ticket.ticketId < 2^64 ∧
  s.ticket.requestedSlot < 2^64 ∧ s.ticket.deadlineSlot < 2^64

def encodeEscapeShell (s : EscapeShell) : ByteArray :=
  "SPLFEXT1".toUTF8 ++ (s.vault ++ (s.venue ++ (s.stateCommit ++
    (s.ticket.requesterCommit ++ (le s.ticket.ticketId 8 ++ (le s.ticket.requestedSlot 8 ++
      (le s.ticket.deadlineSlot 8 ++ le 0 16)))))))

private def splitField (n : Nat) (b : ByteArray) := (b.extract 0 n,b.extract n b.size)

private theorem split_ok {a : ByteArray} {n : Nat} (h : a.size = n) (b : ByteArray) :
    splitField n (a ++ b) = (a,b) := by
  cases h
  rw [splitField, ByteArray.extract_append_eq_left rfl, ByteArray.size_append,
    ByteArray.extract_append_eq_right rfl rfl]

private def takeWord (b : ByteArray) := ((readU64LE b 0).toNat, (splitField 8 b).2)

private theorem take_ok {n : Nat} (h : n < 2^64) (b : ByteArray) :
    takeWord (le n 8 ++ b) = (n,b) := by
  have e := read_le_at .empty b 0 n rfl h
  rw [ByteArray.empty_append] at e
  simp only [takeWord,e,split_ok (le_size ..)]

def decodeEscapeShell (b : ByteArray) : Option EscapeShell :=
  if b.size = 176 then
    decodeFields b
  else none
where
  decodeFields (b : ByteArray) : Option EscapeShell :=
    let (magic,x) := splitField 8 b
    let (v,x) := splitField 32 x
    let (k,x) := splitField 32 x
    let (c,x) := splitField 32 x
    let (r,x) := splitField 32 x
    let (i,x) := takeWord x
    let (s,x) := takeWord x
    let (d,pad) := takeWord x
    if magic = "SPLFEXT1".toUTF8 ∧ pad = le 0 16 then
      some ⟨v,k,c,⟨i,r,s,d⟩⟩
    else none

theorem decodeEscapeShell_rejects_wrong_length {b : ByteArray} (bad : b.size ≠ 176) :
    decodeEscapeShell b = none := by simp only [decodeEscapeShell,ite_eq_right bad]

theorem escape_ticket_discriminator (s : EscapeShell) :
    (encodeEscapeShell s).extract 0 8 = "SPLFEXT1".toUTF8 ∧
    readU64LE ((encodeEscapeShell s).extract 0 8) 0 = MAGIC_ESCAPE_TICKET := by
  have magic : "SPLFEXT1".toUTF8.size = 8 := by decide
  have head : (encodeEscapeShell s).extract 0 8 = "SPLFEXT1".toUTF8 :=
    ByteArray.extract_append_eq_left magic.symm
  refine ⟨head,?_⟩
  rewrite [head]
  decide

theorem escape_shell_roundtrip (s : EscapeShell) (h : s.valid) :
    (encodeEscapeShell s).size = 176 ∧ decodeEscapeShell (encodeEscapeShell s) = some s := by
  obtain ⟨v,k,c,r,i,t,d⟩ := h
  have magic : "SPLFEXT1".toUTF8.size = 8 := by decide
  have len : (encodeEscapeShell s).size = 176 := by
    simp only [encodeEscapeShell,ByteArray.size_append,le_size,magic,v,k,c,r]
  refine ⟨len,?_⟩
  simp only [decodeEscapeShell,len,ite_true,decodeEscapeShell.decodeFields]
  simp only [encodeEscapeShell,split_ok magic,split_ok v,split_ok k,split_ok c,split_ok r,
    take_ok i,take_ok t,take_ok d]
  simp

theorem encodeEscapeShell_injective {s t : EscapeShell} (a : s.valid) (b : t.valid)
    (eq : encodeEscapeShell s = encodeEscapeShell t) : s = t := by
  have e := congrArg decodeEscapeShell eq
  rw [(escape_shell_roundtrip s a).2,(escape_shell_roundtrip t b).2] at e
  exact Option.some.inj e

/-- One account per role. The loader supplies an injective address map,
classic SPL account templates, a preallocated ticket PDA and an LP
balance receipt. The holder, not the venue operator, signs a burn. -/
inductive Role where
  | vault | venue | ticket | receipt | reserve (second : Bool) | wallet (second : Bool)
  deriving DecidableEq

def roles : List Role :=
  [.vault,.venue,.ticket,.receipt,.reserve false,.reserve true,.wallet false,.wallet true]

private theorem listed (r : Role) : r ∈ roles := by
  cases r <;> simp [roles] <;> grind

structure Accounts where
  program : Pubkey
  derive : Derive
  address : Role → Pubkey
  base : Role → AccountState
  holder : Pubkey
  perp : Bool

def Accounts.lookup (c : Accounts) (k : Pubkey) :=
  roles.find? fun r => c.address r == k

def Accounts.asset (c : Accounts) (side : Bool) : Asset := ⟨c.address .vault,side⟩
def Accounts.magic (c : Accounts) := if c.perp then MAGIC_PERP else MAGIC_PROP
def Accounts.len (c : Accounts) := if c.perp then PERP_LEN else PROP_LEN

/-- Private until reveal. During public redemption the venue stores the
remaining A, B and share counts. For perps the second word is reserved
cash and prevents LP burns until all positions have settled. -/
inductive Phase where
  | normal | ticketed | frozen (atSlot : Nat) | unwind (a b supply : Nat)
  deriving DecidableEq

def Phase.bytes : Phase → ByteArray
  | .normal => le 0 32
  | .ticketed => le 1 32
  | .frozen t => le 2 8 ++ le t 8 ++ le 0 16
  | .unwind a b n => le 3 8 ++ le a 8 ++ le b 8 ++ le n 8

structure Ledger where
  commit : ByteArray
  nonce : Nat
  phase : Phase
  ticket : Option EscapeShell
  shares : Nat
  debt : Bool → Nat
  spl : Bool → Nat
  user : Bool → Nat

def cashBytes (raw : ByteArray) (n : Nat) :=
  raw.extract 0 64 ++ (le n 8 ++ raw.extract 72 raw.size)

def vaultBytes (raw : ByteArray) (debt : Bool → Nat) :=
  raw.extract 0 144 ++ (le (debt false) 8 ++ (le (debt true) 8 ++ raw.extract 160 raw.size))

def Accounts.data (c : Accounts) (l : Ledger) (r : Role) : ByteArray :=
  let old := (c.base r).data
  match r with
  | .vault => vaultBytes old l.debt
  | .venue => old.extract 0 40 ++ l.commit ++ old.extract 72 c.len ++ le l.nonce 8 ++ l.phase.bytes
  | .ticket => match l.ticket with
    | none => le 0 176
    | some s => encodeEscapeShell s
  | .receipt => "SPLFRCP1".toUTF8 ++ c.address .venue ++ c.holder ++ le l.shares 8
  | .reserve b => cashBytes old (l.spl b)
  | .wallet b => cashBytes old (l.user b)

def Accounts.row (c : Accounts) (l : Ledger) (r : Role) : AccountState :=
  {c.base r with data := c.data l r}

def Accounts.install (c : Accounts) (w : World) (l : Ledger) : World := fun k =>
  match c.lookup k with
  | none => w k
  | some r => c.row l r

def Accounts.Matches (c : Accounts) (w : World) (l : Ledger) : Prop :=
  ∀ r, w (c.address r) = c.row l r

def Accounts.check (c : Accounts) (w : World) (l : Ledger) :=
  roles.all fun r =>
    let a := w (c.address r)
    let b := c.row l r
    a.lamports == b.lamports && a.owner == b.owner && a.executable == b.executable && a.data == b.data

theorem accounts_check_iff (c : Accounts) (w : World) (l : Ledger) :
    c.check w l = true ↔ c.Matches w l := by
  simp only [Accounts.check,List.all_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · intro h r
    specialize h r (listed r)
    generalize w (c.address r) = a, c.row l r = b at *
    cases a; cases b
    simp only [AccountState.mk.injEq]
    exact ⟨h.1.1.1,h.2,h.1.1.2,h.1.2⟩
  · intro h r _
    rw [h r]
    exact ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩

/-- Static loader contract on account headers and addresses. The clauses
on templates concern only the fixed fields surrounding amount words.
No balance or transfer equation is assumed. -/
structure LayoutOK (c : Accounts) : Prop where
  lookup : ∀ r, c.lookup (c.address r) = some r
  keys : ∀ r, (c.address r).size = 32
  holder : c.holder.size = 32
  vaultLength : (c.base .vault).data.size = VAULT_DATA_LEN
  vaultHeader : ∀ l, record c.program (c.row l .vault) = c.data l .vault ∧
    ProgramProofs.tag (c.data l .vault) = MAGIC_VAULT_U64 ∧ (c.data l .vault).size = VAULT_DATA_LEN
  venue : ∀ l, ProgramProofs.tag (record c.program (c.row l .venue)) = c.magic ∧
    sliceBytes (c.data l .venue) 8 32 = c.address .vault ∧
    sliceBytes (c.data l .vault) (if c.perp then V_PERP else V_PROP) 32 = c.address .venue
  receipt : ∀ l, ProgramProofs.tag (record c.program (c.row l .receipt)) = MAGIC_RECEIPT ∧
    c.address .receipt = (c.derive ["lp".toUTF8,c.address .venue,c.holder] c.program).1
  ticket : (c.base .ticket).owner = c.program ∧ (c.base .ticket).lamports > 0
  emptyTicket : ∀ l, l.ticket = none → ProgramProofs.tag (record c.program (c.row l .ticket)) = 0
  tokens : ∀ l side,
    let v := c.data l .vault
    let m := sliceBytes v (if side then V_MINT_B else V_MINT_A) 32
    let a := c.row l (.reserve side)
    let b := c.row l (.wallet side)
    sliceBytes v (if side then V_RESERVE_B else V_OFF_RESERVE_ATA) 32 = c.address (.reserve side) ∧
    m.size = 32 ∧ tokenProfile a ∧ tokenProfile b ∧
    sliceBytes a.data 0 64 = m ++ (c.derive ["smash-va".toUTF8,c.address .vault] c.program).1 ∧
    sliceBytes b.data 0 64 = m ++ c.holder ∧
    (c.base (.reserve side)).data.size = 165 ∧ (c.base (.wallet side)).data.size = 165
  separate : c.program ≠ tokenKey

/-- Assemble the loader contract from independent metadata checks.
Address uniqueness gives the inverse of the finite lookup. -/
theorem checked_layout (c : Accounts)
    (distinct : ∀ a b, c.address a = c.address b → a = b)
    (keys : ∀ r, (c.address r).size = 32) (holder : c.holder.size = 32)
    (length : (c.base .vault).data.size = VAULT_DATA_LEN)
    (vault : ∀ l, record c.program (c.row l .vault) = c.data l .vault ∧
      ProgramProofs.tag (c.data l .vault) = MAGIC_VAULT_U64 ∧ (c.data l .vault).size = VAULT_DATA_LEN)
    (venue : ∀ l, ProgramProofs.tag (record c.program (c.row l .venue)) = c.magic ∧
      sliceBytes (c.data l .venue) 8 32 = c.address .vault ∧
      sliceBytes (c.data l .vault) (if c.perp then V_PERP else V_PROP) 32 = c.address .venue)
    (receipt : ∀ l, ProgramProofs.tag (record c.program (c.row l .receipt)) = MAGIC_RECEIPT)
    (pda : c.address .receipt = (c.derive ["lp".toUTF8,c.address .venue,c.holder] c.program).1)
    (owner : (c.base .ticket).owner = c.program) (rent : (c.base .ticket).lamports > 0)
    (tokens : ∀ l side,
      let v := c.data l .vault
      let m := sliceBytes v (if side then V_MINT_B else V_MINT_A) 32
      let a := c.row l (.reserve side)
      let b := c.row l (.wallet side)
      sliceBytes v (if side then V_RESERVE_B else V_OFF_RESERVE_ATA) 32 = c.address (.reserve side) ∧
      m.size = 32 ∧ tokenProfile a ∧ tokenProfile b ∧
      sliceBytes a.data 0 64 = m ++ (c.derive ["smash-va".toUTF8,c.address .vault] c.program).1 ∧
      sliceBytes b.data 0 64 = m ++ c.holder ∧
      (c.base (.reserve side)).data.size = 165 ∧ (c.base (.wallet side)).data.size = 165)
    (sep : c.program ≠ tokenKey) : LayoutOK c := by
  refine ⟨?_,keys,holder,length,vault,venue,fun l => ⟨receipt l,pda⟩,⟨owner,rent⟩,?_,tokens,sep⟩
  · intro r
    unfold Accounts.lookup
    cases h : roles.find? (fun x => c.address x == c.address r) with
    | none =>
      have missing := List.find?_eq_none.mp h r (listed r)
      simp at missing
    | some x =>
      have hit := List.find?_some h
      exact congrArg some (distinct x r (beq_iff_eq.mp hit))
  · intro l e
    have zero : (le 0 176).get! 0 = 0 := by
      change (le 0 176).data[0]! = 0
      rw [le_data]
      simp
    simp only [record,Accounts.row,Accounts.data,e,zero,bne_self_eq_false,Bool.and_false,
      Bool.false_eq_true,ite_false]
    rfl

theorem account_roles_bound {c : Accounts} (h : LayoutOK c) (l : Ledger) (r : Role) :
    c.lookup (c.address r) = some r ∧ c.holder.size = 32 ∧
    (c.base .ticket).owner = c.program ∧ (c.base .ticket).lamports > 0 ∧
    (l.ticket = none → ProgramProofs.tag (record c.program (c.row l .ticket)) = 0) ∧
    match r with
    | .reserve b => (c.row l r).data = cashBytes (c.base r).data (l.spl b)
    | .wallet b => (c.row l r).data = cashBytes (c.base r).data (l.user b)
    | _ => (c.row l r).owner = (c.base r).owner := by
  refine ⟨h.lookup r,h.holder,h.ticket.1,h.ticket.2,h.emptyTicket l,?_⟩
  cases r <;> rfl

theorem accounts_fields_spec {c : Accounts} (ok : LayoutOK c) (l : Ledger) (s : Bool) :
    c.program ≠ tokenKey ∧ (c.base .vault).data.size = VAULT_DATA_LEN ∧
    sliceBytes (c.data l .vault) (if c.perp then V_PERP else V_PROP) 32 = c.address .venue ∧
    c.address .receipt = (c.derive ["lp".toUTF8,c.address .venue,c.holder] c.program).1 ∧
    sliceBytes (c.row l (.wallet s)).data 0 64 =
      sliceBytes (c.data l .vault) (if s then V_MINT_B else V_MINT_A) 32 ++ c.holder :=
  ⟨ok.separate,ok.vaultLength,(ok.venue l).2.2,(ok.receipt l).2,(ok.tokens l s).2.2.2.2.2.1⟩

def ticketCanonical : Option EscapeShell → Prop
  | none => True
  | some s => s.valid ∧ s.ticket.requesterCommit ≠ zero32 ∧
      s.ticket.deadlineSlot = s.ticket.requestedSlot + ESCAPE_GRACE_SLOTS

instance (s : Option EscapeShell) : Decidable (ticketCanonical s) := by
  cases s <;> simp only [ticketCanonical,EscapeShell.valid] <;> infer_instance

def Ledger.fits (l : Ledger) : Prop :=
  l.commit.size = 32 ∧ l.nonce < 2^64 ∧ l.shares < 2^64 ∧
  (∀ b, l.debt b < 2^64 ∧ l.spl b < 2^64 ∧ l.user b < 2^64) ∧
  ticketCanonical l.ticket ∧
  match l.phase with
  | .frozen t => t < 2^64
  | .unwind a b n => a < 2^64 ∧ b < 2^64 ∧ n < 2^64
  | _ => True

instance (l : Ledger) : Decidable l.fits := by
  unfold Ledger.fits
  cases l.phase <;> simp only [Bool.forall_bool] <;> infer_instance

private theorem read_cash (raw : ByteArray) (n : Nat) (len : raw.size = 165) (h : n < 2^64) :
    (readU64LE (cashBytes raw n) 64).toNat = n :=
  read_le_at (raw.extract 0 64) (raw.extract 72 raw.size) 64 n (by simp [len]) h

set_option maxHeartbeats 60000 in
theorem ledger_fields_spec {c : Accounts} {w : World} {l : Ledger}
    (ok : LayoutOK c) (m : c.Matches w l) (width : l.fits) (s : Bool) :
    (w (c.address .venue)).data = (c.base .venue).data.extract 0 40 ++ l.commit ++
      (c.base .venue).data.extract 72 c.len ++ le l.nonce 8 ++ l.phase.bytes ∧
    (w (c.address .ticket)).data = (l.ticket.map encodeEscapeShell).getD (le 0 176) ∧
    (w (c.address .receipt)).data = "SPLFRCP1".toUTF8 ++ c.address .venue ++ c.holder ++ le l.shares 8 ∧
    liability (record c.program (w (c.address .vault))) (c.asset s) = l.debt s ∧
    vault_spl_reserve c.program c.derive (c.asset s) w = l.spl s ∧
    (readU64LE (w (c.address (.wallet s))).data 64).toNat = l.user s := by
  obtain ⟨recEq,magic,len⟩ := ok.vaultHeader l
  obtain ⟨addr,ms,profile,_,hdr,_,lenR,lenW⟩ := ok.tokens l s
  rewrite [m .venue,m .ticket,m .receipt,m .vault,recEq,m (.wallet s)]
  refine ⟨rfl,?_,rfl,?_,?_,read_cash (c.base (.wallet s)).data (l.user s) lenW (width.2.2.2.1 s).2.2⟩
  · simp only [Accounts.row,Accounts.data]
    cases l.ticket <;> rfl
  · have pre : ((c.base .vault).data.extract 0 144).size = 144 := by
      rw [ByteArray.size_extract,ok.vaultLength]; decide
    have pair := liability_mints _ (c.address .vault) magic len
    cases s
    · rewrite [Accounts.asset,pair.1]
      exact read_le_at ((c.base .vault).data.extract 0 144)
        (le (l.debt true) 8 ++ (c.base .vault).data.extract 160 (c.base .vault).data.size)
        144 (l.debt false) pre (width.2.2.2.1 false).1
    · rewrite [Accounts.asset,pair.2]
      simp only [Accounts.data,vaultBytes]
      rewrite [← ByteArray.append_assoc]
      exact read_le_at ((c.base .vault).data.extract 0 144 ++ le (l.debt false) 8)
        ((c.base .vault).data.extract 160 (c.base .vault).data.size)
        152 (l.debt true) (by rw [ByteArray.size_append,pre,le_size]) (width.2.2.2.1 true).1
  · unfold vault_spl_reserve Accounts.asset
    rewrite [m .vault,recEq]
    unfold reserveOf
    rewrite [ite_eq_left ⟨magic,len⟩]
    dsimp only
    rewrite [addr]
    unfold backing
    rewrite [m (.reserve s),ite_eq_left ⟨profile,ok.keys .vault,ms,hdr⟩]
    exact read_cash (c.base (.reserve s)).data (l.spl s) lenR (width.2.2.2.1 s).2.1


def Accounts.freshTicket (c : Accounts) (n : Nat) :=
  (c.derive ["exit".toUTF8,c.address .venue,le n 8] c.program).1

def Accounts.shell (c : Accounts) (l : Ledger) (request : ByteArray) (slot : Nat) :
    EscapeShell := ⟨c.address .vault,c.address .venue,l.commit,mkTicket l.nonce request slot⟩

def Ledger.post (l : Ledger) (s : EscapeShell) :=
  {l with phase := .ticketed, ticket := some s, nonce := l.nonce+1}

def Ledger.pay (l : Ledger) (q : Nat) (out : Bool → Nat) (phase : Phase) :=
  {l with
    phase := phase
    shares := l.shares - q
    debt := fun s => l.debt s - out s
    spl := fun s => l.spl s - out s
    user := fun s => l.user s + out s}

def proceeds (a b n q : Nat) (s : Bool) := redeem (if s then b else a) n q

def Ledger.burn (l : Ledger) (a b n q : Nat) :=
  l.pay q (proceeds a b n q)
    (.unwind (a-redeem a n q) (b-redeem b n q) (n-q))

inductive Instruction where
  | post (request : ByteArray) (slot : Nat)
  | serve (next : ByteArray) (slot : Nat) (proofAccepted : Bool)
  | freeze (slot : Nat)
  | reveal (opened : PropState)
  | revealPerp (market : Perp.PerpMarketState)
  | burn (signer : Pubkey) (shares : Nat)

def Ledger.withPhase (l : Ledger) (p : Phase) := {l with phase := p}

def Ledger.served (l : Ledger) (next : ByteArray) := {l with phase := .normal, commit := next}

def Phase.permitsPerp (phase : Phase) (salt : ByteArray) : Bool :=
  match phase with
  | .frozen _ => true
  | .normal => salt == zero32
  | _ => false

theorem perp_disclosure_iff (phase : Phase) (salt : ByteArray) :
    phase.permitsPerp salt = true ↔
      (phase = .normal ∧ salt = zero32) ∨ ∃ t, phase = .frozen t := by
  cases phase <;> simp [Phase.permitsPerp]

def Accounts.plan (c : Accounts) (l : Ledger) : Instruction → Option Ledger
  | .post r t =>
    if l.phase = .normal ∧ l.ticket = none ∧ r.size = 32 ∧ r ≠ zero32 ∧
        t + ESCAPE_GRACE_SLOTS < 2^64 ∧ c.address .ticket = c.freshTicket l.nonce then
      some (l.post (c.shell l r t))
    else none
  | .serve next slot proof =>
    match l.phase,l.ticket with
    | .ticketed,some s =>
      if proof ∧ c.address .ticket = c.freshTicket s.ticket.ticketId ∧
          s.ticket.ticketId + 1 = l.nonce ∧ s.stateCommit = l.commit ∧
          s.ticket.requestedSlot ≤ slot ∧ slot ≤ s.ticket.deadlineSlot ∧
          next ≠ zero32 ∧ next ≠ l.commit then
        some (l.served next)
      else none
    | _,_ => none
  | .freeze slot =>
    match l.phase,l.ticket with
    | .ticketed,some s =>
      if c.address .ticket = c.freshTicket s.ticket.ticketId ∧
          s.ticket.ticketId + 1 = l.nonce ∧ s.stateCommit = l.commit ∧
          s.ticket.deadlineSlot < slot then some (l.withPhase (.frozen slot))
      else none
    | _,_ => none
  | .reveal a =>
    match l.phase with
    | .frozen _ =>
      if c.perp = false ∧ a.commit = l.commit ∧ a.highWaterNavE6 < 2^128 ∧
          a.windowSlot < 2^64 ∧ a.cumBuyFlow < 2^64 ∧ a.cumSellFlow < 2^64 ∧
          a.curveCommit.size = 32 ∧ a.stateSalt.size = 32 then
        some (l.withPhase (.unwind a.reserveA a.reserveB a.lpSupply))
      else none
    | _ => none
  | .revealPerp m =>
    if c.perp ∧ l.phase.permitsPerp m.stateSalt ∧
        Perp.perpStateCommit (c.address .vault) m = l.commit ∧
        m.stateSalt.size = 32 ∧ m.lastSlot < 2^64 ∧
        -(2^63 : Int) ≤ m.cumFundLong ∧ m.cumFundLong < (2^63 : Int) ∧
        -(2^63 : Int) ≤ m.cumFundShort ∧ m.cumFundShort < (2^63 : Int) ∧
        m.reservedCap ≤ m.lpTotal ∧ m.lpTotal ≤ l.debt false ∧ m.lpTotal ≤ l.spl false then
      some (l.withPhase (.unwind m.lpTotal m.reservedCap m.lpSupply))
    else none
  | .burn signer q =>
    match l.phase with
    | .unwind a b n =>
      if signer = c.holder ∧ (c.perp = false ∨ b = 0) ∧
          0 < q ∧ q ≤ n ∧ q ≤ l.shares ∧
          a ≤ l.debt false ∧ b ≤ l.debt true ∧ a ≤ l.spl false ∧ b ≤ l.spl true then
        some (l.burn a b n q)
      else none
    | _ => none

def execEscape (c : Accounts) (w : World) (l : Ledger) (ix : Instruction) : Option World :=
  if c.check w l ∧ l.fits then
    match c.plan l ix with
    | none => none
    | some u => if u.fits then some (c.install w u) else none
  else none

def execPostTicket (c : Accounts) (w : World) (l : Ledger) (r : ByteArray) (slot : Nat) :=
  execEscape c w l (.post r slot)

def execKeeperServe (c : Accounts) (w : World) (l : Ledger) (next : ByteArray)
    (slot : Nat) (accepted : Bool) := execEscape c w l (.serve next slot accepted)

def execTriggerFreeze (c : Accounts) (w : World) (l : Ledger) (t : Nat) :=
  execEscape c w l (.freeze t)

def execRevealPropUnwind (c : Accounts) (w : World) (l : Ledger) (p : PropState) :=
  execEscape c w l (.reveal p)

def execPublicPropRedeem (c : Accounts) (w : World) (l : Ledger) (holder : Pubkey) (q : Nat) :=
  execEscape c w l (.burn holder q)

def execRevealPerpUnwind (c : Accounts) (w : World) (l : Ledger) (p : Perp.PerpMarketState) :=
  execEscape c w l (.revealPerp p)

private theorem installed {c : Accounts} (ok : LayoutOK c) (w : World) (l : Ledger) :
    c.Matches (c.install w l) l := by
  intro r
  simp only [Accounts.install,ok.lookup]

private theorem run_plan {c : Accounts} {w : World} {l u : Ledger} {ix : Instruction}
    (prior : c.Matches w l) (h : l.fits) (plan : c.plan l ix = some u) (fits : u.fits) :
    execEscape c w l ix = some (c.install w u) := by
  simp only [execEscape,(accounts_check_iff ..).mpr prior,h,plan,fits,true_and,ite_true]


/-- Each authorized action constrains its own payload and successor. -/
def Instruction.effects (c : Accounts) (l u : Ledger) (ix : Instruction) : Prop :=
    match ix with
    | .post r t => u.ticket = some (c.shell l r t) ∧ u.nonce = l.nonce + 1
    | .serve next t proof => proof = true ∧ u.commit = next ∧ u.phase = .normal ∧
        ∃ s, l.ticket = some s ∧ s.ticket.requestedSlot ≤ t ∧ t ≤ s.ticket.deadlineSlot
    | .freeze t => u.phase = .frozen t ∧ ∃ s, l.ticket = some s ∧ s.ticket.deadlineSlot < t
    | .reveal p => p.commit = l.commit ∧ u.phase = .unwind p.reserveA p.reserveB p.lpSupply
    | .revealPerp m => Perp.perpStateCommit (c.address .vault) m = l.commit ∧
        m.reservedCap ≤ m.lpTotal ∧ u.phase = .unwind m.lpTotal m.reservedCap m.lpSupply
    | .burn signer q => signer = c.holder ∧ q ≤ l.shares ∧ u.shares = l.shares - q

theorem instruction_fields_spec {c : Accounts} {l u : Ledger} {ix : Instruction}
    (h : c.plan l ix = some u) : ix.effects c l u := by
  cases ix <;> simp only [Accounts.plan] at h <;>
    repeat' first | split at h | contradiction
  all_goals cases h
  · exact ⟨rfl,rfl⟩
  · rename_i s _ ticket ok
    exact ⟨ok.1,rfl,rfl,s,ticket,ok.2.2.2.2.1,ok.2.2.2.2.2.1⟩
  · rename_i s _ ticket ok
    exact ⟨rfl,s,ticket,ok.2.2.2⟩
  · rename_i ok
    exact ⟨ok.2.1,rfl⟩
  · rename_i ok
    obtain ⟨_,_,anchor,_,_,_,_,_,_,covered,_,_⟩ := ok
    exact ⟨anchor,covered,rfl⟩
  · rename_i ok
    exact ⟨ok.1,ok.2.2.2.2.1,rfl⟩

private theorem burn_balance (l : Ledger) (a b n q : Nat) (pos : 0 < q) (le : q ≤ n)
    (da : a ≤ l.debt false) (db : b ≤ l.debt true)
    (sa : a ≤ l.spl false) (sb : b ≤ l.spl true) :
    let u := l.burn a b n q
    ∀ s, l.debt s + u.spl s = u.debt s + l.spl s ∧
      l.user s + l.spl s = u.user s + u.spl s := by
  have ha := (prop_burn_single_reserve a n q pos le).1
  have hb := (prop_burn_single_reserve b n q pos le).1
  intro u s
  cases s <;> simp only [u,Ledger.burn,Ledger.pay,proceeds,Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem plan_balance {c : Accounts} {l u : Ledger} {ix : Instruction}
    (h : c.plan l ix = some u) :
    (l.ticket = none ∨ l.ticket = u.ticket) ∧
    ∀ s, l.debt s + u.spl s = u.debt s + l.spl s ∧
      l.user s + l.spl s = u.user s + u.spl s := by
  cases ix <;> simp only [Accounts.plan] at h <;>
    repeat' first | split at h | contradiction
  all_goals cases h
  · exact ⟨.inl (by rename_i posted; exact posted.2.1),fun _ => ⟨rfl,rfl⟩⟩
  all_goals try exact ⟨.inr rfl,fun _ => ⟨rfl,rfl⟩⟩
  rename_i a b n _ funds
  obtain ⟨_,_,pos,le,_,da,db,sa,sb⟩ := funds
  exact ⟨.inr rfl,burn_balance l a b n _ pos le da db sa sb⟩

private theorem token_blank {a : AccountState} {id : Pubkey}
    (h : tokenProfile a) (ne : id ≠ tokenKey) :
    ProgramProofs.tag (record id a) = 0 := by
  have owner := ((tokenProfile_iff a).mp h).1
  simp [record,owner,Ne.symm ne]
  rfl

private theorem writable {c : Accounts} {w : World} {l u : Ledger}
    (ok : LayoutOK c) (m : c.Matches w l) (ticket : l.ticket = none ∨ l.ticket = u.ticket) :
    WritableChange c.program w (c.install w u) := by
  intro k diff
  unfold Accounts.install at diff
  cases h : c.lookup k with
  | none => simp [h] at diff
  | some r =>
    have e : c.address r = k := by
      unfold Accounts.lookup at h
      have hit := List.find?_some h
      exact beq_iff_eq.mp hit
    subst k
    rw [m r]
    cases r with
    | vault =>
      rw [(ok.vaultHeader l).1,(ok.vaultHeader l).2.1]
      exact List.mem_cons_of_mem _ (.head _)
    | venue =>
      rw [(ok.venue l).1,Accounts.magic]
      split <;> decide
    | receipt => rw [(ok.receipt l).1]; decide
    | reserve b =>
      rw [token_blank (ok.tokens l b).2.2.1 ok.separate]
      exact .head _
    | wallet b =>
      rw [token_blank (ok.tokens l b).2.2.2.1 ok.separate]
      exact .head _
    | ticket =>
      rcases ticket with blank | same
      · rw [ok.emptyTicket l blank]
        exact .head _
      · simp only [h,m .ticket,Accounts.row,Accounts.data,same,ne_eq,not_true_eq_false] at diff


theorem world_prop_escape_preserves_posting_and_writable
    {c : Accounts} {w v : World} {l : Ledger} {ix : Instruction}
    (ok : LayoutOK c) (run : execEscape c w l ix = some v) :
    WritableChange c.program w v ∧
    (∀ k, ProgramProofs.tag (record c.program (w k)) = MAGIC_NULLIFIER_U64 ∨
          ProgramProofs.tag (record c.program (w k)) = MAGIC_EPOCH_ROOT →
        record c.program (v k) = record c.program (w k)) ∧
    (∀ s, Posting (liability (record c.program (w (c.address .vault))) (c.asset s))
      (vault_spl_reserve c.program c.derive (c.asset s) w)
      (liability (record c.program (v (c.address .vault))) (c.asset s))
      (vault_spl_reserve c.program c.derive (c.asset s) v) ∧
      (readU64LE (w (c.address (.wallet s))).data 64).toNat +
        vault_spl_reserve c.program c.derive (c.asset s) w =
      (readU64LE (v (c.address (.wallet s))).data 64).toNat +
        vault_spl_reserve c.program c.derive (c.asset s) v) := by
  unfold execEscape at run
  split at run <;> try contradiction
  rename_i prior
  split at run <;> try contradiction
  rename_i u plan
  split at run <;> try contradiction
  rename_i fits
  cases run
  have m := (accounts_check_iff ..).mp prior.1
  obtain ⟨ticket,bal⟩ := plan_balance plan
  have wr := writable ok m ticket
  refine ⟨wr,?_,?_⟩
  · intro k bad
    apply Classical.byContradiction
    intro ne
    have h := wr k ne
    rcases bad with a|a <;> rw [a] at h
    · exact spent_tag_is_final h
    · exact (by decide : MAGIC_EPOCH_ROOT ∉ mutableTags) h
  · intro s
    obtain ⟨_,_,_,d,r,t⟩ := ledger_fields_spec ok m prior.2 s
    obtain ⟨_,_,_,d',r',t'⟩ := ledger_fields_spec ok (installed ok w u) fits s
    rewrite [d,r,t,d',r',t']
    exact ⟨.inl (bal s).1,(bal s).2⟩


private theorem record_data {id : Pubkey} {a : AccountState}
    (nonzero : ProgramProofs.tag (record id a) ≠ 0) : record id a = a.data := by
  unfold record at *
  split
  · rfl
  · rename_i bad
    rw [ite_eq_right bad] at nonzero
    exact False.elim (nonzero rfl)

theorem world_escape_protected_accounts_untouched
    {c : Accounts} {w v : World} {l : Ledger} {ix : Instruction}
    (ok : LayoutOK c) (run : execEscape c w l ix = some v) (k : Pubkey)
    (protectedKey : ProgramProofs.tag (record c.program (w k)) = MAGIC_NULLIFIER_U64 ∨
      ProgramProofs.tag (record c.program (w k)) = MAGIC_EPOCH_ROOT) : v k = w k := by
  have same := (world_prop_escape_preserves_posting_and_writable ok run).2.1 k protectedKey
  have nz : ProgramProofs.tag (record c.program (w k)) ≠ 0 := by
    rcases protectedKey with h|h <;> rw [h] <;> decide
  have nz' : ProgramProofs.tag (record c.program (v k)) ≠ 0 := by rwa [same]
  rw [record_data nz',record_data nz] at same
  unfold execEscape at run
  split at run <;> try contradiction
  rename_i prior
  split at run <;> try contradiction
  split at run <;> try contradiction
  cases run
  cases hit : c.lookup k with
  | none => simp only [Accounts.install,hit]
  | some r =>
    unfold Accounts.lookup at hit
    have test := List.find?_some hit
    have key : c.address r = k := beq_iff_eq.mp test
    subst k
    have m := (accounts_check_iff ..).mp prior.1
    simp only [Accounts.install,ok.lookup,m r,Accounts.row] at same ⊢
    rw [same]

theorem world_ticket_readback {c : Accounts} {l : Ledger} {w : World}
    (prior : c.Matches w l) (width : l.fits) {s : EscapeShell} (t : l.ticket = some s) :
    decodeEscapeShell (w (c.address .ticket)).data = some s ∧
    s.ticket.deadlineSlot = s.ticket.requestedSlot + ESCAPE_GRACE_SLOTS := by
  have h := width.2.2.2.2.1
  rw [t,ticketCanonical] at h
  simp only [prior .ticket,Accounts.row,Accounts.data,t]
  exact ⟨(escape_shell_roundtrip s h.1).2,h.2.2⟩

/-- A zero-salt market may disclose directly. Salted markets require
freeze. While any lease remains covered LP burns are disabled. -/
theorem world_perp_open_covered {c : Accounts} {w : World} {l : Ledger}
    (m : Perp.PerpMarketState) (ok : LayoutOK c) (prior : c.Matches w l) (width : l.fits)
    (kind : c.perp = true) (canon : CanonicalPerpMarket m)
    (mode : (l.phase = .normal ∧ m.stateSalt = zero32) ∨ ∃ t, l.phase = .frozen t)
    (anchor : Perp.perpStateCommit (c.address .vault) m = l.commit)
    (covered : m.reservedCap ≤ m.lpTotal)
    (cash : m.lpTotal ≤ l.debt false) (funded : m.lpTotal ≤ l.spl false) :
    let u := l.withPhase (.unwind m.lpTotal m.reservedCap m.lpSupply)
    ∃ v, execRevealPerpUnwind c w l m = some v ∧ c.Matches v u ∧
      (0 < m.reservedCap → ∀ holder q, execPublicPropRedeem c v u holder q = none) ∧
      ∀ ps : List Perp.Position, ∀ price : Nat,
        (ps.map Perp.Position.claim).sum ≤ m.reservedCap →
        ∃ endBook, settleLeaseBatch (PerpUnwindState.ofMarket m)
          (ps.map fun p => LeaseClaim.ofPosition p m price) = some endBook ∧
          endBook.totalPaid ≤ l.spl false ∧ m.lpTotal - m.reservedCap ≤ endBook.lpTotal := by
  intro u
  obtain ⟨total,cap,supply,fl,fh,sl,sh,time,salt⟩ := canon
  have allowed := (perp_disclosure_iff l.phase m.stateSalt).mpr mode
  have p : c.plan l (.revealPerp m) = some u :=
    ite_eq_left ⟨kind,allowed,anchor,salt,time,fl,fh,sl,sh,covered,cash,funded⟩
  have fit : u.fits := ⟨width.1,width.2.1,width.2.2.1,width.2.2.2.1,width.2.2.2.2.1,total,cap,supply⟩
  refine ⟨_,run_plan prior width p fit,installed ok w u,?_,?_⟩
  · intro pos holder q
    have no : c.plan u (.burn holder q) = none := by
      simp [Accounts.plan,u,Ledger.withPhase,kind,Nat.ne_of_gt pos]
    simp [execPublicPropRedeem,execEscape,no]
  · intro ps price claims
    obtain ⟨endBook,run,paid,_,floor⟩ :=
      unilateral_perp_positions_solvent m ps price covered claims
    exact ⟨endBook,run,Nat.le_trans paid (Nat.le_trans covered funded),floor⟩

/-- Any funded holder can repeat this step against the current remaining
supply. A final burn collects all rounding dust. -/
theorem world_public_burn_exact {c : Accounts} {w : World} {l : Ledger}
    {a b n q : Nat} (ok : LayoutOK c) (prior : c.Matches w l) (width : l.fits)
    (phase : l.phase = .unwind a b n) (kind : c.perp = false ∨ b = 0)
    (pos : 0 < q) (supply : q ≤ n) (holder : q ≤ l.shares)
    (funds : ∀ s, (if s then b else a) ≤ l.debt s ∧ (if s then b else a) ≤ l.spl s)
    (room : ∀ s, l.user s + proceeds a b n q s < 2^64) :
    ∃ v, execPublicPropRedeem c w l c.holder q = some v ∧
      c.Matches v (l.burn a b n q) ∧
      (∀ s, (readU64LE (v (c.address (.wallet s))).data 64).toNat =
        (readU64LE (w (c.address (.wallet s))).data 64).toNat + proceeds a b n q s) ∧
      (q = n → (l.burn a b n q).phase = .unwind 0 0 0) := by
  have plan : c.plan l (.burn c.holder q) = some (l.burn a b n q) := by
    simp only [Accounts.plan,phase]
    exact ite_eq_left ⟨trivial,kind,pos,supply,holder,(funds false).1,(funds true).1,
      (funds false).2,(funds true).2⟩
  have bounds := width.2.2.2.2.2
  rw [phase] at bounds
  change a < 2^64 ∧ b < 2^64 ∧ n < 2^64 at bounds
  have next : (l.burn a b n q).fits := by
    refine ⟨width.1,width.2.1,Nat.lt_of_le_of_lt (Nat.sub_le ..) width.2.2.1,?_,width.2.2.2.2.1,?_,?_,?_⟩
    · intro s
      have h := width.2.2.2.1 s
      exact ⟨Nat.lt_of_le_of_lt (Nat.sub_le ..) h.1,Nat.lt_of_le_of_lt (Nat.sub_le ..) h.2.1,room s⟩
    · exact Nat.lt_of_le_of_lt (Nat.sub_le ..) bounds.1
    · exact Nat.lt_of_le_of_lt (Nat.sub_le ..) bounds.2.1
    · exact Nat.lt_of_le_of_lt (Nat.sub_le ..) bounds.2.2
  have m := installed ok w (l.burn a b n q)
  refine ⟨_,run_plan prior width plan next,m,?_,?_⟩
  · intro s
    rewrite [(ledger_fields_spec ok m next s).2.2.2.2.2,
      (ledger_fields_spec ok prior width s).2.2.2.2.2]
    rfl
  · intro full
    simp only [Ledger.burn,Ledger.pay,((prop_burn_single_reserve a n q pos supply).2.2 full).2,
      ((prop_burn_single_reserve b n q pos supply).2.2 full).2,Nat.sub_eq_zero_of_le (Nat.le_of_eq full.symm)]

theorem world_prop_dead_manager_liveness_to_zero_reserve
    {c : Accounts} {w : World} {l : Ledger} (opened : PropState) (r : ByteArray) (t late q : Nat)
    (ok : LayoutOK c) (prior : c.Matches w l) (width : l.fits)
    (kind : c.perp = false) (normal : l.phase = .normal) (empty : l.ticket = none)
    (addr : c.address .ticket = c.freshTicket l.nonce)
    (nonce : l.nonce+1 < 2^64) (req : r.size = 32) (nz : r ≠ zero32)
    (timeout : t + ESCAPE_GRACE_SLOTS < late) (clock : late < 2^64)
    (canon : CanonicalPropState opened) (anchor : opened.commit = l.commit)
    (pos : 0 < q) (supply : q ≤ opened.lpSupply) (holder : q ≤ l.shares)
    (funds : ∀ s, (if s then opened.reserveB else opened.reserveA) ≤ l.debt s ∧
      (if s then opened.reserveB else opened.reserveA) ≤ l.spl s)
    (room : ∀ s, l.user s + proceeds opened.reserveA opened.reserveB opened.lpSupply q s < 2^64) :
    let posted := l.post (c.shell l r t)
    let frozen := {posted with phase := Phase.frozen late}
    let a := opened.reserveA
    let b := opened.reserveB
    let n := opened.lpSupply
    let publicBook := {frozen with phase := Phase.unwind a b n}
    ∃ w₁ w₂ w₃ w₄,
      execPostTicket c w l r t = some w₁ ∧
      execTriggerFreeze c w₁ posted late = some w₂ ∧
      execRevealPropUnwind c w₂ frozen opened = some w₃ ∧
      execPublicPropRedeem c w₃ publicBook c.holder q = some w₄ ∧
      c.Matches w₄ (publicBook.burn a b n q) ∧
      (∀ s, (readU64LE (w₄ (c.address (.wallet s))).data 64).toNat =
        (readU64LE (w (c.address (.wallet s))).data 64).toNat + redeem (if s then b else a) n q) ∧
      (q = n → (publicBook.burn a b n q).phase = .unwind 0 0 0) := by
  intro posted frozen a b n publicBook
  obtain ⟨wa,wb,wn,hw,ws,buy,sell,curve,salt⟩ := canon
  have p : c.plan l (.post r t) = some posted :=
    ite_eq_left ⟨normal,empty,req,nz,Nat.lt_trans timeout clock,addr⟩
  have f : c.plan posted (.freeze late) = some frozen := by
    simp only [Accounts.plan,posted,Ledger.post,Accounts.shell,mkTicket,addr,timeout,
      and_self,ite_true,frozen,Ledger.withPhase]
  have u : c.plan frozen (.reveal opened) = some publicBook := by
    simp only [Accounts.plan,frozen]
    exact ite_eq_left ⟨kind,anchor,hw,ws,buy,sell,curve,salt⟩
  have valid : ticketCanonical posted.ticket :=
    ⟨⟨ok.keys .vault,ok.keys .venue,width.1,req,width.2.1,by
        change t < 2^64
        omega, Nat.lt_trans timeout clock⟩,nz,rfl⟩
  have wp : posted.fits := ⟨width.1,nonce,width.2.2.1,width.2.2.2.1,valid,trivial⟩
  have wf : frozen.fits := ⟨width.1,nonce,width.2.2.1,width.2.2.2.1,valid,clock⟩
  have wu : publicBook.fits := ⟨width.1,nonce,width.2.2.1,width.2.2.2.1,valid,wa,wb,wn⟩
  let w₁ := c.install w posted
  let w₂ := c.install w₁ frozen
  let w₃ := c.install w₂ publicBook
  have m : c.Matches w₃ publicBook := installed ok _ _
  obtain ⟨v,run,out,pay,drain⟩ := world_public_burn_exact ok m wu
    (show publicBook.phase = .unwind a b n from rfl) (.inl kind) pos supply holder funds room
  refine ⟨w₁,w₂,w₃,v,run_plan prior width p wp,run_plan (installed ok w posted) wp f wf,
    run_plan (installed ok w₁ frozen) wf u wu,run,out,?_,drain⟩
  intro s
  rewrite [pay s,(ledger_fields_spec ok prior width s).2.2.2.2.2,
    (ledger_fields_spec ok m wu s).2.2.2.2.2]
  rfl

end CancelAndUnwind
end Smashies
