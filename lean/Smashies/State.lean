/-
  Smashies.State
  GNU AGPL-3.0-only

  [Mechanized] Conditional arithmetic and list properties of a single abstract
  root step or Mini fill. The model takes the snapshot, policy decision and
  amounts as inputs. Authentication, actual transfers and atomic execution
  require separate evidence.
  ProgramProofs.nullifier_once proves a history property under WritesOnly and Life.
-/

namespace Smashies.State

/-- Supplied price and clock observations. -/
structure OracleSnapshot where
  pythPriceE6    : Nat  -- e.g. SOL/USD in micro-USD (`164_200_000 = $164.20`)
  pythConfE6     : Nat  -- reported confidence
  unixTimestamp  : Nat  -- Solana `Clock.unix_timestamp`
  slot           : Nat  -- Solana `Clock.slot`
  deriving DecidableEq, Repr

/-- Sovereign Continuity Smashie (root sealed piggybank). -/
structure Smashie where
  ownerPkHash       : Nat
  policyRoot        : Nat
  balance           : Nat
  dailyVelocityCap  : Nat
  windowStartTs     : Nat
  rollingWindowSpent: Nat
  marginDebt        : Nat
  nonce             : Nat
  deriving DecidableEq, Repr

/-- Parameters of an abstract bounded order. -/
structure MiniSmashie where
  ownerInboxPk   : Nat
  policyRoot     : Nat
  lockedAmount   : Nat
  minOutAmount   : Nat
  expirySlot     : Nat
  nullifier      : Nat
  deriving DecidableEq, Repr

/-- Proposed output note. -/
structure InboxNote where
  recipientInboxPk : Nat
  amount           : Nat
  assetMint        : Nat
  deriving DecidableEq, Repr

/-- A reserve and a supplied list of spent identifiers. -/
structure LedgerState where
  vaultReserve : Nat
  spentNullifiers : List Nat
  deriving Repr

/-- Freshness relative to the supplied list. -/
def FreshNullifier (st : LedgerState) (nf : Nat) : Prop :=
  nf ∉ st.spentNullifiers

/-- Conditions on a pair of root records and the proposed flows between them. -/
structure ValidRootSmashStep (prev next : Smashie) (nf : Nat) (clk : OracleSnapshot)
    (spendToExternal miniCarveAmount fee publicDeposit publicWithdraw : Nat)
    (secretPolicyAllows : Bool) (st : LedgerState) : Prop where
  fresh_nf          : FreshNullifier st nf
  owner_preserved   : next.ownerPkHash = prev.ownerPkHash
  cap_preserved     : next.dailyVelocityCap = prev.dailyVelocityCap
  debt_non_dropped  : next.marginDebt = prev.marginDebt
  policy_ok         : secretPolicyAllows = true
  -- The spending window resets after 86,400 seconds.
  velocity_ok       :
    let curOutflow := spendToExternal + publicWithdraw
    if clk.unixTimestamp ≥ prev.windowStartTs + 86400 then
      next.windowStartTs = clk.unixTimestamp ∧
      next.rollingWindowSpent = curOutflow ∧
      curOutflow ≤ prev.dailyVelocityCap
    else
      next.windowStartTs = prev.windowStartTs ∧
      next.rollingWindowSpent = prev.rollingWindowSpent + curOutflow ∧
      prev.rollingWindowSpent + curOutflow ≤ prev.dailyVelocityCap
  -- Balance equation over Nat.
  conservation      :
    prev.balance + publicDeposit =
    next.balance + spendToExternal + miniCarveAmount + publicWithdraw + fee

/-- Assumptions about a proposed fill. The trigger is supplied as a Boolean. -/
structure ValidMiniSmashFill (cap : MiniSmashie) (outNote : InboxNote)
    (oracle : OracleSnapshot) (jupiterInAmount jupiterOutAmount keeperFee : Nat)
    (secretTriggerAllows : Bool) (st : LedgerState) : Prop where
  fresh_nf          : FreshNullifier st cap.nullifier
  not_expired       : oracle.slot ≤ cap.expirySlot
  secret_trigger_ok : secretTriggerAllows = true
  input_bounded     : jupiterInAmount + keeperFee = cap.lockedAmount
  slippage_ok       : jupiterOutAmount ≥ cap.minOutAmount
  inbox_locked      : outNote.recipientInboxPk = cap.ownerInboxPk ∧ outNote.amount = jupiterOutAmount

/-- [Mechanized] For one valid step with the stated reserve and withdrawal
    bounds, the adjusted reserve plus the previous balance equals the original
    reserve plus the next balance, external outflow, carve amount and fee. -/
theorem smash_conservation_sound
    {prev next : Smashie} {nf : Nat} {clk : OracleSnapshot}
    {extOut miniOut fee pubDep pubWith : Nat} {pol : Bool} {st : LedgerState}
    (hvalid : ValidRootSmashStep prev next nf clk extOut miniOut fee pubDep pubWith pol st)
    (hvault : st.vaultReserve ≥ prev.balance ∧ prev.balance + pubDep ≥ pubWith) :
    (st.vaultReserve + pubDep - pubWith) + prev.balance =
    st.vaultReserve + (next.balance + extOut + miniOut + fee) := by
  have hcons := hvalid.conservation
  omega

/-- [Mechanized] A valid fill bounds the input, fixes the note recipient and
    lower-bounds its amount. It assumes a true trigger and an unexpired slot.
    Prepending the identifier to the spent list makes it non-fresh there. -/
theorem mini_smashie_zero_rug_sound
    {cap : MiniSmashie} {outNote : InboxNote} {oracle : OracleSnapshot}
    {jupIn jupOut fee : Nat} {trig : Bool} {st : LedgerState}
    (hfill : ValidMiniSmashFill cap outNote oracle jupIn jupOut fee trig st) :
    jupIn ≤ cap.lockedAmount ∧
    outNote.recipientInboxPk = cap.ownerInboxPk ∧
    outNote.amount ≥ cap.minOutAmount ∧
    trig = true ∧
    oracle.slot ≤ cap.expirySlot ∧
    ¬ FreshNullifier { st with spentNullifiers := cap.nullifier :: st.spentNullifiers } cap.nullifier := by
  refine ⟨?_, hfill.inbox_locked.1, ?_, hfill.secret_trigger_ok, hfill.not_expired, ?_⟩
  · have hb := hfill.input_bounded; omega
  · have hs := hfill.slippage_ok; have hi := hfill.inbox_locked.2; omega
  · unfold FreshNullifier; simp

/-- [Mechanized] Before the window resets, a valid step preserves debt and
    bounds both the new spending counter and the previous counter plus external
    spend and public withdrawal by the previous cap. -/
theorem smashie_velocity_cap_enforced
    {prev next : Smashie} {nf : Nat} {clk : OracleSnapshot}
    {extOut miniOut fee pubDep pubWith : Nat} {pol : Bool} {st : LedgerState}
    (hvalid : ValidRootSmashStep prev next nf clk extOut miniOut fee pubDep pubWith pol st)
    (hin_window : clk.unixTimestamp < prev.windowStartTs + 86400) :
    next.marginDebt = prev.marginDebt ∧
    next.rollingWindowSpent ≤ prev.dailyVelocityCap ∧
    prev.rollingWindowSpent + extOut + pubWith ≤ prev.dailyVelocityCap := by
  have hvel := hvalid.velocity_ok
  dsimp at hvel
  have hnot : ¬ (clk.unixTimestamp ≥ prev.windowStartTs + 86400) := by omega
  simp only [hnot, ↓reduceIte] at hvel
  refine ⟨hvalid.debt_non_dropped, ?_, ?_⟩
  · omega
  · omega


def checkRootSmashStep? (p q : Smashie) (nf : Nat) (clk : OracleSnapshot)
    (out carve fee dep wd : Nat) (allows : Bool) (st : LedgerState) :
    Option (PLift (ValidRootSmashStep p q nf clk out carve fee dep wd allows st)) :=
  let spend := out + wd
  if h : nf ∉ st.spentNullifiers ∧ q.ownerPkHash = p.ownerPkHash ∧
      q.dailyVelocityCap = p.dailyVelocityCap ∧ q.marginDebt = p.marginDebt ∧ allows = true ∧
      (if clk.unixTimestamp ≥ p.windowStartTs + 86400 then
        q.windowStartTs = clk.unixTimestamp ∧ q.rollingWindowSpent = spend ∧ spend ≤ p.dailyVelocityCap
       else q.windowStartTs = p.windowStartTs ∧ q.rollingWindowSpent = p.rollingWindowSpent + spend ∧
         p.rollingWindowSpent + spend ≤ p.dailyVelocityCap) ∧
      p.balance + dep = q.balance + out + carve + wd + fee then
    some ⟨by obtain ⟨a,b,c,d,e,f,g⟩ := h; exact ⟨a,b,c,d,e,f,g⟩⟩
  else none

def checkMiniSmashFill? (cap : MiniSmashie) (note : InboxNote) (o : OracleSnapshot)
    (sold received fee : Nat) (allows : Bool) (st : LedgerState) :
    Option (PLift (ValidMiniSmashFill cap note o sold received fee allows st)) :=
  if h : cap.nullifier ∉ st.spentNullifiers ∧ o.slot ≤ cap.expirySlot ∧ allows = true ∧
      sold + fee = cap.lockedAmount ∧ received ≥ cap.minOutAmount ∧
      note.recipientInboxPk = cap.ownerInboxPk ∧ note.amount = received then
    some ⟨by obtain ⟨a,b,c,d,e,f⟩ := h; exact ⟨a,b,c,d,e,f⟩⟩
  else none

theorem rootStep_of_check {p q : Smashie} {nf out carve fee dep wd : Nat}
    {clk : OracleSnapshot} {allows : Bool} {st : LedgerState}
    (h : (checkRootSmashStep? p q nf clk out carve fee dep wd allows st).isSome) :
    ValidRootSmashStep p q nf clk out carve fee dep wd allows st :=
  ((checkRootSmashStep? ..).get h).down

theorem fill_of_check {cap : MiniSmashie} {note : InboxNote} {o : OracleSnapshot}
    {sold received fee : Nat} {allows : Bool} {st : LedgerState}
    (h : (checkMiniSmashFill? cap note o sold received fee allows st).isSome) :
    ValidMiniSmashFill cap note o sold received fee allows st :=
  ((checkMiniSmashFill? ..).get h).down

theorem rootStep_authorized {p q : Smashie} {nf out carve fee dep wd : Nat}
    {clk : OracleSnapshot} {allows : Bool} {st : LedgerState}
    (valid : ValidRootSmashStep p q nf clk out carve fee dep wd allows st) :
    nf ∉ st.spentNullifiers ∧ q.ownerPkHash = p.ownerPkHash ∧
    q.rollingWindowSpent ≤ q.dailyVelocityCap ∧ allows = true := by
  refine ⟨valid.fresh_nf, valid.owner_preserved, ?_, valid.policy_ok⟩
  rw [valid.cap_preserved]
  have h := valid.velocity_ok
  dsimp only at h
  split at h <;> omega

theorem fill_unique {cap : MiniSmashie} {note : InboxNote} {o : OracleSnapshot}
    {sold received fee : Nat} {allows : Bool} {st : LedgerState}
    (valid : ValidMiniSmashFill cap note o sold received fee allows st)
    (fresh : st.spentNullifiers.Nodup) : (cap.nullifier :: st.spentNullifiers).Nodup :=
  List.nodup_cons.mpr ⟨valid.fresh_nf,fresh⟩

theorem rootStep_complete {p q : Smashie} {nf out carve fee dep wd : Nat}
    {clk : OracleSnapshot} {allows : Bool} {st : LedgerState}
    (v : ValidRootSmashStep p q nf clk out carve fee dep wd allows st) :
    checkRootSmashStep? p q nf clk out carve fee dep wd allows st = some ⟨v⟩ := by
  unfold checkRootSmashStep?
  dsimp only
  rw [dite_eq_left ⟨v.fresh_nf,v.owner_preserved,v.cap_preserved,v.debt_non_dropped,v.policy_ok,
    v.velocity_ok,v.conservation⟩]

theorem fill_complete {cap : MiniSmashie} {note : InboxNote} {o : OracleSnapshot}
    {sold received fee : Nat} {allows : Bool} {st : LedgerState}
    (v : ValidMiniSmashFill cap note o sold received fee allows st) :
    checkMiniSmashFill? cap note o sold received fee allows st = some ⟨v⟩ := by
  unfold checkMiniSmashFill?
  rw [dite_eq_left ⟨v.fresh_nf,v.not_expired,v.secret_trigger_ok,v.input_bounded,v.slippage_ok,v.inbox_locked⟩]

theorem oracle_band (o : OracleSnapshot) (safe : o.pythConfE6 < o.pythPriceE6) :
    0 < o.pythPriceE6 - o.pythConfE6 ∧
    o.pythPriceE6 + o.pythConfE6 - (o.pythPriceE6 - o.pythConfE6) = 2 * o.pythConfE6 := by
  omega

private theorem present_iff {α : Type} {p : Prop} [Decidable p] (f : p → α) :
    (if h : p then some (f h) else none).isSome = decide p := by
  split <;> simp_all

/-- The local arithmetic checker is insensitive to policy and nonce.
    Authentication and freshness of those fields need separate evidence. -/
theorem root_arithmetic_scope (p q : Smashie) (nf : Nat) (clk : OracleSnapshot)
    (out carve fee dep wd : Nat) (allows : Bool) (st : LedgerState) (root nonce : Nat) :
    let changed := {q with policyRoot := root, nonce := nonce}
    changed.policyRoot = root ∧ changed.nonce = nonce ∧
    (checkRootSmashStep? p changed nf clk out carve fee dep wd allows st).isSome =
    (checkRootSmashStep? p q nf clk out carve fee dep wd allows st).isSome := by
  dsimp only
  refine ⟨rfl,rfl,?_⟩
  simp only [checkRootSmashStep?,present_iff]

/-- As with the root relation, the local fill certificate alone gives
    no evidence about the policy preimage or mint. -/
theorem fill_arithmetic_scope (cap : MiniSmashie) (note : InboxNote) (o : OracleSnapshot)
    (sold received fee : Nat) (allows : Bool) (st : LedgerState) (root mint : Nat) :
    let c := {cap with policyRoot := root}
    let n := {note with assetMint := mint}
    c.policyRoot = root ∧ n.assetMint = mint ∧
    (checkMiniSmashFill? c n o sold received fee allows st).isSome =
    (checkMiniSmashFill? cap note o sold received fee allows st).isSome := by
  dsimp only
  refine ⟨rfl,rfl,?_⟩
  simp only [checkMiniSmashFill?,present_iff]

end Smashies.State
