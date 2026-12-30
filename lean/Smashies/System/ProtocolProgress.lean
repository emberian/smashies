-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Protocol.EpochPir
import Smashies.System.FinancialCoalgebra

/-!
Membership and witness construction use the executable SPLIFF functions.
The two settlement systems below model custody and progress with ideal fresh
identifiers. Epoch archival is a proposed extension. Progress is existential
and does not imply scheduling, data availability or guest refinement.
-/
namespace Smashies.ProtocolProgress
open Spliff SpliffAbi Coalgebra

/-! ## Latest root and membership -/

structure FuncTree (d : Nat) where
  leaves : Array ByteArray
  bound : leaves.size ≤ SPLIFF_TREE_ARITY ^ d

def FuncTree.empty (d : Nat) : FuncTree d := ⟨#[],Nat.zero_le _⟩

/-- Canonical padding at every level, derived from the circuit. -/
def FuncTree.emptyHash {d : Nat} (_ : FuncTree d) : Nat → ByteArray := Tree.emptyRoot

abbrev Row := Nat → ByteArray

def bottom (leaves : Array ByteArray) (i : Nat) : ByteArray :=
  leaves[i]?.getD (Tree.emptyRoot 0)

def children (r : Row) (j : Nat) : Tree.Quad :=
  let base := SPLIFF_TREE_ARITY * j
  ⟨r base, r (base+1), r (base+2), r (base+3)⟩

theorem children_order (r : Row) (j : Nat) :
    children r j = ⟨r (4*j),r (4*j+1),r (4*j+2),r (4*j+3)⟩ := rfl

def parents (r : Row) (j : Nat) := (children r j).hash

def rootAt (r : Row) : Nat → ByteArray
  | 0 => r 0
  | d+1 => rootAt (parents r) d

def pathAccum (r : Row) (i : Nat) (acc : List Tree.Quad) : Nat → List Tree.Quad
  | 0 => acc.reverse
  | d+1 => pathAccum (parents r) (i/4) (children r (i/4) :: acc) d

def pathAt (r : Row) (i d : Nat) := pathAccum r i [] d

private theorem path_step (r : Row) (i d : Nat) :
    pathAt r i (d+1) = children r (i/4) :: pathAt (parents r) (i/4) d := by
  have aux (r : Row) (i d : Nat) (acc : List Tree.Quad) :
      pathAccum r i acc d = acc.reverse ++ pathAccum r i [] d := by
    induction d generalizing r i acc with
    | zero => simp [pathAccum]
    | succ d ih =>
      rw [pathAccum, pathAccum, ih _ _ (_ :: acc), ih _ _ [_]]
      simp
  unfold pathAt
  rw [pathAccum, aux]
  simp

def currentTreeRoot (leaves : Array ByteArray) := rootAt (bottom leaves)
def buildPath (leaves : Array ByteArray) := pathAt (bottom leaves)

private theorem replace_child (r : Row) (i : Nat) :
    (children r (i/4)).set i (r i) = children r (i/4) := by
  have eq : r i = r (4*(i/4) + i%4) := by rw [Nat.div_add_mod]
  rcases (show i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 ∨ i%4 = 3 by omega) with h|h|h|h <;>
    simp only [Tree.Quad.set, children_order, eq, h, Nat.add_zero]

private theorem path_correct (r : Row) (i d : Nat) (hi : i < 4^d) :
    (pathAt r i d).length = d ∧
    Tree.authenticate (r i) i (pathAt r i d) = rootAt r d := by
  induction d generalizing r i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    exact ⟨rfl,rfl⟩
  | succ d ih =>
    rw [Nat.pow_succ] at hi
    obtain ⟨len,auth⟩ := ih (parents r) (i/4) (by omega)
    simp only [path_step, List.length_cons, len, Tree.authenticate, replace_child, rootAt]
    exact ⟨trivial,auth⟩

theorem latest_root_path_always_exists (leaves : Array ByteArray) (idx d : Nat)
    (hi : idx < leaves.size) (fit : leaves.size ≤ SPLIFF_TREE_ARITY ^ d) :
    (buildPath leaves idx d).length = d ∧
    Tree.authenticate leaves[idx] idx (buildPath leaves idx d) = currentTreeRoot leaves d := by
  have h := path_correct (bottom leaves) idx d (Nat.lt_of_lt_of_le hi fit)
  have atIndex : bottom leaves idx = leaves[idx] := by
    simp [bottom, Array.getElem?_eq_getElem hi]
  rw [atIndex] at h
  exact h

/-- The inner byte loop in the circuit's frame serializer copies exactly the
    remaining suffix. This connects Quad.hash to the wallet's concatenation. -/
private theorem copy_bytes (part acc : ByteArray) :
    (ForIn.forIn (m := Id) part acc (fun b x => pure (.yield (x.push b)))) =
      acc ++ part := by
  let step := fun (b : UInt8) (x : ByteArray) => (pure (.yield (x.push b)) : Id (ForInStep ByteArray))
  have loop (i : Nat) (h : i ≤ part.size) (a : ByteArray) :
      ByteArray.forIn.loop part step i h a = a ++ part.extract (part.size-i) part.size := by
    induction i generalizing a with
    | zero => simp [ByteArray.forIn.loop]; rfl
    | succ i ih =>
      rw [ByteArray.forIn.loop]
      let k := part.size - 1 - i
      have hk : k+1 ≤ part.size := by unfold k; omega
      change ByteArray.forIn.loop part step i _ (a.push part[k]) = _
      rw [ih]
      have push : a.push part[k] = a ++ part.extract k (k+1) := by
        rw [ByteArray.extract_add_one hk]
        apply ByteArray.ext
        simp only [ByteArray.push, ByteArray.data_append, Array.push_eq_append]
        rfl
      rw [push, ByteArray.append_assoc, show part.size-i = k+1 by unfold k; omega,
        ByteArray.extract_append_extract, Nat.min_eq_left (by omega), Nat.max_eq_right hk]
      rw [show part.size-(i+1) = k by unfold k; omega]
  simpa using! loop part.size (Nat.le_refl _) acc

private theorem frame_node (a b c d : ByteArray) :
    frame #[tag TAG_MERKLE_NODE,a,b,c,d] = EpochPir.nodeTag ++ a ++ b ++ c ++ d := by
  dsimp only [frame, Id.run]
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil, copy_bytes, bind_pure]
  change ByteArray.empty ++ _ ++ _ ++ _ ++ _ ++ _ = _
  rw [ByteArray.empty_append]
  rfl

theorem root_matches_epoch_pir (r : EpochPir.Layer) (d : Nat) :
    rootAt (fun i => (r i).val) d = EpochPir.treeRoot r d := by
  induction d generalizing r with
  | zero => rfl
  | succ d ih =>
    have next : parents (fun i => (r i).val) = fun i => (EpochPir.next r i).val := by
      funext j
      simp only [parents, children, Tree.Quad.hash, merkleParent4, frame_node, EpochPir.next, SPLIFF_TREE_ARITY]
    rw [rootAt, next, EpochPir.treeRoot, ih]

abbrev RootRing := Fin SPLIFF_ROOT_HISTORY → ByteArray

def historyHead (count : Nat) : Fin SPLIFF_ROOT_HISTORY :=
  ⟨(count/2) % SPLIFF_ROOT_HISTORY, Nat.mod_lt _ (by decide)⟩

def writeRoot (old : RootRing) (count : Nat) (root : ByteArray) : RootRing :=
  fun slot => if slot = historyHead count then root else old slot

/-- The last write of appendPairFn, with every other slot arbitrary. -/
def writeCurrent (old : RootRing) (t : FuncTree SPLIFF_TREE_DEPTH) : RootRing :=
  writeRoot old t.leaves.size (currentTreeRoot t.leaves SPLIFF_TREE_DEPTH)

/-- No premise about creation time or survival of an earlier anchor.
    The witness works after arbitrarily many rotations within the active tree. -/
theorem stale_history_never_traps_live_note (t : FuncTree SPLIFF_TREE_DEPTH)
    (old : RootRing) (idx : Nat) (hi : idx < t.leaves.size) :
    ∃ slot : Fin SPLIFF_ROOT_HISTORY, slot = historyHead t.leaves.size ∧
      writeCurrent old t slot = currentTreeRoot t.leaves SPLIFF_TREE_DEPTH ∧
      (buildPath t.leaves idx SPLIFF_TREE_DEPTH).length = SPLIFF_TREE_DEPTH ∧
      Tree.authenticate t.leaves[idx] idx (buildPath t.leaves idx SPLIFF_TREE_DEPTH) =
        writeCurrent old t slot := by
  refine ⟨historyHead t.leaves.size, rfl, by simp [writeCurrent,writeRoot], ?_⟩
  simpa only [writeCurrent, writeRoot, ite_true] using
    latest_root_path_always_exists t.leaves idx _ hi t.bound

/-! ## Executable payments

Validity of a spend already checks ownership, widths and authentication.
A dummy must be zero even if its index differs. Distinct salts alone do
not imply the digest inequalities checked by SpliffStatement.valid.
-/

def FreshPair (x y : ByteArray) : Prop := x ≠ y ∧ x ≠ zero32 ∧ y ≠ zero32

structure Inputs where
  pool : ByteArray
  anchor : ByteArray
  left : Spend
  right : Spend
  poolSize : pool.size = 64
  leftOK : left.valid (sha256 pool) anchor = true
  rightOK : right.valid (sha256 pool) anchor = true
  mint : left.note.asset ≤ 1
  positive : 0 < left.note.value
  dummy : right.note.value = 0
  ordinary : right.note.asset ≠ ASSET_PERP_POS
  fresh : FreshPair (left.nf (sha256 pool)) (right.nf (sha256 pool))

structure Recipient where
  pk : ByteArray
  salt : ByteArray
  keySize : pk.size = 32
  saltSize : salt.size = 32

def Recipient.fromSecrets (sk nonce : ByteArray) : Recipient :=
  ⟨ownerPk sk, sha256 nonce, sha256_size _, sha256_size _⟩

def Recipient.note (r : Recipient) (asset value : Nat) : Note := ⟨asset,value,r.pk,r.salt⟩

def Inputs.witness (p : Inputs) (ctx : ByteArray) (a b : Recipient) (x y : Nat) : Witness :=
  { pool := p.pool, context := ctx, left := p.left, right := p.right
    out0 := a.note p.left.note.asset x, out1 := b.note p.left.note.asset y
    terms := { (default : Terms) with allow := zero32, alternative := zero32, inbox := zero32 }
    opening := zero32, sold := 0, received := 0, earliest := 0 }

def statement (anchor : ByteArray) (act amt : Nat) (w : Witness) : SpliffStatement :=
  { action := act, amountOut := amt, asset := w.left.note.asset, anchor, branch := 0
    domain := sha256 (frame #[w.pool,w.context]), policyCommit := zero32
    nf0 := w.left.nf w.domain, nf1 := w.right.nf w.domain
    cm0 := w.out0.cm w.domain, cm1 := w.out1.cm w.domain }

def OutputsFresh (p : Inputs) (a b : Recipient) (x y : Nat) : Prop :=
  FreshPair ((a.note p.left.note.asset x).cm (sha256 p.pool))
    ((b.note p.left.note.asset y).cm (sha256 p.pool))

private theorem input_range (p : Inputs) : p.left.note.value < 2^64 := by
  have h := p.leftOK
  simp only [Spend.valid, Note.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.2

private theorem input_anchor_size (p : Inputs) : p.anchor.size = 32 := by
  have auth := (Spend.membership_of_positive _ _ _ p.leftOK p.positive).2.2
  have width (qs : List Tree.Quad) (x : ByteArray) (i : Nat) (hx : x.size = 32) :
      (Tree.authenticate x i qs).size = 32 := by
    induction qs generalizing x i with
    | nil => exact hx
    | cons q qs ih =>
      rw [Tree.authenticate]
      apply ih
      simp [Tree.Quad.hash, merkleParent4]
  rw [← auth]
  apply width
  simp [Note.cm, noteCommit]

theorem valid_payment (p : Inputs) (ctx : ByteArray) (a b : Recipient)
    (x y act amt : Nat) (mode : act = ACT_SHIELD_TRANSFER ∧ amt = 0 ∨
      act = ACT_SHIELD_WITHDRAW ∧ 0 < amt)
    (size : amt < 2^64) (domain : sha256 (frame #[p.pool,ctx]) ≠ zero32)
    (fresh : OutputsFresh p a b x y) :
    (statement p.anchor act amt (p.witness ctx a b x y)).valid = true := by
  obtain ⟨n,n₀,n₁⟩ := p.fresh
  obtain ⟨c,c₀,c₁⟩ := fresh
  have z : zero32.size = 32 := rfl
  have hn (s : Spend) (d : ByteArray) : (s.nf d).size = 32 := sha256_size _
  have hc (s : Note) (d : ByteArray) : (s.cm d).size = 32 := sha256_size _
  have mint : p.left.note.asset < NUM_SHIELDED_ASSETS := Nat.lt_of_le_of_lt p.mint (by decide)
  rcases mode with ⟨rfl,rfl⟩|⟨rfl,pos⟩ <;>
    simp [SpliffStatement.valid_eq, statement, Inputs.witness, Witness.domain,
      input_anchor_size, ACT_SHIELD_TRANSFER,
      ACT_SHIELD_WITHDRAW, ACT_SHIELD_DEPOSIT, ACT_PROP_AMM, ACT_CROSS_MINI_PROP, ACT_FILL_ORDER,
      ACT_CREATE_ORDER, ACT_CROSS_PAIR, *]

theorem check_payment (p : Inputs) (ctx : ByteArray) (a b : Recipient)
    (x y act amt : Nat) (mode : act = ACT_SHIELD_TRANSFER ∨ act = ACT_SHIELD_WITHDRAW)
    (ctxSize : ctx.size = contextLength act ctx.size)
    (hx : x < 2^64) (hy : y < 2^64)
    (valid : (statement p.anchor act amt (p.witness ctx a b x y)).valid = true)
    (pred : (p.witness ctx a b x y).predicate
      (statement p.anchor act amt (p.witness ctx a b x y)) = true) :
    checkWitness (statement p.anchor act amt (p.witness ctx a b x y))
      (p.witness ctx a b x y) = true := by
  have z : zero32.size = 32 := rfl
  have mint : p.left.note.asset < NUM_SHIELDED_ASSETS := Nat.lt_of_le_of_lt p.mint (by decide)
  have ordinary : p.left.note.asset ≠ ASSET_PERP_POS := by
    have := p.mint
    unfold ASSET_PERP_POS
    omega
  have noPerp : Perp.isAction act = false := by rcases mode with rfl|rfl <;> decide
  have noFill : act ≠ ACT_FILL_ORDER := by rcases mode with rfl|rfl <;> decide
  have noCross : act ≠ ACT_CROSS_MINI_PROP := by rcases mode with rfl|rfl <;> decide
  have noProp : act ≠ ACT_PROP_AMM := by rcases mode with rfl|rfl <;> decide
  have hctx : (ctx.size == contextLength act ctx.size) = true := beq_iff_eq.mpr ctxSize
  simp only [checkWitness, valid, pred]
  simp [statement, Inputs.witness, Witness.covenantsOK, Covenant.requiredChange,
    Witness.leftDomain, Witness.out0Domain, Witness.domain, Recipient.note,
    Note.valid, Lang.privateTailBytes_eq, noPerp, noFill, noProp, noCross, hctx, p.poolSize, p.leftOK, p.rightOK,
    ordinary, p.ordinary, mint, z, hx, hy, Recipient.keySize, Recipient.saltSize]

theorem transfer_witness_always_enabled (p : Inputs) (a b : Recipient) (x y : Nat)
    (split : x + y = p.left.note.value)
    (domain : sha256 (frame #[p.pool,ByteArray.empty]) ≠ zero32)
    (fresh : OutputsFresh p a b x y) :
    ∃ s w, s.action = ACT_SHIELD_TRANSFER ∧ s.anchor = p.anchor ∧
      w = p.witness .empty a b x y ∧ w.out0.value = x ∧ w.out1.value = y ∧
      checkWitness s w = true := by
  have bound := input_range p
  let w := p.witness .empty a b x y
  refine ⟨statement p.anchor ACT_SHIELD_TRANSFER 0 w, w, rfl,rfl,rfl,rfl,rfl,
    check_payment p _ a b x y _ 0 (.inl rfl) rfl (by omega) (by omega)
      (valid_payment _ _ _ _ _ _ _ _ (.inl ⟨rfl,rfl⟩) (by decide) domain fresh) ?_⟩
  simp +ground only [Witness.predicate, statement, ACT_SHIELD_TRANSFER, Inputs.witness,
    List.any_cons, p.positive, decide_true, Bool.true_or, Bool.true_and, List.nil_append]
  simp only [Amounts.balanced, List.all_eq_true, beq_iff_eq]
  intro k _
  by_cases h : p.left.note.asset = k <;>
    simp [Amounts.total, Recipient.note, h, p.dummy, split]

theorem withdraw_witness_always_enabled (p : Inputs) (a b : Recipient) (amt : Nat)
    (pos : 0 < amt) (enough : amt ≤ p.left.note.value)
    (ctx : ByteArray) (width : ctx.size = 32)
    (domain : sha256 (frame #[p.pool,ctx]) ≠ zero32)
    (fresh : OutputsFresh p a b (p.left.note.value-amt) 0) :
    ∃ s w, s.action = ACT_SHIELD_WITHDRAW ∧ s.amountOut = amt ∧ s.anchor = p.anchor ∧
      w = p.witness ctx a b (p.left.note.value-amt) 0 ∧
      w.out0.value = p.left.note.value-amt ∧ w.out1.value = 0 ∧ checkWitness s w = true := by
  have bound := input_range p
  let w := p.witness ctx a b (p.left.note.value-amt) 0
  refine ⟨statement p.anchor ACT_SHIELD_WITHDRAW amt w, w, rfl,rfl,rfl,rfl,rfl,rfl,
    check_payment p _ a b _ 0 _ amt (.inr rfl) (by rw [width]; rfl) (by omega) (by decide)
      (valid_payment _ _ _ _ _ _ _ _ (.inr ⟨rfl,pos⟩) (by omega) domain fresh) ?_⟩
  simp +ground only [Witness.predicate, statement, ACT_SHIELD_WITHDRAW, Inputs.witness,
    p.mint, decide_true, Bool.true_and, List.nil_append, List.cons_append]
  simp only [Amounts.balanced, List.all_eq_true, beq_iff_eq]
  intro k _
  by_cases h : p.left.note.asset = k <;>
    simp [Amounts.total, Recipient.note, h, p.dummy, Nat.add_sub_of_le enough]

theorem sponsored_withdraw_witness_always_enabled (p : Inputs) (a b : Recipient) (amt : Nat)
    (pos : 0 < amt) (enough : amt ≤ p.left.note.value)
    (ctx : ByteArray) (width : ctx.size = 72)
    (domain : sha256 (frame #[p.pool,ctx]) ≠ zero32)
    (fresh : OutputsFresh p a b (p.left.note.value-amt) 0) :
    ∃ s w, s.action = ACT_SHIELD_WITHDRAW ∧ s.amountOut = amt ∧ s.anchor = p.anchor ∧
      w = p.witness ctx a b (p.left.note.value-amt) 0 ∧
      w.out0.value = p.left.note.value-amt ∧ w.out1.value = 0 ∧ checkWitness s w = true := by
  have bound := input_range p
  let w := p.witness ctx a b (p.left.note.value-amt) 0
  refine ⟨statement p.anchor ACT_SHIELD_WITHDRAW amt w, w, rfl,rfl,rfl,rfl,rfl,rfl,
    check_payment p _ a b _ 0 _ amt (.inr rfl) (by rw [width]; rfl) (by omega) (by decide)
      (valid_payment _ _ _ _ _ _ _ _ (.inr ⟨rfl,pos⟩) (by omega) domain fresh) ?_⟩
  simp +ground only [Witness.predicate, statement, ACT_SHIELD_WITHDRAW, Inputs.witness,
    p.mint, decide_true, Bool.true_and, List.nil_append, List.cons_append]
  simp only [Amounts.balanced, List.all_eq_true, beq_iff_eq]
  intro k _
  by_cases h : p.left.note.asset = k <;>
    simp [Amounts.total, Recipient.note, h, p.dummy, Nat.add_sub_of_le enough]

/-- All sibling bytes are present, including zero padding. -/
def PathWidths (path : List Tree.Quad) : Prop :=
  path.all (fun q => [q.a,q.b,q.c,q.d].all (·.size == 32)) = true

def Digests (leaves : Array ByteArray) := ∀ x ∈ leaves, x.size = 32

theorem buildPath_widths (leaves : Array ByteArray) (widths : Digests leaves) (i d : Nat) :
    PathWidths (buildPath leaves i d) := by
  have base : ∀ j, (bottom leaves j).size = 32 := by
    intro j
    unfold bottom
    cases h : leaves[j]? with
    | none => rfl
    | some x =>
      obtain ⟨hj,rfl⟩ := Array.getElem?_eq_some_iff.mp h
      exact widths _ (Array.getElem_mem hj)
  unfold buildPath
  generalize bottom leaves = r at *
  induction d generalizing r i with
  | zero => rfl
  | succ d ih =>
    have tail := ih (i/4) (parents r) (by intro j; simp [parents, Tree.Quad.hash, merkleParent4])
    unfold PathWidths at *
    rw [path_step]
    rw [List.all_cons, tail]
    simp [children, base]

/-- Turn a committed note and its key into a valid executable spend. -/
theorem latest_spend_valid (t : FuncTree SPLIFF_TREE_DEPTH) (widths : Digests t.leaves)
    (n : Note) (sk domain : ByteArray) (i : Nat) (hi : i < t.leaves.size)
    (leaf : t.leaves[i] = n.cm domain) (ok : n.valid = true)
    (key : sk.size = 32) (owner : n.pk = ownerPk sk) :
    (Spend.mk n sk i (buildPath t.leaves i SPLIFF_TREE_DEPTH)).valid domain
      (currentTreeRoot t.leaves SPLIFF_TREE_DEPTH) = true := by
  obtain ⟨len,auth⟩ := latest_root_path_always_exists t.leaves i _ hi t.bound
  rw [leaf] at auth
  have bound : i < SPLIFF_TREE_CAPACITY := Nat.lt_of_lt_of_le hi t.bound
  simp only [Spend.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true]
  exact ⟨⟨⟨⟨⟨⟨ok,key⟩,owner.symm⟩,bound⟩,len⟩,buildPath_widths _ widths _ _⟩,.inr auth⟩

def Inputs.ofTree (t : FuncTree SPLIFF_TREE_DEPTH) (widths : Digests t.leaves)
    (pool : ByteArray) (poolSize : pool.size = 64) (n : Note) (sk : ByteArray)
    (i : Nat) (hi : i < t.leaves.size) (leaf : t.leaves[i] = n.cm (sha256 pool))
    (ok : n.valid = true) (key : sk.size = 32) (owner : n.pk = ownerPk sk)
    (mint : n.asset ≤ 1) (pos : 0 < n.value) (right : Spend)
    (rightOK : right.valid (sha256 pool) (currentTreeRoot t.leaves SPLIFF_TREE_DEPTH) = true)
    (dummy : right.note.value = 0) (ordinary : right.note.asset ≠ ASSET_PERP_POS)
    (fresh : FreshPair ((Spend.mk n sk i []).nf (sha256 pool)) (right.nf (sha256 pool))) :
    Inputs :=
  ⟨pool, _, ⟨n,sk,i,buildPath t.leaves i SPLIFF_TREE_DEPTH⟩, right, poolSize,
    latest_spend_valid t widths n sk _ i hi leaf ok key owner, rightOK, mint, pos,
    dummy, ordinary, fresh⟩

/-- A single live input supports either operation, with independently chosen
    recipients, output openings and public contexts. -/
theorem witness_transfer_and_withdraw_progress (p : Inputs) (a b c d : Recipient)
    (x y amt : Nat) (split : x+y = p.left.note.value)
    (pos : 0 < amt) (enough : amt ≤ p.left.note.value)
    (ctx : ByteArray) (width : ctx.size = 32)
    (td : sha256 (frame #[p.pool,ByteArray.empty]) ≠ zero32)
    (wd : sha256 (frame #[p.pool,ctx]) ≠ zero32)
    (tf : OutputsFresh p a b x y) (wf : OutputsFresh p c d (p.left.note.value-amt) 0) :
    (∃ s, s.action = ACT_SHIELD_TRANSFER ∧
      checkWitness s (p.witness .empty a b x y) = true) ∧
    (∃ s, s.action = ACT_SHIELD_WITHDRAW ∧ s.amountOut = amt ∧
      checkWitness s (p.witness ctx c d (p.left.note.value-amt) 0) = true) := by
  obtain ⟨s,_,ha,_,rfl,_,_,ht⟩ := transfer_witness_always_enabled p a b x y split td tf
  obtain ⟨u,_,hb,hq,_,rfl,_,_,hw⟩ :=
    withdraw_witness_always_enabled p c d amt pos enough ctx width wd wf
  exact ⟨⟨s,ha,ht⟩,⟨u,hb,hq,hw⟩⟩

/-! ## Custody, membership and epoch storage

The settlement model tracks mint notes. It keeps the active leaves as witness
data. For older epochs the wallet retains a path to the sealed root. The
vault itself needs just one root per completed epoch. Nullifier identifiers
in this model are unrestricted byte strings. Their inexhaustibility does
not assert an infinite supply of distinct 256-bit hashes.
-/

def Enabled {O A Y S : Type} (sys : OpenSystem O A Y S) (s : S) : Prop :=
  ∃ o a y t, sys.step o s a y t

def Terminal {O A Y S : Type} (sys : OpenSystem O A Y S) (s : S) : Prop :=
  ¬ Enabled sys s

def Runs {O A Y S : Type} (sys : OpenSystem O A Y S) (s : S)
    (steps : List (O × A × Y × S)) (t : S) : Prop :=
  steps.foldr (fun (o,a,y,u) next start => sys.step o start a y u ∧ next u)
    (fun finish => finish = t) s

def ReachableTrace {O A Y S : Type} (sys : OpenSystem O A Y S) (s t : S) : Prop :=
  ∃ steps, Runs sys s steps t

structure LiveNoteRecord where
  epoch : Nat
  idx : Nat
  nf : ByteArray
  note : Note

abbrev EpochNoteRecord := LiveNoteRecord

def LiveNoteRecord.value (n : LiveNoteRecord) := n.note.value
def LiveNoteRecord.asset (n : LiveNoteRecord) := n.note.asset
def LiveNoteRecord.credit (n : LiveNoteRecord) (k : Nat) :=
  if n.asset = k then n.value else 0

def LiveNoteRecord.valid (n : LiveNoteRecord) : Prop :=
  n.note.valid = true ∧ n.asset ≤ ASSET_MINT_B ∧ 0 < n.value ∧ n.nf ≠ zero32

def sumLiveMints (k : Nat) (xs : List LiveNoteRecord) :=
  (xs.map fun n => n.credit k).sum

structure ForestVault where
  domain : ByteArray
  curEpoch : Nat
  leaves : Array ByteArray
  archivedEpochRoots : List ByteArray
  spentNfs : List ByteArray
  liveNotes : List EpochNoteRecord
  reserveA : Nat
  reserveB : Nat

def ForestVault.activeLeafCount (s : ForestVault) := s.leaves.size
def ForestVault.activeRoot (s : ForestVault) := currentTreeRoot s.leaves SPLIFF_TREE_DEPTH
def ForestVault.totalLiabilityA (s : ForestVault) := sumLiveMints ASSET_MINT_A s.liveNotes
def ForestVault.totalLiabilityB (s : ForestVault) := sumLiveMints ASSET_MINT_B s.liveNotes

def ForestVault.anchorFor (s : ForestVault) (e : Nat) : Option ByteArray :=
  if e = s.curEpoch then some s.activeRoot else s.archivedEpochRoots[e]?

def Opens (domain root : ByteArray) (n : EpochNoteRecord) : Prop :=
  ∃ path, path.length = SPLIFF_TREE_DEPTH ∧ PathWidths path ∧
    Tree.authenticate (n.note.cm domain) n.idx path = root

def Authenticates (s : ForestVault) (n : EpochNoteRecord) : Prop :=
  ∃ root, s.anchorFor n.epoch = some root ∧ Opens s.domain root n

def Located (s : ForestVault) (n : EpochNoteRecord) : Prop :=
  (n.epoch = s.curEpoch ∧ s.leaves[n.idx]? = some (n.note.cm s.domain)) ∨
  (n.epoch < s.curEpoch ∧ n.idx < SPLIFF_TREE_CAPACITY ∧
    ∃ root, s.archivedEpochRoots[n.epoch]? = some root ∧ Opens s.domain root n)

def Live (s : ForestVault) (n : EpochNoteRecord) : Prop :=
  n.valid ∧ n.nf ∉ s.spentNfs ∧ Located s n

structure ForestInv (s : ForestVault) : Prop where
  even : s.activeLeafCount % 2 = 0
  bound : s.activeLeafCount ≤ SPLIFF_TREE_CAPACITY
  widths : Digests s.leaves
  archive : s.archivedEpochRoots.length = s.curEpoch
  burns : s.spentNfs.Nodup
  unique : (s.liveNotes.map LiveNoteRecord.nf).Nodup
  live : ∀ n ∈ s.liveNotes, Live s n
  backedA : s.totalLiabilityA ≤ s.reserveA
  backedB : s.totalLiabilityB ≤ s.reserveB

private theorem active_open (s : ForestVault) (inv : ForestInv s) (n : EpochNoteRecord)
    (leaf : s.leaves[n.idx]? = some (n.note.cm s.domain)) :
    n.idx < SPLIFF_TREE_CAPACITY ∧ Opens s.domain s.activeRoot n := by
  obtain ⟨hi,e⟩ := Array.getElem?_eq_some_iff.mp leaf
  obtain ⟨len,h⟩ := latest_root_path_always_exists s.leaves n.idx SPLIFF_TREE_DEPTH hi inv.bound
  rw [e] at h
  exact ⟨Nat.lt_of_lt_of_le hi inv.bound, _,len,buildPath_widths _ inv.widths _ _,h⟩

theorem live_note_authenticates (s : ForestVault) (inv : ForestInv s)
    (n : EpochNoteRecord) (mem : n ∈ s.liveNotes) :
    n.epoch ≤ s.curEpoch ∧ n.idx < SPLIFF_TREE_CAPACITY ∧ Authenticates s n := by
  rcases (inv.live n mem).2.2 with ⟨e,leaf⟩|⟨lt,idx,r,stored,path⟩
  · obtain ⟨idx,path⟩ := active_open s inv n leaf
    exact ⟨Nat.le_of_eq e,idx,s.activeRoot,by simp [ForestVault.anchorFor,e],path⟩
  · exact ⟨Nat.le_of_lt lt,idx,r,by simp [ForestVault.anchorFor,Nat.ne_of_lt lt,stored],path⟩

def rolloverEpoch (s : ForestVault) : ForestVault :=
  let root := currentTreeRoot s.leaves SPLIFF_TREE_DEPTH
  { s with
    curEpoch := s.curEpoch+1, leaves := #[]
    archivedEpochRoots := s.archivedEpochRoots ++ [root] }

theorem rollover_preserves_notes (s : ForestVault) (inv : ForestInv s) :
    ForestInv (rolloverEpoch s) ∧
    (rolloverEpoch s).archivedEpochRoots[s.curEpoch]? = some s.activeRoot := by
  have here : (rolloverEpoch s).archivedEpochRoots[s.curEpoch]? = some s.activeRoot := by
    simp [rolloverEpoch,inv.archive,ForestVault.activeRoot]
  refine ⟨⟨rfl,Nat.zero_le _,by simp [Digests,rolloverEpoch],by simp [rolloverEpoch,inv.archive],
    inv.burns,inv.unique,?_,inv.backedA,inv.backedB⟩,here⟩
  intro n mem
  obtain ⟨ok,free,loc⟩ := inv.live n mem
  refine ⟨ok,free,.inr ?_⟩
  rcases loc with ⟨e,leaf⟩|⟨lt,idx,r,stored,path⟩
  · obtain ⟨idx,path⟩ := active_open s inv n leaf
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_eq e),idx,s.activeRoot,by rw [e]; exact here,path⟩
  · refine ⟨Nat.lt_succ_of_lt lt,idx,r,?_,path⟩
    unfold rolloverEpoch
    rw [List.getElem?_append_left (show n.epoch < s.archivedEpochRoots.length by rw [inv.archive]; exact lt)]
    exact stored

/-! ## Pair settlement shared by both machines

Each action consumes at most one positive mint claim and emits at most one
new positive claim. Zero outputs still occupy commitment slots. A venue may
exchange inventory subject to the two reserve checks. Pricing and matching
are outside this custody projection.
-/

inductive Action where
  | deposit (o : LiveNoteRecord)
  | transfer (n o : LiveNoteRecord)
  | withdraw (n : LiveNoteRecord)
  | venueStep (n o : LiveNoteRecord)
  | rolloverEpoch

abbrev Payout := Option (Nat × Nat)
def cash (n : LiveNoteRecord) : Payout := some (n.asset,n.value)

/-- Specify the public reserve changes and the exact positive input/output
    of each action. The two zero outputs of a full withdrawal carry no debt. -/
def Exchange (s : ForestVault) (src dst : Option LiveNoteRecord)
    (paid : Payout) (a b : Nat) : Action → Prop
  | .deposit o => src = none ∧ dst = some o ∧ paid = none ∧
      a = s.reserveA + o.credit ASSET_MINT_A ∧ b = s.reserveB + o.credit ASSET_MINT_B
  | .withdraw n => src = some n ∧ dst = none ∧ paid = cash n ∧
      a + n.credit ASSET_MINT_A = s.reserveA ∧ b + n.credit ASSET_MINT_B = s.reserveB
  | .transfer n o => src = some n ∧ dst = some o ∧ paid = none ∧
      o.asset = n.asset ∧ o.value = n.value ∧ a = s.reserveA ∧ b = s.reserveB
  | .venueStep n o => src = some n ∧ dst = some o ∧ paid = none ∧
      a = s.reserveA ∧ b = s.reserveB
  | .rolloverEpoch => False

def padding (domain token : ByteArray) := (Note.mk 0 0 zero32 (sha256 token)).cm domain

def settle (s : ForestVault) (f g : ByteArray) (rest : List LiveNoteRecord)
    (dst : Option LiveNoteRecord) (a b : Nat) : ForestVault :=
  let x := (dst.map (fun o => o.note.cm s.domain)).getD (padding s.domain f)
  { s with
    leaves := (s.leaves.push x).push (padding s.domain g)
    spentNfs := f :: g :: s.spentNfs
    liveNotes := dst.toList ++ rest
    reserveA := a, reserveB := b }

def Room (s : ForestVault) := s.activeLeafCount + 2 ≤ SPLIFF_TREE_CAPACITY

def Settles (s : ForestVault) (act : Action) (paid : Payout) (t : ForestVault) : Prop :=
  Room s ∧ ∃ f g rest src dst a b,
    Exchange s src dst paid a b act ∧
    s.liveNotes.Perm (src.toList ++ rest) ∧
    (∀ n ∈ src.toList, n.nf = f ∧ Authenticates s n) ∧
    FreshPair f g ∧ f ∉ s.spentNfs ∧ g ∉ s.spentNfs ∧
    (∀ n ∈ rest, n.nf ≠ f ∧ n.nf ≠ g) ∧
    (∀ o ∈ dst.toList, o.valid ∧ o.epoch = s.curEpoch ∧ o.idx = s.activeLeafCount ∧
      o.nf ∉ f :: g :: s.spentNfs ∧ o.nf ∉ rest.map LiveNoteRecord.nf) ∧
    sumLiveMints ASSET_MINT_A (dst.toList ++ rest) ≤ a ∧
    sumLiveMints ASSET_MINT_B (dst.toList ++ rest) ≤ b ∧
    t = settle s f g rest dst a b

def ForestVaultSys : OpenSystem Unit Action Payout ForestVault where
  step _ s act y t := Settles s act y t ∨
    (act = .rolloverEpoch ∧ s.activeLeafCount = SPLIFF_TREE_CAPACITY ∧
      y = none ∧ t = rolloverEpoch s)

theorem settlement_effect (s t : ForestVault) (act : Action) (pay : Payout)
    (step : Settles s act pay t) :
    t.activeLeafCount = s.activeLeafCount + 2 ∧ t.activeLeafCount ≤ SPLIFF_TREE_CAPACITY ∧
    t.curEpoch = s.curEpoch ∧ t.archivedEpochRoots = s.archivedEpochRoots ∧
    ∃ f g, FreshPair f g ∧ f ∉ s.spentNfs ∧ g ∉ s.spentNfs ∧
      t.spentNfs = f :: g :: s.spentNfs := by
  obtain ⟨room,f,g,rest,src,dst,a,b,_,_,_,pair,hf,hg,_,_,_,_,rfl⟩ := step
  have count : (settle s f g rest dst a b).activeLeafCount = s.activeLeafCount + 2 := by
    simp [ForestVault.activeLeafCount,settle]
  exact ⟨count,count.symm ▸ room,rfl,rfl,f,g,pair,hf,hg,rfl⟩

private theorem keep_location (s : ForestVault) (f g : ByteArray)
    (rest : List LiveNoteRecord) (dst : Option LiveNoteRecord) (a b : Nat)
    (n : LiveNoteRecord) (loc : Located s n) : Located (settle s f g rest dst a b) n := by
  rcases loc with ⟨e,leaf⟩|past
  · obtain ⟨i,h⟩ := Array.getElem?_eq_some_iff.mp leaf
    refine .inl ⟨e,?_⟩
    simp only [settle,Array.getElem?_push_lt (show n.idx < (s.leaves.push
      ((dst.map (fun o => o.note.cm s.domain)).getD (padding s.domain f))).size by
        simp; omega), Array.getElem_push_lt i, h]
  · exact .inr past

theorem settlement_preserves_backing (s t : ForestVault) (inv : ForestInv s)
    (act : Action) (pay : Payout) (step : Settles s act pay t) : ForestInv t := by
  obtain ⟨count,bound,_⟩ := settlement_effect s t act pay step
  obtain ⟨_,f,g,rest,src,dst,a,b,_,perm,_,pair,hf,hg,safe,new,ba,bb,rfl⟩ := step
  have unique := (perm.map LiveNoteRecord.nf).nodup_iff.mp inv.unique
  rw [List.map_append] at unique
  have tail := (List.nodup_append.mp unique).2.1
  refine ⟨by rw [count]; have := inv.even; omega, bound, ?_,inv.archive,?_,?_,?_,ba,bb⟩
  · intro cm mem
    simp only [settle,Array.mem_push] at mem
    rcases mem with (h|rfl)|rfl
    · exact inv.widths _ h
    · cases dst <;> simp [padding,Note.cm,noteCommit]
    · simp [padding,Note.cm,noteCommit]
  · simp [settle,List.nodup_cons,pair.1,hf,hg,inv.burns]
  · cases dst with
    | none => exact tail
    | some o =>
      exact List.nodup_cons.mpr ⟨(new o (by simp)).2.2.2.2,tail⟩
  · intro n mem
    change n ∈ dst.toList ++ rest at mem
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨ok,e,i,free,_⟩ := new n h
      refine ⟨ok,free,.inl ⟨e,?_⟩⟩
      cases dst with
      | none => simp at h
      | some o =>
        have eq : n = o := by simpa using h
        subst o
        simp [settle,i,ForestVault.activeLeafCount]
        rw [Array.getElem?_push_lt (by simp),Array.getElem_push_eq]
    · obtain ⟨ok,free,loc⟩ := inv.live n (perm.mem_iff.mpr (List.mem_append_right _ h))
      exact ⟨ok, by simp [settle,(safe n h).1,(safe n h).2,free],
        keep_location s f g rest dst a b n loc⟩

theorem forest_step_preserves_inv (s t : ForestVault) (inv : ForestInv s)
    (act : Action) (pay : Payout) (step : ForestVaultSys.step () s act pay t) :
    ForestInv t := by
  rcases step with h | ⟨_,_,_,rfl⟩
  · exact settlement_preserves_backing s t inv act pay h
  · exact (rollover_preserves_notes s inv).1

/-! ## Constructing enabled actions -/

private theorem unused_id (xs : List ByteArray) : ∃ f : ByteArray, f ∉ xs := by
  let total := (xs.map ByteArray.size).sum
  let f := ByteArray.mk (Array.replicate (total+1) 1)
  have size : f.size = total + 1 := Array.size_replicate
  refine ⟨f,fun mem => ?_⟩
  obtain ⟨pre,post,h⟩ := List.mem_iff_append.mp mem
  have big : f.size ≤ total := by
    unfold total
    rw [h,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega
  omega

private theorem deposit_progress (s : ForestVault) (inv : ForestInv s) (room : Room s) :
    ∃ o t, Settles s (.deposit o) none t ∧ t.liveNotes = o :: s.liveNotes ∧
      o.value = 1 ∧ o.asset = ASSET_MINT_A ∧ o.epoch = s.curEpoch ∧ o.idx = s.activeLeafCount := by
  let used := zero32 :: s.spentNfs ++ s.liveNotes.map LiveNoteRecord.nf
  obtain ⟨f,hf⟩ := unused_id used
  obtain ⟨g,hg⟩ := unused_id (f :: used)
  obtain ⟨nf,hn⟩ := unused_id (f :: g :: used)
  simp [used] at hf hg hn
  let o : LiveNoteRecord := ⟨s.curEpoch,s.activeLeafCount,nf,
    ⟨ASSET_MINT_A,1,ownerPk zero32,sha256 nf⟩⟩
  have ok : o.valid := by
    refine ⟨?_,by change 0 ≤ 1; decide,by change 0 < 1; decide,hn.2.2.1⟩
    simp [o,Note.valid,ownerPk,ASSET_MINT_A,NUM_SHIELDED_ASSETS]
  refine ⟨o,settle s f g s.liveNotes (some o) (s.reserveA + o.credit ASSET_MINT_A)
    (s.reserveB + o.credit ASSET_MINT_B), ⟨room,f,g,s.liveNotes,none,some o,_,_,
    ⟨rfl,rfl,rfl,rfl,rfl⟩,List.Perm.refl _,by simp,⟨Ne.symm hg.1,hf.1,hg.2.1⟩,
    hf.2.1,hg.2.2.1,?_,?_,?_,?_,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  · intro n mem
    exact ⟨hf.2.2 n mem,hg.2.2.2 n mem⟩
  · intro n mem
    have : n = o := by simpa using mem
    subst n
    exact ⟨ok,rfl,rfl,by simp [o,hn.1,hn.2.1,hn.2.2.2.1],by simpa [o] using hn.2.2.2.2⟩
  · change o.credit ASSET_MINT_A + s.totalLiabilityA ≤ _
    rw [Nat.add_comm]
    exact Nat.add_le_add_right inv.backedA _
  · change o.credit ASSET_MINT_B + s.totalLiabilityB ≤ _
    rw [Nat.add_comm]
    exact Nat.add_le_add_right inv.backedB _

/-- The remainder is any ordering of the other notes. Its total and the
    departing note's exact per-mint value are covered by existing reserves. -/
private theorem withdraw_rest (s : ForestVault) (inv : ForestInv s) (room : Room s)
    (n : EpochNoteRecord) (rest : List EpochNoteRecord) (perm : s.liveNotes.Perm (n :: rest)) :
    ∃ t, Settles s (.withdraw n) (cash n) t ∧ t.liveNotes = rest ∧
      t.reserveA + n.credit ASSET_MINT_A = s.reserveA ∧
      t.reserveB + n.credit ASSET_MINT_B = s.reserveB := by
  have mem := perm.mem_iff.mpr (List.mem_cons_self (a := n) (l := rest))
  obtain ⟨ok,free,_⟩ := inv.live n mem
  have auth := (live_note_authenticates s inv n mem).2.2
  have apart := (List.nodup_cons.mp ((perm.map LiveNoteRecord.nf).nodup_iff.mp inv.unique)).1
  obtain ⟨g,hg⟩ := unused_id (n.nf :: zero32 :: (s.spentNfs ++ rest.map LiveNoteRecord.nf))
  simp only [List.mem_append,List.mem_cons,not_or] at hg
  have total (k : Nat) : sumLiveMints k s.liveNotes = n.credit k + sumLiveMints k rest :=
    by simpa only [sumLiveMints,List.map_cons,List.sum_cons] using
      (perm.map (fun m : LiveNoteRecord => m.credit k)).sum_nat
  have ba := inv.backedA
  have bb := inv.backedB
  unfold ForestVault.totalLiabilityA at ba
  unfold ForestVault.totalLiabilityB at bb
  rw [total] at ba bb
  let a := s.reserveA - n.credit ASSET_MINT_A
  let b := s.reserveB - n.credit ASSET_MINT_B
  have ha : a + n.credit ASSET_MINT_A = s.reserveA := Nat.sub_add_cancel (by omega)
  have hb : b + n.credit ASSET_MINT_B = s.reserveB := Nat.sub_add_cancel (by omega)
  refine ⟨settle s n.nf g rest none a b, ⟨room,n.nf,g,rest,some n,none,a,b,
    ⟨rfl,rfl,rfl,ha,hb⟩,perm,?_,⟨Ne.symm hg.1,ok.2.2.2,hg.2.1⟩,free,hg.2.2.1,
    ?_,by simp,?_,?_,rfl⟩,rfl,ha,hb⟩
  · intro m h
    have : m = n := by simpa using h
    subst m
    exact ⟨rfl,auth⟩
  · intro m h
    exact ⟨fun e => apart (List.mem_map.mpr ⟨m,h,e⟩),fun e => hg.2.2.2 (List.mem_map.mpr ⟨m,h,e⟩)⟩
  · change sumLiveMints ASSET_MINT_A rest ≤ a
    omega
  · change sumLiveMints ASSET_MINT_B rest ≤ b
    omega

theorem room_or_full (s : ForestVault) (inv : ForestInv s) :
    Room s ∨ s.activeLeafCount = SPLIFF_TREE_CAPACITY := by
  have even := inv.even
  have bound := inv.bound
  have cap : SPLIFF_TREE_CAPACITY % 2 = 0 := by decide
  unfold Room
  omega

/-! ## The single tree is the invariant epoch-zero subsystem without rollover. -/

structure FixedTreeVault extends ForestVault where
  first : curEpoch = 0
  inv : ForestInv toForestVault

def FixedTreeVault.leafCount (s : FixedTreeVault) := s.toForestVault.activeLeafCount

theorem FixedTreeVault.even (s : FixedTreeVault) : s.leafCount % 2 = 0 := s.inv.even
theorem FixedTreeVault.bound (s : FixedTreeVault) : s.leafCount ≤ SPLIFF_TREE_CAPACITY := s.inv.bound

def FixedTreeVaultSys : OpenSystem Unit Action Payout FixedTreeVault where
  step _ s act pay t := Settles s.toForestVault act pay t.toForestVault

private theorem lift_fixed (s : FixedTreeVault) (t : ForestVault) (act : Action)
    (pay : Payout) (step : Settles s.toForestVault act pay t) :
    ∃ u, FixedTreeVaultSys.step () s act pay u ∧ u.leafCount = s.leafCount + 2 := by
  obtain ⟨count,_,epoch,_⟩ := settlement_effect _ _ _ _ step
  exact ⟨⟨t,epoch.trans s.first,settlement_preserves_backing _ t s.inv _ _ step⟩,step,count⟩

theorem fixed_tree_enabled_with_room (s : FixedTreeVault)
    (room : s.leafCount + 2 ≤ SPLIFF_TREE_CAPACITY) :
    Enabled FixedTreeVaultSys s ∧
    ∀ n ∈ s.liveNotes, ∃ t, FixedTreeVaultSys.step () s (.withdraw n) (cash n) t ∧
      t.leafCount = s.leafCount + 2 := by
  obtain ⟨o,t,h,_⟩ := deposit_progress _ s.inv room
  obtain ⟨u,hu,_⟩ := lift_fixed s t _ _ h
  refine ⟨⟨(),.deposit o,none,u,hu⟩,?_⟩
  intro n mem
  obtain ⟨pre,post,e⟩ := List.mem_iff_append.mp mem
  obtain ⟨v,hv,_⟩ := withdraw_rest _ s.inv room n (pre ++ post) (e ▸ List.perm_middle)
  exact lift_fixed s v _ _ hv

theorem full_tree_blocks_even_withdrawal (s : FixedTreeVault)
    (full : s.leafCount = SPLIFF_TREE_CAPACITY) (n : LiveNoteRecord) :
    ¬ ∃ y t, FixedTreeVaultSys.step () s (.withdraw n) y t := by
  rintro ⟨_,_,h⟩
  have room : s.leafCount + 2 ≤ SPLIFF_TREE_CAPACITY := h.1
  omega

theorem fixed_tree_terminal_iff_capacity_reached (s : FixedTreeVault) :
    Terminal FixedTreeVaultSys s ↔ s.leafCount = SPLIFF_TREE_CAPACITY := by
  constructor
  · intro dead
    exact (room_or_full _ s.inv).resolve_left (fun room =>
      dead (fixed_tree_enabled_with_room s room).1)
  · rintro full ⟨_,_,_,_,h⟩
    have room : s.leafCount + 2 ≤ SPLIFF_TREE_CAPACITY := h.1
    omega

theorem fixed_tree_can_reach_capacity (s : FixedTreeVault) :
    ∃ t, ReachableTrace FixedTreeVaultSys s t ∧ Terminal FixedTreeVaultSys t := by
  rcases room_or_full _ s.inv with room|full
  · obtain ⟨_,t,h,_⟩ := deposit_progress _ s.inv room
    obtain ⟨u,hu,inc⟩ := lift_fixed s t _ _ h
    obtain ⟨v,⟨steps,run⟩,dead⟩ := fixed_tree_can_reach_capacity u
    exact ⟨v,⟨(_,_,_,u) :: steps, hu,run⟩,dead⟩
  · exact ⟨s,⟨[],rfl⟩,(fixed_tree_terminal_iff_capacity_reached s).mpr full⟩
termination_by SPLIFF_TREE_CAPACITY - s.leafCount
decreasing_by
  have fit : s.leafCount + 2 ≤ SPLIFF_TREE_CAPACITY := room
  omega

/-! ## Unbounded progress and withdrawal -/

theorem forest_vault_never_terminal (s : ForestVault) (inv : ForestInv s) :
    Enabled ForestVaultSys s := by
  rcases room_or_full s inv with room|full
  · obtain ⟨o,t,h,_⟩ := deposit_progress s inv room
    exact ⟨(),.deposit o,none,t,.inl h⟩
  · exact ⟨(),.rolloverEpoch,none,rolloverEpoch s,.inr ⟨rfl,full,rfl,rfl⟩⟩

theorem forest_always_enabled (s : ForestVault) (inv : ForestInv s) :
    Always ForestVaultSys (Enabled ForestVaultSys) s := by
  apply always_coinduct (X := ForestInv) _ inv
  exact fun x hx => ⟨forest_vault_never_terminal x hx,
    fun _ a y t h => forest_step_preserves_inv x t hx a y h⟩

def Exit (s : ForestVault) (n : EpochNoteRecord) (t : ForestVault) : Prop :=
  ForestVaultSys.step () s (.withdraw n) (cash n) t ∧ ForestInv t ∧
  s.liveNotes.Perm (n :: t.liveNotes) ∧ n.nf ∈ t.spentNfs ∧
  t.reserveA + n.credit ASSET_MINT_A = s.reserveA ∧
  t.reserveB + n.credit ASSET_MINT_B = s.reserveB

private theorem exit_with_room (s : ForestVault) (inv : ForestInv s)
    (room : Room s) (n : EpochNoteRecord) (rest : List EpochNoteRecord)
    (perm : s.liveNotes.Perm (n :: rest)) :
    ∃ t, Exit s n t ∧ t.liveNotes = rest := by
  obtain ⟨t,h,e,ha,hb⟩ := withdraw_rest s inv room n rest perm
  have ok := settlement_preserves_backing s t inv _ _ h
  have burned : n.nf ∈ t.spentNfs := by
    obtain ⟨_,f,g,_,src,_,_,_,ex,_,burn,_,_,_,_,_,_,_,rfl⟩ := h
    have input : src = some n := ex.1
    subst src
    rw [(burn n (by simp)).1]
    exact List.mem_cons_self
  exact ⟨t,⟨.inl h,ok,by rw [e]; exact perm,burned,ha,hb⟩,e⟩

theorem historical_note_two_step_withdraw_progress (s : ForestVault) (inv : ForestInv s)
    (n : EpochNoteRecord) (mem : n ∈ s.liveNotes) :
    (Room s ∧ ∃ t, Exit s n t) ∨
    (s.activeLeafCount = SPLIFF_TREE_CAPACITY ∧
      ForestVaultSys.step () s .rolloverEpoch none (rolloverEpoch s) ∧
      ForestInv (rolloverEpoch s) ∧ ∃ t, Exit (rolloverEpoch s) n t) := by
  obtain ⟨pre,post,e⟩ := List.mem_iff_append.mp mem
  have perm : s.liveNotes.Perm (n :: (pre ++ post)) := by rw [e]; exact List.perm_middle
  rcases room_or_full s inv with room|full
  · obtain ⟨t,h,_⟩ := exit_with_room s inv room n _ perm
    exact .inl ⟨room,t,h⟩
  · have ok := (rollover_preserves_notes s inv).1
    obtain ⟨t,h,_⟩ := exit_with_room _ ok (show 0+2 ≤ SPLIFF_TREE_CAPACITY by decide) n _ perm
    exact .inr ⟨full,.inr ⟨rfl,full,rfl,rfl⟩,ok,t,h⟩

/-- Every previously sealed root stays at its original list index, across
    arbitrary mixtures of rollovers and settlements. -/
theorem archived_epoch_roots_never_expire (s t : ForestVault)
    (run : ReachableTrace ForestVaultSys s t) (e : Nat) (r : ByteArray)
    (stored : s.archivedEpochRoots[e]? = some r) : t.archivedEpochRoots[e]? = some r := by
  obtain ⟨steps,h⟩ := run
  induction steps generalizing s with
  | nil =>
    have : s = t := h
    exact this ▸ stored
  | cons entry steps ih =>
    obtain ⟨o,a,y,u⟩ := entry
    change ForestVaultSys.step o s a y u ∧ Runs ForestVaultSys u steps t at h
    refine ih u ?_ h.2
    rcases h.1 with step|⟨_,_,_,rfl⟩
    · rw [(settlement_effect _ _ _ _ step).2.2.2.1]
      exact stored
    · obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp stored
      simp only [rolloverEpoch,List.getElem?_append_left hi,stored]

abbrev ForestEvent := Unit × Action × Payout × ForestVault

/-- Account for the exact paid withdrawals in a trace. Only rollovers may
    be interleaved. The returned list preserves the initial note ordering. -/
def IsDrain (steps : List ForestEvent) (notes : List EpochNoteRecord) : Prop :=
  (∀ e ∈ steps, e.2.1 = .rolloverEpoch ∨ ∃ n, e.2.1 = .withdraw n ∧ e.2.2.1 = cash n) ∧
    steps.filterMap (fun e => match e.2.1 with | .withdraw n => some n | _ => none) = notes

private theorem prepend_exit (n : EpochNoteRecord) (s : ForestVault)
    (steps : List ForestEvent) (notes : List EpochNoteRecord) (h : IsDrain steps notes) :
    IsDrain (((),.withdraw n,cash n,s) :: steps) (n :: notes) := by
  refine ⟨?_,by simp only [List.filterMap_cons,h.2]⟩
  intro e he
  rcases List.mem_cons.mp he with rfl|mem
  · exact .inr ⟨n,rfl,rfl⟩
  · exact h.1 e mem

private theorem prepend_roll (s : ForestVault) (steps : List ForestEvent)
    (notes : List EpochNoteRecord) (h : IsDrain steps notes) :
    IsDrain (((),.rolloverEpoch,none,s) :: steps) notes := by
  refine ⟨?_,by simp only [List.filterMap_cons,h.2]⟩
  intro e he
  rcases List.mem_cons.mp he with rfl|mem
  · exact .inl rfl
  · exact h.1 e mem

theorem drain_trace (s : ForestVault) (inv : ForestInv s) :
    ∃ t steps, Runs ForestVaultSys s steps t ∧ IsDrain steps s.liveNotes ∧
      ForestInv t ∧ t.liveNotes = [] ∧ steps.length ≤ 2 * s.liveNotes.length := by
  cases e : s.liveNotes with
  | nil => exact ⟨s,[],rfl,⟨by simp,rfl⟩,inv,e,Nat.zero_le _⟩
  | cons n rest =>
    have perm : s.liveNotes.Perm (n :: rest) := by rw [e]
    have ready : ∃ u, (u = s ∨ ForestVaultSys.step () s .rolloverEpoch none u) ∧
        ForestInv u ∧ Room u ∧ u.liveNotes = s.liveNotes := by
      rcases room_or_full s inv with room|full
      · exact ⟨s,.inl rfl,inv,room,rfl⟩
      · exact ⟨rolloverEpoch s,.inr (.inr ⟨rfl,full,rfl,rfl⟩),(rollover_preserves_notes s inv).1,
          show 0+2 ≤ SPLIFF_TREE_CAPACITY by decide,rfl⟩
    obtain ⟨u,first,ok,room,same⟩ := ready
    obtain ⟨v,exit,tail⟩ := exit_with_room u ok room n rest (by rw [same]; exact perm)
    obtain ⟨t,steps,run,paid,final,empty,len⟩ := drain_trace v exit.2.1
    rw [tail] at paid len
    have cons := prepend_exit n v steps rest paid
    rcases first with rfl|roll
    · exact ⟨t,((),.withdraw n,cash n,v) :: steps,⟨exit.1,run⟩,cons,final,empty,by simp only [List.length_cons]; omega⟩
    · exact ⟨t,((),.rolloverEpoch,none,u) :: ((),.withdraw n,cash n,v) :: steps,
        ⟨roll,exit.1,run⟩,prepend_roll u _ _ cons,final,empty,
        by simp only [List.length_cons]; omega⟩
termination_by s.liveNotes.length
decreasing_by rw [tail,e]; simp

theorem full_drain_terminates_at_zero_liability (s : ForestVault) (inv : ForestInv s) :
    ∃ t, ReachableTrace ForestVaultSys s t ∧ ForestInv t ∧
      t.liveNotes = [] ∧ t.totalLiabilityA = 0 ∧ t.totalLiabilityB = 0 := by
  obtain ⟨t,steps,run,_,ok,h,_⟩ := drain_trace s inv
  refine ⟨t,⟨steps,run⟩,ok,h,?_⟩
  simp [ForestVault.totalLiabilityA,ForestVault.totalLiabilityB,h,sumLiveMints]

/-! ## A concrete final pair followed by a historical withdrawal -/

def lastPairIndex := SPLIFF_TREE_CAPACITY - 2

noncomputable def beforeLastPair : ForestVault :=
  ⟨zero32,0,Array.replicate lastPairIndex zero32,[],[],[],0,0⟩

theorem before_last_pair_valid : ForestInv beforeLastPair := by
  have count : beforeLastPair.activeLeafCount = SPLIFF_TREE_CAPACITY-2 := Array.size_replicate
  refine ⟨by rw [count]; decide,by rw [count]; decide,?_,rfl,by simp [beforeLastPair],
    by simp [beforeLastPair],by simp [beforeLastPair],Nat.le_refl 0,Nat.le_refl 0⟩
  intro x h
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp h
  simp only [beforeLastPair,Array.getElem_replicate]
  rfl

noncomputable def fixedBeforeLastPair : FixedTreeVault := ⟨beforeLastPair,rfl,before_last_pair_valid⟩

theorem fixed_tree_latest_anchor (s : FixedTreeVault) (n : LiveNoteRecord)
    (mem : n ∈ s.liveNotes) :
    n.epoch = 0 ∧ Opens s.domain s.activeRoot n := by
  obtain ⟨le,_,r,h,auth⟩ := live_note_authenticates _ s.inv n mem
  rw [s.first] at le
  have e := Nat.eq_zero_of_le_zero le
  simp [ForestVault.anchorFor,e,s.first] at h
  exact ⟨e,h ▸ auth⟩

theorem LiveNoteRecord.payout_exact (n : LiveNoteRecord) :
    cash n = some (n.note.asset,n.note.value) ∧ n.credit n.asset = n.value ∧
    ∀ k, k ≠ n.asset → n.credit k = 0 := by
  refine ⟨rfl,by simp [credit],fun k h => ?_⟩
  simp [credit,Ne.symm h]

theorem ForestVault.anchor_for_epoch (s : ForestVault) (e : Nat) :
    s.anchorFor s.curEpoch = some s.activeRoot ∧
    (e < s.curEpoch → s.anchorFor e = s.archivedEpochRoots[e]?) := by
  exact ⟨by simp [anchorFor],fun h => by simp [anchorFor,Nat.ne_of_lt h]⟩

theorem history_retains_other_slots (t : FuncTree SPLIFF_TREE_DEPTH) (ring : RootRing)
    (slot : Fin SPLIFF_ROOT_HISTORY) (other : slot ≠ historyHead t.leaves.size) :
    writeCurrent ring t slot = ring slot := by simp [writeCurrent,writeRoot,other]

/-- Deposit a unit of mint A into the last available pair, reach the fixed
    tree deadlock, seal epoch zero and recover the unit from its old root. -/
theorem rollover_boundary_withdrawal :
    ∃ (n : LiveNoteRecord) (s : FixedTreeVault) (t : ForestVault),
      FixedTreeVaultSys.step () fixedBeforeLastPair (.deposit n) none s ∧
      n.idx = 4294967294 ∧ n.epoch = 0 ∧ n ∈ s.liveNotes ∧
      s.leafCount = 4294967296 ∧ Terminal FixedTreeVaultSys s ∧
      ForestVaultSys.step () s.toForestVault .rolloverEpoch none (rolloverEpoch s.toForestVault) ∧
      (rolloverEpoch s.toForestVault).curEpoch = 1 ∧
      (rolloverEpoch s.toForestVault).archivedEpochRoots[0]? = some s.activeRoot ∧
      ForestVaultSys.step () (rolloverEpoch s.toForestVault) (.withdraw n)
        (some (ASSET_MINT_A,1)) t ∧
      ForestInv t ∧ t.activeLeafCount = 2 ∧ t.liveNotes = [] := by
  have count : beforeLastPair.activeLeafCount = 4294967294 := Array.size_replicate
  have room : Room beforeLastPair := by unfold Room; rw [count]; decide
  obtain ⟨n,u,step,notes,one,mint,epoch,idx⟩ :=
    deposit_progress beforeLastPair before_last_pair_valid room
  obtain ⟨inc,_,same,_⟩ := settlement_effect _ _ _ _ step
  have full : u.activeLeafCount = SPLIFF_TREE_CAPACITY := by rw [inc,count]; decide
  have ok := settlement_preserves_backing _ u before_last_pair_valid _ _ step
  let s : FixedTreeVault := ⟨u,same,ok⟩
  have mem : n ∈ u.liveNotes := by rw [notes]; exact List.mem_cons_self
  obtain ⟨next,sealed⟩ := rollover_preserves_notes u ok
  have head : (rolloverEpoch u).liveNotes.Perm [n] := List.Perm.of_eq notes
  obtain ⟨t,exit,empty⟩ := exit_with_room _ next (show 0+2 ≤ SPLIFF_TREE_CAPACITY by decide) n [] head
  have paid : cash n = some (ASSET_MINT_A,1) := by rw [cash,mint,one]
  have size : t.activeLeafCount = 2 := by
    rcases exit.1 with h|⟨bad,_⟩
    · exact (settlement_effect _ _ _ _ h).1
    · cases bad
  rw [same] at sealed
  exact ⟨n,s,t,step,idx.trans count,epoch,mem,full,
    (fixed_tree_terminal_iff_capacity_reached s).mpr full,.inr ⟨rfl,full,rfl,rfl⟩,
    congrArg Nat.succ same,sealed,paid ▸ exit.1,exit.2.1,size,empty⟩

/-! Small closed checks for child ordering, slot wraparound, mint routing
and the distinction between past, active and future epochs. -/
theorem adjacent_children_example :
    let q := children (fun i => tag i.toUInt8) 3
    q.a = tag 12 ∧ q.b = tag 13 ∧ q.c = tag 14 ∧ q.d = tag 15 := by decide

theorem after_history_wrap :
    let old : RootRing := fun _ => tag 9
    let updated := writeRoot old 130 (tag 10)
    updated ⟨1,by decide⟩ = tag 10 ∧ updated ⟨0,by decide⟩ = tag 9 ∧
    (historyHead 128).val = 0 ∧ lastPairIndex = 4294967294 := by decide

theorem accounting_mint_b_exit :
    let n : LiveNoteRecord := ⟨0,2,tag 7,⟨ASSET_MINT_B,5,zero32,zero32⟩⟩
    cash n = some (1,5) ∧ n.credit 0 = 0 ∧ n.credit 1 = 5 := by decide

theorem anchor_epoch_selection :
    let s : ForestVault := ⟨zero32,2,#[],[tag 1,tag 2],[],[],0,0⟩
    (s.anchorFor 3).isNone = true ∧ (s.anchorFor 2).isSome = true ∧
    s.anchorFor 1 = some (tag 2) ∧ (rolloverEpoch s).curEpoch = 3 := by decide

end Smashies.ProtocolProgress
