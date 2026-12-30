-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Protocol.CovenantSpec
import Smashies.Protocol.PropAmm
import Smashies.Protocol.PerpWire

namespace Smashies.Spliff
open SpliffAbi

def header := le SPLIFF_PROOF_MAGIC_U32.toNat 4 ++ tag 0

structure SpliffStatement where
  action : Nat
  asset : Nat
  branch : Nat
  domain : ByteArray
  anchor : ByteArray
  nf0 : ByteArray
  nf1 : ByteArray
  cm0 : ByteArray
  cm1 : ByteArray
  policyCommit : ByteArray
  amountIn : Nat := 0
  amountOut : Nat := 0
  priceE6 : Nat := 0
  confE6 : Nat := 0
  slot : Nat := 0
  remaining : Nat := 0
  nextSlot : Nat := 0
  deriving Inhabited

def SpliffStatement.encode (s : SpliffStatement) :=
  let pre := ((header.push s.action.toUInt8).push s.asset.toUInt8).push s.branch.toUInt8
  let hashes := frame #[s.domain,s.anchor,s.nf0,s.nf1,s.cm0,s.cm1,s.policyCommit]
  [s.amountIn,s.amountOut,s.priceE6,s.confE6,s.slot,s.remaining,s.nextSlot].foldl
    (fun b n => putLE b n 8) (frame #[pre,hashes])

structure Terms where
  kind : Nat
  lower : Nat
  upper : Nat
  altLower : Nat
  altUpper : Nat
  maxConfBps : Nat
  slipBps : Nat
  locked : Nat
  minOut : Nat
  expiry : Nat
  slice : Nat
  interval : Nat
  inbox : ByteArray
  allow : ByteArray
  alternative : ByteArray
  deriving Inhabited

def Terms.fields (t : Terms) := [t.lower,t.upper,t.altLower,t.altUpper,t.maxConfBps,
  t.slipBps,t.locked,t.minOut,t.expiry,t.slice,t.interval]

def Terms.encode (t : Terms) :=
  t.fields.foldl (fun b x => putLE b x 8) (tag t.kind.toUInt8) ++ t.inbox ++ t.allow ++ t.alternative

structure Spend where
  note : Note
  sk : ByteArray
  idx : Nat
  path : List Tree.Quad
  deriving Inhabited

def Spend.nf (s : Spend) (d : ByteArray) :=
  nullifier d s.sk (s.note.cm d) s.idx (s.note.value == 0)

structure Witness where
  pool : ByteArray
  context : ByteArray
  left : Spend
  right : Spend
  out0 : Note
  out1 : Note
  terms : Terms
  opening : ByteArray
  sold : Nat
  received : Nat
  earliest : Nat
  reserves : ByteArray := ByteArray.empty
  covenants : Option Covenant.Spec × Option Covenant.Spec := (none,none)
  deriving Inhabited

/-- Stable note/nullifier domain across transfers. The statement additionally
    binds the public action context (program id and vault key form pool). -/
def Witness.domain (w : Witness) := sha256 w.pool

/-- Asset 7 shares of an explicitly pinned venue use a separate note
domain for each program, vault and venue key. The default (zero digest)
keeps the original domain. Only LP mint output 0 and burn input 0 use
this domain. Ordinary transfers cannot relabel an explicitly scoped LP. -/
def shareDomain (pool context : ByteArray) : ByteArray :=
  if context.extract 120 152 == zero32 then sha256 pool
  else sha256 (pool ++ context.extract 0 32)

def Witness.leftDomain (w : Witness) (s : SpliffStatement) : ByteArray :=
  if s.action == ACT_PROP_AMM && s.branch == 0 && s.asset == ASSET_PROP_LP then
    shareDomain w.pool w.context
  else w.domain

def Witness.out0Domain (w : Witness) (s : SpliffStatement) : ByteArray :=
  if s.action == ACT_PROP_AMM && s.branch == 0 && s.asset == ASSET_MINT_A then
    shareDomain w.pool w.context
  else w.domain

def lotMessage (salt : ByteArray) (a b : Nat) :=
  frame #[tag TAG_CROSS_LOT,le a 8,le b 8,salt]

def stateMessage (vault : ByteArray) (x y : Nat) :=
  frame #[tag TAG_AMM_STATE,le x 8,le y 8,vault]

def Witness.lot (w : Witness) (asset : Nat) :=
  let salt := w.right.note.salt
  if asset == 0 then lotMessage salt w.sold w.received else lotMessage salt w.received w.sold

/-- On venue transitions the first two private numeric words open the
    old reserve or outstanding-token balances. The vault is always bound. -/
def Witness.nextPair (w : Witness) (s : SpliffStatement) : Nat × Nat :=
  let x := w.terms.lower
  let y := w.terms.upper
  match s.action with
  | 8 =>
    if w.context.extract 32 64 == zero32 then (w.sold,w.received)
    else if s.asset == 0 then (x+w.sold,y-w.received) else (x-w.received,y+w.sold)
  | 9 => (x+w.sold,y+w.sold)
  | _ => if w.left.note.asset == 2 then (x-w.sold,y) else (x,y-w.sold)

def Witness.fillBefore (w : Witness) :=
  (getLE w.reserves 0 8, getLE w.reserves 8 8)

def Witness.fillAfter (w : Witness) (asset : Nat) : Nat × Nat :=
  let (x,y) := w.fillBefore
  if asset == 0 then (x+w.sold,y-w.received) else (x-w.received,y+w.sold)

/-- External fills bind the router, lot, raw amounts, expiry and vault
    decimals. They have a distinct domain length from a pool fill. -/
def externalContextBytes := 80 + 32 + 32 + 40
def Witness.external (w : Witness) := w.context.size == externalContextBytes

/-- The private action tail contains one old state, the curve opening,
a fresh salt for the derived successor, and the LP quantity. -/
def Witness.propState (w : Witness) : PropAmm.PropState :=
  let b := w.reserves
  let n := fun i => getLE b i 8
  ⟨n 0,n 8,n 16,getLE b 24 16,n 40,n 48,n 56,b.extract 64 96,b.extract 96 128⟩

def Witness.propCurve (w : Witness) : PropAmm.Curve :=
  let b := w.reserves
  ⟨getLE b 128 8,getLE b 136 8,getLE b 144 8,b.extract 152 184,b.extract 184 216⟩

def Witness.propShares (w : Witness) := getLE w.reserves 248 8

def Witness.propNext (w : Witness) (s : SpliffStatement) :=
  w.propState.next s.branch s.asset w.sold w.received w.propShares s.slot s.priceE6 w.propCurve
    (w.reserves.extract 216 248)

end Smashies.Spliff
