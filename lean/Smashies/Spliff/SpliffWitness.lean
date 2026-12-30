-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Protocol.Covenant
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

def SpliffStatement.valid (s : SpliffStatement) : Bool :=
  1 ≤ s.action && s.action ≤ ACT_CROSS_MINI_PROP && s.asset < NUM_SHIELDED_ASSETS &&
  (s.branch == 0 || (s.action == ACT_CROSS_MINI_PROP && s.branch == 128) ||
    (s.action == ACT_FILL_ORDER && (s.branch == 1 || s.branch == 128)) ||
    ((s.action == ACT_PERP_SETTLE || s.action == ACT_PROP_AMM) && s.branch == 1)) &&
  [s.domain,s.anchor,s.nf0,s.nf1,s.cm0,s.cm1,s.policyCommit].all (·.size == 32) &&
  s.domain != zero32 && s.nf0 != s.nf1 && s.nf0 != zero32 && s.nf1 != zero32 &&
  s.cm0 != s.cm1 && s.cm0 != zero32 && s.cm1 != zero32 &&
  [s.amountIn,s.amountOut,s.priceE6,s.confE6,s.slot].all (· < 2^64) &&
  ((s.amountIn > 0) == (s.action == ACT_SHIELD_DEPOSIT)) &&
  ((s.amountOut > 0) == (s.action == ACT_SHIELD_WITHDRAW)) &&
  s.remaining == 0 && s.nextSlot == 0 &&
  (s.action != ACT_FILL_ORDER && s.action != ACT_CROSS_PAIR && s.action != ACT_CROSS_MINI_PROP || s.priceE6 > 0) &&
  (s.action < ACT_CREATE_ORDER || s.action > ACT_CROSS_PAIR || s.policyCommit != zero32)

def SpliffStatement.decode (b : ByteArray) : Option SpliffStatement := do
  guard (b.size == SPLIFF_STATEMENT_BYTES && b.extract 0 5 == header)
  let hash := fun i => b.extract i (i+32)
  let u := fun i => getLE b i 8
  let s : SpliffStatement := ⟨b[5]!.toNat,b[6]!.toNat,b[7]!.toNat,hash 8,hash 40,
    hash 72,hash 104,hash 136,hash 168,hash 200,u 232,u 240,u 248,u 256,u 264,u 272,u 280⟩
  guard s.valid
  return s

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

def Terms.valid (t : Terms) : Bool :=
  t.kind ≤ 2 && t.fields.all (· < 2^64) && t.lower ≤ t.upper && t.altLower ≤ t.altUpper &&
  t.maxConfBps ≤ 10000 && t.slipBps ≤ 10000 && t.minOut > 0 && t.locked > 0 &&
  t.expiry > 0 && [t.inbox,t.allow,t.alternative].all (·.size == 32) &&
  t.allow != zero32 && t.inbox != zero32 && ((t.kind == 1) == (t.alternative != zero32)) &&
  (if t.kind == 2 then t.slice > 0 && t.slice < t.locked && t.locked%t.slice == 0 && t.interval > 0
   else t.slice == 0 && t.interval == 0)

def Terms.commit (t : Terms) (opening : ByteArray) :=
  sha256 (frame #[tag TAG_ORDER_POL,opening,t.encode])

def Terms.permits (t : Terms) (branch price conf slot : Nat) : Bool :=
  let index := Policy.regimeIdx slot price conf
  let choice := fun lo hi table => Policy.band price lo hi && Policy.bit table index == 1
  t.valid && slot ≤ t.expiry && Policy.confidence price conf t.maxConfBps &&
    Policy.oco branch (choice t.lower t.upper t.allow)
      (t.kind == 1 && choice t.altLower t.altUpper t.alternative)

def Terms.eligible (t : Terms) (branch price conf slot earliest remaining sold received : Nat)
    (scaleA := 1) (scaleB := 1) : Bool :=
  t.permits (branch%128) price conf slot && earliest ≤ slot && received ≥ t.minOut &&
  Policy.slippage price (sold*scaleA) (received*scaleB) t.slipBps && remaining ≤ t.locked &&
  (if t.kind == 2 then
    sold == t.slice && remaining % sold == 0 && sold ≤ remaining &&
    (if sold < remaining then branch == 128 && slot+t.interval < 2^64 else branch == 0)
   else sold == t.locked && remaining == sold && branch ≤ 1)

structure Spend where
  note : Note
  sk : ByteArray
  idx : Nat
  path : List Tree.Quad
  deriving Inhabited

def Spend.nf (s : Spend) (d : ByteArray) :=
  nullifier d s.sk (s.note.cm d) s.idx (s.note.value == 0)

def Spend.valid (s : Spend) (d root : ByteArray) (spec : Option Covenant.Spec := none) : Bool :=
  s.note.valid && s.sk.size == 32 && Covenant.ownerPk s.sk spec == s.note.pk &&
  s.idx < SPLIFF_TREE_CAPACITY && s.path.length == SPLIFF_TREE_DEPTH &&
  s.path.all (fun q => [q.a,q.b,q.c,q.d].all (·.size == 32)) &&
  (s.note.value == 0 || Tree.authenticate (s.note.cm d) s.idx s.path == root)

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

def Witness.venue (w : Witness) (s : SpliffStatement) : Bool :=
  let vault := w.pool.extract 32 64
  let old := w.context.extract 32 64
  let x := w.terms.lower
  let y := w.terms.upper
  let (a,b) := w.nextPair s
  let (src,dst) := if s.asset == 0 then (x,y) else (y,x)
  let opening := if old == zero32 then x == 0 && y == 0 else old == sha256 (stateMessage vault x y)
  w.context.size == 104 && opening && [x,y,a,b].all (· < 2^64) &&
    w.context.extract 64 96 == sha256 (stateMessage vault a b) &&
    (s.action == 10 || getLE w.context 96 8 == 0) &&
    (match s.action with
    | 8 => if old == zero32 then
        s.asset == 0 && w.left.note.asset == 0 && w.right.note.asset == 1 &&
        w.left.note.value == w.sold && w.right.note.value == w.received
      else 0 < src && 0 < dst && w.received == dst*w.sold/(src+w.sold) && x*y ≤ a*b
    | 9 => x == y
    | 10 => if w.left.note.asset == 2 then w.sold ≤ x else w.sold ≤ y
    | _ => false)

def Witness.fillBefore (w : Witness) :=
  (getLE w.reserves 0 8, getLE w.reserves 8 8)

def Witness.fillAfter (w : Witness) (asset : Nat) : Nat × Nat :=
  let (x,y) := w.fillBefore
  if asset == 0 then (x+w.sold,y-w.received) else (x-w.received,y+w.sold)

/-- Existing funded pool only. The price policy can choose any positive
    output up to the constant-product limit in the indicated direction. -/
def Witness.fundedFill (w : Witness) (asset : Nat) : Bool :=
  w.reserves.size == 16 && w.context.size == 176 && asset ≤ 1 &&
    w.context.extract 80 112 != zero32 && w.context.extract 112 144 != zero32 &&
    w.context.extract 144 176 != zero32 && w.context.extract 144 176 != w.context.extract 112 144 &&
    w.sold > 0 && w.received > 0 &&
    (let (x,y) := w.fillBefore
     let (a,b) := w.fillAfter asset
     let vault := w.pool.extract 32 64
     0 < x && 0 < y && w.received < (if asset == 0 then y else x) &&
       a < 2^64 && b < 2^64 && x*y ≤ a*b &&
       w.context.extract 112 144 == sha256 (stateMessage vault x y) &&
       w.context.extract 144 176 == sha256 (stateMessage vault a b))

/-- External fills bind the router, lot, raw amounts, expiry and vault
    decimals. They have a distinct domain length from a pool fill. -/
def externalContextBytes := 80 + 32 + 32 + 40
def Witness.external (w : Witness) := w.context.size == externalContextBytes
def Witness.decimal (w : Witness) (i : Nat) :=
  if w.external then getLE w.context (176+i) 1 else 0
def Witness.scaleA (w : Witness) := 10 ^ (w.decimal 1 - w.decimal 0)
def Witness.scaleB (w : Witness) := 10 ^ (w.decimal 0 - w.decimal 1)

def Witness.externalFill (w : Witness) (asset : Nat) : Bool :=
  let a := w.decimal 0
  let b := w.decimal 1
  w.sold > 0 && w.received > 0 && w.right.note.salt != zero32 &&
    w.context.extract 80 112 != zero32 && w.context.extract 112 144 == sha256 (w.lot asset) &&
    w.context.extract 144 152 == "SPLFDEX1".toUTF8 && getLE w.context 152 8 == w.sold &&
    getLE w.context 160 8 == w.received && getLE w.context 168 8 == w.terms.expiry &&
    a ≤ 18 && b ≤ 18 && a ≤ b+12 && b ≤ a+12 &&
    getLE w.context 178 6 == 0 && w.reserves == le 0 16

def Witness.orderState (w : Witness) : Bool :=
  let t := w.terms
  let before := w.left.note.value
  w.context.size ≥ 80 && (if t.kind == 2 then
    let generation := getLE w.context 64 8
    let last := getLE w.context 72 8
    generation*t.slice + before == t.locked &&
      (if generation == 0 then last == 0 else last + t.interval ≤ w.earliest)
   else before == t.locked && getLE w.context 64 8 == 0)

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

def propBounds (a : PropAmm.PropState) : Bool :=
  [a.reserveA,a.reserveB,a.lpSupply,a.windowSlot,a.cumBuyFlow,a.cumSellFlow].all (· < 2^64) &&
  a.highWaterNavE6 < 2^128 && a.stateSalt.size == 32 && a.stateSalt != zero32 &&
  (if a.lpSupply == 0 then a.reserveA == 0 && a.reserveB == 0 && a.highWaterNavE6 == 0
   else a.reserveA > 0 && a.reserveB > 0 && a.highWaterNavE6 > 0)

def Witness.propLP (w : Witness) (s : SpliffStatement) (a : PropAmm.PropState) : Bool :=
  let m := w.propShares
  let n := fun (t : Note) k v => t.asset == k && t.value == v
  m > 0 && (if s.asset == ASSET_PROP_LP then
    m ≤ a.lpSupply && n w.left.note ASSET_PROP_LP m && w.right.note.value == 0 &&
    w.sold == PropAmm.redeem a.reserveA a.lpSupply m &&
    w.received == PropAmm.redeem a.reserveB a.lpSupply m &&
    n w.out0 0 w.sold && n w.out1 1 w.received
  else s.asset == 0 && w.sold > 0 && w.received > 0 &&
    n w.left.note 0 w.sold && n w.right.note 1 w.received &&
    m == PropAmm.mint a.reserveA a.reserveB a.lpSupply w.sold w.received &&
    n w.out0 ASSET_PROP_LP m && w.out1.value == 0)

def Witness.propFill (w : Witness) (s : SpliffStatement) (a b : PropAmm.PropState)
    (c : PropAmm.Curve) (fair dd stale age : Nat) : Bool :=
  let sell := s.asset == 0
  let p := s.priceE6
  let u := if sell then 1000000 else p
  let v := if sell then p else 1000000
  let flow := if sell then a.sell s.slot else a.buy s.slot
  let heavy := if sell then a.reserveA*p ≥ a.reserveB*1000000 else a.reserveB*1000000 ≥ a.reserveA*p
  s.asset ≤ 1 && w.propShares == 0 && w.sold > 0 && w.received > 0 &&
  w.received < (if sell then a.reserveB else a.reserveA) &&
  w.left.note.asset == s.asset && w.right.note.value == 0 &&
  w.out0.asset == 1-s.asset && w.out0.value == w.received &&
  w.out1.asset == s.asset && w.out1.value + w.sold == w.left.note.value &&
  Policy.bit c.secretLut (Policy.regimeIdx s.slot p s.confE6) == 1 &&
  PropAmm.quote c flow w.received u (w.sold*v) p s.confE6 stale age heavy &&
  PropAmm.riskCheck fair dd a.highWaterNavE6 (PropAmm.nav a.reserveA a.reserveB p)
    (PropAmm.nav b.reserveA b.reserveB p) (w.sold*v) (w.received*u)

def Witness.prop (w : Witness) (s : SpliffStatement) : Bool :=
  w.context.size == 160 && w.reserves.size == 256 &&
  (let a := w.propState
   let c := w.propCurve
   let b := a.next s.branch s.asset w.sold w.received w.propShares s.slot s.priceE6 c
     (w.reserves.extract 216 248)
   let old := w.context.extract 32 64
   let new := w.context.extract 64 96
   let fair := getLE w.context 96 8
   let dd := getLE w.context 104 8
   let stale := getLE w.context 112 8
   let age := getLE w.context 152 8
   w.context.extract 0 32 != zero32 && old != new && new != zero32 &&
   fair < 10000 && dd < 10000 && stale ≤ 10000 && age ≤ 30 &&
   s.priceE6 > s.confE6 && a.windowSlot ≤ s.slot &&
   propBounds a && propBounds b && a.stateSalt != b.stateSalt &&
   c.curveSalt != zero32 && c.curveSalt != a.stateSalt && c.curveSalt != b.stateSalt &&
   a.curveCommit == b.curveCommit && b.commit == new &&
   (if old == zero32 then
     a.lpSupply == 0 && a.windowSlot == 0 && a.cumBuyFlow == 0 && a.cumSellFlow == 0 &&
     s.policyCommit == zero32 && s.branch == 0
    else a.commit == old && s.policyCommit == w.context.extract 120 152) &&
   (if s.branch == 0 then w.propLP s a else s.branch == 1 && w.propFill s a b c fair dd stale age))

/-- Keep the order policy distinct from the matcher digest. Project the
same private spends, amounts and outputs onto both established predicates. -/
def Witness.crossOrder (w : Witness) : Witness :=
  {w with context := w.context.extract 0 32 ++ w.context.extract 64 112}

def Witness.crossVenue (w : Witness) : Witness :=
  {w with context := w.context.extract 112 272}

def Witness.crossMiniProp (w : Witness) (s : SpliffStatement) : Bool :=
  let t := w.terms
  let before := w.left.note.value
  let maker := w.crossOrder
  let reverse := t.permits (s.branch%128) s.priceE6 s.confE6 s.slot && w.earliest ≤ s.slot &&
    w.sold*1000000*(10000-t.slipBps) ≤ w.received*s.priceE6*10000 && before ≤ t.locked &&
    (if t.kind == 2 then
      w.sold == t.slice && before % w.sold == 0 && w.sold ≤ before &&
      (if w.sold < before then s.branch == 128 && s.slot+t.interval < 2^64 else s.branch == 0)
     else w.sold == t.locked && before == w.sold && s.branch == 0)
  w.context.size == 272 && w.context.extract 32 64 == t.commit w.opening &&
    maker.orderState && w.context.extract 64 96 == w.left.note.cm w.domain &&
    (if s.asset == 0 then t.eligible s.branch s.priceE6 s.confE6 s.slot w.earliest before w.sold w.received
     else reverse) &&
    w.out0.pk == t.inbox && t.minOut ≤ w.out0.value &&
    (s.branch != 128 || w.out1.pk == w.left.note.pk) &&
    w.crossVenue.prop {s with action := ACT_PROP_AMM, branch := 1}

def Witness.covenantsOK (w : Witness) (s : SpliffStatement) : Bool :=
  let check := fun (n : Note) (spec : Option Covenant.Spec) =>
    spec.all (fun c => Covenant.permits c s.action n.value s.slot s.priceE6 s.confE6)
  check w.left.note w.covenants.1 && check w.right.note w.covenants.2

def Witness.predicate (w : Witness) (s : SpliffStatement) : Bool :=
  let a := s.asset
  let t := w.terms
  let inputs := [w.left.note,w.right.note]
  let outputs := [w.out0,w.out1]
  let flow := fun k qty => Note.mk k qty zero32 zero32
  let conserved := fun credit debit => Amounts.balanced (credit ++ inputs) (debit ++ outputs)
  let order := t.valid && s.policyCommit == t.commit w.opening
  let primary := w.left.note.asset == a && w.right.note.value == 0
  let before := w.left.note.value
  let escrow := w.orderState && w.context.extract 32 64 == w.left.note.cm w.domain
  let fill := primary && escrow && order && a ≤ 1 && w.out0.pk == t.inbox &&
    w.out0.asset == 1-a && w.out0.value == w.received && w.out1.asset == a &&
    w.out1.value + w.sold == before &&
    (if a == 0 then t.eligible s.branch s.priceE6 s.confE6 s.slot w.earliest before w.sold w.received w.scaleA w.scaleB
     else t.permits (s.branch%128) s.priceE6 s.confE6 s.slot && w.earliest ≤ s.slot &&
       w.received ≥ t.minOut && w.sold == before && before == t.locked && s.branch ≤ 1 &&
       w.sold*w.scaleB*1000000*(10000-t.slipBps) ≤ w.received*w.scaleA*s.priceE6*10000) &&
    conserved [flow (1-a) w.received] [flow a w.sold]
  match s.action with
  | 1 => a ≤ 1 && inputs.all (·.value == 0) && conserved [flow a s.amountIn] []
  | 2 => inputs.any (·.value > 0) && conserved [] []
  | 3 => a ≤ 1 && conserved [] [flow a s.amountOut]
  | 4 => order && w.out1.asset == a && w.out1.value == t.locked && conserved [] []
  | 5 => fill && (if w.external then w.externalFill a else w.fundedFill a)
  | 6 => order && escrow && primary && before > 0 &&
      (w.context.size == 80 || (w.out0.pk == t.inbox && w.out0.asset == a &&
       w.out0.value == before && w.out1.value == 0)) && conserved [] []
  | 7 => fill && w.context.extract 80 112 == sha256 (w.lot a) && (if a == 0 then w.sold*s.priceE6 == w.received*1000000
                  else w.sold*1000000 == w.received*s.priceE6)
  | 8 => w.venue s && a ≤ 1 && w.sold > 0 && w.received > 0 &&
      (if w.context.extract 32 64 == zero32 then
         conserved [] [flow 0 w.sold,flow 1 w.received]
       else primary && conserved [flow (1-a) w.received] [flow a w.sold])
  | 9 => w.venue s && a == ASSET_MINT_A && w.sold > 0 && conserved [flow 2 w.sold,flow 3 w.sold] [flow a w.sold]
  | 10 => w.venue s && w.sold > 0 && a == ASSET_MINT_A &&
      (w.left.note.asset == 2 || w.left.note.asset == 3) &&
      getLE w.context 96 8 == w.left.note.asset && conserved [flow a w.sold] [flow w.left.note.asset w.sold]
  | 11 | 12 | 13 | 14 =>
    s.policyCommit == zero32 && w.sold == before && w.received == w.out0.value &&
    Perp.check (w.pool.extract 32 64) w.domain w.context w.reserves s.action a s.branch
      s.priceE6 s.confE6 s.slot w.left.note w.right.note w.out0 w.out1
  | 15 => w.prop s
  | 16 => w.crossMiniProp s && conserved [flow (1-a) w.received] [flow a w.sold]
  | _ => false

def contextLength (action : Nat) (actual : Nat := 0) : Nat :=
  match action with
  | 1 => 32
  | 4 => if actual == 128 then 128 else 32
  | 3 => if actual == 72 then 72 else 32
  | 2 => 0
  | 5 => if actual == externalContextBytes then externalContextBytes else 176
  | 6 => if actual == 112 then 112 else 80
  | 7 => 112
  | 11 | 12 | 13 | 14 => Perp.contextBytes action
  | 15 => 160
  | 16 => 272
  | _ => 104

def checkWitness (s : SpliffStatement) (w : Witness) : Bool :=
  let d := w.domain
  s.valid && w.covenantsOK s &&
  -- A position is spendable only with its lease. Its owner key is public.
  (Perp.isAction s.action || [w.left.note,w.right.note,w.out0,w.out1].all (·.asset != ASSET_PERP_POS)) &&
  w.reserves.size == (if s.action == ACT_FILL_ORDER then 16 else if Perp.isAction s.action then Perp.tailBytes
    else if s.action == ACT_PROP_AMM || s.action == ACT_CROSS_MINI_PROP then 256 else 0) && w.context.size == contextLength s.action w.context.size &&
  [w.terms.allow,w.terms.alternative,w.terms.inbox].all (·.size == 32) &&
  w.pool.size == 64 && s.domain == sha256 (frame #[w.pool,w.context]) &&
  w.opening.size == 32 && [w.sold,w.received,w.earliest].all (· < 2^64) &&
  w.left.valid d s.anchor w.covenants.1 && w.right.valid d s.anchor w.covenants.2 &&
  w.out0.valid && w.out1.valid && w.left.nf d == s.nf0 && w.right.nf d == s.nf1 &&
  w.out0.cm d == s.cm0 && w.out1.cm d == s.cm1 && w.predicate s

def noteBytes := 1 + 8 + 2*32
def spendBytes := noteBytes + 32 + 4 + SPLIFF_TREE_DEPTH*128
def termsBytes := 1 + 11*8 + 3*32
def witnessPrefixBytes := 64 + 2*spendBytes + 2*noteBytes + termsBytes + 32 + 3*8
def covenantBytes := 4 + 2*96
def witnessSizes := [0,32,72,80,104,112,128,176+16,externalContextBytes+16,160+256,272+256,464,576].map (witnessPrefixBytes + ·)

/-- Canonical private file. Hash paths are level-major, four children per level. -/
def Witness.encode (w : Witness) : ByteArray :=
  let note := fun n : Note => frame #[tag n.asset.toUInt8,le n.value 8,n.pk,n.salt]
  let spend := fun s : Spend => Id.run do
    let mut path := ByteArray.emptyWithCapacity (SPLIFF_TREE_DEPTH*128)
    for q in s.path do
      for child in [q.a,q.b,q.c,q.d] do
        for b in child do path := path.push b
    return frame #[note s.note,s.sk,le s.idx 4,path]
  let record := fun (c : Option Covenant.Spec) => (c.map Covenant.Spec.encode).getD (le 0 96)
  let extra := if w.covenants.1.isNone && w.covenants.2.isNone then ByteArray.empty
    else frame #["COV1".toUTF8,record w.covenants.1,record w.covenants.2]
  w.pool ++ spend w.left ++ spend w.right ++ note w.out0 ++ note w.out1 ++ w.terms.encode ++
    w.opening ++ le w.sold 8 ++ le w.received 8 ++ le w.earliest 8 ++ w.context ++ w.reserves ++ extra

def Witness.decode (b : ByteArray) : Option Witness := do
  -- Disjoint sets of base and extended lengths. Never look inside a
  -- legacy witness for a marker that could be part of a private opening.
  let sizes := witnessSizes
  let base := if sizes.contains b.size then b.size else b.size-covenantBytes
  guard (sizes.contains base)
  let suffix := base - witnessPrefixBytes
  let perp := suffix == 464 || suffix == 576
  let h := fun i => b.extract i (i+32)
  let u := fun i => getLE b i 8
  let note := fun i => Note.mk b[i]!.toNat (u (i+1)) (h (i+9)) (h (i+41))
  let spend := fun i => Spend.mk (note i) (h (i+noteBytes)) (getLE b (i+noteBytes+32) 4)
    ((List.range SPLIFF_TREE_DEPTH).map fun l => let a := i+noteBytes+32+4+128*l; ⟨h a,h (a+32),h (a+64),h (a+96)⟩)
  let outputs := 64 + 2*spendBytes
  let k := outputs + 2*noteBytes
  let opening := k + termsBytes
  let t : Terms := ⟨b[k]!.toNat,u (k+1),u (k+9),u (k+17),u (k+25),u (k+33),u (k+41),
    u (k+49),u (k+57),u (k+65),u (k+73),u (k+81),h (k+89),h (k+121),h (k+153)⟩
  let endCtx := if suffix == 176+16 || suffix == externalContextBytes+16 then base - 16 else if perp then base - Perp.tailBytes
    else if suffix == 160+256 || suffix == 272+256 then base - 256 else base
  let record := fun j => if b.extract j (j+96) == le 0 96 then none else
    some (Covenant.Spec.mk (u j) (u (j+8)) (u (j+16)) (getLE b (j+24) 4) (getLE b (j+28) 4)
      (h (j+32)) (h (j+64)))
  let pair ← if base == b.size then pure (none,none) else do
    guard (b.extract base (base+4) == "COV1".toUTF8)
    let l := record (base+4)
    let r := record (base+100)
    guard (l.isSome || r.isSome)
    pure (l,r)
  return ⟨b.extract 0 64,b.extract witnessPrefixBytes endCtx,spend 64,spend (64+spendBytes),
    note outputs,note (outputs+noteBytes),t,h opening,u (opening+32),u (opening+40),u (opening+48),b.extract endCtx base,pair⟩

end Smashies.Spliff
