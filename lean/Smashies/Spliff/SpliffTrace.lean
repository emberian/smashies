-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffOpening
import Smashies.Spliff.SpliffSchedule

namespace Smashies.Spliff
open SpliffAbi

def productArgs (s : SpliffStatement) (w : Witness) (k : Nat) : Nat × Nat :=
  if s.action == ACT_PROP_AMM || s.action == ACT_CROSS_MINI_PROP then
    let s := if s.action == ACT_CROSS_MINI_PROP then {s with branch := 1} else s
    let a := w.propState
    match k with
    | 0 => (a.reserveA,s.priceE6)
    | 1 => ((w.propNext s).reserveA,s.priceE6)
    | 2 => (2 * (if s.asset == 0 then a.sell s.slot else a.buy s.slot) + w.received,w.received)
    | 3 => (w.sold,a.lpSupply)
    | 4 => (w.received,a.lpSupply)
    | 5 => (w.propShares,a.reserveA)
    | 6 => (w.propShares,a.reserveB)
    | 7 => (s.confE6,10000)
    | 9 => if s.action == ACT_CROSS_MINI_PROP then (s.priceE6,w.terms.maxConfBps) else (w.sold,s.priceE6)
    | 10 => if s.action == ACT_CROSS_MINI_PROP then (w.received,1000000) else (w.sold,s.priceE6)
    | _ => (w.sold,s.priceE6)
  else match k with
  | 0 => (s.priceE6,w.sold)
  | 1 => (s.confE6,10000)
  | 2 => (s.priceE6,w.terms.maxConfBps)
  | 3 => (w.received,1000000)
  | 4 => if s.action == ACT_FILL_ORDER then w.fillBefore else if s.action == ACT_AMM_SWAP then (w.terms.lower,w.terms.upper) else (w.terms.slice,k)
  | 5 => if s.action == ACT_FILL_ORDER then w.fillAfter s.asset else if s.action == ACT_AMM_SWAP then w.nextPair s else (w.terms.slice,k)
  | _ => (w.terms.slice,k)

def sumArgs (w : Witness) (i : Nat) : Nat × Nat :=
  match i with
  | 0 => (w.left.note.value,w.right.note.value)
  | 1 => (w.out0.value,w.out1.value)
  | 2 => (w.sold,w.out1.value)
  | 3 => (w.earliest,w.terms.interval)
  | _ =>
    let ofAsset := fun n : Note => if n.asset == i-4 then n.value else 0
    (ofAsset w.left.note,ofAsset w.right.note)

def tableFor (s : SpliffStatement) (w : Witness) (k : Nat) : ByteArray :=
  let base := if s.action == ACT_PROP_AMM && s.branch == 1 then w.propCurve.secretLut
    else if s.branch == 1 then w.terms.alternative else w.terms.allow
  match k with
  | 3 => if s.action == ACT_CROSS_MINI_PROP then w.propCurve.secretLut else base
  | 1 => (w.covenants.1.map Covenant.Spec.regimeLut).getD base
  | 2 => (w.covenants.2.map Covenant.Spec.regimeLut).getD base
  | _ => base

/-- Each tagged owner and spec needs three extra blocks. Preserve the
    mandatory hashes even on two-input actions with less room. -/
private def covenantBudget (s : SpliffStatement) (ctxSize : Nat := 0) : Nat :=
  if s.action == ACT_CREATE_ORDER || s.action == ACT_CANCEL_ORDER ||
      s.action == ACT_CROSS_PAIR ||
      (s.action == ACT_PROP_AMM && s.branch == 0 && s.asset == 0) then 0
  else if (ACT_AMM_SWAP ≤ s.action && s.action ≤ ACT_PARTITION_REDEEM) ||
      (s.action == ACT_SHIELD_WITHDRAW && ctxSize == 72) then 1
  else 2

private abbrev Operands := Array (Nat × Nat)

/-- Decode the perps openings once for both SHA messages and fixed-width
    arithmetic ports. Product i occupies four successive 16-bit slices. -/
private def schedule (s : SpliffStatement) (w : Witness) :
    Array ByteArray × Nat × Operands × Operands := Id.run do
  let d := w.domain
  let note := fun n : Note => noteMessage d n.asset n.value n.pk n.salt
  let mut ms := #[]
  let mut budget := covenantBudget s w.context.size
  for sp in [w.left,w.right], side in [:2] do
    let cov := if budget == 0 then none else if side == 0 then w.covenants.1 else w.covenants.2
    ms := ms.push (Covenant.ownerMessage sp.sk cov)
    if let some c := cov then
      ms := ms.push (frame #[tag TAG_COV_SPEC,c.encode])
      budget := budget - 1
    ms := ms.push (note sp.note)
    let mut x := sp.note.cm d
    let mut i := sp.idx
    ms := ms.push (nfMessage d sp.sk x i (sp.note.value == 0))
    -- Only omit paths that are dummy by the public action schedule.
    if side == 1 && (s.action == ACT_FILL_ORDER || s.action == ACT_CROSS_MINI_PROP || Perp.isAction s.action ||
        (s.action == ACT_PROP_AMM && (s.branch == 1 || s.asset == ASSET_PROP_LP))) then continue
    for q in sp.path do
      let parent := q.set i x
      ms := ms.push parent.bytes
      x := parent.hash
      i := i/4
  ms := (ms.push (note w.out0)).push (note w.out1)
  if (s.action ≥ ACT_CREATE_ORDER && s.action ≤ ACT_CROSS_PAIR) || s.action == ACT_CROSS_MINI_PROP then
    ms := ms.push (frame #[tag TAG_ORDER_POL,w.opening,w.terms.encode])
  if s.action == ACT_CROSS_PAIR then ms := ms.push (w.lot s.asset)
  if s.action == ACT_FILL_ORDER && w.external then ms := ms.push (w.lot s.asset)
  if s.action == ACT_FILL_ORDER && !w.external then
    let vault := w.pool.extract 32 64
    let (x,y) := w.fillBefore
    let (a,b) := w.fillAfter s.asset
    ms := (ms.push (stateMessage vault x y)).push (stateMessage vault a b)
  if s.action ≥ ACT_AMM_SWAP && s.action ≤ ACT_PARTITION_REDEEM then
    let vault := w.pool.extract 32 64
    if w.context.extract 32 64 != zero32 then
      ms := ms.push (stateMessage vault w.terms.lower w.terms.upper)
    let (x,y) := w.nextPair s
    ms := ms.push (stateMessage vault x y)
  if s.action == ACT_CROSS_MINI_PROP then
    ms := ms.push w.propState.message
    ms := ms.push (w.propNext {s with branch := 1}).message
    ms := ms.push w.propCurve.encode
  if s.action == ACT_PROP_AMM then
    if w.context.extract 32 64 != zero32 then
      ms := ms.push w.propState.message
    ms := ms.push (w.propNext s).message
    if s.branch == 1 then ms := ms.push w.propCurve.encode
  let publicDomain := frame #[w.pool,w.context]
  if Perp.isAction s.action then
    let vault := w.pool.extract 32 64
    let m := Perp.PerpMarketState.read w.reserves 0
    let n := Perp.PerpMarketState.read w.reserves 80
    let p := Perp.Position.read w.reserves 160
    let q := Perp.Position.read w.reserves 264
    ms := (ms.push (Perp.stateMessage vault m)).push (Perp.stateMessage vault n)
    ms := (ms.push p.message).push q.message
    let x := w.left.note.value
    let y := w.out0.value
    let products := #[(p.longSize,s.priceE6),(p.shortSize,s.priceE6),
      (p.longSize,p.entryLongE6),(p.shortSize,p.entryShortE6),
      (q.longSize,s.priceE6),(q.shortSize,s.priceE6),(x,m.lpSupply),(x,m.lpTotal),
      (y,10000),(p.collateral,20),(q.collateral,20),(y,m.lpTotal)]
    let sums := #[(p.collateral,p.maxGain),(q.collateral,q.maxGain),
      (p.longSize,p.shortSize),(q.longSize,q.shortSize),(m.lpTotal,x),
      (m.reservedCap,y),(n.lpTotal,y),(n.reservedCap,x),(m.lpSupply,y)]
    return (ms.push publicDomain,budget,products,sums)
  return (ms.push publicDomain,budget,(Array.range (SPLIFF_K/4)).map (productArgs s w),
    (Array.range 9).map (sumArgs w))

def messages (s : SpliffStatement) (w : Witness) := (schedule s w).1

def beWord (b : ByteArray) (pos : Nat) :=
  b[pos]!.toNat * 16777216 + b[pos+1]!.toNat * 65536 + b[pos+2]!.toNat * 256 + b[pos+3]!.toNat

private def bitsAt (v : Array Int) (offset n x : Nat) : Array Int := Id.run do
  let mut out := v
  for i in [:n] do out := out.set! (offset+i) ((x >>> i)%2)
  return out

private def readBits (z v : Array Int) (ports : Array Nat) (start n : Nat) : Nat := Id.run do
  let mut x := 0
  for i in [:n] do
    let j := ports[start+i]!
    let b := if j < SPLIFF_M then z[j]! else v[j-SPLIFF_M]!
    x := x + (b.toNat <<< i)
  return x

private def column (s : SpliffStatement) (w : Witness) (iv : Array Nat)
    (products sums : Operands) (bytes : ByteArray) (offset k : Nat) : Except String (Array Int × Array Int × Array Nat) := do
  let mut raw := Array.replicate SPLIFF_M (0 : Int)
  for j in [:8] do raw := bitsAt raw (j*32) 32 iv[j]!
  for j in [:16] do raw := bitsAt raw (256+j*32) 32 (beWord bytes (offset+4*j))
  let (x,y) := products[k/4]?.getD (0,0)
  let shift := 16*(k%4)
  let acc := (x%(1 <<< shift)*y) >>> shift
  raw := bitsAt raw 27648 16 (x >>> shift)
  raw := bitsAt raw 27664 64 y
  raw := bitsAt raw 27728 64 acc
  let table := tableFor s w k
  let idx := Policy.regimeIdx s.slot s.priceE6 s.confE6
  raw := bitsAt raw 29840 8 idx
  for i in [:32] do raw := bitsAt raw (29848+8*i) 8 table[i]!.toNat
  for i in [:9] do
    let (a,b) := sums[i]!
    raw := bitsAt raw (30869+i*198) 66 a
    raw := bitsAt raw (30935+i*198) 66 b
  let (z,v) := Cone.trace Cone.dag raw
  let ports := Cone.template.1
  if readBits z v ports.product 0 80 != acc + (x >>> shift)%65536*y then throw "product routing"
  if v[ports.selected-SPLIFF_M]!.toNat != Policy.bit table idx then throw "lookup routing"
  for i in [:9] do
    let (a,b) := sums[i]!
    if readBits z v ports.sums[i]! 0 66 != a+b then throw "sum routing"
  let next := (Array.range 8).map fun i => readBits z v ports.digest (32*i) 32
  return (z,v,next)

def buildTrace (s : SpliffStatement) (w : Witness) : Except String Trace := do
  let mut ws := Array.emptyWithCapacity SPLIFF_K
  let mut vs := Array.emptyWithCapacity SPLIFF_K
  let initial := Sha256.initial.map UInt32.toNat
  let (ms,remaining,products,sums) := schedule s w
  for msg in ms do
    let mut block := msg.push 128
    for _ in [:(119-msg.size%64)%64] do block := block.push 0
    for i in [:8] do block := block.push ((msg.size*8) >>> (56-i*8)).toUInt8
    let mut state := initial
    for j in [:block.size/64] do
      let (z,v,next) ← column s w state products sums block (64*j) ws.size
      ws := ws.push z
      vs := vs.push v
      state := next
    let expected := sha256 msg
    for i in [:8] do
      if state[i]! != beWord expected (4*i) then throw "SHA compression routing"
  finishTrace s.priceE6 remaining ws vs

end Smashies.Spliff
