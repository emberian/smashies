-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffOpening
import Smashies.Spliff.SpliffSchedule

namespace Smashies.Spliff
open SpliffAbi

/-- Shared owner, covenant, spend, output and public-domain hashes, in wire order. -/
private def schedule (s : SpliffStatement) (w : Witness) :
    Array ByteArray × Nat × Lang.PortPlan := Id.run do
  let plan := Lang.venuePortSpec s.action s w
  let omitRight := Lang.omitRightPath s.action s.branch s.asset
  let note := fun (d : ByteArray) (n : Note) => noteMessage d n.asset n.value n.pk n.salt
  let mut ms := #[]
  let mut budget := Lang.covenantBudget s.action s.branch s.asset w.context.size
  for sp in [w.left,w.right], side in [:2] do
    let cov := if budget == 0 then none else if side == 0 then w.covenants.1 else w.covenants.2
    ms := ms.push (Covenant.ownerMessage sp.sk cov)
    if let some c := cov then
      ms := ms.push (frame #[tag TAG_COV_SPEC,c.encode])
      budget := budget - 1
    let d := if side == 0 then w.leftDomain s else w.domain
    ms := ms.push (note d sp.note)
    let mut x := sp.note.cm d
    let mut i := sp.idx
    ms := ms.push (nfMessage d sp.sk x i (sp.note.value == 0))
    -- Only omit paths that are dummy by the public action schedule.
    if side == 1 && omitRight then continue
    for q in sp.path do
      let parent := q.set i x
      ms := ms.push parent.bytes
      x := parent.hash
      i := i/4
  ms := (ms.push (note (w.out0Domain s) w.out0)).push (note w.domain w.out1)
  ms := ms ++ plan.venueMessages
  return (ms.push (frame #[w.pool,w.context]),budget,plan)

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

private def column (s : SpliffStatement) (plan : Lang.PortPlan) (iv : Array Nat)
    (bytes : ByteArray) (offset k : Nat) : Except String (Array Int × Array Int × Array Nat) := do
  let mut raw := Array.replicate SPLIFF_M (0 : Int)
  for j in [:8] do raw := bitsAt raw (j*32) 32 iv[j]!
  for j in [:16] do raw := bitsAt raw (256+j*32) 32 (beWord bytes (offset+4*j))
  let (x,y) := plan.mulOperands[k/4]?.getD (0,0)
  let shift := 16*(k%4)
  let acc := (x%(1 <<< shift)*y) >>> shift
  raw := bitsAt raw 27648 16 (x >>> shift)
  raw := bitsAt raw 27664 64 y
  raw := bitsAt raw 27728 64 acc
  let table := plan.lutTable k
  let idx := Policy.regimeIdx s.slot s.priceE6 s.confE6
  raw := bitsAt raw 29840 8 idx
  for i in [:32] do raw := bitsAt raw (29848+8*i) 8 table[i]!.toNat
  for i in [:9] do
    let (a,b) := plan.addOperands[i]!
    raw := bitsAt raw (30869+i*198) 66 a
    raw := bitsAt raw (30935+i*198) 66 b
  let (z,v) := Cone.trace Cone.dag raw
  let ports := Cone.template.1
  if readBits z v ports.product 0 80 != acc + (x >>> shift)%65536*y then throw "product routing"
  if v[ports.selected-SPLIFF_M]!.toNat != Policy.bit table idx then throw "lookup routing"
  for i in [:9] do
    let (a,b) := plan.addOperands[i]!
    if readBits z v ports.sums[i]! 0 66 != a+b then throw "sum routing"
  let next := (Array.range 8).map fun i => readBits z v ports.digest (32*i) 32
  return (z,v,next)

def buildTrace (s : SpliffStatement) (w : Witness) : Except String Trace := do
  let mut ws := Array.emptyWithCapacity SPLIFF_K
  let mut vs := Array.emptyWithCapacity SPLIFF_K
  let initial := Sha256.initial.map UInt32.toNat
  let (ms,remaining,plan) := schedule s w
  for msg in ms do
    let mut block := msg.push 128
    for _ in [:(119-msg.size%64)%64] do block := block.push 0
    for i in [:8] do block := block.push ((msg.size*8) >>> (56-i*8)).toUInt8
    let mut state := initial
    for j in [:block.size/64] do
      let (z,v,next) ← column s plan state block (64*j) ws.size
      ws := ws.push z
      vs := vs.push v
      state := next
    let expected := sha256 msg
    for i in [:8] do
      if state[i]! != beWord expected (4*i) then throw "SHA compression routing"
  finishTrace s.priceE6 remaining ws vs

end Smashies.Spliff
