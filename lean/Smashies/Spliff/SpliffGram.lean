-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffTrace

namespace Smashies.Spliff
open SpliffAbi

def fpChallenge (b : ByteArray) : Fp3 :=
  let c := fun i => (getLE b i 8 &&& P61)%P61
  ⟨c 0,c 8,c 16⟩

def preJ (stmt pre : ByteArray) := sha256 (tag TAG_FS_U1 ++ stmt ++ pre.extract 0 Wire.u2)
def preAlpha (stmt pre : ByteArray) :=
  sha256 (tag TAG_FS_U2 ++ preJ stmt pre ++ pre.extract Wire.u2 Wire.rounds)

def pushDigits (a : Array Int) (x : Int) (n : Nat) : Array Int := Id.run do
  let mut out := a
  let mut v := x
  for _ in [:n] do
    out := out.push ((v+7)%15-7)
    v := (v+7)/15
  return out

def pushFp (a : Array Int) (x : Fp3) :=
  pushDigits (pushDigits (pushDigits a x.a 16) x.b 16) x.c 16

def commitLayer (data : Array Int) (seed : ByteArray) (used := data.size) : Array Int := Id.run do
  let mut out := #[]
  for i in [:(data.size+63999)/64000] do
    let u := blockCommit (data.extract (64000*i) (64000*i+64000)) (putLE seed i 4) (min 64000 (used-64000*i))
    for x in u do out := pushDigits out (centered x) 8
  return out

def packedWitness (tr : Trace) : Array Int := Id.run do
  let mut data := Array.emptyWithCapacity ((SPLIFF_K*SPLIFF_M+2)/3)
  let mut x := 0
  let mut n := 0
  for w in tr.w do
    for bit in w do
      x := x*2 + bit
      n := n+1
      if n == 3 then
        data := data.push x
        x := 0
        n := 0
  if n != 0 then data := data.push x
  return data

/-- The witness and folded columns both reduce to two child commitments.
    Keep the counter stream independent at each height. -/
def columnRoot (data bank : Array Int) (seed : ByteArray) (used : Nat) : ByteArray := Id.run do
  let a := commitLayer data (seedDomain seed 0) used
  let b := commitLayer a (seedDomain seed 1)
  let c := commitLayer b (seedDomain seed 2)
  return encodeRoot (blockCommit (c ++ bank) (seedDomain seed 3))

private def pack (w : Array Int) : Array UInt64 := Id.run do
  let mut out := Array.emptyWithCapacity 512
  for k in [:512] do
    let mut x : UInt64 := 0
    for j in [:64] do
      x := x ||| (w[k*64+j]!.toNat.toUInt64 <<< j.toUInt64)
    out := out.push x
  return out

@[inline] private def pop (x : UInt64) : UInt64 :=
  let a := x - ((x >>> 1) &&& (0x5555555555555555 : UInt64))
  let b := (a &&& (0x3333333333333333 : UInt64)) + ((a >>> 2) &&& (0x3333333333333333 : UInt64))
  (((b + (b >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64)) * (0x0101010101010101 : UInt64)) >>> 56

def gram (v : Array (Array Int)) : Array Int := Id.run do
  let vs := v.map pack
  let mut g := Array.replicate (SPLIFF_K*SPLIFF_K) (0 : Int)
  for i in [:SPLIFF_K] do
    for j in [i:SPLIFF_K] do
      let mut x := 0
      for k in [:512] do x := x + pop (vs[i]![k]! &&& vs[j]![k]!)
      g := (g.set! (SPLIFF_K*i+j) x.toNat).set! (SPLIFF_K*j+i) x.toNat
  return g

/-- Bin1 is the difference of two independent bits, not a uniform trit. -/
def bin1 (seed : ByteArray) : Array UInt64 := Id.run do
  let mut out := Array.emptyWithCapacity 262144
  for i in [:65536] do
    let h := sha256 (putLE seed i 4)
    for j in [:4] do out := out.push (getLE h (8*j) 8).toUInt64
  return out

def projection (j : Array UInt64) (tr : Trace) : Except String (Array Int) := do
  let mut y := Array.emptyWithCapacity (SPLIFF_K*SPLIFF_BIN1_ROWS)
  for col in [:tr.scheduled] do
    let w := pack tr.w[col]!
    let mut sq := 0
    for r in [:256] do
      let mut a : UInt64 := 0
      let mut b : UInt64 := 0
      for k in [:512] do
        let i := r*1024+2*k
        a := a + pop (w[k]! &&& j[i]!)
        b := b + pop (w[k]! &&& j[i+1]!)
      let x := Int.ofNat a.toNat - b.toNat
      if x.natAbs > 1687 then throw "Bin1 digit overflow"
      sq := sq + x.natAbs^2
      y := y.push x
    if sq > smashiesGramParams.bProj^2 then throw "Bin1 norm overflow"
  return y ++ Array.replicate ((SPLIFF_K-tr.scheduled)*SPLIFF_BIN1_ROWS) 0

def route (s : SpliffStatement) (w : Witness) (tr : Trace) (challenge : Fp3) :
    Except String (Array Fp3) := do
  let mut out := #[]
  for msg in messages s w do
    let count := (msg.size+72)/64
    let expected := sha256 msg
    for k in [:count] do
      let col := out.size
      let mut actual := Fp3.zero
      let mut dest := Fp3.zero
      for i in [:256] do
        let v := tr.v[col]![Cone.template.1.digest[i]!-SPLIFF_M]!
        let bit := if k+1 < count then tr.w[col+1]![i]! else
          Int.ofNat ((beWord expected (4*(i/32)) >>> (i%32))%2)
        actual := actual*challenge + Fp3.scalar v
        dest := dest*challenge + Fp3.scalar bit
      unless actual == dest do throw "invalid digest route"
      out := out.push actual
  return out ++ Array.replicate (SPLIFF_K-out.size) Fp3.zero

def metadata (g y : Array Int) (routes : Array Fp3) : Array Int := Id.run do
  let mut data := Array.emptyWithCapacity (5*SPLIFF_K*(SPLIFF_K+1)/2 + SPLIFF_K*(3*SPLIFF_BIN1_ROWS+48))
  for i in [:SPLIFF_K] do
    for j in [i:SPLIFF_K] do data := pushDigits data g[SPLIFF_K*i+j]! 5
  for x in y do data := pushDigits data x 3
  for v in routes do data := pushFp data v
  return data

/-- Fixed memory access schedule on secret bit planes. The range is
    determined by the public message layout, never by the bit contents. -/
def foldZ (tr : Trace) (alpha : Array Int) : Array (Array Int) := Id.run do
  let mut out := Array.emptyWithCapacity SPLIFF_TAU
  for j in [:SPLIFF_TAU] do
    let mut z := Array.replicate SPLIFF_M (0 : Int)
    for i in [:tr.scheduled] do
      let a := alpha[i*SPLIFF_TAU+j]!
      let w := tr.w[i]!
      for k in [:SPLIFF_M] do z := z.set! k (z[k]! + w[k]!*a)
    out := out.push z
  return out

def combine (cols : Array (Array Int)) (coeff : Array Int) : Array Int := Id.run do
  let mut z := Array.replicate SPLIFF_M (0 : Int)
  for i in [:cols.size] do
    let a := coeff[i]!
    for k in [:SPLIFF_M] do z := z.set! k (z[k]! + cols[i]![k]!*a)
  return z

def alphaDot (alpha coeff : Array Int) : Array Int := Id.run do
  let mut out := #[]
  for i in [:SPLIFF_K] do
    let mut v := 0
    for j in [:SPLIFF_TAU] do v := v+alpha[i*SPLIFF_TAU+j]!*coeff[j]!
    out := out.push v
  return out

/-- Integer Gram target for the bilinear batch and linear diagonal tie. -/
def gramClaim (g u v : Array Int) (lambda : Int) : Int := Id.run do
  let mut t := 0
  for i in [:SPLIFF_K] do
    t := t + lambda*g[i*SPLIFF_K+i]!*u[i]!
    for j in [:SPLIFF_K] do t := t + g[i*SPLIFF_K+j]!*u[i]!*v[j]!
  return t

/-- Check all 256 projected rows against the matching batch of Z. -/
def projectionTie (j : Array UInt64) (z y u : Array Int) : Bool := Id.run do
  for r in [:256] do
    let mut sum := 0
    for i in [:SPLIFF_K] do sum := sum - y[i*256+r]!*u[i]!
    for k in [:512] do
      let a := j[r*1024+2*k]!
      let b := j[r*1024+2*k+1]!
      for f in [:64] do
        let bit := (1 : UInt64) <<< f.toUInt64
        if (a ^^^ b) &&& bit != 0 then
          if a &&& bit != 0 then sum := sum + z[k*64+f]! else sum := sum - z[k*64+f]!
    if sum != 0 then return false
  return true

end Smashies.Spliff
