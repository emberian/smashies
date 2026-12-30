-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffGram

/-! Reference research transcript. The prover checks the complete local trace
and integer ties. The public verifier checks both sumcheck recurrences,
the equality polynomial and the ring response. [Open] Authentication of
the three masked evaluations against the digit commitments. In particular this
verifier alone does not establish knowledge of a valid private spend. -/
namespace Smashies.Spliff
open SpliffAbi

def eqWeights (rs : Array Fp3) : Array Fp3 := Id.run do
  let mut w := #[Fp3.one]
  for r in rs do
    let mut next := Array.emptyWithCapacity (2*w.size)
    for x in w do next := next.push (x*(Fp3.one-r))
    for x in w do next := next.push (x*r)
    w := next
  return w

private def evalDot (weights : Array Fp3) (z : Array Int) (init : Fp3) : Fp3 := Id.run do
  let mut s := init
  for i in [:z.size] do s := s + weights[i]!.scaleInt z[i]!
  return s

private def collapse (v : Array Fp3) (r : Fp3) : Array Fp3 := Id.run do
  let mut out := Array.emptyWithCapacity (v.size/2)
  for i in [:v.size/2] do
    let t := v[2*i]!
    out := out.push (t + (v[2*i+1]!-t)*r)
  return out

def roundHash (state msg : ByteArray) := sha256 (frame #[tag TAG_FS_SUMCHECK,state,msg])

private def sumcheck (init : ByteArray) (left right : Array Int) (leftOne rightOne : Int)
    (lambda claim : Int) (masks : Array Fp3) :
    Except String (ByteArray × Array Fp3 × Array Fp3 × Array Fp3 × Fp3) := do
  let mut x := (Cone.evaluate Cone.dag left leftOne).map Fp3.scalar
  let mut y := (Cone.evaluate Cone.dag right rightOne).map fun a => Fp3.scalar (a+lambda)
  let xs := x
  let ys := y
  let mut expected := Fp3.zero
  let mut correction := Fp3.scalar (-claim)
  let mut h := init
  let mut rs := #[]
  let mut out := ByteArray.emptyWithCapacity 720
  for j in [:15] do
    let m := masks[2*j]!
    let n := masks[2*j+1]!
    -- m(2X-1)+n(X²-X) has zero endpoint sum. Carry half of the
    -- previous correction into each endpoint of the next polynomial.
    let mut a := correction.scaleInt ((P61+1)/2 : Nat) - m
    let mut b := m+m-n
    let mut c := n
    for i in [:x.size/2] do
      let u := x[2*i]!
      let v := y[2*i]!
      let dx := x[2*i+1]! - u
      let dy := y[2*i+1]! - v
      a := a + u*v
      b := b + dx*v + u*dy
      c := c + dx*dy
    if a+a+b+c != expected then throw "Gram sumcheck endpoint mismatch"
    let msg := frame #[a.encode,c.encode]
    for byte in msg do out := out.push byte
    h := roundHash h msg
    let r := fpChallenge h
    rs := rs.push r
    expected := a + r*(b + r*c)
    correction := correction.scaleInt ((P61+1)/2 : Nat) + m*(r+r-Fp3.one) + n*(r*r-r)
    x := collapse x r
    y := collapse y r
  let (weights,bias) := Cone.adjoint Cone.dag (eqWeights rs)
  let xEval := evalDot weights left (bias.scaleInt leftOne)
  let yEval := evalDot weights right (bias.scaleInt rightOne) + Fp3.scalar lambda
  if xEval != x[0]! || yEval != y[0]! || xEval*yEval + correction != expected then
    throw "adjoint terminal mismatch"
  let l := masks[30]!
  let r := masks[31]!
  let adj := correction - l*yEval - r*xEval - l*r
  return (out ++ (xEval+l).encode ++ (yEval+r).encode ++ adj.encode,rs,xs,ys,correction)

def outerSeed (stmt p : ByteArray) :=
  sha256 (tag TAG_FS_U3 ++ stmt ++ p.extract 0 Wire.outer)

def batch3 (beta x y m : Fp3) := x + beta*(y + beta*m)

private def batchAt (p : ByteArray) (pos : Nat) (beta : Fp3) : Option Fp3 := do
  return batch3 beta (← Fp3.decode p pos) (← Fp3.decode p (pos+24)) (← Fp3.decode p (pos+48))

/-- Add an independent affine pad vanishing at the first twelve challenges.
    Each coordinate is in little-endian Boolean cube order. -/
private def affinePad (rs pads : Array Fp3) (off : Nat) : Array Fp3 := Id.run do
  let mut v := #[Fp3.zero]
  for j in [:SPLIFF_OUTER_ROUNDS] do
    let a := pads[off+j]!
    let b := a*rs[j]!
    v := v.map (· - b)
    v := v ++ v.map (· + a)
  return v

/-- Contract the high three bits of the two affine cone outputs first.
    The third column distributes the Libra terminal correction over rows. -/
private def outerSumcheck (stmt pre : ByteArray) (rs xs ys masks pads : Array Fp3)
    (correction : Fp3) : Except String ByteArray := do
  let mut h := outerSeed stmt pre
  let beta := fpChallenge h
  let some init := batchAt pre Wire.terminal beta | throw "missing first terminal"
  let mut expected := init
  let high := eqWeights (rs.extract SPLIFF_OUTER_ROUNDS 15)
  let mut w := eqWeights (rs.extract 0 SPLIFF_OUTER_ROUNDS)
  let l := masks[30]!
  let r := masks[31]!
  let mut x := affinePad rs pads 0
  let mut y := affinePad rs pads 12
  let mut m := affinePad rs pads 24
  for i in [:SPLIFF_LEAF_SCALARS] do
    let mut u := Fp3.zero
    let mut v := Fp3.zero
    for j in [:high.size] do
      u := u + xs[j*SPLIFF_LEAF_SCALARS+i]!*high[j]!
      v := v + ys[j*SPLIFF_LEAF_SCALARS+i]!*high[j]!
    x := x.set! i (x[i]! + u + l)
    y := y.set! i (y[i]! + v + r)
    m := m.set! i (m[i]! + correction - l*v - r*u - l*r)
  let mut f := (Array.range w.size).map fun i => batch3 beta x[i]! y[i]! m[i]!
  let mut out := ByteArray.emptyWithCapacity (Wire.leaf0-Wire.outer)
  for _ in [:SPLIFF_OUTER_ROUNDS] do
    let mut a := Fp3.zero
    let mut b := Fp3.zero
    let mut c := Fp3.zero
    for i in [:w.size/2] do
      let u := w[2*i]!
      let v := f[2*i]!
      let du := w[2*i+1]!-u
      let dv := f[2*i+1]!-v
      a := a + u*v
      b := b + du*v + u*dv
      c := c + du*dv
    unless a+a+b+c == expected do throw "outer endpoint mismatch"
    let msg := frame #[a.encode,c.encode]
    for byte in msg do out := out.push byte
    h := roundHash h msg
    let t := fpChallenge h
    expected := a+t*(b+t*c)
    w := collapse w t
    f := collapse f t
    x := collapse x t
    y := collapse y t
    m := collapse m t
  unless w[0]! * batch3 beta x[0]! y[0]! m[0]! == expected do throw "outer terminal mismatch"
  return out ++ x[0]!.encode ++ y[0]!.encode ++ m[0]!.encode

def checkOuter (stmt p : ByteArray) (rs : Array Fp3) : Option (Array Fp3) := do
  guard (rs.size == 15 && p.size == Wire.size)
  let mut h := outerSeed stmt p
  let beta := fpChallenge h
  let mut expected ← batchAt p Wire.terminal beta
  let mut eq := Fp3.one
  let mut point := #[]
  for i in [:SPLIFF_OUTER_ROUNDS] do
    let pos := Wire.outer + i*48
    let a ← Fp3.decode p pos
    let c ← Fp3.decode p (pos+24)
    let b := expected - a - a - c
    h := roundHash h (p.extract pos (pos+48))
    let t := fpChallenge h
    point := point.push t
    expected := a+t*(b+t*c)
    eq := eq * (rs[i]!*t + (Fp3.one-rs[i]!)*(Fp3.one-t))
  guard (eq * (← batchAt p Wire.post beta) == expected)
  return point

def checkFirst (stmt p : ByteArray) : Option (Array Fp3) := do
  guard (p.size == Wire.size && p.extract 0 8 == Wire.magic)
  let mut h := preAlpha stmt p
  let mut expected := Fp3.zero
  let mut rs := #[]
  for i in [:15] do
    let pos := Wire.rounds + i*48
    let a ← Fp3.decode p pos
    let c ← Fp3.decode p (pos+24)
    let b := expected - a - a - c
    h := roundHash h (p.extract pos (pos+48))
    let r := fpChallenge h
    rs := rs.push r
    expected := a+r*(b+r*c)
  let x ← Fp3.decode p Wire.terminal
  let y ← Fp3.decode p (Wire.terminal+24)
  let mask ← Fp3.decode p Wire.mask
  guard (x*y+mask == expected)
  return rs

def checkSumcheck (stmt p : ByteArray) : Option (Array Fp3) := do
  let rs ← checkFirst stmt p
  let _ ← checkOuter stmt p rs
  return rs

def verifySpliff (statement proof : ByteArray) : Bool :=
  (SpliffStatement.decode statement).isSome && (checkSumcheck statement proof).isSome &&
    verifyLeaf statement proof

private def proveTrace (s : SpliffStatement) (w : Witness) (tr : Trace) (seed : ByteArray) :
    IO ByteArray := do
  let stmt := s.encode
  let masksSeed := seedDomain seed 1
  let masks := (Array.range 32).map fun i => fpChallenge (sha256 (putLE masksSeed i 4))
  let bank := masks.foldl pushFp #[]
  let packed := packedWitness tr
  let head := Wire.magic ++ columnRoot packed bank (sha256 (seedDomain seed 0)) ((tr.scheduled*SPLIFF_M+2)/3)
  let t := preJ stmt head
  let g := gram tr.v
  let j := bin1 t
  let y ← IO.ofExcept (projection j tr)
  let routes ← IO.ofExcept (route s w tr (fpChallenge (sha256 (seedDomain t 1))))
  let data := metadata g y routes
  let u2 := encodeRoot (blockCommit (commitLayer data (sha256 (seedDomain seed 6))) (sha256 (seedDomain seed 7)))
  let pre := head ++ u2
  let h := preAlpha stmt pre
  let alpha := randomSmall (tag TAG_FS_ALPHA ++ h) (SPLIFF_K*SPLIFF_TAU) 255
  let z := foldZ tr alpha
  let rho := randomSmall (seedDomain h 0) SPLIFF_TAU 255
  let sigma := randomSmall (seedDomain h 1) SPLIFF_TAU 255
  let lambda := (randomSmall (seedDomain h 2) 1 255)[0]!
  let left := combine z rho
  let right := combine z sigma
  let u := alphaDot alpha rho
  let v := alphaDot alpha sigma
  unless projectionTie j left y u do throw (IO.userError "Bin1 projection mismatch")
  let claim := gramClaim g u v lambda
  -- Only real compressions contribute the affine unit. With both indices
  -- in [0,SPLIFF_K], the high bit of unsigned subtraction is exactly i < active.
  let mut leftOne : Int := 0
  let mut rightOne : Int := 0
  for i in [:SPLIFF_K] do
    let bit := ((i.toUInt64 - tr.active.toUInt64) >>> 63).toNat
    leftOne := leftOne + u[i]! * bit
    rightOne := rightOne + v[i]! * bit
  let (rounds,rs,xs,ys,correction) ← IO.ofExcept (sumcheck h left right leftOne rightOne lambda claim masks)
  let mut digits := Array.emptyWithCapacity (4*SPLIFF_TAU*SPLIFF_M+data.size+bank.size)
  for col in z do
    for x in col do digits := pushDigits digits x 4
  -- Exact Euclidean quotients of the checked projection and Gram batches.
  for i in [:SPLIFF_BIN1_ROWS] do
    let mut dot := 0
    for k in [:SPLIFF_K] do dot := dot + y[k*SPLIFF_BIN1_ROWS+i]! * u[k]!
    digits := pushDigits digits (dot / (P_LS : Int)) 3
  digits := pushDigits digits (claim / (P61 : Int)) 3
  let padsSeed := seedDomain seed 8
  let pads := (Array.range 36).map fun i => fpChallenge (sha256 (putLE padsSeed i 4))
  digits := pads.foldl pushFp digits
  let u3 := columnRoot digits #[] (sha256 (seedDomain seed 9)) digits.size
  let before := pre ++ rounds ++ u3
  let outer ← IO.ofExcept (outerSumcheck stmt before rs xs ys masks pads correction)
  let proof ← openLeaf stmt (before ++ outer) seed (digits ++ data ++ bank ++ packed)
  unless verifySpliff stmt proof do throw (IO.userError "internal transcript verification failed")
  return proof

def proveWithSeed (s : SpliffStatement) (w : Witness) (seed : ByteArray) : IO ByteArray := do
  unless seed.size == 32 && checkWitness s w do throw (IO.userError "invalid private witness")
  proveTrace s w (← IO.ofExcept (buildTrace s w)) seed

def proveSpliff (s : SpliffStatement) (w : Witness) : IO ByteArray := do
  proveWithSeed s w (← IO.getRandomBytes 32)

end Smashies.Spliff
