-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffGram

/-! Reference research transcript. The prover checks the complete local trace
and integer ties. The public verifier checks the sumcheck recurrence, the
terminal scalar constraint and all ring equations. [Open] A succinct opening
of every committed trace, mask and metadata evaluation. In particular this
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
    (lambda claim : Int) (masks : Array Fp3) : Except String ByteArray := do
  let mut x := (Cone.evaluate Cone.dag left leftOne).map Fp3.scalar
  let mut y := (Cone.evaluate Cone.dag right rightOne).map fun a => Fp3.scalar (a+lambda)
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
  return out ++ (xEval+l).encode ++ (yEval+r).encode ++ adj.encode

def checkSumcheck (stmt p : ByteArray) : Option (Array Fp3) := do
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

def verifySpliff (statement proof : ByteArray) : Bool :=
  (SpliffStatement.decode statement).isSome && (checkSumcheck statement proof).isSome &&
    verifyLeaf statement proof

private def proveTrace (s : SpliffStatement) (w : Witness) (tr : Trace) (seed : ByteArray) :
    IO ByteArray := do
  let stmt := s.encode
  let masks := (Array.range 32).map fun i => fpChallenge (sha256 (putLE (seed.push 1) i 4))
  let bank := masks.foldl pushFp #[]
  let head := Wire.magic ++ witnessRoot tr bank (sha256 (seed.push 0))
  let t := preJ stmt head
  let g := gram tr.v
  let j := bin1 t
  let y ← IO.ofExcept (projection j tr)
  let routes ← IO.ofExcept (route s w tr (fpChallenge (sha256 (t.push 1))))
  let data := metadata g y routes
  let u2 := encodeRoot (blockCommit (commitLayer data (sha256 (seed.push 6))) (sha256 (seed.push 7)))
  let pre := head ++ u2
  let h := preAlpha stmt pre
  let alpha := randomSmall (tag TAG_FS_ALPHA ++ h) (SPLIFF_K*SPLIFF_TAU) 255
  let z := foldZ tr alpha
  let rho := randomSmall (h.push 0) SPLIFF_TAU 255
  let sigma := randomSmall (h.push 1) SPLIFF_TAU 255
  let lambda := (randomSmall (h.push 2) 1 255)[0]!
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
  let rounds ← IO.ofExcept (sumcheck h left right leftOne rightOne lambda claim masks)
  let mut digits := Array.emptyWithCapacity (4*SPLIFF_TAU*SPLIFF_M+data.size+bank.size)
  for col in z do
    for x in col do digits := pushDigits digits x 4
  let proof ← openLeaf stmt (pre ++ rounds) seed (digits ++ data ++ bank)
  unless verifySpliff stmt proof do throw (IO.userError "internal transcript verification failed")
  return proof

def proveWithSeed (s : SpliffStatement) (w : Witness) (seed : ByteArray) : IO ByteArray := do
  unless seed.size == 32 && checkWitness s w do throw (IO.userError "invalid private witness")
  proveTrace s w (← IO.ofExcept (buildTrace s w)) seed

def proveSpliff (s : SpliffStatement) (w : Witness) : IO ByteArray := do
  proveWithSeed s w (← IO.getRandomBytes 32)

end Smashies.Spliff
