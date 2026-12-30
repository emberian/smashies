-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffProver
import Smashies.Tools.PerpFixtures
import Smashies.Tools.PropFixtures

namespace Smashies.SpliffTests
open Spliff SpliffAbi

def actions := ["deposit","transfer","withdraw","create","limit","cancel","cross","amm","mint","redeem"]

def fixture (name : String) (price := 2000000) (conf := 100) (slot := 400000000)
    (preimage := ByteArray.empty) : Except String (SpliffStatement × Witness) := do
  if name == "cross-mini-prop" || name == "cross-mini-prop-dca" then
    unless preimage.isEmpty do throw "crossed order uses the fixture vault"
    return ← PropFixtures.crossMiniProp (name.endsWith "-dca") price conf slot
  if name.startsWith "prop-" then return ← PropFixtures.fixture name price conf slot preimage
  if name.startsWith "perp-" then
    let (s,w) ← PerpFixtures.fixture name price conf slot preimage
    unless checkWitness s w do throw "perpetual fixture fails the private predicate"
    return (s,w)
  let kind := if name.contains "dca" || name == "cancel" then 2 else if name.contains "oco" then 1 else 0
  let dex := name == "external"
  let action := if dex then 5 else if name == "cancel-delegated" then 6
    else if name.startsWith "create-" then 4 else if name.startsWith "cross" then 7
    else if name == "oco0" || name == "oco1" || name == "dca" then 5 else actions.idxOf name + 1
  if action > 10 then throw "unknown action"
  let asset := if name.endsWith "cross1" then 1 else 0
  let branch := if name == "oco1" then 1 else if name == "dca" then 128 else 0
  let pool := if preimage.isEmpty then stream "fixture vault".toUTF8 64 else preimage.extract 0 64
  let d := sha256 pool
  let sk := fun i => sha256 (d.push i)
  let mk := fun i a n => Note.mk a n (ownerPk (sk i)) (sha256 ((sk i).push 1))
  let allow : ByteArray := ⟨Array.replicate 32 255⟩
  let locked := if asset == 1 then 2000000 else 1000000
  let terms : Terms := ⟨kind,1000000,1000000000000,1500000,3000000,100,100,locked,1,
    900000000,if kind == 2 then 250000 else 0,if kind == 2 then 60 else 0,
    ownerPk (sk 9),allow,if kind == 1 then allow else zero32⟩
  let terms := match action with
    | 8 => {terms with lower := 10000000, upper := 22000000}
    | 9 => {terms with lower := 0, upper := 0}
    | 10 => {terms with lower := locked, upper := locked}
    | _ => terms
  let opening := sk 17
  let sold := if kind == 2 then 250000 else locked
  let received := if dex then sold*price/1000000000 else if action == 8 then 2000000 else if asset == 0 then sold*price/1000000 else sold*1000000/price
  let cash := mk 2 0 1000000
  let empty := mk 3 0 0
  let moved := mk 4 0 1000000
  let spare := mk 5 0 0
  let win := if preimage.size == 168 && action == 10 then getLE preimage 160 8 else 2
  let id := if name == "cancel-delegated" then 8 else if action == 2 then 2 else if action == 3 then 4 else (32+action).toUInt8
  let left := mk id (if action == 10 then win else asset) (if action == 1 then 0 else locked)
  let right := if action == 2 then empty else if action == 3 then spare else mk (id+64) asset 0
  let some first := (appendPairPure Tree.emptyFrontier 0 (cash.cm d) (empty.cm d)) | throw "first pair"
  let idx := if action == 3 then 2 else 0
  let some (root,path) := (appendPairPure (if idx == 2 then first.2 else Tree.emptyFrontier)
      idx (left.cm d) (right.cm d)) | throw "input pair"
  let l : Spend := ⟨left,sk id,idx,path⟩
  let r : Spend := ⟨right,sk (if action == 2 then 3 else if action == 3 then 5 else id+64),idx+1,path⟩
  let refund := (mk 9 asset locked,mk 10 asset 0)
  let (out0,out1) := if name == "cancel-delegated" then refund else match action with
    | 1 => (cash,empty)
    | 2 => (moved,spare)
    | 3 => (mk 7 0 0,mk 8 0 0)
    | 4 => (mk 7 asset 0,mk 8 asset locked)
    | 5 | 7 | 8 => (mk 9 (1-asset) received,mk 8 asset (locked-sold))
    | 9 => (mk 7 2 sold,mk 8 3 sold)
    | _ => (mk 7 asset locked,mk 8 asset 0)
  let vault := pool.extract 32 64
  let lot := if asset == 0 then lotMessage right.salt sold received else lotMessage right.salt received sold
  let state := fun a b => sha256 (stateMessage vault a b)
  let fillCtx := frame #[sk 10,state 10000000 22000000,state (10000000+sold) (22000000-received)]
  let auth := sha256 (frame #[tag TAG_CANCEL_PK,sk 18,sk 14])
  let ctx := if !preimage.isEmpty then preimage.extract 64 preimage.size
    else if name == "create-delegated" then frame #[sk 14,auth,refund.1.cm d,refund.2.cm d]
    else if name == "cancel-delegated" then frame #[sk 14,left.cm d,le 0 16,auth]
    else if dex then frame #[sk 14,left.cm d,le 0 16,sk 10,sha256 lot,"SPLFDEX1".toUTF8,
      le sold 8,le received 8,le terms.expiry 8,tag 9,tag 6,le 0 6]
    else if action == 5 || action == 6 || action == 7 then
      frame #[sk 14,left.cm d,le 0 16,(if action == 7 then sha256 lot else if action == 5 then fillCtx else ByteArray.empty)]
    else if action == 8 then frame #[sk 10,state 10000000 22000000,state 11000000 20000000,le 0 8]
    else if action == 9 then frame #[sk 10,zero32,state sold sold,le 0 8]
    else if action == 10 then frame #[sk 10,state sold sold,state 0 sold,le win 8]
    else stream (sk 11) (contextLength action)
  let w : Witness := ⟨pool,ctx,l,r,out0,out1,terms,opening,sold,received,0,
    if dex then le 0 16 else if action == 5 then le 10000000 8 ++ le 22000000 8 else ByteArray.empty,(none,none)⟩
  let s : SpliffStatement := {
    action, asset, branch, domain := sha256 (frame #[pool,ctx])
    anchor := if action == 1 then emptyRoot SPLIFF_TREE_DEPTH else root
    nf0 := l.nf d, nf1 := r.nf d, cm0 := out0.cm d, cm1 := out1.cm d
    policyCommit := if action ≥ 4 && action ≤ 7 then terms.commit opening else zero32
    amountIn := if action == 1 then 1000000 else 0
    amountOut := if action == 3 then 1000000 else 0
    priceE6 := price, confE6 := conf, slot }
  unless checkWitness s w do throw "fixture fails note or order predicate"
  return (s,w)

def seedFor (s : SpliffStatement) := sha256 (frame #["public test vector".toUTF8,s.encode])

def check (b : Bool) (label : String) : IO Unit :=
  unless b do throw (IO.userError s!"SPLIFF test failed — {label}")

def selfTest : IO Unit := do
  PropFixtures.refusals
  PerpFixtures.refusals
  check Sha256.knownAnswers "SHA-256 known answers"
  check (Cone.wellScoped Cone.dag && Cone.edgeCount Cone.dag == 117310) "cone"
  let xs := (Array.range 256).map fun i => (i*i*130001)%P_LS
  check (intt (ntt xs) == xs) "NTT inverse"
  let unit := fun i n => (Array.replicate 256 (0 : Nat)).set! i n
  let xn := ntt (unit 255 1)
  let x1 := ntt (unit 1 1)
  check (intt (ringProduct xn x1) == unit 0 (P_LS-1)) "negacyclic X^256"
  let ys := xs.reverse
  let naive := (Array.range 256).map fun i =>
    ((Array.range 256).foldl (fun acc j =>
      let coeff := xs[j]!*ys[(i+256-j)%256]!%P_LS
      (acc + if i < j then P_LS-coeff else coeff)%P_LS) 0)
  check (intt (ringProduct (ntt xs) (ntt ys)) == naive) "dense negacyclic product"
  let edge := (Array.range 4096).map fun i => Int.ofNat (i%4*1398101) - 2097152
  check (decodeZ (ByteArray.mk (Array.replicate Wire.response 0) ++ encodeZ edge) == edge) "signed i22"
  check (!acceptShift (Array.replicate 4096 0) (Array.replicate 4096 15000) 0) "shift discipline"
  check (cdt128.size == 225 && cdt128.back! == 2^128 && sampleBase (2^127) == 0 &&
    expNeg192 0 1 == 2^192 && expNeg192 96 1 == 0) "integer CDT and rejection limits"
  check ((sampleLevel9 zero32 1).isNone) "short sampler input"
  let x : Fp3 := ⟨1,2,3⟩
  check (x*x.inv == Fp3.one) "cubic inverse"
  for i in [:2*SPLIFF_Z_MAX+1] do
    let d := Int.ofNat i - SPLIFF_Z_MAX
    check (recombine (digits15 d 4) == d) "four-digit folding range"
  for a in [-1073741624,-16256,0,16256,1073741624] do
    check (recombine (digits15 a 8) == a) "balanced digits"
  for name in ["deposit","transfer","withdraw","limit","oco0","oco1","dca","cross","external","create-delegated","cancel-delegated"] ++ PerpFixtures.names ++ PropFixtures.names do
    let (s,w) ← IO.ofExcept (fixture name)
    let some parsed := Witness.decode w.encode | throw (IO.userError "witness codec")
    check (parsed.encode == w.encode && checkWitness s parsed) "witness round trip"
    let started ← IO.monoMsNow
    let p ← proveWithSeed s w (seedFor s)
    check (verifySpliff s.encode p) name
    IO.println s!"  [OK] {name} bytes={p.size} reference proof and checks {(← IO.monoMsNow)-started} ms"
    if name == "transfer" then
      -- Recommit the edited note so that conservation is the rejecting predicate.
      for n in [{w.out0 with asset := 1}, {w.out0 with value := w.out0.value+1}] do
        let changed := {s with cm0 := n.cm w.domain}
        check (changed.valid && !checkWitness changed {w with out0 := n}) "unbalanced transfer"
    if name == "limit" then
      check (Sha256.hex (sha256 p) ==
        "32ea7081a978e3e5765c19503ba46913c48cc1c35ffb7452a54d95c0dbc10246") "Limit transcript vector"
      for off in [0,Wire.u1,Wire.u2,Wire.rounds,Wire.terminal,Wire.terminal+24,
          Wire.mask,Wire.u3,Wire.outer,Wire.post,Wire.post+24,Wire.post+48,Wire.leaf0,Wire.challenge,Wire.response] do
        check (!verifySpliff s.encode (p.set! off (p[off]! ^^^ 1))) s!"edited section {off}"
      let oversized := ((p.set! Wire.response 255).set! (Wire.response+1) 255).set! (Wire.response+2) 31
      check (!checkRespBounds (decodeZ oversized) && !verifySpliff s.encode oversized) "response infinity norm"
      let heavy := Array.replicate SPLIFF_LEAF_SCALARS (Int.ofNat SPLIFF_RESP_LINF_MAX)
      let heavyProof := frame #[p.extract 0 Wire.response,encodeZ heavy]
      check (!checkRespBounds heavy && !verifySpliff s.encode heavyProof) "response squared norm"
      let badRoot := frame #[p.extract 0 Wire.u1,le P_LS 4,p.extract (Wire.u1+4) Wire.size]
      let badFp := frame #[p.extract 0 Wire.rounds,le P61 8,p.extract (Wire.rounds+8) Wire.size]
      check (!canonicalRoots badRoot && !verifySpliff s.encode badRoot) "noncanonical P_LS"
      check ((checkSumcheck s.encode badFp).isNone && !verifySpliff s.encode badFp) "noncanonical Fp3"
      check (!verifySpliff s.encode (p.push 0) && !verifySpliff s.encode (p.extract 0 (Wire.size-1))) "length"
      check (!checkWitness s {w with reserves := le 10000000 8 ++ le 22000001 8}) "wrong pool opening"
      let newCtx := w.context.extract 0 144 ++ w.context.extract 112 144
      check (!checkWitness {s with domain := sha256 (w.pool ++ newCtx)} {w with context := newCtx})
        "unchanged pool commitment"
      let bad := {w with received := w.received+1}
      let (a,b) := bad.fillAfter 0
      let ctx := w.context.extract 0 144 ++ sha256 (stateMessage (w.pool.extract 32 64) a b)
      check (!({bad with context := ctx} : Witness).fundedFill 0) "decreasing product"
      let low := { s with priceE6 := 999999 }
      check (!checkWitness low w && !verifySpliff low.encode p) "limit"
      check (!checkWitness s {w with out0 := {w.out0 with asset := 0}}) "asset"
      let idx := Policy.regimeIdx s.slot s.priceE6 s.confE6
      let forged := {w.terms with allow := w.terms.allow.set! (idx/8) 0}
      check (!checkWitness {s with policyCommit := forged.commit w.opening} {w with terms := forged}) "regime"
      check (!checkWitness {s with anchor := emptyRoot SPLIFF_TREE_DEPTH} w) "membership"
  IO.println "  [OK] SPLIFF research transcripts and private-witness refusals"

end Smashies.SpliffTests
