-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffProver
import Smashies.Tools.PropFixtures
import Smashies.Guest.SpliffVerifierAsm

/-! LiteSVM only. Deterministic keys and note salts are public test data.
    The private witness is never passed to the guest. Rebuild membership
    paths from the commitments actually appended in previous transactions. -/
namespace Smashies.TurnFixture
open Spliff SpliffAbi

private def path (leaves : Array ByteArray) (index : Nat) : List Tree.Quad × ByteArray := Id.run do
  let mut nodes := leaves
  let mut k := index
  let mut qs := []
  let mut empty := zero32
  for _ in [:SPLIFF_TREE_DEPTH] do
    let quad := fun i => Tree.Quad.mk (nodes[i]?.getD empty) (nodes[i+1]?.getD empty)
      (nodes[i+2]?.getD empty) (nodes[i+3]?.getD empty)
    qs := quad (k/4*4) :: qs
    nodes := (Array.range ((nodes.size+3)/4)).map fun j => (quad (4*j)).hash
    empty := merkleParent4 empty empty empty empty
    k := k/4
  return (qs.reverse,nodes[0]?.getD empty)

def prepare (dir : System.FilePath) : IO Unit := do
  let req ← IO.FS.readBinFile (dir / "request.bin")
  let raw ← IO.FS.readBinFile (dir / "leaves.bin")
  unless req.size ≥ 160 && raw.size%64 == 0 do throw (IO.userError "invalid test input")
  let leaves := (Array.range (raw.size/32)).map fun i => raw.extract (32*i) (32*i+32)
  let field := fun j => getLE req (8*j) 8
  let act := field 0
  let asset := field 1
  let kind := field 2
  let branch := field 3
  let before := field 4
  let index := field 5
  let sold := field 6
  let received := field 7
  let price := field 8
  let slot := field 9
  let idx := field 10
  let locked := field 11
  let pool := req.extract 96 160
  let endCtx := if act == ACT_CROSS_MINI_PROP then 432 else if act == ACT_PROP_AMM then 320 else if Perp.isAction act then 160+Perp.contextBytes act else if act == ACT_FILL_ORDER then req.size-16 else req.size
  let ctx := req.extract 160 endCtx
  let domain := sha256 pool
  let key := sha256 (tag 0xa0 ++ pool)
  let pk := ownerPk key
  let note := fun a v i => Note.mk a v pk (sha256 (tag 0xa1 ++ pool ++ le i 8))
  let (qs,root) := path leaves index
  let dummy := fun j => Spend.mk (note asset 0 (SPLIFF_TREE_CAPACITY + j)) key 0 qs
  let left := if before == 0 then dummy idx else
    Spend.mk (note (if act == 10 then 2 else asset) before index) key index qs
  -- Test-only agent wallets deposit directly into a program-owned note.
  let agent := kind == ACT_PROP_AMM
  let spec := if agent && act != ACT_SHIELD_DEPOSIT then some (PropFixtures.agent pool) else none
  let agentPk := Covenant.ownerPk key (some (PropFixtures.agent pool))
  let left := if spec.isSome then {left with note := {left.note with pk := agentPk}} else left
  let tail := req.extract endCtx req.size
  let lease := ctx.extract 96 128
  let left := if act == ACT_PERP_SETTLE || act == ACT_PERP_EXPIRE then
      Spend.mk ((Perp.Position.read tail 160).note lease) lease index qs
    else left
  let funding := (act == 8 && ctx.extract 32 64 == zero32) ||
    (act == ACT_PROP_AMM && branch == 0 && asset == 0)
  let right := if funding then
      Spend.mk (note 1 received (index+2)) key (index+2) (path leaves (index+2)).1
    else if act == 7 || (act == ACT_FILL_ORDER && ctx.size == externalContextBytes) then
      Spend.mk (Note.mk asset 0 pk (sha256 (tag 0xa3 ++ pool))) key 0 qs
    else dummy (idx+1)
  -- Exercise sequential openings in a single shard with real receipts.
  let right ← if act == ACT_SHIELD_TRANSFER && kind == 31 then do
      let first := (left.nf domain)[0]!
      let some j := (List.range 16384).find? (fun j =>
        ((dummy (idx+1000+j)).nf domain)[0]! == first)
        | throw (IO.userError "test prefix search exhausted")
      pure (dummy (idx+1000+j))
    else pure right
  let right := if act == ACT_PERP_EXPIRE then
      -- Relay key is unrelated to the holder's wallet key.
      let relay := sha256 (tag 0xa4 ++ pool ++ le idx 8)
      Spend.mk (Note.mk 0 0 (ownerPk relay) relay) relay 0 qs
    else if Perp.isAction act then {right with note := {right.note with asset := 0}} else right
  let (x,y) := match act with
    | 15 =>
      if branch == 1 then
        let change := note asset (before-sold) (idx+1)
        (note (1-asset) received idx,if agent then {change with pk := agentPk} else change)
      else if funding then (note ASSET_PROP_LP (getLE tail 248 8) idx,note 0 0 (idx+1))
      else (note 0 sold idx,note 1 received (idx+1))
    | 11 => (note (if asset == 0 then ASSET_PERP_LP else 0) received idx,note 0 0 (idx+1))
    | 12 | 13 | 14 =>
      let out := if act == ACT_PERP_OPEN || branch == 1 then (Perp.Position.read tail 264).note lease
        else note 0 received idx
      (out,note 0 0 (idx+1))
    | 1 => (note asset sold idx,note asset 0 (idx+1))
    | 3 => (note asset (before-sold) idx,note asset 0 (idx+1))
    | 4 => (note asset (before-locked) idx,note asset locked (idx+1))
    | 8 => if funding then (note 0 0 idx,note 1 0 (idx+1)) else
        (note (1-asset) received idx,note asset (before-sold) (idx+1))
    | 5 | 7 | 16 => (note (1-asset) received idx,note asset (before-sold) (idx+1))
    | 9 => (note 2 sold idx,note 3 sold (idx+1))
    | _ => (note asset before idx,note asset 0 (idx+1))
  let x := if agent && act == ACT_SHIELD_DEPOSIT then {x with pk := agentPk} else x
  let allow := ByteArray.mk (Array.replicate 32 255)
  let t : Terms := ⟨kind,1500000,1000000000000,1800000,2100000,100,500,locked,1,500000000,
    if kind == 2 then 10 else 0,if kind == 2 then 5 else 0,pk,allow,if kind == 1 then allow else zero32⟩
  let t := if act == 8 then {t with lower := if funding then 0 else 100, upper := if funding then 0 else 220}
    else if act == 9 then {t with lower := 0, upper := 0}
    else if act == 10 then {t with lower := 10, upper := 10}
    else t
  let opening := sha256 (tag 0xa2 ++ pool ++ ctx.extract 0 32)
  let last := if act == ACT_CROSS_MINI_PROP then getLE ctx 104 8 else if ctx.size == 80 || act == ACT_FILL_ORDER then getLE ctx 72 8 else 0
  let w : Witness := ⟨pool,ctx,left,right,x,y,t,opening,sold,received,
    if last == 0 then 0 else last+t.interval,tail,(spec,none)⟩
  let s : SpliffStatement := {
    action := act, asset, branch, domain := sha256 (pool ++ ctx), anchor := root,
    nf0 := left.nf (if act == ACT_PROP_AMM && asset == ASSET_PROP_LP then shareDomain pool ctx else domain),
    nf1 := right.nf domain, cm0 := x.cm (if act == ACT_PROP_AMM && funding then shareDomain pool ctx else domain),
    cm1 := y.cm domain,
    policyCommit := if act == ACT_CROSS_MINI_PROP then ctx.extract 232 264
      else if act == ACT_PROP_AMM && ctx.extract 32 64 != zero32 then ctx.extract 120 152
      else if 4 ≤ act && act ≤ 7 then t.commit opening else zero32,
    amountIn := if act == 1 then sold else 0, amountOut := if act == 3 then sold else 0,
    priceE6 := price, confE6 := if price == 0 then 0 else 100, slot }
  IO.FS.writeBinFile (dir / "statement.bin") s.encode
  IO.FS.writeBinFile (dir / "witness.bin") w.encode

/-- Reference transpose of the local affine operator. Fold committed
    columns modulo X^256 - 1. Evaluate the virtual columns at
    gamma^(1 + j % 128), retaining the affine coefficient separately. -/
def foldedOperator (dag : Cone.Dag) (weights : Array Fp3) (gamma : Fp3) (start count : Nat) : ByteArray := Id.run do
  let mut powers := #[gamma]
  for _ in [:127] do powers := powers.push (powers.back! * gamma)
  let mut ws := Array.replicate 256 Fp3.zero
  let mut acc := Fp3.zero
  for i in [start:start+count] do
    let row := dag[i]!
    for (j,a) in (if row.isEmpty then [(i,1)] else row) do
      let t := weights[i]!.scaleInt a
      if j == Cone.unitWire then acc := acc + t
      else if j < SPLIFF_M then ws := ws.set! (j%256) (ws[j%256]! + t)
      else acc := acc + t * powers[j%128]!
  let mut buf := acc.encode
  for w in ws do
    for b in w.encode do buf := buf.push b
  return buf

def checkAdjoint (dir : System.FilePath) : IO Unit := do
  let stmt ← IO.FS.readBinFile (dir / "statement.bin")
  let p ← IO.FS.readBinFile (dir / "proof.bin")
  let some rs := checkSumcheck stmt p | throw (IO.userError "invalid sumcheck")
  let bytes ← IO.FS.readBinFile (dir / "matcher.smsh")
  let some dag := Cone.decodeMatcher bytes | throw (IO.userError "invalid matcher")
  let mut fs := preAlpha stmt p
  for i in [:15] do
    let offset := Wire.rounds + 48*i
    fs := roundHash fs (p.extract offset (offset+48))
  let gamma := fpChallenge (sha256 (tag TAG_FS_LINEAR ++ fs ++ sha256 bytes))
  let weights := eqWeights rs
  let mut buf := zero32
  let custom := stmt[Layout.S_ACTION]!.toNat ≥ ACT_PROP_AMM &&
    stmt.extract Layout.S_POLICY (Layout.S_POLICY+32) != zero32
  let count := if custom then SpliffVerifierAsm.customRows else SpliffVerifierAsm.rowsPerPart
  for i in [:SPLIFF_M/count] do
    buf := sha256 (buf ++ foldedOperator dag weights gamma (SPLIFF_M-(i+1)*count) count)
  let actual ← IO.FS.readBinFile (dir / "operator.bin")
  unless actual.extract 0 32 == buf && actual.extract 392 416 == gamma.encode do
    throw (IO.userError "guest operator or linear challenge mismatch")
  for i in [:rs.size] do
    let offset := 32 + 24*i
    unless actual.extract offset (offset+24) == rs[i]!.encode do
      throw (IO.userError s!"guest round challenge mismatch at {i}")
  let some ts := checkOuter stmt p rs | throw (IO.userError "invalid outer sumcheck")
  for i in [:ts.size] do
    let offset := 416 + 24*i
    unless actual.extract offset (offset+24) == ts[i]!.encode do
      throw (IO.userError s!"guest outer challenge mismatch at {i}")
  unless buf == (← IO.FS.readBinFile (dir / "linear.bin")) do
    throw (IO.userError "guest operator disagrees with the Lean reference")

end Smashies.TurnFixture
