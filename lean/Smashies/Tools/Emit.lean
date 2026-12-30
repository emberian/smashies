-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.System.CheckTurn
import Smashies.Tools.TurnFixture
import Smashies.Lang.Registry

open Smashies.Layout Smashies.Lang

/-- Independent sBPF test counterparty. Only emitted on explicit request
    by the integration harness. Its PDA owns the test buy inventory. -/
private def fixtureRouter : Except String ByteArray :=
  open Smashies.Sbpf Smashies.Stm Smashies.Custody Smashies.AccountWalk in
  let swap := Stm.all [
    walkAccountsStm, count 4, size 8, fixedKey (acctKeyAddr 3) tokenId,
    save 13056 (.lit (strToU64LE "test-dex")), seed 0 (ptr 13056) 8, derive 0 1,
    cAccount 0 1 true false, cAccount 1 2 true false, cAccount 2 0 false true,
    .storeHeap .b1 payload.toUInt16 3, save (payload+1) (ix 0), invoke 3 3 9 2]
  assembleChecked [compileEntryFunction swap] (Smashies.Spliff.le 0 8)

def main (args : List String) : IO UInt32 := do
  if let ["router-fixture", path] := args then
    IO.FS.writeBinFile path (← IO.ofExcept fixtureRouter)
    return 0
  if let ["prepare-turn", dir] := args then
    Smashies.TurnFixture.prepare dir
    return 0
  if let ["check-adjoint", dir] := args then
    Smashies.TurnFixture.checkAdjoint dir
    return 0
  if let ["check-fill", input, side, sold, received] := args then
    let some x := sold.toNat? | throw (IO.userError "invalid debit")
    let some y := received.toNat? | throw (IO.userError "invalid credit")
    unless side == "0" || side == "1" do throw (IO.userError "invalid side")
    IO.ofExcept (Smashies.CheckTurn.check (← IO.FS.readBinFile input) (some (side == "1",x,y)))
    return 0
  if let ["check-turn", input] := args then
    let bytes ← IO.FS.readBinFile input
    match Smashies.CheckTurn.check bytes with
    | .ok () => return 0
    | .error e => throw (IO.userError e)
  IO.ofExcept Registry.validate
  let path : System.FilePath := args.headD "../target/deploy/smashies.so"
  let dir := path.parent.getD "."
  let bytes ← match Smashies.Program.build with
    | .ok bytes => pure bytes
    | .error e => throw (IO.userError e)
  IO.FS.createDirAll dir
  IO.FS.writeBinFile path bytes
  let abi := Registry.rustSource
  let offsets := dir / "abi.rs"
  let old ← if ← offsets.pathExists then IO.FS.readFile offsets else pure ""
  if old != abi then
    IO.FS.writeFile offsets abi
  IO.println s!"[smashies-emit] {path} ({bytes.size} bytes)"
  return 0
