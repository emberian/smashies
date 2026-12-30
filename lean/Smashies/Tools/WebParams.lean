-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Tools.SpliffTests
import Smashies.Lang.Registry

open Smashies.Lang

namespace Smashies.WebParams

-- Ship exactly Cone.encode in the static module. No fetch, filesystem
-- adapter or independent JavaScript reconstruction of the circuit.
def base64 (bs : ByteArray) : String := Id.run do
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8
  let mut out := ByteArray.emptyWithCapacity ((bs.size+2)/3*4)
  for i in [:bs.size:3] do
    let a := bs[i]!.toNat
    let b := if i+1 < bs.size then bs[i+1]!.toNat else 0
    let c := if i+2 < bs.size then bs[i+2]!.toNat else 0
    out := out.push alphabet[a/4]!
    out := out.push alphabet[a%4*16+b/16]!
    out := out.push (if i+1 < bs.size then alphabet[b%16*4+c/64]! else 61)
    out := out.push (if i+2 < bs.size then alphabet[c%64]! else 61)
  return String.fromUTF8! out

end Smashies.WebParams

def main (args : List String) : IO Unit := do
  IO.ofExcept Registry.validate
  if args == ["--swift"] then
    IO.print Registry.swiftSource
    return
  unless args.isEmpty do throw (IO.userError "usage: smashies-web-params [--swift]")
  IO.println "// SPDX-License-Identifier: AGPL-3.0-only"
  IO.println "// Generated from Smashies/Tools/WebParams.lean. Do not edit."
  IO.print Registry.jsSource
  IO.println "export const CDT128 = Object.freeze(["
  for threshold in Smashies.Spliff.cdt128 do
    IO.println s!"  {threshold}n,"
  IO.println "]);"

  let cone := Smashies.Spliff.Cone.encode Smashies.Spliff.Cone.dag
  IO.println s!"export const CONE_BASE64 = '{Smashies.WebParams.base64 cone}';"
  let ports := Smashies.Spliff.Cone.template.1
  for (key, wires) in [("DIGEST", ports.digest), ("PRODUCT", ports.product),
                       ("SELECTED", #[ports.selected]), ("SUMS", ports.sums.flatten)] do
    let offsets := wires.toList.map (fun w => toString w)
    IO.println s!"export const PORT_{key} = [{String.intercalate "," offsets}];"

  -- Public test keys only. The worker runs this known-answer test once
  -- during initialization and never accepts a seed from the application.
  let (s,w) ← IO.ofExcept (Smashies.SpliffTests.fixture "limit")
  let seed := Smashies.SpliffTests.seedFor s
  let proof ← Smashies.Spliff.proveWithSeed s w seed
  for (key, bytes) in [("STATEMENT",s.encode), ("WITNESS",w.encode),
                       ("SEED",seed), ("DIGEST",Smashies.sha256 proof)] do
    IO.println s!"export const TEST_{key} = '{Smashies.WebParams.base64 bytes}';"
