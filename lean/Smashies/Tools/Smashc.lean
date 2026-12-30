-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Lang.SmashLang

namespace Smashies.Smashc
open SmashLang Spliff SpliffAbi

private def usage := "smashc list
smashc compile TARGET -o FILE.smsh
smashc verify FILE.smsh [--sha256 HEX]
smashc self-test"

private def check (b : Bool) (msg : String) : IO Unit :=
  unless b do throw (IO.userError msg)

private def stats (dag : Cone.Dag) : String :=
  let n := (dag.filter List.isEmpty).size
  s!"rows={dag.size} gates={dag.size-n} identity={n} terms={Cone.edgeCount dag}"

private def target (name : String) : IO Cone.Dag := do
  let some d := program name | throw (IO.userError s!"unknown or oversized target {name}")
  check (Cone.wellScoped d) "invalid generated circuit"
  return d

private def readProgram (bytes : ByteArray) : IO Cone.Dag := do
  let some d := Cone.decodeMatcher bytes |
    throw (IO.userError "invalid SMSH header, index, row, wire, coefficient or norm")
  return d

private def digest (bytes : ByteArray) := Sha256.hex (sha256 bytes)

private def verify (file : String) (expected : Option String) : IO Unit := do
  let bytes ← IO.FS.readBinFile file
  let d ← readProgram bytes
  let h := digest bytes
  if let some pin := expected then check (h == pin.toLower) "SHA-256 mismatch"
  IO.println s!"{stats d} bytes={bytes.size} sha256={h}"

private def roundTrip (d : Cone.Dag) : IO ByteArray := do
  let bytes := Cone.encode d
  check ((← readProgram bytes) == d) "program round trip failed"
  return bytes

private def arithmetic (x y : UInt64) : Transition Unit := do
  let a ← input64
  let b ← input64
  assertEq (← mul64Lo a b) (lit (x*y))
  assertEq (← add64 a b) (lit (x+y))
  assertEq (← sub64 a b) (lit (x-y))
  assertEq (← and64 a b) (lit (x &&& y))
  assertEq (← xor64 a b) (lit (x ^^^ y))
  assertEq (← mux64 (← ule64 a b) a b) (lit (min x y))

private def selfTest : IO Unit := do
  for name in targets do
    let dag ← target name
    let bytes ← roundTrip dag
    for pos in [0,4,6,8,12,8+4*SPLIFF_M] do
      check (Cone.decodeMatcher (bytes.set! pos (bytes[pos]! ^^^ 1))).isNone "accepted a corrupt index or header"
    check (Cone.decodeMatcher (bytes.push 0)).isNone "accepted a trailing byte"
    IO.println s!"{name} {stats dag} sha256={digest bytes}"
  let guardCases (t : Transition Unit) (ok : Array UInt64) (bad : List (Nat × UInt64)) : IO Unit := do
    let p := (t.run {}).2
    check (accepts p ok) "rejected a valid transition"
    for (i,x) in bad do
      check (!accepts p (ok.set! i x)) s!"accepted invalid transition at word {i}"
  -- Table bit 35 (x=3, y=2) selects the two-segment curve.
  guardCases propCurve #[10,6,16,15,17,100,90,10,3,2,34359738368,0,0,0]
    [(2,15),(3,17),(4,15),(6,89),(8,19),(10,0)]
  guardCases darkBatchAuction #[10,10,1,9,5,10,4,10,9,8,100]
    [(0,12),(4,4),(8,10),(9,10),(4,(0xffffffffffffffff : UInt64))]
  guardCases riskConeMargin #[15,10,7,4,3,5] [(0,14),(2,8),(5,6),(0,(0xffffffffffffffff : UInt64))]
  for (x,y) in [((0xffffffffffffffff : UInt64),7),(0,1),(0xdeadbeef,0x8000000000000001)] do
    guardCases (arithmetic x y) #[x,y] [(0,x+1)]
  IO.println "smashc self-test passed"

def run (args : List String) : IO Unit := do
  match args with
  | ["list"] => for name in targets do IO.println s!"{name} {stats (← target name)}"
  | ["compile",name,"-o",path] =>
    let dag ← target name
    let bytes ← roundTrip dag
    IO.FS.writeBinFile path bytes
    IO.println s!"{name} {stats dag} bytes={bytes.size} sha256={digest bytes}"
  | ["verify",file] => verify file none
  | ["verify",file,"--sha256",pin] => verify file (some pin)
  | ["self-test"] => selfTest
  | [] | ["--help"] => IO.println usage
  | _ => throw (IO.userError usage)

end Smashies.Smashc

def main (args : List String) : IO UInt32 := do
  try
    Smashies.Smashc.run args
    return 0
  catch e =>
    IO.eprintln e
    return 1
