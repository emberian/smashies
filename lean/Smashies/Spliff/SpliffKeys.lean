-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffCone

namespace Smashies.Spliff
open SpliffAbi

def encodePLS (xs : Array Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (4*xs.size)
  for x in xs do out := putLE out x 4
  return out

/-- Sample uniformly in the evaluation basis. Each row is column-major
    with 256 consecutive evaluations per matrix entry. -/
def deriveKey (name : String) (width : Nat) : Array Nat := Id.run do
  let label := ("Smashies/SPLIFF/" ++ name).toUTF8
  let n := SPLIFF_NSIS * width
  let mut key := Array.emptyWithCapacity n
  for i in [:n] do
    let digest := sha256 (putLE label i 4)
    for j in [:8] do
      let x := getLE digest (4*j) 4
      if x < 2*P_LS then key := key.push (x%P_LS)
      if key.size == n then break
    if key.size == n then return key
  return #[]

def blockKey := deriveKey "A_blk" SPLIFF_BLK_RINGS
def leafKey := deriveKey "A_leaf" SPLIFF_LEAF_RINGS
def vkBytes := encodePLS blockKey ++ encodePLS leafKey

/-- Decode exactly the bytes accepted by the batched page validator.
    Check each boundary against the sequential cursor before consuming terms. -/
def Cone.decodeMatcher (b : ByteArray) : Option Cone.Dag := do
  let mut off := Cone.tableEnd SPLIFF_M
  guard (b.size ≥ off + SPLIFF_M && b.size ≤ off + SPLIFF_M*(1+3*SPLIFF_MAX_CONE_L1))
  guard (b.extract 0 8 == Cone.header SPLIFF_M && getLE b 8 4 == off)
  let mut out := Array.emptyWithCapacity SPLIFF_M
  for i in [:SPLIFF_M] do
    guard (off < b.size)
    let n := b[off]!.toNat
    let stop := off + 1 + 3*n
    guard (n ≤ SPLIFF_MAX_CONE_L1 && stop ≤ b.size && getLE b (12+4*i) 4 == stop)
    off := off+1
    let mut terms := []
    for _ in [:n] do
      let c := b[off+2]!.toNat
      let a := if c < 128 then Int.ofNat c else Int.ofNat c - 256
      terms := (getLE b off 2,a) :: terms
      off := off+3
    out := out.push terms.reverse
  guard (off == b.size && Cone.wellScoped out)
  return out

def emitArtifacts (dir : System.FilePath) : IO Unit := do
  unless blockKey.size == SPLIFF_NSIS*SPLIFF_BLK_RINGS &&
      leafKey.size == SPLIFF_NSIS*SPLIFF_LEAF_RINGS do throw (IO.userError "key expansion exhausted")
  unless Cone.wellScoped Cone.dag do throw (IO.userError "malformed cone")
  IO.FS.createDirAll dir
  IO.println s!"rows={Cone.dag.size} signed terms={Cone.edgeCount Cone.dag} identity rows={(Cone.dag.filter List.isEmpty).size}"
  for (name,blob) in [("kernel.smsh",Cone.encode Cone.dag),("spliff_vk.bin",vkBytes)] do
    IO.FS.writeBinFile (dir / name) blob
    IO.println s!"{name} bytes={blob.size} sha256={Sha256.hex (sha256 blob)}"

end Smashies.Spliff
