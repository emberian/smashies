-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Data.Json
import Smashies.Protocol.Inbox
import Smashies.Guest.Program
import Smashies.Tools.SpliffTests
import Smashies.Protocol.EpochPir
import Smashies.Protocol.TachyonNullifiers
import Smashies.Protocol.DiversifiedStealth

namespace Smashies.Cli
open Lean System Spliff

def usage := "smashies-cli
  keygen KEY
  pir-sync [INDEX]    local 256-note research epoch
  pir-sync INDEX ROOT32 EPOCH    independently pinned root, 256 packed 1568-byte shards
  pir-reply EPOCH QUERY REPLY    compressed binary frames
  pir-self-test
  tachyon-self-test
  stealth-self-test
  stealth-address KEY32 DIVERSIFIER16 ADDRESS
  stealth-seal ADDRESS SECRET32 CIPHERTEXT
  stealth-open KEY32 CIPHERTEXT SECRET32 DIVERSIFIER16
  inbox-seal DELIVERY_KEY CONTEXT128 MEMO20 ENVELOPE48
  inbox-open DELIVERY_KEY CONTEXT128 ENVELOPE48 MEMO20
  emit-spliff-artifacts DIR
  verify-smsh FILE.smsh
  bench-block
  Prop actions include prop-mint, prop-fill and prop-redeem.
  fixture-spliff DIR [ACTION [PREIMAGE_HEX ANCHOR_HEX PRICE_E6 CONF_E6 SLOT]]
  Perps actions include perp-lp, perp-redeem, perp-open-long, perp-open-short,
    perp-open-hedged, perp-heartbeat, perp-close and perp-expire.
  prove-spliff WITNESS.bin STATEMENT.bin PROOF.bin
  verify-spliff STATEMENT.bin PROOF.bin
  commit-order KEY SPEC.json PRIVATE.json
  export-minismash KEY PRIVATE.json BUNDLE.minismash
  keeper-check BUNDLE.minismash SNAPSHOT.json
  export-proof-relay STATEMENT.bin PROOF.bin RELAY.smashrelay
  verify-proof-relay RELAY.smashrelay
  verify-elf FILE.so
  self-test

Research transcripts only. The private predicate opening is incomplete.
Fixture keys and masks are public. Keep wallet, witness and order files private."

def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

def nibble (c : UInt8) : IO UInt8 := do
  if 48 ≤ c && c ≤ 57 then return c-48
  if 97 ≤ c && c ≤ 102 then return c-87
  if 65 ≤ c && c ≤ 70 then return c-55
  fail "invalid hexadecimal digit"

def parseHex (s : String) (size : Nat) : IO ByteArray := do
  let bs := s.toUTF8
  if bs.size != 2 * size then fail s!"expected exactly {2 * size} hexadecimal digits"
  let mut out := ByteArray.emptyWithCapacity size
  for i in [:size] do
    out := out.push ((← nibble bs[2*i]!) * 16 + (← nibble bs[2*i+1]!))
  return out

def parse32 (s : String) := parseHex s 32

def writeNew (file : FilePath) (bs : ByteArray) : IO Unit :=
  IO.FS.withFile file .writeNew fun h => do
    IO.setAccessRights file { user := { read := true, write := true } }
    h.write bs
    h.flush

private def verify (s p : ByteArray) : IO Unit := do
  unless verifySpliff s p do fail "SPLIFF transcript rejected"
  IO.println s!"verified research transcript ({p.size} bytes). Full private relation opening remains unproved."

def fixtureFile (dir : FilePath) (action : String) (args : List String) : IO Unit := do
  let name := match action.toNat? with
    | some 11 => "perp-lp"
    | some 12 => "perp-open-long"
    | some 13 => "perp-close"
    | some 14 => "perp-expire"
    | some i => if i == 0 then "" else SpliffTests.actions[i-1]?.getD ""
    | none => action
  let (pre,anchor,p,c,k) ← match args with
    | [] => pure (ByteArray.empty,emptyRoot SpliffAbi.SPLIFF_TREE_DEPTH,2000000,100,400000000)
    | [d,a,p,c,k] => do
      let some price := p.toNat? | fail "invalid price"
      let some conf := c.toNat? | fail "invalid confidence"
      let some slot := k.toNat? | fail "invalid slot"
      pure (← parseHex d (d.utf8ByteSize/2),← parse32 a,price,conf,slot)
    | _ => fail usage
  let (s,w) ← IO.ofExcept (SpliffTests.fixture name p c k pre)
  unless anchor == emptyRoot SpliffAbi.SPLIFF_TREE_DEPTH || anchor == s.anchor do fail "anchor mismatch"
  let seed := SpliffTests.seedFor s
  let start ← IO.monoMsNow
  let proof ← proveWithSeed s w seed
  IO.println s!"fixture {name}, public test keys, {(← IO.monoMsNow)-start} ms, sha256={Sha256.hex (sha256 proof)}"
  IO.FS.createDirAll dir
  for (file,bytes) in [("statement.bin",s.encode),("proof.bin",proof),("witness.bin",w.encode),("seed.bin",seed)] do
    IO.FS.writeBinFile (dir / file) bytes

def verifyElf (file : FilePath) : IO Unit := do
  let actual ← IO.FS.readBinFile file
  let expected ← IO.ofExcept Program.build
  let image ← IO.ofExcept (Sbpf.parseSbpfV3Elf actual)
  let slots ← IO.ofExcept (Sbpf.decodeSlots image.text)
  unless Sbpf.verifyCheckedCode slots image.entryPc do fail "sBPF code check failed"
  let hash := sha256 actual
  unless hash == sha256 expected && actual == expected do fail "ELF differs from the Lean program"
  IO.println s!"verified {actual.size} bytes, {slots.size} slots, sha256={Sha256.hex hash}"


structure OrderSpec where
  kind : Nat
  lower : Nat
  upper : Nat
  altLower : Nat
  altUpper : Nat
  maxConfBps : Nat
  slipBps : Nat
  locked : Nat
  minOut : Nat
  expiry : Nat
  slice : Nat
  interval : Nat
  inbox : String
  allow : String
  alternative : String
  deriving FromJson, ToJson

structure Bundle where
  version : Nat
  policy : OrderSpec
  salt : String
  opening : String
  policyCommit : String
  deriving FromJson, ToJson

structure Snapshot where
  priceE6 : Nat
  confE6 : Nat
  publishTime : Nat
  unixTimestamp : Nat
  slot : Nat
  earliestSlot : Nat
  remainingLocked : Nat
  swapIn : Nat
  swapOut : Nat
  inbox : String
  policyCommit : String
  spent : Bool
  deriving FromJson, ToJson

structure Relay where
  version : Nat
  statement : String
  proof : String
  deriving FromJson, ToJson

private def readWire {α : Type} [FromJson α] [ToJson α] (path : FilePath) : IO α := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let value : α ← IO.ofExcept (fromJson? json)
  unless toJson value == json do fail "unexpected JSON fields or encoding"
  return value

def OrderSpec.terms (p : OrderSpec) : IO Terms := do
  let t : Terms := ⟨p.kind,p.lower,p.upper,p.altLower,p.altUpper,p.maxConfBps,p.slipBps,
    p.locked,p.minOut,p.expiry,p.slice,p.interval,← parse32 p.inbox,← parse32 p.allow,← parse32 p.alternative⟩
  unless t.valid do fail "invalid private order policy"
  return t

private def deriveOpening (key : FilePath) (t : Terms) (salt : ByteArray) : IO ByteArray := do
  let k ← IO.FS.readBinFile key
  unless k.size == 32 do fail "expected a 32-byte wallet key"
  return sha256 (tag SpliffAbi.TAG_FILL_SALT ++ k ++ salt ++ sha256 t.encode)

private def commitOrder (key file dest : FilePath) : IO Unit := do
  let spec : OrderSpec ← readWire file
  let t ← spec.terms
  let salt ← IO.getRandomBytes 32
  let opening ← deriveOpening key t salt
  let b : Bundle := ⟨1,spec,Sha256.hex salt,Sha256.hex opening,Sha256.hex (t.commit opening)⟩
  writeNew dest (toJson b).pretty.toUTF8
  IO.println s!"policyCommit={b.policyCommit}"

private def readBundle (file : FilePath) : IO (Bundle × Terms) := do
  let b : Bundle ← readWire file
  let t ← b.policy.terms
  discard (parse32 b.salt)
  let opening ← parse32 b.opening
  unless b.version == 1 && b.policyCommit == Sha256.hex (t.commit opening) do
    fail "policy commitment mismatch"
  return (b,t)

private def exportMini (key file dest : FilePath) : IO Unit := do
  let (b,t) ← readBundle file
  let expected ← deriveOpening key t (← parse32 b.salt)
  unless expected == (← parse32 b.opening) do fail "wrong wallet key"
  writeNew dest (toJson b).pretty.toUTF8
  IO.println "Confidential order bundle exported. Protect the policy and opening."

private def keeperCheck (file snap : FilePath) : IO Unit := do
  let (b,t) ← readBundle file
  let s : Snapshot ← readWire snap
  if s.spent || s.policyCommit != b.policyCommit || (← parse32 s.inbox) != t.inbox then
    fail "unavailable order or incorrect binding"
  if s.publishTime > s.unixTimestamp || s.unixTimestamp ≥ 2^63 ||
      s.unixTimestamp-s.publishTime > 30 || s.priceE6 == 0 ||
      [s.swapIn,s.swapOut,s.priceE6,s.confE6,s.slot,s.earliestSlot,s.remainingLocked].any (· ≥ 2^64) then
    fail "invalid or stale snapshot"
  let some branch := [0,1,128].find? (fun i =>
    t.eligible i s.priceE6 s.confE6 s.slot s.earliestSlot s.remainingLocked s.swapIn s.swapOut)
    | fail "order predicate denied"
  let idx := Spliff.Policy.regimeIdx s.slot s.priceE6 s.confE6
  let remaining := s.remainingLocked-s.swapIn
  let next := if remaining == 0 then 0 else s.slot+t.interval
  IO.println s!"eligible branch={branch} index={idx} remaining={remaining} next_slot={next}"

private def verifyRelay (relay : Relay) : IO Unit := do
  if relay.version != 1 then fail "invalid relay version"
  let s ← parseHex relay.statement SpliffAbi.SPLIFF_STATEMENT_BYTES
  let p ← parseHex relay.proof Wire.size
  unless relay.statement == Sha256.hex s && relay.proof == Sha256.hex p do fail "noncanonical relay"
  verify s p

private def exportRelay (statement proof dest : FilePath) : IO Unit := do
  let relay : Relay := ⟨1,Sha256.hex (← IO.FS.readBinFile statement),Sha256.hex (← IO.FS.readBinFile proof)⟩
  verifyRelay relay
  writeNew dest (toJson relay).compress.toUTF8

private def benchBlock : IO Unit := do
  let data := (Array.range 64000).map fun i => Int.ofNat (i%8)
  for n in [64000,32768,0] do
    let xs := data.extract 0 n
    let mut times := #[]
    let mut checksum := 0
    for j in [:12] do
      let start ← IO.monoNanosNow
      let result := blockCommit xs (le j 32)
      let elapsed := (← IO.monoNanosNow)-start
      if j > 0 then times := times.push elapsed
      checksum := checksum + result[0]!
    IO.println s!"used={n} median_ns={(times.qsort (· < ·))[5]!} checksum={checksum}"

private def read32 (file : String) : IO ByteArray := do
  let b ← IO.FS.readBinFile file
  unless b.size == 32 do fail "expected a 32-byte file"
  return b

private def runPir (n : Nat) : IO Unit := do
  if h : n < 256 then
    let some leaf := EpochPir.sync (← IO.getRandomBytes 32) ⟨n,h⟩ | return
    IO.println s!"local epoch verified commitment {Sha256.hex leaf}"
  else fail "index must be between 0 and 255"

private def walletCheck (label : String) (pass : Bool) : IO Unit := do
  unless pass do fail s!"{label} failed"
  IO.println s!"[OK] {label}"

private def pirTest := walletCheck s!"PIR batch, private selection and depth-{SpliffAbi.SPLIFF_TREE_DEPTH} vault path"
  (EpochPir.selfTest "7c-test-epoch".toUTF8)
private def stealthTest := walletCheck "Stealth round trip, tampering and foreign key"
  (Stealth.selfTest "7c-test-key".toUTF8)
private def tachyonTest := walletCheck "Tachyon growth, rollover and gap rejection" Tachyon.selfTest

private def command (args : List String) : IO Unit := do
  match args with
  | [] | ["--help"] | ["help"] => IO.println usage
  | ["bench-block"] => benchBlock
  | ["verify-smsh",file] =>
    let b ← IO.FS.readBinFile file
    let some dag := Cone.decodeMatcher b | fail "invalid program header, row layout, term or norm"
    IO.println s!"rows={dag.size} terms={Cone.edgeCount dag} sha256={Sha256.hex (sha256 b)}"
  | ["emit-spliff-artifacts",dir] => Spliff.emitArtifacts dir
  | ["keygen",dest] => writeNew dest (← IO.getRandomBytes 32)
  | ["pir-sync"] => runPir 173
  | ["pir-sync",idx] =>
    let some n := idx.toNat? | fail "invalid index"
    runPir n
  | ["pir-sync",idx,anchor,epoch] =>
    let some n := idx.toNat? | fail "invalid index"
    if h : n < 256 then
      let root ← read32 anchor
      let raw ← IO.FS.readBinFile epoch
      let size := EpochPir.shardSize
      unless raw.size == 256 * size do return
      let db := (Array.range 256).map fun j => raw.extract (j*size) ((j+1)*size)
      let some leaf := EpochPir.syncDatabase (← IO.getRandomBytes 32) root db ⟨n,h⟩ | return
      IO.println s!"verified commitment {Sha256.hex leaf}"
    else fail "index must be between 0 and 255"
  | ["pir-reply",epoch,request,out] =>
    let raw ← IO.FS.readBinFile epoch
    let size := EpochPir.shardSize
    unless raw.size == 256 * size do fail "invalid epoch"
    let db := (Array.range 256).map fun j => raw.extract (j*size) ((j+1)*size)
    let some reply := EpochPir.serveFrame db (← IO.FS.readBinFile request) |
      fail "invalid query"
    writeNew out reply
  | ["pir-self-test"] => pirTest
  | ["tachyon-self-test"] => tachyonTest
  | ["stealth-self-test"] => stealthTest
  | ["stealth-address",key,dfile,out] =>
    let d ← IO.FS.readBinFile dfile
    unless Stealth.validDiversifier d do fail "expected a 16-byte diversifier"
    writeNew out (Stealth.address (Stealth.master (← read32 key)) (Stealth.unpackD d)).bytes
  | ["stealth-seal",addr,secret,out] =>
    let some a := Stealth.Address.parse (← IO.FS.readBinFile addr) | fail "invalid address"
    writeNew out (Stealth.encapsulate a (Stealth.unpackBits (← read32 secret))).bytes
  | ["stealth-open",key,ct,out,dfile] =>
    let sk := Stealth.master (← read32 key)
    let some c := Stealth.Ciphertext.parse (← IO.FS.readBinFile ct) | fail "delivery rejected"
    let some (m,d) := Stealth.decapsulate sk c | fail "delivery rejected"
    writeNew out (Stealth.packBits m)
    writeNew dfile (Stealth.packD d)
  | ["inbox-seal",key,ctx,msg,dest] =>
    let some out := Inbox.sealMemo (← IO.FS.readBinFile key) (← IO.getRandomBytes 12)
      (← IO.FS.readBinFile ctx) (← IO.FS.readBinFile msg)
      | fail "expected 32-byte delivery key, 128-byte context and 20-byte message"
    writeNew dest out
  | ["inbox-open",key,ctx,envelope,dest] =>
    let some msg := Inbox.openMemo (← IO.FS.readBinFile key)
      (← IO.FS.readBinFile ctx) (← IO.FS.readBinFile envelope)
      | fail "invalid or unauthenticated inbox memo"
    writeNew dest msg
  | ["prove-spliff",file,statement,dest] =>
    let some w := Witness.decode (← IO.FS.readBinFile file) | fail "invalid witness encoding"
    let some s := SpliffStatement.decode (← IO.FS.readBinFile statement) | fail "invalid statement"
    writeNew dest (← proveSpliff s w)
  | ["verify-spliff",statement,file] => verify (← IO.FS.readBinFile statement) (← IO.FS.readBinFile file)
  | ["fixture-spliff",dir] => fixtureFile dir "limit" []
  | "fixture-spliff"::dir::action::rest => fixtureFile dir action rest
  | ["commit-order",key,spec,dest] => commitOrder key spec dest
  | ["export-minismash",key,file,dest] => exportMini key file dest
  | ["keeper-check",file,snapshot] => keeperCheck file snapshot
  | ["export-proof-relay",s,p,dest] => exportRelay s p dest
  | ["verify-proof-relay",file] => verifyRelay (← readWire file)
  | ["verify-elf",file] => verifyElf file
  | ["self-test"] =>
    SpliffTests.selfTest
    pirTest
    tachyonTest
    stealthTest
  | _ => fail usage

end Smashies.Cli

def main (args : List String) : IO UInt32 := do
  try
    Smashies.Cli.command args
    return 0
  catch e =>
    IO.eprintln s!"smashies-cli error — {e}"
    return 1
