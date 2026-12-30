-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Vm.Sbpf

/-! Client-only, fixed-size ChaCha20-Poly1305 memo (RFC 8439 §2.8).
The sender and recipient share a separate 32-byte delivery key. The program
commits the envelope as opaque bytes. It cannot authenticate it for them.
The associated data is program, vault, recipient hash and origin (the
order key, or the note key for a direct payment). The reference Nat-based
Poly1305 is intended for interoperability tests, with no timing guarantee. -/
namespace Smashies.Inbox
open Sbpf

private def rot (x n : UInt32) := (x <<< n) ||| (x >>> (32-n))

private def quarter (v : Array UInt32) (a b c d : Nat) : Array UInt32 :=
  let x := v[a]! + v[b]!
  let w := rot (v[d]! ^^^ x) 16
  let z := v[c]! + w
  let y := rot (v[b]! ^^^ z) 12
  let x := x + y
  let w := rot (w ^^^ x) 8
  let z := z + w
  let y := rot (y ^^^ z) 7
  (((v.set! a x).set! b y).set! c z).set! d w

private def block (key nonce : ByteArray) (counter : UInt32) : ByteArray := Id.run do
  let init := #[0x61707865,0x3320646e,0x79622d32,0x6b206574] ++
    (Array.range 8).map (fun i => readU32LE key (4*i)) ++ #[counter] ++
    (Array.range 3).map (fun i => readU32LE nonce (4*i))
  let mut v := init
  for _ in [:10] do
    for j in [:4] do v := quarter v j (4+j) (8+j) (12+j)
    for j in [:4] do v := quarter v j (4+(j+1)%4) (8+(j+2)%4) (12+(j+3)%4)
  let mut out := ByteArray.empty
  for i in [:16] do out := pushU32LE out (init[i]! + v[i]!)
  return out

private def le128 (b : ByteArray) (i : Nat) :=
  (readU64LE b i).toNat + (readU64LE b (i+8)).toNat * 2^64

private def pad (x : ByteArray) := padZeroBytes ((16 - x.size%16)%16) x

private def tag (key nonce ctx cipher : ByteArray) : ByteArray := Id.run do
  let k := block key nonce 0
  let r := le128 k 0 &&& 0x0ffffffc0ffffffc0ffffffc0fffffff
  let aad := "smashies/inbox/v1".toUTF8 ++ ctx
  let data := pushU64LE (pushU64LE (pad aad ++ pad cipher) aad.size.toUInt64) cipher.size.toUInt64
  let mut acc := 0
  for j in [:data.size/16] do
    acc := ((acc + le128 data (16*j) + 2^128) * r) % (2^130-5)
  let z := acc + le128 k 16
  return pushU64LE (pushU64LE ByteArray.empty z.toUInt64) (z >>> 64).toUInt64

private def crypt (key nonce message : ByteArray) : ByteArray :=
  let stream := block key nonce 1
  ByteArray.mk <| (Array.range 20).map fun j => message[j]! ^^^ stream[j]!

def sealMemo (key nonce ctx message : ByteArray) : Option ByteArray := do
  guard (key.size == 32 && nonce.size == 12 && ctx.size == 128 && message.size == 20)
  let cipher := crypt key nonce message
  return nonce ++ cipher ++ tag key nonce ctx cipher

def openMemo (key ctx envelope : ByteArray) : Option ByteArray := do
  guard (key.size == 32 && ctx.size == 128 && envelope.size == 48)
  let nonce := envelope.extract 0 12
  let cipher := envelope.extract 12 32
  let expected := tag key nonce ctx cipher
  let mut diff : UInt8 := 0
  for i in [:16] do diff := diff ||| (expected[i]! ^^^ envelope[32+i]!)
  guard (diff == 0)
  return crypt key nonce cipher

/-- Independent ChaCha20Poly1305 test vector. Each input counts up from
zero, except for the domain string prepended to the associated data. -/
def checkVector : Bool := Id.run do
  let bytes := fun n => ByteArray.mk ((Array.range n).map Nat.toUInt8)
  let expected := bytes 12 ++ ByteArray.mk #[137,250,10,3,45,18,163,71,191,138,53,248,148,16,
    0,108,217,97,160,244,118,29,237,13,199,177,6,190,118,243,145,64,71,113,172,252]
  return sealMemo (bytes 32) (bytes 12) (bytes 128) (bytes 20) == some expected &&
    openMemo (bytes 32) (bytes 128) expected == some (bytes 20) &&
    (openMemo (bytes 32) (bytes 128) (expected.set! 13 0)).isNone

end Smashies.Inbox
