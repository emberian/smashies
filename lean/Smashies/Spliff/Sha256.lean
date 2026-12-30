-- SPDX-License-Identifier: AGPL-3.0-only
/- FIPS 180-4 sections 5.1.1, 5.3.3 and 6.2. All arithmetic here wraps at 32 bits. -/
namespace Smashies
namespace Sha256

def initial : Array UInt32 := #[
  0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]

def constants : Array UInt32 := #[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]

@[inline] private def rot (x n : UInt32) := (x >>> n) ||| (x <<< (32-n))

private def compress (s : Array UInt32) (msg : ByteArray) (pos : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.emptyWithCapacity 64
  for j in [:16] do
    let i := pos + j*4
    w := w.push ((msg[i]!.toUInt32 <<< 24) ||| (msg[i+1]!.toUInt32 <<< 16) |||
      (msg[i+2]!.toUInt32 <<< 8) ||| msg[i+3]!.toUInt32)
  for i in [16:64] do
    let x := w[i-15]!
    let y := w[i-2]!
    w := w.push (w[i-16]! + (rot x 7 ^^^ rot x 18 ^^^ (x >>> 3)) +
      w[i-7]! + (rot y 17 ^^^ rot y 19 ^^^ (y >>> 10)))
  let mut a := s[0]!
  let mut b := s[1]!
  let mut c := s[2]!
  let mut d := s[3]!
  let mut e := s[4]!
  let mut f := s[5]!
  let mut g := s[6]!
  let mut h := s[7]!
  for i in [:64] do
    let t := h + (rot e 6 ^^^ rot e 11 ^^^ rot e 25) +
      (g ^^^ (e &&& (f ^^^ g))) + constants[i]! + w[i]!
    let u := (rot a 2 ^^^ rot a 13 ^^^ rot a 22) + ((a &&& b) ^^^ ((a ^^^ b) &&& c))
    h := g
    g := f
    f := e
    e := d + t
    d := c
    c := b
    b := a
    a := t + u
  return #[s[0]!+a,s[1]!+b,s[2]!+c,s[3]!+d,s[4]!+e,s[5]!+f,s[6]!+g,s[7]!+h]

def hex (bs : ByteArray) : String := Id.run do
  let digits := "0123456789abcdef".toUTF8
  let mut out := ""
  for b in bs do
    out := out.push (Char.ofNat digits[b.toNat / 16]!.toNat)
    out := out.push (Char.ofNat digits[b.toNat % 16]!.toNat)
  return out
end Sha256

private def Sha256.finalState (msg : ByteArray) : Array UInt32 := Id.run do
  let bits := msg.size.toUInt64 * 8
  let pad := (119 - msg.size % 64) % 64
  let mut data := msg.push 128
  for _ in [:pad] do data := data.push 0
  for i in [:8] do data := data.push (bits >>> (56 - i.toUInt64 * 8)).toUInt8
  let mut state := Sha256.initial
  for i in [:data.size / 64] do state := Sha256.compress state data (64*i)
  return state

def sha256 (msg : ByteArray) : ByteArray :=
  let state := Sha256.finalState msg
  ByteArray.mk <| Array.ofFn fun i : Fin 32 =>
    (state[i.val / 4]! >>> (24 - (i.val % 4).toUInt32 * 8)).toUInt8

@[simp] theorem sha256_size (msg : ByteArray) : (sha256 msg).size = 32 := by
  simp [sha256, ByteArray.size]

/-- NIST SHA-256 examples including the two-block padding boundary. -/
def Sha256.knownAnswers : Bool :=
  [("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
   ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
   ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")].all
    fun (m,h) => hex (sha256 m.toUTF8) == h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem sha256_kat_abc : sha256 "abc".toUTF8 = ByteArray.mk #[
    0xba,0x78,0x16,0xbf,0x8f,0x01,0xcf,0xea,0x41,0x41,0x40,0xde,0x5d,0xae,0x22,0x23,
    0xb0,0x03,0x61,0xa3,0x96,0x17,0x7a,0x9c,0xb4,0x10,0xff,0x61,0xf2,0x00,0x15,0xad] := by
  decide +kernel

end Smashies
