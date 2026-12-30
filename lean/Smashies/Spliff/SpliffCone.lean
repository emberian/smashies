-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffField
import PositiveConeGram.TopLevel

/-! An affine row is either an identity or a list of signed terms. A carry
is a committed W coordinate. Its parity is a virtual V coordinate. -/
namespace Smashies.Spliff.Cone
open SpliffAbi PositiveConeGram.Gates

abbrev Terms := List (Nat × Int)
abbrev Dag := Array Terms
abbrev Build := StateM Dag
abbrev Word := Array Nat
def unitWire := 65535
def noWire := 65536

def input : Build Nat := fun d => (d.size, d.push [])

def inputs (n : Nat) : Build Word := do
  let mut xs := Array.emptyWithCapacity n
  for _ in [:n] do xs := xs.push (← input)
  return xs

private def plus (xs : List Nat) : Terms := (xs.filter (· != noWire)).map (·,1)

private def gate (ts : Terms) : Build (Nat × Nat) := fun d =>
  let i := d.size
  ((i,SPLIFF_M+i), d.push ((i,-2)::ts))

private def wide (xs : List Nat) : Build (Nat × Nat × Nat) := do
  let l ← input
  let h := l+1
  modify (·.push ((h,-4)::(l,-2)::plus xs))
  return (l,h,SPLIFF_M+h)

private def sigma (w : Word) (a b c : Nat) (shift := false) : Build Word := do
  let mut out := Array.emptyWithCapacity 32
  for i in [:32] do
    let z := if shift && i+c ≥ 32 then noWire else w[(i+c)%32]!
    let (_,r) ← gate (plus [w[(i+a)%32]!,w[(i+b)%32]!,z])
    out := out.push r
  return out

private def addWords (x y : Word) : Build Word := do
  let mut out := Array.emptyWithCapacity x.size
  let mut carry := noWire
  for i in [:x.size] do
    let (q,r) ← gate (plus [x[i]!,y[i]!,carry])
    carry := q
    out := out.push r
  return out

private def wideWord (xs : Nat → List Nat) : Build Word := do
  let mut out := Array.emptyWithCapacity 32
  let mut l := noWire
  let mut h := noWire
  let mut prev := noWire
  for i in [:32] do
    let (p,q,r) ← wide (l::prev::xs i)
    prev := h
    h := q
    l := p
    out := out.push r
  return out

/-- One FIPS 180-4 compression. The low and high carries of a wide row
    feed positions i+1 and i+2 respectively. -/
def compression : Build Word := do
  let mut iv := #[]
  for _ in [:8] do iv := iv.push (← inputs 32)
  let mut w := #[]
  for _ in [:16] do w := w.push (← inputs 32)
  for j in [16:64] do
    let s ← sigma w[j-15]! 7 18 3 true
    let t ← sigma w[j-2]! 17 19 10 true
    let u ← wideWord fun i => [w[j-16]![i]!,s[i]!,w[j-7]![i]!,t[i]!]
    w := w.push u
  let mut v := iv
  for j in [:64] do
    let a := v[0]!
    let e := v[4]!
    let s ← sigma a 2 13 22
    let t ← sigma e 6 11 25
    let mut ch := #[]
    let mut maj := #[]
    for i in [:32] do
      let (f,_) ← gate (plus [e[i]!,v[5]![i]!])
      let (g,_) ← gate [(unitWire,1),(e[i]!,-1),(v[6]![i]!,1)]
      ch := ch.push (f,g)
      let (m,_) ← gate (plus [a[i]!,v[1]![i]!,v[2]![i]!])
      maj := maj.push m
    -- The two terms of Choose are mutually exclusive.
    let t1 ← wideWord fun i =>
      let k := if (Sha256.constants[j]! >>> i.toUInt32) &&& 1 == 1 then unitWire else noWire
      [v[7]![i]!,t[i]!,ch[i]!.1,ch[i]!.2,k,w[j]![i]!]
    let nextE ← addWords v[3]! t1
    let nextA ← wideWord fun i => [t1[i]!,s[i]!,maj[i]!]
    v := #[nextA,a,v[1]!,v[2]!,nextE,e,v[5]!,v[6]!]
  let mut out := #[]
  for i in [:8] do
    for wire in ← addWords v[i]! iv[i]! do out := out.push wire
  return out

/-- Sixteen schoolbook steps. Concatenate four lanes to multiply u64 by u64.
    At each step the low bit of acc + bit*y is emitted, the rest becomes acc. -/
private def mulTile : Build Word := do
  let xs ← inputs 16
  let y ← inputs 64
  let mut acc ← inputs 64
  let mut out := #[]
  for x in xs do
    let mut high := noWire
    let mut next := #[]
    for j in [:64] do
      let (p,_) ← gate (plus [x,y[j]!])
      let (q,r) ← gate (plus [p,acc[j]!,high])
      high := q
      if j == 0 then out := out.push r else next := next.push r
    acc := next.push high
  return out ++ acc

/-- Multiplex an arbitrary private 256-bit table by its eight little-endian address bits. -/
private def lookup : Build Nat := do
  let addr ← inputs 8
  let mut xs ← inputs 256
  for s in addr do
    let mut next := #[]
    for i in [:xs.size/2] do
      let (a,_) ← gate [(unitWire,1),(s,-1),(xs[2*i]!,1)]
      let (b,_) ← gate (plus [s,xs[2*i+1]!])
      let (_,r) ← gate (plus [a,b])
      next := next.push r
    xs := next
  return xs[0]!

structure Ports where
  digest : Word
  product : Word
  selected : Nat
  sums : Array Word

def template : Ports × Dag := Id.run do
  let build : Build Ports := do
    let digest ← compression
    let product ← mulTile
    let selected ← lookup
    let mut sums := #[]
    for _ in [:9] do
      let x ← inputs 66
      let y ← inputs 66
      sums := sums.push (← addWords x y)
    let n := (← get).size
    discard (inputs (SPLIFF_M-n))
    return ⟨digest,product,selected,sums⟩
  return build.run #[]

def dag : Dag := template.2

/-- Absolute offsets, including the sentinel at the end of the last row. -/
def tableEnd (m : Nat) := 8 + 4*(m+1)
def header (m : Nat) := "SMSH".toUTF8 ++ le 0 2 ++ le m 2

def indexStep (s : ByteArray × Nat) (row : Terms) : ByteArray × Nat :=
  (putLE s.1 s.2 4, s.2 + 1 + 3*row.length)

def indexedHeader (d : Dag) : ByteArray :=
  let (index, stop) := d.foldl indexStep (header d.size, tableEnd d.size)
  putLE index stop 4

def encode (d : Dag) : ByteArray := Id.run do
  let mut out := indexedHeader d
  for row in d do
    out := out.push row.length.toUInt8
    for (i,a) in row do
      out := (putLE out i 2).push (a%256).toNat.toUInt8
  return out

def wellScoped (d : Dag) : Bool := Id.run do
  if d.size != SPLIFF_M then return false
  for i in [:d.size] do
    let mut l := 0
    for (k,a) in d[i]! do
      if !(k < SPLIFF_M+i || k == unitWire) || !(a == -4 || a == -2 || a == -1 || a == 1) then return false
      l := l + a.natAbs
    if l > SPLIFF_MAX_CONE_L1 then return false
  return true

def edgeCount (d : Dag) := d.foldl (fun n row => n+row.length) 0

/-- For each nonidentity row, compute honest carries from the available
    inputs. The wide gate fills the previous low-carry slot as well. -/
def trace (d : Dag) (raw : Array Int) : Array Int × Array Int := Id.run do
  let mut w := raw
  let mut v := Array.emptyWithCapacity d.size
  for i in [:d.size] do
    match d[i]! with
    | [] => v := v.push w[i]!
    | (_,a)::ts =>
      let terms := if a == -4 then ts.tail else ts
      let mut s := 0
      for (j,b) in terms do
        let x := if j == unitWire then 1 else if j < SPLIFF_M then w[j]! else v[j-SPLIFF_M]!
        s := s + b*x
      if a == -4 then
        w := w.set! (i-1) (s / 2 % 2)
        v := v.set! (i-1) (s / 2 % 2)
      w := w.set! i (s / (-a))
      v := v.push (s % 2)
  return (w,v)

def evaluate (d : Dag) (w : Array Int) (one : Int := 1) : Array Int := Id.run do
  let mut v := Array.emptyWithCapacity d.size
  for i in [:d.size] do
    let mut s := if d[i]!.isEmpty then w[i]! else 0
    for (j,b) in d[i]! do
      let x := if j == unitWire then one else if j < SPLIFF_M then w[j]! else v[j-SPLIFF_M]!
      s := s + b*x
    v := v.push s
  return v

/-- Reverse-mode accumulation includes the affine constant. -/
def adjoint (d : Dag) (weights : Array Fp3) : Array Fp3 × Fp3 := Id.run do
  let mut w := Array.replicate SPLIFF_M Fp3.zero
  let mut v := weights
  let mut c := Fp3.zero
  for k in [:d.size] do
    let i := d.size-1-k
    let r := v[i]!
    if d[i]!.isEmpty then w := w.set! i (w[i]! + r)
    for (j,a) in d[i]! do
      let t := r.scaleInt a
      if j == unitWire then c := c + t
      else if j < SPLIFF_M then w := w.set! j (w[j]! + t)
      else v := v.set! (j-SPLIFF_M) (v[j-SPLIFF_M]! + t)
  return (w,c)

/-- Local semantics used by both the schedule and the compression rounds. -/
theorem carry_sound (s l h : Int) (hs : 0 ≤ s ∧ s ≤ 7)
    (hz : boolDefect (s-2*l-4*h) + boolDefect l = 0) :
    l = (s/2)%2 ∧ h = s/4 ∧ s-2*l-4*h = s%2 := by
  have t := (five_input_skip_adder_two_row_iff s l h hs).mp hz
  exact ⟨t.2.2.2.2.2.1, t.2.2.2.2.2.2, t.2.2.2.2.1⟩

end Smashies.Spliff.Cone
