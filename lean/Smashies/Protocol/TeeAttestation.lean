-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Protocol.DiversifiedStealth
import Smashies.Guest.Layout

/-! Off-chain quote decoding and the release decision. The authentication
function must validate the indicated signed bytes, certificates, endorsement
extensions and (on TDX) the quoting enclave identity. A nonce comes from
the relying party. Report data alone cannot prove possession of a secret. -/
namespace Smashies.TeeAttestation
open Spliff SpliffAbi Layout

structure Policy where
  nowMs : Nat
  maxAgeMs : Nat
  skewMs : Nat
  snpFloor : Vector UInt8 4
  tdFloor : Vector UInt8 16

structure Node where
  platform : Nat
  measurement : ByteArray
  binding : ByteArray
  endpoint : ByteArray

def registry (b : ByteArray) : Option Node := do
  guard (b.size == KEEPER_NODE_LEN)
  guard (getLE b 0 8 == MAGIC_KEEPER_NODE.toNat && getLE b K_STATUS 8 == 1 &&
    getLE b K_BONDED 8 >= MIN_KEEPER_BOND_DREGG && getLE b K_MIN_PARK 8 > 0)
  return ⟨getLE b K_PLATFORM 8, b.extract K_MEASUREMENT K_BINDING,
    b.extract K_BINDING K_ENDPOINT, b.extract K_ENDPOINT K_STATUS⟩

inductive Evidence where
  | snp (policy guestSvn : Nat) (signed signature chip reported : ByteArray)
  | nitro (signed signature leaf : ByteArray) (bundle : Array ByteArray)
  | tdx (attributes : Nat) (signed signature key qe qeSig auth pck rtmrs : ByteArray)

structure Quote where
  evidence : Evidence
  image : ByteArray
  binding : ByteArray
  nonce : ByteArray

def Evidence.platform : Evidence → Nat
  | .snp .. => 1
  | .nitro .. => 2
  | .tdx .. => 3

private def nonzero (b : ByteArray) := b.data.toList.any (· != 0)
private def reverseBytes (b : ByteArray) := ByteArray.mk b.data.reverse

def Policy.sufficient (p : Policy) (snp : Bool) (i : Nat) (level : UInt8) : Prop :=
  if snp then p.snpFloor.toArray[i]! ≤ level else p.tdFloor.toArray[i]! ≤ level

instance (p : Policy) (s : Bool) (i : Nat) (v : UInt8) : Decidable (p.sufficient s i v) := by
  unfold Policy.sufficient
  split <;> infer_instance

def Policy.fresh (p : Policy) (ts : Nat) : Prop :=
  ts > 0 ∧ ts + p.maxAgeMs ≥ p.nowMs ∧ ts ≤ p.nowMs + p.skewMs

instance (p : Policy) (ts : Nat) : Decidable (p.fresh ts) := by
  unfold Policy.fresh
  infer_instance

def sevSnp (p : Policy) (b : ByteArray) : Option Quote := do
  guard (b.size == 1184)
  guard (getLE b 0 4 >= 2 && getLE b 48 4 == 0 && getLE b 52 4 == 1 &&
    (getLE b 72 4 &&& 0x1c) == 0)
  for i in [:4] do
    let k := #[0,1,6,7][i]!
    guard (p.sufficient true i b[56+k]! ∧ p.sufficient true i b[384+k]!)
  -- Each scalar occupies a zero-extended 72-byte little-endian slot.
  guard (!nonzero (b.extract 720 744) && !nonzero (b.extract 792 1184))
  let signature := reverseBytes (b.extract 672 720) ++ reverseBytes (b.extract 744 792)
  return ⟨.snp (getLE b 8 8) (getLE b 4 4) (b.extract 0 672) signature
    (b.extract 416 480) (b.extract 384 392), b.extract 144 192, b.extract 80 112, b.extract 112 144⟩

def tdxV4 (p : Policy) (b : ByteArray) : Option Quote := do
  guard (1226 < b.size && b.size <= 65536)
  guard (getLE b 0 2 == 4 && getLE b 2 2 == 2 && getLE b 4 4 == 129 &&
    (b.extract 12 28).data == #[147,154,114,51,247,156,76,169,148,10,13,179,149,127,6,7])
  for i in [:16] do guard (p.sufficient false i b[48+i]!)
  guard (getLE b 632 4 + 636 == b.size && getLE b 764 2 == 6 && getLE b 766 4 + 770 == b.size)
  let endAuth := 1220 + getLE b 1218 2
  guard (endAuth + 6 < b.size)
  guard (getLE b endAuth 2 == 5 && endAuth + 6 + getLE b (endAuth+2) 4 == b.size)
  let key := b.extract 700 764
  let auth := b.extract 1220 endAuth
  guard (b.extract 1090 1122 == sha256 (key ++ auth) && !nonzero (b.extract 1122 1154))
  return ⟨.tdx (getLE b 168 8) (b.extract 0 632) (b.extract 636 700) key
    (b.extract 770 1154) (b.extract 1154 1218) auth (b.extract (endAuth+6) b.size)
    (b.extract 376 568), b.extract 184 232, b.extract 568 600, b.extract 600 632⟩

namespace Cbor

inductive Key where
  | num (n : Nat)
  | text (s : String)
  deriving BEq

inductive Item where
  | num (n : Nat)
  | text (s : String)
  | bytes (b : ByteArray)
  | arr (a : Array Item)
  | obj (a : Array (Key × Item))
  | null

private def header (b : ByteArray) (i : Nat) : Option (Nat × Nat × Nat) := do
  let h := (← b[i]?).toNat
  let a := h % 32
  if a < 24 then return (h/32,a,i+1)
  guard (a <= 27)
  let w := 2^(a-24)
  guard (i+1+w <= b.size)
  let mut n := 0
  for j in [:w] do n := 256*n + b[i+1+j]!.toNat
  guard (n >= (if w == 1 then 24 else 2^(4*w)))
  return (h/32,n,i+1+w)

/-- Bounded, definite-length subset used by the attestation document.
Unique map keys, shortest arguments and full consumption. Preserve the
original payload order when reconstructing the signed message. -/
def read (b : ByteArray) : Nat → Nat → Option (Item × Nat)
  | 0, _ => none
  | fuel+1, pos => do
    let (major,n,i) ← header b pos
    match major with
    | 0 => return (.num n,i)
    | 2 | 3 =>
      guard (i+n <= b.size)
      let v := b.extract i (i+n)
      if major == 2 then return (.bytes v,i+n)
      return (.text (← String.fromUTF8? v),i+n)
    | 4 =>
      guard (n <= 32)
      let mut a := #[]
      let mut j := i
      for _ in [:n] do
        let (v,k) ← read b fuel j
        a := a.push v
        j := k
      return (.arr a,j)
    | 5 =>
      guard (n <= 32)
      let mut a : Array (Key × Item) := #[]
      let mut j := i
      for _ in [:n] do
        let (key,k) ← read b fuel j
        let key ← match key with
          | .num x => some (Key.num x)
          | .text s => some (.text s)
          | _ => none
        guard (!a.any (·.1 == key))
        let (v,l) ← read b fuel k
        a := a.push (key,v)
        j := l
      return (.obj a,j)
    | 7 => guard (n == 22); return (.null,i)
    | _ => none

def sameKey (x y : Key) : Prop :=
  match x, y with
  | .num a, .num b => a = b
  | .text a, .text b => a = b
  | _, _ => False

theorem key_equality (x y : Key) : (x == y) = true ↔ sameKey x y := by
  cases x <;> cases y
  · rename_i a b
    change (a == b) = true ↔ a = b
    exact beq_iff_eq
  · exact ⟨fun h => Bool.noConfusion h, False.elim⟩
  · exact ⟨fun h => Bool.noConfusion h, False.elim⟩
  · rename_i a b
    change (a == b) = true ↔ a = b
    exact beq_iff_eq

def get (a : Array (Key × Item)) (k : Key) : Option Item :=
  (a.find? (·.1 == k)).map Prod.snd

def bstr (b : ByteArray) : ByteArray :=
  let n := b.size
  (if n < 24 then tag (64+n).toUInt8 else if n < 256 then tag 88 ++ tag n.toUInt8
   else tag 89 ++ tag (n / 256).toUInt8 ++ tag n.toUInt8) ++ b

end Cbor

def coseStart (b : ByteArray) := if b[0]? == some 210 then 1 else 0

def nitro (p : Policy) (b : ByteArray) : Option Quote := do
  guard (b.size <= 65536)
  let (.arr parts,endPos) ← Cbor.read b 4 (coseStart b) | none
  guard (endPos == b.size)
  let [.bytes protectedBytes, .obj headers, .bytes payload, .bytes signature] := parts.toList | none
  guard (protectedBytes.data == #[161,1,56,34] && headers.isEmpty && signature.size == 96)
  let (.obj doc,stop) ← Cbor.read payload 4 0 | none
  guard (stop == payload.size)
  let field := fun s => Cbor.get doc (.text s)
  let .text name ← field "module_id" | none
  let .text digest ← field "digest" | none
  let .num ts ← field "timestamp" | none
  guard (!name.isEmpty && digest == "SHA384")
  guard (p.fresh ts)
  let .obj pcrs ← field "pcrs" | none
  for (k,v) in pcrs do
    let .num index := k | none
    let .bytes bytes := v | none
    guard (index < 32 && bytes.size == 48)
  let .bytes image ← Cbor.get pcrs (.num 0) | none
  let .bytes kernel ← Cbor.get pcrs (.num 1) | none
  let .bytes app ← Cbor.get pcrs (.num 2) | none
  guard (nonzero kernel && nonzero app)
  let .bytes data ← field "user_data" | none
  guard (data.size == 64)
  let .bytes leaf ← field "certificate" | none
  let .arr certs ← field "cabundle" | none
  guard (!certs.isEmpty && certs.size <= 7 && !leaf.isEmpty)
  let mut chain := #[]
  for cert in certs do
    let .bytes c := cert | none
    guard (!c.isEmpty)
    chain := chain.push c
  let signed := frame #[⟨#[132,106]⟩,"Signature1".toUTF8,Cbor.bstr protectedBytes,tag 64,Cbor.bstr payload]
  return ⟨.nitro signed signature leaf chain,image,data.extract 0 32,data.extract 32 64⟩

def parse (p : Policy) (node : Node) (raw : ByteArray) : Option Quote :=
  match node.platform with
  | 1 => sevSnp p raw
  | 2 => nitro p raw
  | 3 => tdxV4 p raw
  | _ => none

theorem platform_dispatch (p : Policy) (m b e raw : ByteArray) :
    parse p ⟨1,m,b,e⟩ raw = sevSnp p raw ∧ parse p ⟨2,m,b,e⟩ raw = nitro p raw ∧
    parse p ⟨3,m,b,e⟩ raw = tdxV4 p raw := ⟨rfl,rfl,rfl⟩

set_option maxRecDepth 4096 in
theorem cose_headers :
    coseStart ⟨#[210,132]⟩ = 1 ∧ coseStart ⟨#[132]⟩ = 0 ∧
    (Cbor.bstr ⟨#[161,1,56,34]⟩).data = #[68,161,1,56,34] ∧
    Cbor.bstr ⟨Array.replicate 24 0⟩ = tag 88 ++ tag 24 ++ ⟨Array.replicate 24 0⟩ ∧
    Cbor.bstr ⟨Array.replicate 256 0⟩ = tag 89 ++ ⟨#[1,0]⟩ ++ ⟨Array.replicate 256 0⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem lookup_first_pcr (a b : ByteArray) :
    Cbor.get #[(.num 1,.bytes b),(.num 0,.bytes a)] (.num 0) = some (.bytes a) := by rfl

/-- Each validator returns the DER root SubjectPublicKeyInfo only after
checking the path, endorsement policy and signatures. The relying party
chooses the trusted pins separately. -/
structure Validators where
  snp : Nat → ByteArray → ByteArray → ByteArray → ByteArray → Option ByteArray
  nitro : ByteArray → ByteArray → ByteArray → Array ByteArray → Option ByteArray
  tdx : ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → Option ByteArray

def Evidence.pins : Evidence → List String
  | .snp .. => ["9f056bee44377e29308cb5ffa895bdfb62d18881fa6bed8d6f075b0204089cb9",
                "429a69c9422aa258ee4d8db5fcda9c6470ef15f8cd5a9cebd6cbc7d90b863831"]
  | .nitro .. => ["f2caf5ecc6190b4a8399b78bc58a2bbcd0382375db8a1bfd78a82743874fd225"]
  | .tdx .. => ["a0af031289f5d5d4132f9186068a7fc13628633ba235777472e29b6b6c67a49e"]

def validatedRoot (v : Validators) : Evidence → Option ByteArray
  | .snp _ svn msg sig chip tcb => v.snp svn msg sig chip tcb
  | .nitro msg sig leaf chain => v.nitro msg sig leaf chain
  | .tdx _ msg sig key qe qeSig extra pck regs => v.tdx msg sig key qe qeSig extra pck regs

def authenticate (v : Validators) (ev : Evidence) :=
  (validatedRoot v ev).any fun key => ev.pins.contains (Sha256.hex (sha256 key))

def Authenticated (v : Validators) (ev : Evidence) : Prop :=
  ∃ key, Sha256.hex (sha256 key) ∈ ev.pins ∧
    match ev with
    | .snp _ svn msg sig chip tcb => v.snp svn msg sig chip tcb = some key
    | .nitro msg sig leaf chain => v.nitro msg sig leaf chain = some key
    | .tdx _ msg sig key' qe qeSig extra pck regs => v.tdx msg sig key' qe qeSig extra pck regs = some key

theorem authenticated_evidence (v : Validators) (ev : Evidence) :
    authenticate v ev = true ↔ Authenticated v ev := by
  cases ev <;> simp [authenticate,validatedRoot,Authenticated,Option.any_eq_true, and_comm]

def safe (q : Quote) : Bool :=
  match q.evidence with
  | .snp bits .. => (bits &&& (1 <<< 19)) == 0 && (bits &&& (1 <<< 18)) == 0
  | .nitro .. => nonzero q.image
  | .tdx bits .. => (bits &&& 1) == 0 && (bits &&& (1 <<< 28)) != 0

def preimage (platform : Nat) (image addr : ByteArray) :=
  (tag TAG_TEE_ATTEST ++ le platform 8 ++ image) ++ addr

def authorize (v : Validators) (n : Node) (addr endpoint challenge : ByteArray)
    (q : Quote) : Bool :=
  safe q && q.evidence.platform == n.platform && q.image == n.measurement &&
    q.binding == n.binding && q.binding == sha256 (preimage n.platform n.measurement addr) &&
    q.nonce == challenge && challenge.size == 32 && nonzero challenge &&
    n.measurement.size == 48 && nonzero n.measurement && n.endpoint == sha256 endpoint &&
    (Stealth.Address.parse addr).isSome && authenticate v q.evidence

def verify (v : Validators) (p : Policy) (n : Node)
    (addr endpoint challenge raw : ByteArray) : Option Quote :=
  (parse p n raw).filter (authorize v n addr endpoint challenge)

variable {auth : Validators} {n : Node} {a e c : ByteArray} {q : Quote}

theorem sev_snp_debug_or_migratable_always_rejected {bits svn : Nat} {msg sig chip tcb : ByteArray}
    (snp : q.evidence = .snp bits svn msg sig chip tcb)
    (bad : bits &&& (1 <<< 19) ≠ 0 ∨ bits &&& (1 <<< 18) ≠ 0) :
    authorize auth n a e c q = false := by
  simp at bad
  rcases bad with h|h <;> simp [authorize,safe,snp,h]

theorem nitro_zero_pcr0_debug_always_rejected {msg sig leaf : ByteArray} {chain : Array ByteArray}
    (aws : q.evidence = .nitro msg sig leaf chain) (zero : q.image = ⟨Array.replicate 48 0⟩) :
    authorize auth n a e c q = false := by
  have h : nonzero q.image = false := by simp [zero,nonzero]
  simp [authorize,safe,aws,h]

theorem tdx_debug_or_sept_ve_always_rejected {bits : Nat}
    {msg sig key qe qeSig extra pck regs : ByteArray}
    (td : q.evidence = .tdx bits msg sig key qe qeSig extra pck regs)
    (bad : bits &&& 1 ≠ 0 ∨ bits &&& (1 <<< 28) = 0) :
    authorize auth n a e c q = false := by
  simp at bad
  rcases bad with h|h <;> simp [authorize,safe,td,h]

/-- A measured program supplies the address it encoded. No injectivity
assumption about SHA-256 is needed to locate both collision inputs. -/
theorem verified_tee_quote_authenticates_dregg_keeper_node_or_collision
    {p : Policy} {raw : ByteArray} {enclave : Stealth.Address}
    (ok : verify auth p n a e c raw = some q)
    (encoded : q.binding = sha256 (preimage q.evidence.platform q.image enclave.bytes)) :
    parse p n raw = some q ∧ Authenticated auth q.evidence ∧ safe q = true ∧
    q.evidence.platform = n.platform ∧ q.image = n.measurement ∧
    q.binding = n.binding ∧ q.nonce = c ∧ n.endpoint = sha256 e ∧
    (enclave.bytes = a ∨
      ∃ x y, x = preimage n.platform n.measurement enclave.bytes ∧
        y = preimage n.platform n.measurement a ∧ x ≠ y ∧ sha256 x = sha256 y) := by
  simp only [verify, Option.filter_eq_some_iff, authorize, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨parsed, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨mode,platform⟩,image⟩,binding⟩,hash⟩,nonce⟩,_⟩,_⟩,_⟩,_⟩,endpoint⟩,_⟩,signed⟩⟩ := ok
  refine ⟨parsed,(authenticated_evidence _ _).mp signed,mode,platform,image,binding,nonce,endpoint,?_⟩
  rw [platform,image] at encoded
  by_cases h : enclave.bytes = a
  · exact .inl h
  · exact .inr ⟨_,_,rfl,rfl,fun eq => h (Located.separate eq rfl).2,encoded.symm.trans hash⟩

end Smashies.TeeAttestation
