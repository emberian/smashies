-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Protocol.Perps
import Smashies.Spliff.SpliffCircuit

namespace Smashies.Perp
open Spliff SpliffAbi

def isAction (a : Nat) : Bool := ACT_PERP_LP ≤ a && a ≤ ACT_PERP_EXPIRE
def tailBytes := 368
def contextBytes (a : Nat) := if a == ACT_PERP_LP then 96 else 208

/-- Signed words use two's complement. All decoded values are in range by
construction. Arithmetic checks below compare *before* re-encoding. -/
def i64 (n : Int) := le (n % 2^64).toNat 8
def signed (b : ByteArray) (i : Nat) : Int :=
  let n := getLE b i 8
  if n < 2^63 then Int.ofNat n else Int.ofNat n - 2^64

structure PerpMarketState where
  lpTotal : Nat
  reservedCap : Nat
  lpSupply : Nat
  cumFundLong : Int
  cumFundShort : Int
  lastSlot : Nat
  stateSalt : ByteArray
  deriving Inhabited

structure Position where
  longSize : Nat
  shortSize : Nat
  collateral : Nat
  maxGain : Nat
  entryLongE6 : Nat
  entryShortE6 : Nat
  fundSnapLong : Int
  fundSnapShort : Int
  maturitySlot : Nat
  posSalt : ByteArray
  deriving Inhabited

def PerpMarketState.encode (m : PerpMarketState) :=
  frame #[le m.lpTotal 8, le m.reservedCap 8, le m.lpSupply 8, i64 m.cumFundLong,
    i64 m.cumFundShort, le m.lastSlot 8, m.stateSalt]

def PerpMarketState.read (b : ByteArray) (i : Nat) : PerpMarketState :=
  ⟨getLE b i 8,getLE b (i+8) 8,getLE b (i+16) 8,signed b (i+24),signed b (i+32),
    getLE b (i+40) 8,b.extract (i+48) (i+80)⟩

def Position.encode (p : Position) :=
  frame #[le p.longSize 8, le p.shortSize 8, le p.collateral 8, le p.maxGain 8,
    le p.entryLongE6 8, le p.entryShortE6 8, i64 p.fundSnapLong, i64 p.fundSnapShort,
    le p.maturitySlot 8, p.posSalt]

def Position.read (b : ByteArray) (i : Nat) : Position :=
  let u := fun off => getLE b (i+off) 8
  ⟨u 0,u 8,u 16,u 24,u 32,u 40,signed b (i+48),signed b (i+56),u 64,b.extract (i+72) (i+104)⟩

def stateMessage (vault : ByteArray) (m : PerpMarketState) :=
  frame #[tag TAG_PERP_STATE,vault,m.encode]
def perpStateCommit (vault : ByteArray) (m : PerpMarketState) := sha256 (stateMessage vault m)
def Position.message (p : Position) := frame #[tag TAG_PERP_POS,p.encode]
def Position.claim (p : Position) := p.collateral + p.maxGain
def Position.pnl (p : Position) (m : PerpMarketState) (price : Nat) :=
  rawPnl p.longSize p.shortSize p.entryLongE6 p.entryShortE6 price
    p.fundSnapLong p.fundSnapShort m.cumFundLong m.cumFundShort

def Position.note (p : Position) (leaseId : ByteArray) : Note :=
  ⟨ASSET_PERP_POS,p.claim,ownerPk leaseId,sha256 p.message⟩

def Position.matches (p : Position) (leaseId : ByteArray) (n : Note) : Bool :=
  n.asset == ASSET_PERP_POS && n.value == p.claim && p.claim > 0 &&
  n.pk == ownerPk leaseId && n.salt == sha256 p.message && p.posSalt != zero32

def genesis : PerpMarketState := ⟨0,0,0,0,0,0,zero32⟩
def absent : Position := ⟨0,0,0,0,0,0,0,0,0,zero32⟩

/-- Public markets start from the committed genesis and stay public. The
zero prior remains reserved for the first private LP operation. -/
def publicPair (prior : ByteArray) (m n : PerpMarketState) : Bool :=
  prior != zero32 && m.stateSalt == zero32 && n.stateSalt == zero32

def marketOK (vault ctx : ByteArray) (act slot : Nat) (m n : PerpMarketState) : Bool :=
  let prior := ctx.extract 32 64
  let after := ctx.extract 64 96
  ctx.extract 0 32 != zero32 && m.reservedCap ≤ m.lpTotal && n.reservedCap ≤ n.lpTotal &&
  n.lastSlot == slot && (publicPair prior m n || n.stateSalt != zero32) &&
  (publicPair prior m n || n.stateSalt != m.stateSalt) &&
  after != zero32 && after != prior && after == perpStateCommit vault n &&
  (if prior == zero32 then
     act == ACT_PERP_LP && m.encode == genesis.encode && n.cumFundLong == 0 && n.cumFundShort == 0
   else (publicPair prior m n || m.stateSalt != zero32) && prior == perpStateCommit vault m &&
     fundingOK m.cumFundLong n.cumFundLong m.lastSlot slot PERP_MAX_FUND_STEP &&
     fundingOK m.cumFundShort n.cumFundShort m.lastSlot slot PERP_MAX_FUND_STEP)

def lpOK (a : Nat) (m n : PerpMarketState) (x y : Note) : Bool :=
  m.reservedCap == n.reservedCap && x.value > 0 && y.value > 0 && x.pk == y.pk &&
  a == x.asset &&
  if a == ASSET_MINT_A then
    y.asset == ASSET_PERP_LP && (m.lpSupply != 0 || m.lpTotal == 0) &&
    y.value == mintShares m.lpTotal m.lpSupply x.value &&
    n.lpTotal == m.lpTotal + x.value && n.lpSupply == m.lpSupply + y.value
  else
    a == ASSET_PERP_LP && y.asset == ASSET_MINT_A &&
    redeemOK m.lpTotal m.reservedCap m.lpSupply x.value &&
    y.value == redeemCash m.lpTotal m.lpSupply x.value &&
    n.lpTotal + y.value == m.lpTotal && n.lpSupply + x.value == m.lpSupply

def Position.atMark (q : Position) (m : PerpMarketState) (price slot maturity : Nat) : Bool :=
  q.entryLongE6 == price && q.entryShortE6 == price &&
  q.fundSnapLong == m.cumFundLong && q.fundSnapShort == m.cumFundShort &&
  q.maturitySlot == maturity && maturity == slot + PERP_LEASE_SLOTS

/-- Positions are escrow notes. The lease key permits a unique spend on
expiry without a wallet secret. A live owner action additionally proves
control of the beneficiary key via the zero-valued second spend. -/
def positionOK (ctx domain : ByteArray) (act branch price slot : Nat)
    (m n : PerpMarketState) (p q : Position) (x auth y : Note) : Bool :=
  let id := ctx.extract 96 128
  let cm := ctx.extract 128 160
  let pk := ctx.extract 160 192
  let maturity := getLE ctx 192 8
  let next := getLE ctx 200 8
  let write := q.atMark n price slot next && q.matches id y && q.posSalt != p.posSalt
  id != zero32 && pk != zero32 && m.lpSupply == n.lpSupply && m.lpSupply > 0 &&
  if act == ACT_PERP_OPEN then
    let notional := (q.longSize + q.shortSize) * price
    p.encode == absent.encode && cm == zero32 && maturity == 0 &&
    x.asset == ASSET_MINT_A && x.pk == pk && x.value == q.collateral &&
    q.collateral > 0 && q.maxGain > 0 && q.collateral*1000000 ≤ notional &&
    notional ≤ q.collateral*20000000 && write &&
    n.lpTotal == m.lpTotal + q.collateral && n.reservedCap == m.reservedCap + q.claim
  else
    let (equity,back) := recenter p.collateral p.maxGain (p.pnl n price)
    p.matches id x && cm == x.cm domain && maturity == p.maturitySlot && p.claim ≤ m.reservedCap &&
    (if act == ACT_PERP_EXPIRE then expired slot maturity && branch == 0
     else act == ACT_PERP_SETTLE && slot ≤ maturity && auth.pk == pk) &&
    if branch == 1 then
      heartbeatOK slot maturity equity p.longSize p.shortSize price PERP_MM_BPS &&
      write && q.longSize == p.longSize && q.shortSize == p.shortSize &&
      q.collateral == equity && q.maxGain == back &&
      n.lpTotal == m.lpTotal && n.reservedCap == m.reservedCap
    else
      q.encode == absent.encode && next == 0 && y.asset == ASSET_MINT_A && y.pk == pk &&
      y.value == equity && n.lpTotal + equity == m.lpTotal &&
      n.reservedCap + p.claim == m.reservedCap

def check (vault domain ctx tailBytes' : ByteArray) (act asset branch price conf slot : Nat)
    (x auth y z : Note) : Bool :=
  let m := PerpMarketState.read tailBytes' 0
  let n := PerpMarketState.read tailBytes' 80
  let p := Position.read tailBytes' 160
  let q := Position.read tailBytes' 264
  price > conf && auth.value == 0 && z.value == 0 && auth.asset == 0 && z.asset == 0 &&
  marketOK vault ctx act slot m n &&
  if act == ACT_PERP_LP then
    p.encode == absent.encode && q.encode == absent.encode && lpOK asset m n x y
  else asset == ASSET_MINT_A && positionOK ctx domain act branch price slot m n p q x auth y

end Smashies.Perp
