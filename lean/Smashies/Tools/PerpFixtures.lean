-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffProver

/-! Public test vectors only. Wallet, salts and proof seeds are deterministic. -/
namespace Smashies.PerpFixtures
open Spliff SpliffAbi Perp

def names := ["perp-lp","perp-open-long","perp-open-short","perp-heartbeat","perp-close","perp-expire"]

def fixture (name : String) (price conf slot : Nat) (preimage : ByteArray) :
    Except String (SpliffStatement × Witness) := do
  let action ← match name with
    | "perp-lp" | "perp-redeem" => pure ACT_PERP_LP
    | "perp-open-long" | "perp-open-short" | "perp-open-hedged" => pure ACT_PERP_OPEN
    | "perp-heartbeat" | "perp-close" => pure ACT_PERP_SETTLE
    | "perp-expire" => pure ACT_PERP_EXPIRE
    | _ => throw "unknown perpetual fixture"
  let lp := action == ACT_PERP_LP
  let redeem := name == "perp-redeem"
  let opening := action == ACT_PERP_OPEN
  let heartbeat := name == "perp-heartbeat"
  let expiry := action == ACT_PERP_EXPIRE
  let asset := if redeem then ASSET_PERP_LP else ASSET_MINT_A
  let pool := if preimage.isEmpty then stream "fixture vault".toUTF8 64 else preimage.extract 0 64
  let vault := pool.extract 32 64
  let d := sha256 pool
  let salt := fun i => sha256 (d.push i)
  let key := salt 2
  let pk := ownerPk key
  let market := salt 60
  let id := salt 61
  let cash := fun a value i => Note.mk a value pk (salt i)
  let maturity := if expiry then slot-1 else slot+10
  let p : Position := if lp || opening then absent else
    ⟨50000,0,10000,20000,2000000,2000000,0,0,maturity,salt 62⟩
  let m : PerpMarketState := if lp && !redeem then genesis else
    ⟨100000+p.collateral,p.claim,100000,0,0,slot-1,salt 63⟩
  let (equity,back) := recenter p.collateral p.maxGain (p.pnl m price)
  let size := 100000000000 / price
  let long := if name == "perp-open-short" then 0 else
    if name == "perp-open-hedged" then size/2 else size
  let q : Position :=
    if opening then ⟨long,size-long,10000,20000,price,price,0,0,slot+PERP_LEASE_SLOTS,salt 64⟩
    else if heartbeat then ⟨p.longSize,p.shortSize,equity,back,price,price,0,0,slot+PERP_LEASE_SLOTS,salt 64⟩
    else absent
  let n : PerpMarketState :=
    if lp then
      let total := if redeem then 90000 else 100000
      ⟨total,0,total,0,0,slot,salt 65⟩
    else if opening then ⟨m.lpTotal+q.collateral,m.reservedCap+q.claim,m.lpSupply,0,0,slot,salt 65⟩
    else if heartbeat then {m with lastSlot := slot, stateSalt := salt 65}
    else ⟨m.lpTotal-equity,0,m.lpSupply,0,0,slot,salt 65⟩
  let x := if lp || opening then cash asset (if lp && !redeem then 100000 else 10000) 66 else p.note id
  let y := if lp then cash (if redeem then 0 else ASSET_PERP_LP) x.value 67
    else if opening || heartbeat then q.note id else cash 0 equity 67
  let authKey := if expiry then salt 71 else key
  let auth : Note := ⟨0,0,ownerPk authKey,salt 68⟩
  let some (root,path) := appendPairPure Tree.emptyFrontier 0 (x.cm d) (auth.cm d) | throw "perp pair"
  let l : Spend := ⟨x,if lp || opening then key else id,0,path⟩
  let r : Spend := ⟨auth,authKey,1,path⟩
  let extra := if lp then ByteArray.empty else
    frame #[id,if opening then zero32 else x.cm d,pk,le p.maturitySlot 8,le q.maturitySlot 8]
  let ctx := if preimage.isEmpty then
      frame #[market,if lp && !redeem then zero32 else perpStateCommit vault m,perpStateCommit vault n,extra]
    else preimage.extract 64 preimage.size
  let terms : Terms := ⟨0,0,0,0,0,0,0,0,0,0,0,0,pk,zero32,zero32⟩
  let w : Witness := {
    pool, context := ctx, left := l, right := r, out0 := y, out1 := cash 0 0 69,
    terms, opening := salt 70, sold := x.value, received := y.value, earliest := 0,
    reserves := frame #[m.encode,n.encode,p.encode,q.encode] }
  let s : SpliffStatement := {
    action, asset, branch := heartbeat.toNat, domain := sha256 (pool ++ ctx), anchor := root
    nf0 := l.nf d, nf1 := r.nf d, cm0 := y.cm d, cm1 := w.out1.cm d, policyCommit := zero32
    priceE6 := price, confE6 := conf, slot }
  return (s,w)

/-- These failures are checked at the witness boundary. In particular
    the crash vector reopens *all* successor commitments at the bad mark. -/
def refusals : IO Unit := do
  let test := fun (b : Bool) (label : String) => unless b do throw (IO.userError label)
  let (h,w) ← IO.ofExcept (fixture "perp-heartbeat" 100000 100 400000000 .empty)
  let q := Position.read w.reserves 264
  test (q.collateral == 0 && q.matches (w.context.extract 96 128) w.out0 && !checkWitness h w) "under-margin heartbeat accepted"
  let (s,x) ← IO.ofExcept (fixture "perp-close" 2000000 100 400000000 .empty)
  test (checkWitness s x && !checkWitness {s with action := ACT_PERP_EXPIRE} x) "early expiry accepted"
  let (e,v) ← IO.ofExcept (fixture "perp-expire" 2000000 100 400000000 .empty)
  let stolen := {v.out0 with pk := v.right.note.pk}
  test (checkWitness e v && !checkWitness {e with cm0 := stolen.cm v.domain} {v with out0 := stolen})
    "wrong expiry beneficiary"
  let (a,b) ← IO.ofExcept (fixture "perp-open-hedged" 2000000 100 400000000 .empty)
  let hedge := Position.read b.reserves 264
  test (checkWitness a b && hedge.longSize == hedge.shortSize && hedge.posSalt != zero32)
    "two-leg hedge"
  -- Recommit the successor market so a salt or funding error is the
  -- failing condition. Changing just the tail would fail hash binding first.
  let prior := PerpMarketState.read b.reserves 0
  let after := PerpMarketState.read b.reserves 80
  let vault := b.pool.extract 32 64
  let accepts := fun state =>
    let ctx := frame #[b.context.extract 0 64,perpStateCommit vault state,b.context.extract 96 208]
    marketOK vault ctx a.action a.slot prior state
  test (accepts after && !accepts {after with stateSalt := zero32} &&
    !accepts {after with stateSalt := prior.stateSalt} &&
    !accepts {after with cumFundLong := 101} && !accepts {after with cumFundShort := -101})
    "unblinded, repeated or out-of-bounds funding state"
  let other := {x.right with sk := v.right.sk, note := v.right.note}
  test (!checkWitness {s with nf1 := other.nf x.domain} {x with right := other})
    "cash close without beneficiary authorization"
  let (burn,lp) ← IO.ofExcept (fixture "perp-redeem" 2000000 100 400000000 .empty)
  test (checkWitness burn lp && lp.out0.value == 10000) "LP share redemption"
  test (fundingOK (-10) 90 3 4 100 && !fundingOK 0 (-101) 3 4 100 &&
    !fundingOK 0 0 4 3 100 && signed (i64 (-(2^63))) 0 == -(2^63) &&
    signed (i64 (2^63-1)) 0 == 2^63-1) "signed funding"
  test (!redeemOK 110 30 100 90 && redeemOK 110 30 100 73) "reserved LP redemption"
  IO.println "  [Tested] perps maintenance, expiry, beneficiary, reserved liquidity and signed funding"

end Smashies.PerpFixtures
