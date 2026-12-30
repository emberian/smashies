-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffWitness

/-! Deterministic public vectors. None of these keys or salts are secret. -/
namespace Smashies.PropFixtures
open Spliff SpliffAbi PropAmm

def names := ["prop-mint","prop-fill","prop-redeem"]

def agent (pool : ByteArray) : Covenant.Spec :=
  ⟨104,1,500000000,1 <<< ACT_PROP_AMM,100,⟨Array.replicate 32 255⟩,sha256 (pool.push 91)⟩

def fixture (name : String) (price conf slot : Nat) (preimage : ByteArray) :
    Except String (SpliffStatement × Witness) := do
  unless names.contains name do throw "unknown PropVault fixture"
  let pool := if preimage.isEmpty then stream "fixture vault".toUTF8 64 else preimage.extract 0 64
  let d := sha256 pool
  let sk := fun i => sha256 (d.push i)
  let fill := name == "prop-fill"
  let initial := name == "prop-mint"
  let asset := if name == "prop-redeem" then ASSET_PROP_LP else 0
  let sold := if initial then 10000 else if fill then 104 else 1000
  let received := if initial then 20000 else if fill then 200 else 2000
  let shares := if fill then 0 else sold
  let curve : Curve := ⟨5,1,3,⟨Array.replicate 32 255⟩,sk 20⟩
  let before : PropState := if initial then ⟨0,0,0,0,0,0,0,sha256 curve.encode,sk 21⟩
    else ⟨10000,20000,10000,nav 10000 20000 price,slot,0,50,sha256 curve.encode,sk 21⟩
  let after := before.next fill.toNat asset sold received shares slot price curve (sk 22)
  let ctx := if preimage.isEmpty then frame #[sk 23,if initial then zero32 else before.commit,
      after.commit,le 500 8,le 1000 8,le 10 8,zero32,le 1 8]
    else preimage.extract 64 preimage.size
  let spec := if fill then some (agent pool) else none
  let note := fun i a v => Note.mk a v (ownerPk (sk i)) (sk (i+32))
  let x := {note 1 asset sold with pk := Covenant.ownerPk (sk 1) spec}
  let y := note 2 1 (if initial then received else 0)
  let leftDomain := if asset == ASSET_PROP_LP then shareDomain pool ctx else d
  let outDomain := if initial then shareDomain pool ctx else d
  let some (root,path) := appendPairPure Tree.emptyFrontier 0 (x.cm leftDomain) (y.cm d) | throw "prop path"
  let l : Spend := ⟨x,sk 1,0,path⟩
  let r : Spend := ⟨y,sk 2,1,path⟩
  let out0 := if initial then note 3 ASSET_PROP_LP shares else if fill then note 3 1 received else note 3 0 sold
  let out1 := if asset == ASSET_PROP_LP then note 4 1 received else note 4 0 0
  let terms : Terms := ⟨0,0,0,0,0,0,0,0,0,0,0,0,zero32,zero32,zero32⟩
  let w : Witness := {
    pool, context := ctx, left := l, right := r, out0, out1, terms, opening := sk 5
    sold, received, earliest := 0, covenants := (spec,none)
    reserves := frame #[before.encode,curve.encode,sk 22,le shares 8] }
  let s : SpliffStatement := {
    action := ACT_PROP_AMM, asset, branch := fill.toNat, domain := sha256 (pool ++ ctx), anchor := root
    nf0 := l.nf leftDomain, nf1 := r.nf d, cm0 := out0.cm outDomain, cm1 := out1.cm d
    policyCommit := if initial then zero32 else ctx.extract 120 152
    priceE6 := price, confE6 := conf, slot }
  unless checkWitness s w do throw "invalid PropVault witness"
  return (s,w)

/-- Exercise both order branches with the same underlying market trade.
    Only the order's selected regime is enabled, unlike the curve's table. -/
def crossMiniProp (continuing : Bool) (price conf slot : Nat) :
    Except String (SpliffStatement × Witness) := do
  let (s,w) ← fixture "prop-fill" price conf slot ByteArray.empty
  let amount := if continuing then 2*w.sold else w.sold
  let x := {w.left.note with pk := ownerPk w.left.sk, value := amount}
  let change := {w.out1 with pk := x.pk, value := amount-w.sold}
  let some (anchor,path) := appendPairPure Tree.emptyFrontier 0 (x.cm w.domain) (w.right.note.cm w.domain)
    | throw "order path"
  let left := {w.left with note := x, path}
  let terms := {w.terms with
    kind := if continuing then 2 else 0
    upper := price, maxConfBps := 100, slipBps := 500, locked := amount, minOut := w.received
    expiry := slot + 1000, inbox := w.out0.pk, allow := le (1 <<< Policy.regimeIdx slot price conf) 32
    slice := if continuing then w.sold else 0
    interval := if continuing then 60 else 0}
  let context := frame #[sha256 w.opening,terms.commit w.opening,x.cm w.domain,le 0 16,w.context]
  let w := {w with left, right := {w.right with path}, out1 := change, terms, context, covenants := (none,none)}
  let s := {s with action := ACT_CROSS_MINI_PROP, branch := if continuing then 128 else 0
                   anchor, domain := sha256 (w.pool ++ context), nf0 := left.nf w.domain, cm1 := change.cm w.domain}
  unless checkWitness s w do throw "invalid crossed order"
  return (s,w)

def refusals : IO Unit := do
  let test := fun (b : Bool) (label : String) => unless b do throw (IO.userError label)
  let (s,w) ← IO.ofExcept (fixture "prop-fill" 2000000 100 400000000 ByteArray.empty)
  let c := agent w.pool
  test (w.covenantsOK s && !w.covenantsOK {s with action := ACT_SHIELD_WITHDRAW})
    "covenant withdrawal"
  test (!checkWitness s {w with covenants := (none,none)}) "covenant removal"
  for bad in [{c with minSlot := s.slot+1},{c with maxSlot := s.slot-1},
      {c with maxSpendValue := 103},{c with maxConfBps := 0},{c with regimeLut := zero32}] do
    test (!Covenant.permits bad s.action 104 s.slot s.priceE6 s.confE6) "covenant rule"
  -- A fully authenticated large treasury pays only the 104-atom quote.
  let rule := {c with allowedActionMask := c.allowedActionMask |||
    Covenant.RULE_FLAG_RECURSIVE_CHANGE ||| Covenant.RULE_FLAG_ASSET_PRESERVING}
  let treasury := {w.left.note with value := 10000, pk := Covenant.ownerPk w.left.sk (some rule)}
  let change := {w.out1 with value := treasury.value - w.sold, pk := treasury.pk}
  let some (anchor,path) := appendPairPure Tree.emptyFrontier 0 (treasury.cm w.domain) (w.right.note.cm w.domain)
    | throw (IO.userError "treasury path")
  let input := {w.left with note := treasury, path}
  let spend := {w with left := input, out1 := change, covenants := (some rule,none)}
  let stmt := {s with anchor, nf0 := input.nf w.domain, cm1 := change.cm w.domain}
  let some decoded := Witness.decode spend.encode | throw (IO.userError "treasury encoding")
  test (rule.encode.size == 96 && checkWitness stmt decoded) "treasury spend"
  let diverted := {change with pk := w.out0.pk}
  test (!checkWitness {stmt with cm1 := diverted.cm w.domain} {spend with out1 := diverted})
    "diverted change"
  let allow := fun (c : Covenant.Spec) (n y : Note) (withdraw : Nat) =>
    Covenant.permitsSpend c s.action n w.out0 y withdraw s.slot s.priceE6 s.confE6
  test (!allow c treasury change 0 && !allow rule treasury {change with value := change.value-1} 0 &&
    !allow rule treasury {change with asset := 1} 0 && !allow rule treasury change 1 &&
    allow rule {treasury with value := 2^64-1} {change with value := 2^64-1} 0)
    "treasury limits"
  let both := {spend with right := input, covenants := (some rule,some rule)}
  test (!both.covenantsOK s && ({both with out1 := {change with value := 2*change.value}}).covenantsOK s)
    "combined change"
  test (!riskCheck 500 1000 1000 1000 980 80 100 && !riskCheck 500 1000 1200 1000 1000 100 100)
    "fairness and historical drawdown"
  let a := w.propState
  let b := w.propNext s
  test (b.cumSellFlow == 250 && b.sell (s.slot+1) == 0 && b.buy s.slot == 0 &&
    impact 50 100 + impact 150 100 == impact 50 200) "window impact"
  -- Recompute note and state commitments for an excessively large output.
  let bad := {w with received := 1000, out0 := {w.out0 with value := 1000}}
  let ctx := w.context.extract 0 64 ++ (bad.propNext s).commit ++ w.context.extract 96 160
  test (!checkWitness {s with cm0 := bad.out0.cm w.domain, domain := sha256 (w.pool ++ ctx)}
    {bad with context := ctx}) "toxic output"
  let badSalt := {w with reserves := frame #[a.encode,w.propCurve.encode,a.stateSalt,le 0 8]}
  let ctx := w.context.extract 0 64 ++ (badSalt.propNext s).commit ++ w.context.extract 96 160
  test (!checkWitness {s with domain := sha256 (w.pool ++ ctx)} {badSalt with context := ctx})
    "reused salt"
  let reverseTrade := b.next 1 1 104 50 0 s.slot s.priceE6 w.propCurve a.stateSalt
  test (reverseTrade.cumBuyFlow == 50 && reverseTrade.cumSellFlow == 250 &&
    reverseTrade.curveCommit == b.curveCommit && reverseTrade.lpSupply == b.lpSupply &&
    reverseTrade.reserveA + 50 == b.reserveA && reverseTrade.reserveB == b.reserveB + 104)
    "independent reverse flow"
  let (m,lp) ← IO.ofExcept (fixture "prop-mint" 2000000 100 400000000 ByteArray.empty)
  let inflated := {lp.out0 with value := lp.out0.value+1}
  test (!checkWitness {m with cm0 := inflated.cm lp.domain} {lp with out0 := inflated}) "LP inflation"
  test (mint 100 200 100 7 12 == 6 && redeem 205 100 6 == 12) "LP floors"
  -- Add liquidity to an existing pool with a covenant on the second input.
  let spec := some {c with maxSpendValue := lp.received}
  let y := {lp.right.note with pk := Covenant.ownerPk lp.right.sk spec}
  let some (root,path) := appendPairPure Tree.emptyFrontier 0 (lp.left.note.cm lp.domain) (y.cm lp.domain)
    | throw (IO.userError "LP add path")
  let right := {lp.right with note := y,path}
  let add := {lp with
    left := {lp.left with path},right,covenants := (none,spec)
    reserves := frame #[a.encode,w.propCurve.encode,b.stateSalt,le lp.propShares 8]}
  let ctx := lp.context.extract 0 32 ++ a.commit ++ (add.propNext m).commit ++ lp.context.extract 96 160
  let add := {add with context := ctx}
  let stmt := {m with anchor := root,nf1 := right.nf lp.domain,domain := sha256 (lp.pool ++ ctx)}
  let some parsed := Witness.decode add.encode | throw (IO.userError "LP add decoding")
  test (checkWitness stmt parsed && (parsed.propNext stmt).cumSellFlow == a.cumSellFlow &&
    !checkWitness stmt {parsed with covenants := (none,none)}) "LP add and second covenant"
  test ((Witness.decode (lp.encode ++ "RULE".toUTF8 ++ le 0 192)).isNone)
    "noncanonical empty covenant extension"

end Smashies.PropFixtures
