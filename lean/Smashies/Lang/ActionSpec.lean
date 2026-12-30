-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.WitnessData

/-! Public statement, witness layout and circuit schedule for each wire action. -/
namespace Smashies.Lang
open SpliffAbi Spliff

inductive CovBudgetRule where
  | fixed (slots : Nat)
  | withdrawSponsored72
  | propDepositZero
  deriving DecidableEq, Repr, Inhabited

inductive RightPathRule where
  | alwaysPresent
  | alwaysOmitted
  | propOmitIfTradeOrLp
  deriving DecidableEq, Repr, Inhabited

inductive ActionKind where
  | deposit | transfer | withdraw
  | createOrder | fillOrder | cancelOrder | crossPair
  | ammSwap | partitionMint | partitionRedeem
  | perpLP | perpOpen | perpSettle | perpExpire
  | propAmm | crossMiniProp
  | invalid
  deriving DecidableEq, Repr, Inhabited

structure ActionMeta where
  id : Nat
  name : String
  kind : ActionKind
  contextBytes : Nat
  alternateContext : Option Nat := none
  tailBytes : Nat := 0
  allowedBranches : List Nat := [0]
  publicAmountIn : Bool := false
  publicAmountOut : Bool := false
  requiresPositivePrice : Bool := false
  requiresPolicyCommit : Bool := false
  covBudget : CovBudgetRule := .fixed 2
  rightPath : RightPathRule := .alwaysPresent
  deriving DecidableEq, Repr, Inhabited

def allActions : Array ActionMeta := #[
  { id := ACT_SHIELD_DEPOSIT, name := "ShieldDeposit", kind := .deposit, contextBytes := 32,
    publicAmountIn := true },
  { id := ACT_SHIELD_TRANSFER, name := "ShieldTransfer", kind := .transfer, contextBytes := 0 },
  { id := ACT_SHIELD_WITHDRAW, name := "ShieldWithdraw", kind := .withdraw, contextBytes := 32,
    alternateContext := some 72, publicAmountOut := true, covBudget := .withdrawSponsored72 },
  { id := ACT_CREATE_ORDER, name := "CreateOrder", kind := .createOrder, contextBytes := 32,
    alternateContext := some 128, requiresPolicyCommit := true, covBudget := .fixed 0 },
  { id := ACT_FILL_ORDER, name := "FillOrder", kind := .fillOrder, contextBytes := 176,
    alternateContext := some externalContextBytes, tailBytes := 16, allowedBranches := [0,1,128],
    requiresPositivePrice := true, requiresPolicyCommit := true, rightPath := .alwaysOmitted },
  { id := ACT_CANCEL_ORDER, name := "CancelOrder", kind := .cancelOrder, contextBytes := 80,
    alternateContext := some 112, requiresPolicyCommit := true, covBudget := .fixed 0 },
  { id := ACT_CROSS_PAIR, name := "CrossPair", kind := .crossPair, contextBytes := 112,
    requiresPositivePrice := true, requiresPolicyCommit := true, covBudget := .fixed 0 },
  { id := ACT_AMM_SWAP, name := "AmmSwap", kind := .ammSwap, contextBytes := 104, covBudget := .fixed 1 },
  { id := ACT_PARTITION_MINT, name := "PartitionMint", kind := .partitionMint, contextBytes := 104,
    covBudget := .fixed 1 },
  { id := ACT_PARTITION_REDEEM, name := "PartitionRedeem", kind := .partitionRedeem, contextBytes := 104,
    covBudget := .fixed 1 },
  { id := ACT_PERP_LP, name := "PerpLP", kind := .perpLP, contextBytes := Perp.contextBytes ACT_PERP_LP,
    tailBytes := Perp.tailBytes, rightPath := .alwaysOmitted },
  { id := ACT_PERP_OPEN, name := "PerpOpen", kind := .perpOpen, contextBytes := Perp.contextBytes ACT_PERP_OPEN,
    tailBytes := Perp.tailBytes, rightPath := .alwaysOmitted },
  { id := ACT_PERP_SETTLE, name := "PerpSettle", kind := .perpSettle, contextBytes := Perp.contextBytes ACT_PERP_SETTLE,
    tailBytes := Perp.tailBytes, allowedBranches := [0,1], rightPath := .alwaysOmitted },
  { id := ACT_PERP_EXPIRE, name := "PerpExpire", kind := .perpExpire, contextBytes := Perp.contextBytes ACT_PERP_EXPIRE,
    tailBytes := Perp.tailBytes, rightPath := .alwaysOmitted },
  { id := ACT_PROP_AMM, name := "PropAmm", kind := .propAmm, contextBytes := 160,
    tailBytes := 256, allowedBranches := [0,1], covBudget := .propDepositZero, rightPath := .propOmitIfTradeOrLp },
  { id := ACT_CROSS_MINI_PROP, name := "CrossMiniProp", kind := .crossMiniProp, contextBytes := 272,
    tailBytes := 256, allowedBranches := [0,128], requiresPositivePrice := true, rightPath := .alwaysOmitted }
]

theorem allActions_ids_canonical : allActions.map (·.id) = (Array.range 16).map (· + 1) := by
  decide +kernel

def actionMeta? (act : Nat) : Option ActionMeta :=
  if act == 0 then none else allActions[act-1]?

def actionKind (act : Nat) : ActionKind := ((actionMeta? act).map (·.kind)).getD .invalid

def ActionMeta.validStatementFlags (m : ActionMeta) (branch : Nat)
    (inPositive outPositive priced committed : Bool) : Bool :=
  m.allowedBranches.contains branch && (inPositive == m.publicAmountIn) &&
    (outPositive == m.publicAmountOut) && (!m.requiresPositivePrice || priced) &&
    (!m.requiresPolicyCommit || committed)

def ActionMeta.covenantBudget (m : ActionMeta) (branch asset ctxSize : Nat) : Nat :=
  match m.covBudget with
  | .fixed slots => slots
  | .withdrawSponsored72 => if ctxSize == 72 then 1 else 2
  | .propDepositZero => if branch == 0 && asset == 0 then 0 else 2

def ActionMeta.omitRightPath (m : ActionMeta) (branch asset : Nat) : Bool :=
  match m.rightPath with
  | .alwaysPresent => false
  | .alwaysOmitted => true
  | .propOmitIfTradeOrLp => branch == 1 || asset == ASSET_PROP_LP

def validStatementFlags (act branch : Nat) (i o p c : Bool) : Bool :=
  (actionMeta? act).any (·.validStatementFlags branch i o p c)

def covenantBudget (act branch asset ctxSize : Nat) : Nat :=
  ((actionMeta? act).map (·.covenantBudget branch asset ctxSize)).getD 2

def omitRightPath (act branch asset : Nat) : Bool :=
  (actionMeta? act).any (·.omitRightPath branch asset)

def privateTailBytes (act : Nat) : Nat := ((actionMeta? act).map (·.tailBytes)).getD 0

private theorem unknown_action (act : Nat) (h : 16 < act) : actionMeta? act = none := by
  have hs : allActions.size = 16 := rfl
  simp [actionMeta?, show act ≠ 0 by omega, Array.getElem?_eq_none (show allActions.size ≤ act-1 by omega)]

theorem actionKind_id (act : Nat) (lo : 1 ≤ act) (hi : act ≤ 16) :
    (actionKind act).ctorIdx + 1 = act := by
  have h : ∀ i : Fin 16, (actionKind (i.val+1)).ctorIdx = i.val := by decide +kernel
  have hk : (actionKind (act-1+1)).ctorIdx = act-1 := h ⟨_,by omega⟩
  rw [Nat.sub_add_cancel lo] at hk
  omega

private theorem action_cases (a : Nat) :
    16 < a ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨
    a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 := by omega

/-- Check the public classification for all natural action numbers. No bound on
    branches, asset indices or context widths is needed by the interpreters. -/
theorem validStatementFlags_eq (a b : Nat) (i o p c : Bool) :
    validStatementFlags a b i o p c =
    (1 ≤ a && a ≤ ACT_CROSS_MINI_PROP &&
     (b == 0 || (a == ACT_CROSS_MINI_PROP && b == 128) ||
       (a == ACT_FILL_ORDER && (b == 1 || b == 128)) ||
       ((a == ACT_PERP_SETTLE || a == ACT_PROP_AMM) && b == 1)) &&
     (i == (a == ACT_SHIELD_DEPOSIT)) && (o == (a == ACT_SHIELD_WITHDRAW)) &&
     (a != ACT_FILL_ORDER && a != ACT_CROSS_PAIR && a != ACT_CROSS_MINI_PROP || p) &&
     (a < ACT_CREATE_ORDER || a > ACT_CROSS_PAIR || c)) := by
  rcases action_cases a with h|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  case inl =>
    simp [validStatementFlags, unknown_action a h, Option.any, ACT_CROSS_MINI_PROP, ACT_FILL_ORDER, ACT_PERP_SETTLE, ACT_PROP_AMM,
      ACT_SHIELD_DEPOSIT, ACT_SHIELD_WITHDRAW, ACT_CROSS_PAIR, ACT_CREATE_ORDER] <;> grind
  all_goals
    simp [validStatementFlags, ActionMeta.validStatementFlags, actionMeta?, allActions, Option.any,
      ACT_CROSS_MINI_PROP, ACT_FILL_ORDER, ACT_PERP_SETTLE, ACT_PROP_AMM,
      ACT_SHIELD_DEPOSIT, ACT_SHIELD_WITHDRAW, ACT_CROSS_PAIR, ACT_CREATE_ORDER] <;> simp only [Bool.beq_eq_decide_eq]

theorem covenantBudget_eq (a b asset ctx : Nat) :
    covenantBudget a b asset ctx =
    (if a == ACT_CREATE_ORDER || a == ACT_CANCEL_ORDER || a == ACT_CROSS_PAIR ||
        (a == ACT_PROP_AMM && b == 0 && asset == 0) then 0
     else if (ACT_AMM_SWAP ≤ a && a ≤ ACT_PARTITION_REDEEM) ||
        (a == ACT_SHIELD_WITHDRAW && ctx == 72) then 1 else 2) := by
  rcases action_cases a with h|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  case inl =>
    simp [covenantBudget, unknown_action a h, ACT_CREATE_ORDER, ACT_CANCEL_ORDER, ACT_CROSS_PAIR, ACT_PROP_AMM,
      ACT_AMM_SWAP, ACT_PARTITION_REDEEM, ACT_SHIELD_WITHDRAW] <;> grind
  all_goals
    simp [covenantBudget, ActionMeta.covenantBudget, actionMeta?, allActions,
      ACT_CREATE_ORDER, ACT_CANCEL_ORDER, ACT_CROSS_PAIR, ACT_PROP_AMM,
      ACT_AMM_SWAP, ACT_PARTITION_REDEEM, ACT_SHIELD_WITHDRAW]

theorem omitRightPath_eq (a b asset : Nat) :
    omitRightPath a b asset =
    (a == ACT_FILL_ORDER || a == ACT_CROSS_MINI_PROP || Perp.isAction a ||
      (a == ACT_PROP_AMM && (b == 1 || asset == ASSET_PROP_LP))) := by
  rcases action_cases a with h|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  case inl =>
    simp [omitRightPath, unknown_action a h, Option.any, ACT_FILL_ORDER, ACT_CROSS_MINI_PROP, Perp.isAction, ACT_PERP_LP, ACT_PERP_EXPIRE, ACT_PROP_AMM] <;> grind
  all_goals
    simp [omitRightPath, ActionMeta.omitRightPath, actionMeta?, allActions, Option.any,
      ACT_FILL_ORDER, ACT_CROSS_MINI_PROP, Perp.isAction, ACT_PERP_LP, ACT_PERP_EXPIRE, ACT_PROP_AMM]

theorem privateTailBytes_eq (a : Nat) :
    privateTailBytes a = (if a == ACT_FILL_ORDER then 16 else if Perp.isAction a then Perp.tailBytes
      else if a == ACT_PROP_AMM || a == ACT_CROSS_MINI_PROP then 256 else 0) := by
  rcases action_cases a with h|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  case inl =>
    simp [privateTailBytes, unknown_action a h, ACT_FILL_ORDER, ACT_CROSS_MINI_PROP,
      Perp.isAction, ACT_PERP_LP, ACT_PERP_EXPIRE, ACT_PROP_AMM] <;> grind
  all_goals decide +kernel

inductive Venue where
  | coreShield | miniOrder | ammPartition | perpMarket | propVault | crossMiniProp
  deriving Repr, DecidableEq, Inhabited

def ActionKind.venue : ActionKind → Venue
  | .deposit | .transfer | .withdraw | .invalid => .coreShield
  | .createOrder | .fillOrder | .cancelOrder | .crossPair => .miniOrder
  | .ammSwap | .partitionMint | .partitionRedeem => .ammPartition
  | .perpLP | .perpOpen | .perpSettle | .perpExpire => .perpMarket
  | .propAmm => .propVault
  | .crossMiniProp => .crossMiniProp

abbrev Operands := Array (Nat × Nat)

/-- All ports for one statement. Each product occupies four successive
    16-bit slices. The lookup is indexed by column, not product. -/
structure PortPlan where
  venueMessages : Array ByteArray
  mulOperands : Operands
  addOperands : Operands
  lutTable : Nat → ByteArray

/-- Lower all four ports together so that they share the same decoded openings. -/
abbrev VenuePortSpec := SpliffStatement → Witness → PortPlan

private def sums (w : Witness) : Operands :=
  let byAsset := fun (a : Nat) (n : Note) => if n.asset == a then n.value else 0
  #[(w.left.note.value,w.right.note.value),(w.out0.value,w.out1.value),
    (w.sold,w.out1.value),(w.earliest,w.terms.interval)] ++
    (Array.range 5).map fun a => (byAsset a w.left.note,byAsset a w.right.note)

private def products (ports : Operands) (fill : Nat → Nat × Nat) : Operands :=
  ports ++ (Array.range (SPLIFF_K/4 - ports.size)).map (fun i => fill (ports.size+i))

private def lookup (w : Witness) (base : ByteArray) (other : Option ByteArray := none) : Nat → ByteArray
  | 1 => (w.covenants.1.map Covenant.Spec.regimeLut).getD base
  | 2 => (w.covenants.2.map Covenant.Spec.regimeLut).getD base
  | 3 => other.getD base
  | _ => base

private def orderTable (s : SpliffStatement) (w : Witness) :=
  if s.branch == 1 then w.terms.alternative else w.terms.allow

private def cashPorts (s : SpliffStatement) (w : Witness) (ms : Array ByteArray)
    (pairs : Operands := #[]) : PortPlan :=
  let base := #[(s.priceE6,w.sold),(s.confE6,10000),(s.priceE6,w.terms.maxConfBps),(w.received,1000000)]
  ⟨ms, products (base ++ pairs) (fun k => (w.terms.slice,k)), sums w, lookup w (orderTable s w)⟩

def coreShieldSpec : VenuePortSpec := fun s w => cashPorts s w #[]

private def orderMessage (w : Witness) := frame #[tag TAG_ORDER_POL,w.opening,w.terms.encode]

private def reserveMessage (w : Witness) (pair : Nat × Nat) :=
  stateMessage (w.pool.extract 32 64) pair.1 pair.2

def miniOrderSpec : VenuePortSpec := fun s w =>
  let ms := #[orderMessage w]
  match actionKind s.action with
  | .crossPair => cashPorts s w (ms.push (w.lot s.asset))
  | .fillOrder =>
    let pairs := #[w.fillBefore,w.fillAfter s.asset]
    let extra := if w.external then #[w.lot s.asset] else pairs.map (reserveMessage w)
    cashPorts s w (ms ++ extra) pairs
  | _ => cashPorts s w ms

def ammPartitionSpec : VenuePortSpec := fun s w =>
  let old := (w.terms.lower,w.terms.upper)
  let next := w.nextPair s
  let ms := if w.context.extract 32 64 == zero32 then #[] else #[reserveMessage w old]
  let pairs := if actionKind s.action = .ammSwap then #[old,next] else #[]
  cashPorts s w (ms.push (reserveMessage w next)) pairs

def perpMarketSpec : VenuePortSpec := fun s w =>
  let vault := w.pool.extract 32 64
  let m := Perp.PerpMarketState.read w.reserves 0
  let n := Perp.PerpMarketState.read w.reserves 80
  let p := Perp.Position.read w.reserves 160
  let q := Perp.Position.read w.reserves 264
  let x := w.left.note.value
  let y := w.out0.value
  { venueMessages := #[Perp.stateMessage vault m,Perp.stateMessage vault n,p.message,q.message]
    mulOperands := products #[(p.longSize,s.priceE6),(p.shortSize,s.priceE6),
      (p.longSize,p.entryLongE6),(p.shortSize,p.entryShortE6),
      (q.longSize,s.priceE6),(q.shortSize,s.priceE6),(x,m.lpSupply),(x,m.lpTotal),
      (y,10000),(p.collateral,20),(q.collateral,20),(y,m.lpTotal)] (fun _ => (0,0))
    addOperands := #[(p.collateral,p.maxGain),(q.collateral,q.maxGain),
      (p.longSize,p.shortSize),(q.longSize,q.shortSize),(m.lpTotal,x),
      (m.reservedCap,y),(n.lpTotal,y),(n.reservedCap,x),(m.lpSupply,y)]
    lutTable := lookup w (orderTable s w) }

private def propPorts (s : SpliffStatement) (w : Witness) (ms : Array ByteArray)
    (extra : Operands) (table : Nat → ByteArray) : PortPlan :=
  let a := w.propState
  let n := w.propNext s
  let ms := ms.push n.message
  let flow := if s.asset == 0 then a.sell s.slot else a.buy s.slot
  let pairs := #[(a.reserveA,s.priceE6),(n.reserveA,s.priceE6),(2*flow+w.received,w.received),
    (w.sold,a.lpSupply),(w.received,a.lpSupply),(w.propShares,a.reserveA),(w.propShares,a.reserveB),
    (s.confE6,10000)]
  { venueMessages := if s.branch == 1 then ms.push w.propCurve.encode else ms
    mulOperands := products (pairs ++ extra) (fun _ => (w.sold,s.priceE6))
    addOperands := sums w
    lutTable := table }

def propVaultSpec : VenuePortSpec := fun s w =>
  let ms := if w.context.extract 32 64 == zero32 then #[] else #[w.propState.message]
  let base := if s.branch == 1 then w.propCurve.secretLut else w.terms.allow
  propPorts s w ms #[] (lookup w base)

def crossMiniPropSpec : VenuePortSpec := fun s w =>
  -- The public branch selects order continuation. The market always executes a trade.
  propPorts {s with branch := 1} w #[orderMessage w,w.propState.message]
    #[(w.sold,s.priceE6),(s.priceE6,w.terms.maxConfBps),(w.received,1000000)]
    (lookup w (orderTable s w) (some w.propCurve.secretLut))

def venuePortSpec (act : Nat) : VenuePortSpec :=
  match (actionKind act).venue with
  | .coreShield => coreShieldSpec
  | .miniOrder => miniOrderSpec
  | .ammPartition => ammPartitionSpec
  | .perpMarket => perpMarketSpec
  | .propVault => propVaultSpec
  | .crossMiniProp => crossMiniPropSpec

end Smashies.Lang
