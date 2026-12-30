-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffCircuit

/-! The mask is a 32-bit field on the wire. Only actions 1 through 16
are dispatchable. The two high flags are part of the committed owner. -/
namespace Smashies.Covenant
open Spliff SpliffAbi

structure Spec where
  maxSpendValue : Nat
  minSlot : Nat
  maxSlot : Nat
  allowedActionMask : Nat
  maxConfBps : Nat
  regimeLut : ByteArray
  covSalt : ByteArray
  deriving Inhabited

def Spec.encode (c : Spec) : ByteArray :=
  frame #[le c.maxSpendValue 8, le c.minSlot 8, le c.maxSlot 8, le c.allowedActionMask 4,
    le c.maxConfBps 4, c.regimeLut, c.covSalt]

def Spec.commit (c : Spec) := sha256 (frame #[tag TAG_COV_SPEC,c.encode])

def ownerMessage (sk : ByteArray) (spec : Option Spec) : ByteArray :=
  match spec with
  | none => frame #[tag TAG_OWNER_PK,sk]
  | some c => frame #[tag TAG_COVENANT,sk,c.commit]

def ownerPk (sk : ByteArray) (spec : Option Spec) := sha256 (ownerMessage sk spec)

def Spec.valid (c : Spec) : Bool :=
  c.maxSpendValue < 2^64 && c.minSlot ≤ c.maxSlot && c.maxSlot < 2^64 &&
  c.allowedActionMask < 2^32 && c.maxConfBps ≤ 10000 &&
  c.regimeLut.size == 32 && c.covSalt.size == 32 && c.covSalt != zero32

def permits (c : Spec) (action value slot price conf : Nat) : Bool :=
  c.valid && 1 ≤ action && action ≤ ACT_CROSS_MINI_PROP && c.allowedActionMask.testBit action &&
  value ≤ c.maxSpendValue && c.minSlot ≤ slot && slot ≤ c.maxSlot &&
  Policy.confidence price conf c.maxConfBps &&
  Policy.bit c.regimeLut (Policy.regimeIdx slot price conf) == 1

def RULE_FLAG_RECURSIVE_CHANGE : Nat := 1 <<< 30
def RULE_FLAG_ASSET_PRESERVING : Nat := 1 <<< 31

def Spec.recursiveChange (c : Spec) : Bool :=
  c.allowedActionMask &&& RULE_FLAG_RECURSIVE_CHANGE != 0

def Spec.assetPreserving (c : Spec) : Bool :=
  c.allowedActionMask &&& RULE_FLAG_ASSET_PRESERVING != 0

/-- Saturating subtraction also handles incoming funds and avoids a 64-bit addition. -/
def chargedValue (c : Spec) (input out1 : Note) : Nat :=
  if c.recursiveChange then input.value - out1.value else input.value

def permitsSpend (c : Spec) (action : Nat) (input out0 out1 : Note)
    (amountOut slot price conf : Nat) : Bool :=
  permits c action (chargedValue c input out1) slot price conf &&
  (!c.recursiveChange || (out1.asset == input.asset && out1.pk == input.pk)) &&
  (!c.assetPreserving || (amountOut == 0 && out0.asset < NUM_SHIELDED_ASSETS &&
    out1.asset < NUM_SHIELDED_ASSETS))

/-- Two funded inputs cannot claim the same units of change twice. -/
def requiredChange (input : Note) (rule : Option Spec) : Nat :=
  match rule with
  | some c => if c.recursiveChange then input.value - c.maxSpendValue else 0
  | none => 0

end Smashies.Covenant
