-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffCircuit

/-! A covenant authorizes a *note spend*. The cap covers the entire consumed
note, including change. Bit n authorizes action n. The observation must be
authenticated separately by the settlement protocol. -/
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

theorem owner_domains (sk : ByteArray) (c : Spec) :
    ownerPk sk none = Spliff.ownerPk sk ∧
    ownerPk sk (some c) = sha256 (frame #[tag 0x24,sk,sha256 (frame #[tag 0x25,
      frame #[le c.maxSpendValue 8,le c.minSlot 8,le c.maxSlot 8,le c.allowedActionMask 4,
        le c.maxConfBps 4,c.regimeLut,c.covSalt]])]) := by
  exact ⟨rfl,rfl⟩

def Spec.valid (c : Spec) : Bool :=
  c.maxSpendValue < 2^64 && c.minSlot ≤ c.maxSlot && c.maxSlot < 2^64 &&
  c.allowedActionMask < 2^32 && c.maxConfBps ≤ 10000 &&
  c.regimeLut.size == 32 && c.covSalt.size == 32 && c.covSalt != zero32

def permits (c : Spec) (action value slot price conf : Nat) : Bool :=
  c.valid && action < 32 && c.allowedActionMask.testBit action &&
  value ≤ c.maxSpendValue && c.minSlot ≤ slot && slot ≤ c.maxSlot &&
  Policy.confidence price conf c.maxConfBps &&
  Policy.bit c.regimeLut (Policy.regimeIdx slot price conf) == 1

theorem permits_iff (c : Spec) (a v s p f : Nat) :
    permits c a v s p f = true ↔
      c.maxSpendValue < 2^64 ∧ c.minSlot ≤ c.maxSlot ∧ c.maxSlot < 2^64 ∧
      c.allowedActionMask < 2^32 ∧ c.maxConfBps ≤ 10000 ∧
      c.regimeLut.size = 32 ∧ c.covSalt.size = 32 ∧ c.covSalt ≠ zero32 ∧
      a < 32 ∧ c.allowedActionMask.testBit a = true ∧
      v ≤ c.maxSpendValue ∧ c.minSlot ≤ s ∧ s ≤ c.maxSlot ∧
      0 < p ∧ f*10000 ≤ p*c.maxConfBps ∧
      Policy.bit c.regimeLut (Policy.regimeIdx s p f) = 1 := by
  simp [permits, Spec.valid, Policy.confidence, and_assoc]

theorem action_mask_enforced {c : Spec} {a v s p f : Nat} (h : permits c a v s p f = true) :
    a < 32 ∧ c.allowedActionMask.testBit a = true := by
  simp only [permits,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.2,h.1.1.1.1.1.2⟩

theorem value_cap_and_window_sound {c : Spec} {a v s p f : Nat} (h : permits c a v s p f = true) :
    v ≤ c.maxSpendValue ∧ c.minSlot ≤ s ∧ s ≤ c.maxSlot := by
  simp only [permits,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.2,h.1.1.1.2,h.1.1.2⟩

theorem regime_lut_enforced {c : Spec} {a v s p f : Nat} (h : permits c a v s p f = true) :
    0 < p ∧ f ≤ p*c.maxConfBps/10000 ∧ Policy.regimeIdx s p f < 256 ∧
    Policy.bit c.regimeLut (Policy.regimeIdx s p f) = 1 := by
  simp only [permits,Bool.and_eq_true,Policy.confidence_bps_iff,beq_iff_eq] at h
  exact ⟨h.1.2.1,h.1.2.2,by unfold Policy.regimeIdx; omega,h.2⟩

end Smashies.Covenant
