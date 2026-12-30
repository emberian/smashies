-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.Cone.Gates

namespace Smashies.ConeSemantics
open Spliff SpliffAbi PositiveConeGram.Gates PublicWiringBridge

noncomputable section

def sigmaOp (w : Cone.Word) (a b c : Nat) (shift := false) : Cone.Build Cone.Word := do
  let mut out := Array.emptyWithCapacity 32
  for i in [:32] do
    let z := if shift && i + c ≥ 32 then Cone.noWire else w[(i + c) % 32]!
    let (_, r) ← gateOp (plusOp [w[(i + a) % 32]!, w[(i + b) % 32]!, z])
    out := out.push r
  return out

def addWordsOp (x y : Cone.Word) : Cone.Build Cone.Word := do
  let mut out := Array.emptyWithCapacity x.size
  let mut carry := Cone.noWire
  for i in [:x.size] do
    let (q, r) ← gateOp (plusOp [x[i]!, y[i]!, carry])
    carry := q
    out := out.push r
  return out

def wideWordOp (xs : Nat → List Nat) : Cone.Build Cone.Word := do
  let mut out := Array.emptyWithCapacity 32
  let mut l := Cone.noWire
  let mut h := Cone.noWire
  let mut prev := Cone.noWire
  for i in [:32] do
    let (p, q, r) ← wideOp (l :: prev :: xs i)
    prev := h
    h := q
    l := p
    out := out.push r
  return out

def mulTileOp : Cone.Build Cone.Word := do
  let xs ← Cone.inputs 16
  let y ← Cone.inputs 64
  let mut acc ← Cone.inputs 64
  let mut out := #[]
  for x in xs do
    let mut high := Cone.noWire
    let mut next := #[]
    for j in [:64] do
      let (p, _) ← gateOp (plusOp [x, y[j]!])
      let (q, r) ← gateOp (plusOp [p, acc[j]!, high])
      high := q
      if j == 0 then out := out.push r else next := next.push r
    acc := next.push high
  return out ++ acc

def lookupOp : Cone.Build Nat := do
  let addr ← Cone.inputs 8
  let mut xs ← Cone.inputs 256
  for s in addr do
    let mut next := #[]
    for i in [:xs.size / 2] do
      let (a, _) ← gateOp [(Cone.unitWire, 1), (s, -1), (xs[2 * i]!, 1)]
      let (b, _) ← gateOp (plusOp [s, xs[2 * i + 1]!])
      let (_, r) ← gateOp (plusOp [a, b])
      next := next.push r
    xs := next
  return xs[0]!

private def wordPrefixVal (w v : Array Int) (word : Cone.Word) (k : Nat) : Nat :=
  listBitsToNat ((List.range k).map (fun i => wireVal w v word[i]!))

private theorem wordPrefixVal_zero (w v : Array Int) (word : Cone.Word) :
    wordPrefixVal w v word 0 = 0 := rfl

private theorem wordPrefixVal_succ (w v : Array Int) (word : Cone.Word) (k : Nat) :
    wordPrefixVal w v word (k + 1) =
    wordPrefixVal w v word k + (wireVal w v word[k]!).toNat * 2 ^ k := by
  unfold wordPrefixVal
  rw [List.range_succ, List.map_append, List.map_singleton, listBitsToNat_append,
      List.length_map, List.length_range]

private theorem wordPrefixVal_full (w v : Array Int) (word : Cone.Word) :
    wordPrefixVal w v word word.size = wordVal w v word := by
  unfold wordPrefixVal wordVal
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    have hi : i < word.size := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    rw [getElem!_pos word i hi]

/-- Soundness of `addWordsOp x y` for arbitrary `n`-bit boolean words `x, y`:
    emits `n` ripple-carry full-adder gates and satisfies the exact integer
    relation `wordVal w V out + carryBit * 2^n = wordVal w V x + wordVal w V y`. -/
theorem addWords_sound (x y : Cone.Word) (n : Nat) (hxSz : x.size = n) (hySz : y.size = n)
    (d : Cone.Dag) (hdLt : d.size + n ≤ 32767)
    (hxSc : ∀ i < n, RealWire d.size x[i]!)
    (hySc : ∀ i < n, RealWire d.size y[i]!) :
    let res := (addWordsOp x y).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + n ∧ res.1.size = n ∧
    (∀ i < n, RealWire res.2.size res.1[i]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ i < n, IsBitInt (wireVal w V x[i]!)) →
      (∀ i < n, IsBitInt (wireVal w V y[i]!)) →
      (∀ i < n, IsBitInt w[d.size + i]! ∧ IsBitInt V[d.size + i]! ∧
                IsBitInt (wireVal w V res.1[i]!)) ∧
      (∃ carryBit : Nat, carryBit ≤ 1 ∧
        wordVal w V res.1 + carryBit * 2 ^ n = wordVal w V x + wordVal w V y) ∧
      wordVal w V res.1 = (wordVal w V x + wordVal w V y) % 2 ^ n) := by
  intro res
  have hCap : (Array.emptyWithCapacity x.size : Array Nat) = #[] := rfl
  have hR : [:n].size = n := by simp
  let addStep : Nat → (Cone.Word × Nat) → Cone.Build (Cone.Word × Nat) :=
    fun i st => do
      let pr ← gateOp (plusOp [x[i]!, y[i]!, st.2])
      pure (st.1.push pr.2, pr.1)
  obtain ⟨loopRes, hLoopEq⟩ :
      ∃ p, (forIn (m := Cone.Build) (List.range' 0 n 1) ((#[] : Cone.Word), Cone.noWire)
        (fun i st => do let st' ← addStep i st; pure (ForInStep.yield st'))).run d = p :=
    ⟨_, rfl⟩
  have hRunAddEq : res = (loopRes.1.1, loopRes.2) := by
    dsimp only [res, addWordsOp]
    rw [hCap, hxSz]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hR, build_run_bind, build_run_pure]
    rw [← hLoopEq]
    rfl
  let Str : Nat → (Cone.Word × Nat) → Cone.Dag → Prop := fun k st dk =>
    IsPrefix d dk ∧ dk.size = d.size + k ∧ st.1.size = k ∧
    ScopedWire dk.size st.2 ∧ ∀ i < k, RealWire dk.size st.1[i]!
  let Sem : Cone.Dag → Array Int → Nat → (Cone.Word × Nat) → Cone.Dag → Prop :=
    fun D w k st _ =>
      let V := Cone.evaluate D w 1
      ((∀ i < n, IsBitInt (wireVal w V x[i]!)) ∧ (∀ i < n, IsBitInt (wireVal w V y[i]!))) →
      IsBitInt (wireVal w V st.2) ∧
      (∀ i < k, IsBitInt w[d.size + i]! ∧ IsBitInt V[d.size + i]! ∧
                IsBitInt (wireVal w V st.1[i]!)) ∧
      wordVal w V st.1 + (wireVal w V st.2).toNat * 2 ^ k =
        wordPrefixVal w V x k + wordPrefixVal w V y k
  have hInv := build_forIn_range_zero_inv n ((#[] : Cone.Word), Cone.noWire)
    addStep Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, rfl, Or.inr (Or.inl rfl), fun _ h => by omega⟩
    (fun k hk st dk ⟨hPreDk, hdkSz, houtSz, hCarrySc, houtSc⟩ => by
      simp only [addStep, build_run_bind, build_run_pure]
      have hG := gateOp_plus_sound [x[k]!, y[k]!, st.2] dk (by omega)
      refine ⟨hG.2.2.1, IsPrefix.trans hPreDk hG.2.2.1, by rw [hG.2.2.2.1, hdkSz]; omega,
              by simp [Array.size_push, houtSz], hG.2.2.2.2.1.toScoped, ?_⟩
      intro i hi
      by_cases hik : i < k
      · rw [array_push_getElem!_lt st.1 _ i (by omega)]
        exact RealWire.mono (houtSc i hik) hG.2.2.1.1
      · have hieq : i = k := by omega
        rw [hieq, ← houtSz, array_push_getElem!_eq, houtSz]
        exact hG.2.2.2.2.2.1)
    (fun _ _ _ _ _ => ⟨by rw [wireVal_noWire]; exact isBitInt_zero, fun _ h => by omega,
      by simp [wireVal_noWire, listBitsToNat, wordVal, wordPrefixVal]⟩)
    (fun D w hAmb k hk st dk ⟨hPreDk, hdkSz, houtSz, hCarrySc, _⟩ hSemK hPreD => by
      simp only [addStep, build_run_bind, build_run_pure] at hPreD ⊢
      intro hXY
      obtain ⟨hCarryBit, hPrevBits, hPrevSum⟩ := hSemK hXY
      have hxBit := hXY.1 k hk
      have hyBit := hXY.2 k hk
      have hxB := isBitInt_bounds hxBit
      have hyB := isBitInt_bounds hyBit
      have hcB := isBitInt_bounds hCarryBit
      have hListSc : ∀ u ∈ [x[k]!, y[k]!, st.2], ScopedWire dk.size u := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact ScopedWire.mono (hxSc k hk).toScoped hPreDk.1
        · exact ScopedWire.mono (hySc k hk).toScoped hPreDk.1
        · exact hCarrySc
      obtain ⟨gRes, hgEq⟩ : ∃ p, (gateOp (plusOp [x[k]!, y[k]!, st.2])).run dk = p := ⟨_, rfl⟩
      rw [hgEq] at hPreD ⊢
      have hGBase := gateOp_plus_sound [x[k]!, y[k]!, st.2] dk (by omega)
      dsimp only at hGBase; rw [hgEq] at hGBase
      have hG := hGBase.2.2.2.2.2.2 D w hPreD hAmb hListSc (by simp only [wireSum]; omega)
      obtain ⟨hBitWk, hBitVk, hBitQ, hBitR, _, _, hGateLin⟩ := hG
      refine ⟨hBitQ, ?_, ?_⟩
      · intro i hi
        by_cases hik : i < k
        · rw [array_push_getElem!_lt st.1 _ i (by omega)]
          exact hPrevBits i hik
        · have hieq : i = k := by omega
          rw [hieq, ← houtSz, array_push_getElem!_eq, houtSz, ← hdkSz]
          exact ⟨hBitWk, hBitVk, hBitR⟩
      · dsimp only
        rw [wordVal_push, houtSz, wordPrefixVal_succ, wordPrefixVal_succ]
        simp only [wireSum] at hGateLin
        have hNatLin :
            2 * (wireVal w (Cone.evaluate D w 1) gRes.1.1).toNat +
            (wireVal w (Cone.evaluate D w 1) gRes.1.2).toNat =
            (wireVal w (Cone.evaluate D w 1) x[k]!).toNat +
            (wireVal w (Cone.evaluate D w 1) y[k]!).toNat +
            (wireVal w (Cone.evaluate D w 1) st.2).toNat := by
          have := isBitInt_ofNat_toNat hBitQ
          have := isBitInt_ofNat_toNat hBitR
          have := isBitInt_ofNat_toNat hxBit
          have := isBitInt_ofNat_toNat hyBit
          have := isBitInt_ofNat_toNat hCarryBit
          omega
        have hMul := congrArg (· * 2 ^ k) hNatLin
        have hPow2 : 2 * ((wireVal w (Cone.evaluate D w 1) gRes.1.1).toNat * 2 ^ k) =
                     (wireVal w (Cone.evaluate D w 1) gRes.1.1).toNat * 2 ^ (k + 1) := by
          rw [Nat.mul_comm 2 _, Nat.pow_succ, Nat.mul_assoc]
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2 _ (2 ^ k), hPow2] at hMul
        omega)
  suffices ∀ (p : Cone.Word × Cone.Dag), p = (loopRes.1.1, loopRes.2) →
      (IsPrefix d p.2 ∧ p.2.size = d.size + n ∧ p.1.size = n ∧
       (∀ i < n, RealWire p.2.size p.1[i]!) ∧
       (∀ D w, IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         (∀ i < n, IsBitInt (wireVal w V x[i]!)) →
         (∀ i < n, IsBitInt (wireVal w V y[i]!)) →
         (∀ i < n, IsBitInt w[d.size + i]! ∧ IsBitInt V[d.size + i]! ∧
                   IsBitInt (wireVal w V p.1[i]!)) ∧
         (∃ carryBit : Nat, carryBit ≤ 1 ∧
           wordVal w V p.1 + carryBit * 2 ^ n = wordVal w V x + wordVal w V y) ∧
         wordVal w V p.1 = (wordVal w V x + wordVal w V y) % 2 ^ n)) from
    this res hRunAddEq
  rintro _ rfl
  rw [hLoopEq] at hInv
  obtain ⟨hPre, ⟨_, hd'Sz, houtSz, _, houtSc⟩, hSem⟩ := hInv
  refine ⟨hPre, hd'Sz, houtSz, houtSc, ?_⟩
  intro D w hPreD hAmb V hxBits hyBits
  obtain ⟨hCarryBit, hOutBits, hSumEq⟩ := hSem D w hPreD hAmb ⟨hxBits, hyBits⟩
  rw [← hxSz, wordPrefixVal_full, hxSz, ← hySz, wordPrefixVal_full, hySz] at hSumEq
  have hcLe : (wireVal w (Cone.evaluate D w 1) loopRes.1.2).toNat ≤ 1 := isBitInt_toNat_lt_two hCarryBit
  have houtLt : wordVal w (Cone.evaluate D w 1) loopRes.1.1 < 2 ^ n := by
    rw [← houtSz]
    exact wordVal_lt w _ loopRes.1.1 (fun i hi => (hOutBits i (by omega)).2.2)
  refine ⟨hOutBits, ⟨(wireVal w (Cone.evaluate D w 1) loopRes.1.2).toNat, hcLe, hSumEq⟩, ?_⟩
  rw [← hSumEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt houtLt]

/-- Non-wrapping `66`-bit addition corollary for `ports.sums`: any two summands `< 2^64`
    satisfy `wordVal w V out = wordVal w V x + wordVal w V y` with zero modular wraparound. -/
theorem addWords_66_no_wrap (x y : Cone.Word) (hxSz : x.size = 66) (hySz : y.size = 66)
    (d : Cone.Dag) (hdLt : d.size + 66 ≤ 32767)
    (hxSc : ∀ i < 66, RealWire d.size x[i]!)
    (hySc : ∀ i < 66, RealWire d.size y[i]!)
    (D : Cone.Dag) (w : Array Int)
    (hPreD : IsPrefix ((addWordsOp x y).run d).2 D) (hAmb : AmbientBool D w)
    (hxBits : ∀ i < 66, IsBitInt (wireVal w (Cone.evaluate D w 1) x[i]!))
    (hyBits : ∀ i < 66, IsBitInt (wireVal w (Cone.evaluate D w 1) y[i]!))
    (hxLt : wordVal w (Cone.evaluate D w 1) x < 2 ^ 64)
    (hyLt : wordVal w (Cone.evaluate D w 1) y < 2 ^ 64) :
    wordVal w (Cone.evaluate D w 1) ((addWordsOp x y).run d).1 =
    wordVal w (Cone.evaluate D w 1) x + wordVal w (Cone.evaluate D w 1) y := by
  have hMod := ((addWords_sound x y 66 hxSz hySz d hdLt hxSc hySc).2.2.2.2
    D w hPreD hAmb hxBits hyBits).2.2
  rw [hMod, Nat.mod_eq_of_lt (by omega)]

private def lookupLayerLoop (s : Nat) (xs : Cone.Word) : Cone.Build Cone.Word :=
  forIn (m := Cone.Build) [:xs.size / 2] (#[] : Cone.Word) fun i next => do
    let (a, _) ← gateOp [(Cone.unitWire, 1), (s, -1), (xs[2 * i]!, 1)]
    let (b, _) ← gateOp (plusOp [s, xs[2 * i + 1]!])
    let (_, r) ← gateOp (plusOp [a, b])
    pure (ForInStep.yield (next.push r))

/-- Single 2-to-1 mux layer inside `lookupOp`: selects `xs[2 * i + sBit]!` across `m` pairs. -/
private theorem lookup_layer_sound (s : Nat) (xs : Cone.Word) (m : Nat)
    (hxsSz : xs.size = 2 * m) (d : Cone.Dag) (hdLt : d.size + 3 * m ≤ 32767)
    (hsSc : RealWire d.size s) (hxsSc : ∀ j < 2 * m, RealWire d.size xs[j]!) :
    let res := (lookupLayerLoop s xs).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 3 * m ∧ res.1.size = m ∧
    (∀ i < m, RealWire res.2.size res.1[i]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      IsBitInt (wireVal w V s) →
      (∀ j < 2 * m, IsBitInt (wireVal w V xs[j]!)) →
      (∀ j < 3 * m, IsBitInt w[d.size + j]! ∧ IsBitInt V[d.size + j]!) ∧
      (∀ i < m, IsBitInt (wireVal w V res.1[i]!) ∧
                wireVal w V res.1[i]! = wireVal w V xs[2 * i + (wireVal w V s).toNat]!)) := by
  unfold lookupLayerLoop
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hR : [:xs.size / 2].size = m := by simp; omega
  rw [hR]
  let muxStep : Nat → Cone.Word → Cone.Build Cone.Word := fun i next => do
    let (a, _) ← gateOp [(Cone.unitWire, 1), (s, -1), (xs[2 * i]!, 1)]
    let (b, _) ← gateOp (plusOp [s, xs[2 * i + 1]!])
    let (_, r) ← gateOp (plusOp [a, b])
    pure (next.push r)
  let Str : Nat → Cone.Word → Cone.Dag → Prop := fun k acc dk =>
    IsPrefix d dk ∧ dk.size = d.size + 3 * k ∧ acc.size = k ∧
    ∀ i < k, RealWire dk.size acc[i]!
  let Sem : Cone.Dag → Array Int → Nat → Cone.Word → Cone.Dag → Prop := fun D w k acc _ =>
    let V := Cone.evaluate D w 1
    (IsBitInt (wireVal w V s) ∧ ∀ j < 2 * m, IsBitInt (wireVal w V xs[j]!)) →
    (∀ j < 3 * k, IsBitInt w[d.size + j]! ∧ IsBitInt V[d.size + j]!) ∧
    (∀ i < k, IsBitInt (wireVal w V acc[i]!) ∧
              wireVal w V acc[i]! = wireVal w V xs[2 * i + (wireVal w V s).toNat]!)
  have hInv := build_forIn_range_zero_inv m (#[] : Cone.Word) muxStep Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, rfl, fun _ h => by omega⟩
    (fun k hk acc dk ⟨hPreDk, hdkSz, haccSz, haccSc⟩ => by
      simp only [muxStep, build_run_bind, build_run_pure]
      have hG1 := gateOp_neg_and_sound s xs[2 * k]! dk (by omega)
      let step1 := (gateOp [(Cone.unitWire, 1), (s, -1), (xs[2 * k]!, 1)]).run dk
      have hG2 := gateOp_plus_sound [s, xs[2 * k + 1]!] step1.2 (by rw [hG1.2.2.2.1]; omega)
      let step2 := (gateOp (plusOp [s, xs[2 * k + 1]!])).run step1.2
      have hG3 := gateOp_plus_sound [step1.1.1, step2.1.1] step2.2 (by rw [hG2.2.2.2.1, hG1.2.2.2.1]; omega)
      let step3 := (gateOp (plusOp [step1.1.1, step2.1.1])).run step2.2
      have hPreStep : IsPrefix dk step3.2 := IsPrefix.trans hG1.2.2.1 (IsPrefix.trans hG2.2.2.1 hG3.2.2.1)
      refine ⟨hPreStep, IsPrefix.trans hPreDk hPreStep, ?_, by rw [Array.size_push, haccSz], ?_⟩
      · change step3.2.size = d.size + 3 * (k + 1)
        rw [hG3.2.2.2.1, hG2.2.2.2.1, hG1.2.2.2.1, hdkSz]; omega
      · intro i hi
        change RealWire step3.2.size ((acc.push step3.1.2)[i]!)
        by_cases hik : i < k
        · rw [array_push_getElem!_lt acc step3.1.2 i (by omega)]
          exact RealWire.mono (haccSc i hik) hPreStep.1
        · have hieq : i = k := by omega
          subst hieq
          rw [← haccSz, array_push_getElem!_eq]
          exact hG3.2.2.2.2.2.1)
    (fun _ _ _ _ _ => ⟨fun _ h => by omega, fun _ h => by omega⟩)
    (fun D w hAmb k hk acc dk ⟨hPreDk, hdkSz, haccSz, _⟩ hSemK hPreD ⟨hsBit, hxsBits⟩ => by
      simp only [muxStep, build_run_bind, build_run_pure] at hPreD ⊢
      obtain ⟨hPrevWV, hPrevOut⟩ := hSemK ⟨hsBit, hxsBits⟩
      let V := Cone.evaluate D w 1
      have hG1B := gateOp_neg_and_sound s xs[2 * k]! dk (by omega)
      let step1 := (gateOp [(Cone.unitWire, 1), (s, -1), (xs[2 * k]!, 1)]).run dk
      have hG2B := gateOp_plus_sound [s, xs[2 * k + 1]!] step1.2 (by rw [hG1B.2.2.2.1]; omega)
      let step2 := (gateOp (plusOp [s, xs[2 * k + 1]!])).run step1.2
      have hG3B := gateOp_plus_sound [step1.1.1, step2.1.1] step2.2
        (by rw [hG2B.2.2.2.1, hG1B.2.2.2.1]; omega)
      let step3 := (gateOp (plusOp [step1.1.1, step2.1.1])).run step2.2
      have hPre2D : IsPrefix step2.2 D := IsPrefix.trans hG3B.2.2.1 hPreD
      have hPre1D : IsPrefix step1.2 D := IsPrefix.trans hG2B.2.2.1 hPre2D
      have hx0Bit := hxsBits (2 * k) (by omega)
      have hx1Bit := hxsBits (2 * k + 1) (by omega)
      have hS1 := hG1B.2.2.2.2.2.2 D w hPre1D hAmb
        (RealWire.mono hsSc hPreDk.1) (RealWire.mono (hxsSc (2 * k) (by omega)) hPreDk.1)
        hsBit hx0Bit
      have hSc2 : ∀ u ∈ [s, xs[2 * k + 1]!], ScopedWire step1.2.size u := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ScopedWire.mono hsSc.toScoped (Nat.le_trans hPreDk.1 hG1B.2.2.1.1)
        · exact ScopedWire.mono (hxsSc (2 * k + 1) (by omega)).toScoped (Nat.le_trans hPreDk.1 hG1B.2.2.1.1)
      have hsBnd := isBitInt_bounds hsBit
      have hx1Bnd := isBitInt_bounds hx1Bit
      have hS2 := hG2B.2.2.2.2.2.2 D w hPre2D hAmb hSc2 (by simp only [wireSum]; omega)
      have hSc3 : ∀ u ∈ [step1.1.1, step2.1.1], ScopedWire step2.2.size u := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ScopedWire.mono hG1B.2.2.2.2.1.toScoped hG2B.2.2.1.1
        · exact hG2B.2.2.2.2.1.toScoped
      have haBnd : 0 ≤ wireVal w (Cone.evaluate D w 1) step1.1.1 ∧
                   wireVal w (Cone.evaluate D w 1) step1.1.1 ≤ 1 := isBitInt_bounds hS1.2.2.1
      have hbBnd : 0 ≤ wireVal w (Cone.evaluate D w 1) step2.1.1 ∧
                   wireVal w (Cone.evaluate D w 1) step2.1.1 ≤ 1 := isBitInt_bounds hS2.2.2.1
      have hS3 := hG3B.2.2.2.2.2.2 D w hPreD hAmb hSc3 (by simp only [wireSum]; omega)
      refine ⟨?_, ?_⟩
      · intro j hj
        by_cases hjk : j < 3 * k
        · exact hPrevWV j hjk
        · have hcase : j = 3 * k ∨ j = 3 * k + 1 ∨ j = 3 * k + 2 := by omega
          rcases hcase with rfl | rfl | rfl
          · rw [← hdkSz]; exact ⟨hS1.1, hS1.2.1⟩
          · have hIdx : step1.2.size = d.size + (3 * k + 1) := by rw [hG1B.2.2.2.1, hdkSz]; omega
            rw [← hIdx]; exact ⟨hS2.1, hS2.2.1⟩
          · have hIdx : step2.2.size = d.size + (3 * k + 2) := by
              rw [hG2B.2.2.2.1, hG1B.2.2.2.1, hdkSz]; omega
            rw [← hIdx]; exact ⟨hS3.1, hS3.2.1⟩
      · intro i hi
        change IsBitInt (wireVal w V ((acc.push step3.1.2)[i]!)) ∧
               wireVal w V ((acc.push step3.1.2)[i]!) = _
        by_cases hik : i < k
        · rw [array_push_getElem!_lt acc step3.1.2 i (by omega)]
          exact hPrevOut i hik
        · have hieq : i = k := by omega
          subst hieq
          rw [← haccSz, array_push_getElem!_eq, haccSz]
          refine ⟨hS3.2.2.2.1, ?_⟩
          have hValR := hS3.2.2.2.2.2.1
          have hValA := hS1.2.2.2
          have hValB := hS2.2.2.2.2.1
          simp only [wireSum] at hValB hValR
          rw [hValR, Int.add_zero, hValA, hValB, Int.add_zero,
              mux_mod2_eq _ _ _ hsBit hx0Bit hx1Bit]
          rcases hsBit with hs0 | hs1
          · rw [hs0]; simp
          · rw [hs1]; simp)
  obtain ⟨hPre, ⟨_, hd'Sz, hnextSz, hnextSc⟩, hSem⟩ := hInv
  refine ⟨hPre, hd'Sz, hnextSz, hnextSc, ?_⟩
  intro D w hPreD hAmb hsBit hxsBits
  exact hSem D w hPreD hAmb ⟨hsBit, hxsBits⟩

/-- Soundness of `lookupOp`: 8-layer 256-to-1 binary mux tree (`8 + 256 + 765 = 1,029` rows)
    forcing `wireVal w V selected = w[d.size + 8 + addrVal]!` on any boolean `(w, V)`. -/
theorem lookup_sound (d : Cone.Dag) (hdLt : d.size + 1029 ≤ 32767) :
    let res := lookupOp.run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 1029 ∧ RealWire res.2.size res.1 ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      let addrVal := listBitsToNat ((List.range 8).map (fun i => w[d.size + i]!))
      addrVal < 256 ∧
      (∀ j < 1029, IsBitInt w[d.size + j]! ∧ IsBitInt V[d.size + j]!) ∧
      IsBitInt (wireVal w V res.1) ∧
      wireVal w V res.1 = w[d.size + 8 + addrVal]!) := by
  obtain ⟨addrRes, hAddrEq⟩ : ∃ p, (Cone.inputs 8).run d = p := ⟨_, rfl⟩
  have hInAddr := inputs_sound 8 d
  dsimp only at hInAddr; rw [hAddrEq] at hInAddr
  obtain ⟨tblRes, hTblEq⟩ : ∃ p, (Cone.inputs 256).run addrRes.2 = p := ⟨_, rfl⟩
  have hInTbl := inputs_sound 256 addrRes.2
  dsimp only at hInTbl; rw [hTblEq] at hInTbl
  have hAddrSz : addrRes.1.size = 8 := hInAddr.2.2.1
  have hTblSz : tblRes.1.size = 256 := hInTbl.2.2.1
  have hdTblSz : tblRes.2.size = d.size + 264 := by
    have h1 : addrRes.2.size = d.size + 8 := hInAddr.2.1
    have h2 : tblRes.2.size = addrRes.2.size + 256 := hInTbl.2.1
    omega
  let loopAct := forIn (m := Cone.Build) (List.range' 0 8 1) tblRes.1 fun lvl xs => do
    let next ← lookupLayerLoop addrRes.1[lvl]! xs
    pure (ForInStep.yield next)
  obtain ⟨loopRes, hLoopEq⟩ : ∃ p, loopAct.run tblRes.2 = p := ⟨_, rfl⟩
  have hForEq :
      (forIn (m := Cone.Build) addrRes.1 tblRes.1 fun s xs => do
        let next ← forIn (m := Cone.Build) [:xs.size / 2] (#[] : Cone.Word) fun i next => do
          let (a, _) ← gateOp [(Cone.unitWire, 1), (s, -1), (xs[2 * i]!, 1)]
          let (b, _) ← gateOp (plusOp [s, xs[2 * i + 1]!])
          let (_, r) ← gateOp (plusOp [a, b])
          pure (ForInStep.yield (next.push r))
        pure (ForInStep.yield next)) = loopAct := by
    dsimp only [loopAct, lookupLayerLoop]
    rw [forIn_array_eq_range', hAddrSz]
  have hRunEq : lookupOp.run d = (loopRes.1[0]!, loopRes.2) := by
    unfold lookupOp
    simp only [build_run_bind, build_run_pure]
    rw [hAddrEq, hTblEq, hForEq, hLoopEq]
  let Str : Nat → Cone.Word → Cone.Dag → Prop := fun lvl xs dl =>
    lvl ≤ 8 ∧ IsPrefix tblRes.2 dl ∧
    dl.size = d.size + 264 + 3 * (256 - 2 ^ (8 - lvl)) ∧
    xs.size = 2 ^ (8 - lvl) ∧
    ∀ i < 2 ^ (8 - lvl), RealWire dl.size xs[i]!
  let Sem : Cone.Dag → Array Int → Nat → Cone.Word → Cone.Dag → Prop :=
    fun D w lvl xs _ =>
      let V := Cone.evaluate D w 1
      ((∀ i < 8, IsBitInt (wireVal w V addrRes.1[i]!)) ∧
       (∀ j < 256, IsBitInt (wireVal w V tblRes.1[j]!))) →
      (∀ j < 3 * (256 - 2 ^ (8 - lvl)),
        IsBitInt w[d.size + 264 + j]! ∧ IsBitInt V[d.size + 264 + j]!) ∧
      (∀ i < 2 ^ (8 - lvl),
        IsBitInt (wireVal w V xs[i]!) ∧
        wireVal w V xs[i]! =
          wireVal w V tblRes.1[i * 2 ^ lvl + wordPrefixVal w V addrRes.1 lvl]!)
  have hPowSplit : ∀ lvl < 8,
      2 ^ (8 - lvl) = 2 * 2 ^ (8 - (lvl + 1)) ∧
      1 ≤ 2 ^ (8 - (lvl + 1)) ∧ 2 ^ (8 - (lvl + 1)) ≤ 128 := by
    intro lvl hlvl
    rcases (show lvl = 0 ∨ lvl = 1 ∨ lvl = 2 ∨ lvl = 3 ∨ lvl = 4 ∨ lvl = 5 ∨ lvl = 6 ∨ lvl = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hLoop := build_forIn_range_zero_inv 8 tblRes.1
    (fun lvl xs => lookupLayerLoop addrRes.1[lvl]! xs)
    Str Sem tblRes.2
    ⟨by decide, IsPrefix.refl _, by rw [hdTblSz], hTblSz, fun i hi =>
      RealWire.mono (hInTbl.2.2.2.1 i hi).2 (Nat.le_refl _)⟩
    (fun lvl hlvl xs dl ⟨_, hPreDl, hdlSz, hxsSz, hxsSc⟩ => by
      obtain ⟨hTwoM, hMpos, hMle⟩ := hPowSplit lvl hlvl
      let m := 2 ^ (8 - (lvl + 1))
      have hsSc : RealWire dl.size addrRes.1[lvl]! :=
        RealWire.mono (hInAddr.2.2.2.1 lvl hlvl).2 (Nat.le_trans hInTbl.1.1 hPreDl.1)
      have hLay := lookup_layer_sound addrRes.1[lvl]! xs m (hxsSz.trans hTwoM) dl
        (by rw [hdlSz, hTwoM]; dsimp only [m] at hMpos hMle ⊢; omega) hsSc
        (fun j hj => hxsSc j (by omega))
      refine ⟨hLay.1, by omega, IsPrefix.trans hPreDl hLay.1, ?_, hLay.2.2.1, hLay.2.2.2.1⟩
      rw [hLay.2.1, hdlSz, hTwoM]
      dsimp only [m] at hMpos hMle ⊢
      omega)
    (fun _ _ _ _ ⟨_, hTblBits⟩ =>
      ⟨fun _ h => by simp at h,
       fun i hi => ⟨hTblBits i hi, by simp [wordPrefixVal, listBitsToNat]⟩⟩)
    (fun D w hAmb lvl hlvl xs dl ⟨_, hPreDl, hdlSz, hxsSz, hxsSc⟩ hSemL hPreD ⟨hAddrBits, hTblBits⟩ => by
      obtain ⟨hPrevWV, hPrevXs⟩ := hSemL ⟨hAddrBits, hTblBits⟩
      obtain ⟨hTwoM, hMpos, hMle⟩ := hPowSplit lvl hlvl
      let m := 2 ^ (8 - (lvl + 1))
      have hsSc : RealWire dl.size addrRes.1[lvl]! :=
        RealWire.mono (hInAddr.2.2.2.1 lvl hlvl).2 (Nat.le_trans hInTbl.1.1 hPreDl.1)
      have hLay := (lookup_layer_sound addrRes.1[lvl]! xs m (hxsSz.trans hTwoM) dl
        (by rw [hdlSz, hTwoM]; dsimp only [m] at hMpos hMle ⊢; omega) hsSc
        (fun j hj => hxsSc j (by omega))).2.2.2.2
        D w hPreD hAmb (hAddrBits lvl hlvl) (fun j hj => (hPrevXs j (by omega)).1)
      obtain ⟨hStepWV, hStepNext⟩ := hLay
      refine ⟨?_, ?_⟩
      · intro j hj
        by_cases hjOld : j < 3 * (256 - 2 ^ (8 - lvl))
        · exact hPrevWV j hjOld
        · have hjSub : j - 3 * (256 - 2 ^ (8 - lvl)) < 3 * m := by
            dsimp only [m] at hTwoM hMpos hMle ⊢; omega
          have h := hStepWV (j - 3 * (256 - 2 ^ (8 - lvl))) hjSub
          rw [hdlSz] at h
          have hIdxEq : d.size + 264 + 3 * (256 - 2 ^ (8 - lvl)) +
                        (j - 3 * (256 - 2 ^ (8 - lvl))) = d.size + 264 + j := by omega
          rwa [hIdxEq] at h
      · intro i hi
        obtain ⟨hBitNext, hEqNext⟩ := hStepNext i hi
        refine ⟨hBitNext, ?_⟩
        let sBit := (wireVal w (Cone.evaluate D w 1) addrRes.1[lvl]!).toNat
        have hsLe : sBit ≤ 1 := isBitInt_toNat_lt_two (hAddrBits lvl hlvl)
        have hIdxLt : 2 * i + sBit < 2 ^ (8 - lvl) := by
          have : 2 * i + sBit < 2 * m := by omega
          omega
        rw [hEqNext, (hPrevXs (2 * i + sBit) hIdxLt).2, wordPrefixVal_succ]
        have hArith : (2 * i + sBit) * 2 ^ lvl + wordPrefixVal w (Cone.evaluate D w 1) addrRes.1 lvl =
                      i * 2 ^ (lvl + 1) +
                      (wordPrefixVal w (Cone.evaluate D w 1) addrRes.1 lvl + sBit * 2 ^ lvl) := by
          rw [Nat.pow_succ, Nat.add_mul, ← Nat.mul_assoc i (2 ^ lvl) 2,
              Nat.mul_comm (i * 2 ^ lvl) 2, Nat.mul_assoc 2 i (2 ^ lvl)]
          omega
        rw [hArith])
  intro res
  suffices ∀ (p : Nat × Cone.Dag), p = (loopRes.1[0]!, loopRes.2) →
      (IsPrefix d p.2 ∧ p.2.size = d.size + 1029 ∧ RealWire p.2.size p.1 ∧
       (∀ D w, IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         let addrVal := listBitsToNat ((List.range 8).map (fun i => w[d.size + i]!))
         addrVal < 256 ∧
         (∀ j < 1029, IsBitInt w[d.size + j]! ∧ IsBitInt V[d.size + j]!) ∧
         IsBitInt (wireVal w V p.1) ∧
         wireVal w V p.1 = w[d.size + 8 + addrVal]!)) from
    this res hRunEq
  rintro _ rfl
  dsimp only [loopAct] at hLoopEq
  rw [hLoopEq] at hLoop
  obtain ⟨hPreLoop, ⟨_, _, hd'Sz, hxs8Sz, hxs8Sc⟩, hSemLoop⟩ := hLoop
  have hPreTotal : IsPrefix d loopRes.2 :=
    IsPrefix.trans hInAddr.1 (IsPrefix.trans hInTbl.1 hPreLoop)
  have hd'SzSimp : d.size + 264 + 3 * (256 - 2 ^ (8 - 8)) = d.size + 1029 := by omega
  rw [hd'SzSimp] at hd'Sz
  refine ⟨hPreTotal, hd'Sz, hxs8Sc 0 (by decide), ?_⟩
  intro D w hPreD hAmb
  have hPreTblD : IsPrefix tblRes.2 D := IsPrefix.trans hPreLoop hPreD
  have hPreAddrD : IsPrefix addrRes.2 D := IsPrefix.trans hInTbl.1 hPreTblD
  have hAddrLeM : addrRes.2.size ≤ SPLIFF_M :=
    Nat.le_of_lt (show addrRes.2.size < 32768 by rw [hInAddr.2.1]; omega)
  have hTblLeM : tblRes.2.size ≤ SPLIFF_M :=
    Nat.le_of_lt (show tblRes.2.size < 32768 by rw [hdTblSz]; omega)
  have hAddrS := hInAddr.2.2.2.2 D w hAddrLeM hPreAddrD hAmb
  have hTblS := hInTbl.2.2.2.2 D w hTblLeM hPreTblD hAmb
  obtain ⟨hMuxWV, hMuxSel⟩ := hSemLoop D w hPreD hAmb
    ⟨fun i hi => (hAddrS.1 i hi).2.2.2, fun j hj => (hTblS.1 j hj).2.2.2⟩
  have hAddrValEq : wordPrefixVal w (Cone.evaluate D w 1) addrRes.1 8 =
                    listBitsToNat ((List.range 8).map (fun i => w[d.size + i]!)) := by
    have h1 := wordPrefixVal_full w (Cone.evaluate D w 1) addrRes.1
    rw [hAddrSz] at h1
    exact h1.trans hAddrS.2
  have hAddrLt : listBitsToNat ((List.range 8).map (fun i => w[d.size + i]!)) < 256 := by
    rw [← hAddrS.2]
    have := wordVal_lt w (Cone.evaluate D w 1) addrRes.1 (fun i hi => (hAddrS.1 i (by omega)).2.2.2)
    rwa [hAddrSz] at this
  obtain ⟨hSelBit, hSelEq⟩ := hMuxSel 0 (by decide)
  rw [Nat.zero_mul, Nat.zero_add, hAddrValEq] at hSelEq
  rw [(hTblS.1 _ hAddrLt).1, hInAddr.2.1] at hSelEq
  refine ⟨hAddrLt, ?_, hSelBit, hSelEq⟩
  intro j hj
  by_cases hj8 : j < 8
  · exact ⟨(hAddrS.1 j hj8).2.2.1, by rw [(hAddrS.1 j hj8).2.1]; exact (hAddrS.1 j hj8).2.2.1⟩
  · by_cases hj264 : j < 264
    · have hSub := hTblS.1 (j - 8) (by omega)
      rw [hInAddr.2.1] at hSub
      have hIdx : d.size + 8 + (j - 8) = d.size + j := by omega
      rw [hIdx] at hSub
      exact ⟨hSub.2.2.1, by rw [hSub.2.1]; exact hSub.2.2.1⟩
    · have hSub := hMuxWV (j - 264) (by omega)
      have hIdx : d.size + 264 + (j - 264) = d.size + j := by omega
      rwa [hIdx] at hSub

/-- Policy table lookup specialization matching `SpliffTrace.column`: when the 256
    table inputs encode `Policy.bit table idx`, `lookupOp` outputs `Policy.bit table addrVal`. -/
theorem lookup_policy_bit_sound (d : Cone.Dag) (hdLt : d.size + 1029 ≤ 32767)
    (D : Cone.Dag) (w : Array Int) (table : ByteArray)
    (hPreD : IsPrefix (lookupOp.run d).2 D) (hAmb : AmbientBool D w)
    (hTblLoad : ∀ idx < 256, w[d.size + 8 + idx]! = Int.ofNat (Policy.bit table idx)) :
    wireVal w (Cone.evaluate D w 1) (lookupOp.run d).1 =
    Int.ofNat (Policy.bit table (listBitsToNat ((List.range 8).map (fun i => w[d.size + i]!)))) := by
  have hL := (lookup_sound d hdLt).2.2.2 D w hPreD hAmb
  rw [hL.2.2.2, hTblLoad _ hL.1]

private def mulRowLoop (x : Nat) (y acc out : Cone.Word) :
    Cone.Build (Cone.Word × Nat × Cone.Word) :=
  forIn (m := Cone.Build) [:64] (out, Cone.noWire, (#[] : Cone.Word))
    fun j st => do
      let (p, _) ← gateOp (plusOp [x, y[j]!])
      let (q, r) ← gateOp (plusOp [p, acc[j]!, st.2.1])
      if j == 0 then
        pure (ForInStep.yield (st.1.push r, q, st.2.2))
      else
        pure (ForInStep.yield (st.1, q, st.2.2.push r))

/-- Single 64-bit inner schoolbook MAC row of `mulTileOp` (matching Lean's `do` mutable-state
    tuple `(out, high, next)`): computes `out' = out.push r₀` and `acc' = next.push high`. -/
private theorem mulTile_row_sound (x : Nat) (y acc out : Cone.Word)
    (hySz : y.size = 64) (haccSz : acc.size = 64)
    (d : Cone.Dag) (hdLt : d.size + 128 ≤ 32767)
    (hxSc : RealWire d.size x)
    (hySc : ∀ j < 64, RealWire d.size y[j]!)
    (haccSc : ∀ j < 64, RealWire d.size acc[j]!)
    (houtSc : ∀ i < out.size, RealWire d.size out[i]!) :
    let res := (mulRowLoop x y acc out).run d
    let out' := res.1.1
    let acc' := res.1.2.2.push res.1.2.1
    IsPrefix d res.2 ∧ res.2.size = d.size + 128 ∧
    out'.size = out.size + 1 ∧ acc'.size = 64 ∧
    (∀ i < out'.size, RealWire res.2.size out'[i]!) ∧
    (∀ j < 64, RealWire res.2.size acc'[j]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      IsBitInt (wireVal w V x) →
      (∀ j < 64, IsBitInt (wireVal w V y[j]!)) →
      (∀ j < 64, IsBitInt (wireVal w V acc[j]!)) →
      (∀ i < out.size, IsBitInt (wireVal w V out[i]!)) →
      (∀ t < 128, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ i < out'.size, IsBitInt (wireVal w V out'[i]!)) ∧
      (∀ j < 64, IsBitInt (wireVal w V acc'[j]!)) ∧
      wordVal w V out' + wordVal w V acc' * 2 ^ (out.size + 1) =
        wordVal w V out +
        ((wireVal w V x).toNat * wordVal w V y + wordVal w V acc) * 2 ^ out.size) := by
  unfold mulRowLoop
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hR : [:64].size = 64 := by simp
  rw [hR]
  let rowStep : Nat → (Cone.Word × Nat × Cone.Word) → Cone.Build (Cone.Word × Nat × Cone.Word) :=
    fun j st => do
      let (p, _) ← gateOp (plusOp [x, y[j]!])
      let (q, r) ← gateOp (plusOp [p, acc[j]!, st.2.1])
      pure (if j == 0 then (st.1.push r, q, st.2.2) else (st.1, q, st.2.2.push r))
  have hBodyEq :
      (fun j (st : Cone.Word × Nat × Cone.Word) => do
        let (p, _) ← gateOp (plusOp [x, y[j]!])
        let (q, r) ← gateOp (plusOp [p, acc[j]!, st.2.1])
        if j == 0 then
          pure (ForInStep.yield (st.1.push r, q, st.2.2))
        else
          pure (ForInStep.yield (st.1, q, st.2.2.push r))) =
      (fun j st => do let st' ← rowStep j st; pure (ForInStep.yield st')) := by
    funext j st
    dsimp only [rowStep]
    by_cases hj0 : j == 0 <;> simp [hj0]
  rw [hBodyEq]
  let Str : Nat → (Cone.Word × Nat × Cone.Word) → Cone.Dag → Prop := fun k st dk =>
    IsPrefix d dk ∧ dk.size = d.size + 2 * k ∧
    ScopedWire dk.size st.2.1 ∧
    (k > 0 → RealWire dk.size st.2.1) ∧
    st.2.2.size = k - 1 ∧
    st.1.size = (if k = 0 then out.size else out.size + 1) ∧
    (∀ j < st.2.2.size, RealWire dk.size st.2.2[j]!) ∧
    (∀ i < st.1.size, RealWire dk.size st.1[i]!)
  let Sem : Cone.Dag → Array Int → Nat → (Cone.Word × Nat × Cone.Word) → Cone.Dag → Prop :=
    fun D w k st _ =>
      (IsBitInt (wireVal w (Cone.evaluate D w 1) x) ∧
       (∀ j < 64, IsBitInt (wireVal w (Cone.evaluate D w 1) y[j]!)) ∧
       (∀ j < 64, IsBitInt (wireVal w (Cone.evaluate D w 1) acc[j]!)) ∧
       (∀ i < out.size, IsBitInt (wireVal w (Cone.evaluate D w 1) out[i]!))) →
      IsBitInt (wireVal w (Cone.evaluate D w 1) st.2.1) ∧
      (∀ t < 2 * k, IsBitInt w[d.size + t]! ∧ IsBitInt (Cone.evaluate D w 1)[d.size + t]!) ∧
      (∀ j < st.2.2.size, IsBitInt (wireVal w (Cone.evaluate D w 1) st.2.2[j]!)) ∧
      (∀ i < st.1.size, IsBitInt (wireVal w (Cone.evaluate D w 1) st.1[i]!)) ∧
      wordVal w (Cone.evaluate D w 1) st.1 +
        (wordVal w (Cone.evaluate D w 1) st.2.2 * 2 +
          (wireVal w (Cone.evaluate D w 1) st.2.1).toNat * 2 ^ k) * 2 ^ out.size =
        wordVal w (Cone.evaluate D w 1) out +
        ((wireVal w (Cone.evaluate D w 1) x).toNat * wordPrefixVal w (Cone.evaluate D w 1) y k +
          wordPrefixVal w (Cone.evaluate D w 1) acc k) * 2 ^ out.size
  have hInv := build_forIn_range_zero_inv 64 (out, Cone.noWire, (#[] : Cone.Word))
    rowStep Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, Or.inr (Or.inl rfl), fun h => by omega,
     rfl, rfl, fun _ h => by simp at h, houtSc⟩
    (fun k hk st dk ⟨hPreDk, hdkSz, _, _, hNextSz, hOutCurSz, hNextSc, hOutCurSc⟩ => by
      simp only [rowStep, build_run_bind, build_run_pure]
      have hG1 := gateOp_plus_sound [x, y[k]!] dk (by omega)
      let s1 := (gateOp (plusOp [x, y[k]!])).run dk
      have hG2 := gateOp_plus_sound [s1.1.1, acc[k]!, st.2.1] s1.2 (by rw [hG1.2.2.2.1]; omega)
      let s2 := (gateOp (plusOp [s1.1.1, acc[k]!, st.2.1])).run s1.2
      have hPreStep : IsPrefix dk s2.2 := IsPrefix.trans hG1.2.2.1 hG2.2.2.1
      refine ⟨hPreStep, IsPrefix.trans hPreDk hPreStep, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change s2.2.size = d.size + 2 * (k + 1)
        rw [hG2.2.2.2.1, hG1.2.2.2.1, hdkSz]; omega
      · by_cases hk0 : k = 0
        · have hbf0 : (k == 0) = true := beq_iff_eq.mpr hk0
          simp only [hbf0, ite_true]
          exact hG2.2.2.2.2.1.toScoped
        · have hbf : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
          simp only [hbf, Bool.false_eq_true, ite_false]
          exact hG2.2.2.2.2.1.toScoped
      · intro _
        by_cases hk0 : k = 0
        · have hbf0 : (k == 0) = true := beq_iff_eq.mpr hk0
          simp only [hbf0, ite_true]
          exact hG2.2.2.2.2.1
        · have hbf : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
          simp only [hbf, Bool.false_eq_true, ite_false]
          exact hG2.2.2.2.2.1
      · by_cases hk0 : k = 0 <;> simp [hk0, hNextSz] <;> omega
      · by_cases hk0 : k = 0 <;> simp [hk0, hOutCurSz]
      · by_cases hk0 : k = 0
        · subst hk0; simp [hNextSz]
        · have hbf : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
          simp only [hbf, Bool.false_eq_true, ite_false]
          intro j hj
          rw [Array.size_push] at hj
          by_cases hSub : j < st.2.2.size
          · rw [array_push_getElem!_lt st.2.2 s2.1.2 j hSub]
            exact RealWire.mono (hNextSc j hSub) hPreStep.1
          · have hjeq : j = st.2.2.size := by omega
            subst hjeq; rw [array_push_getElem!_eq]; exact hG2.2.2.2.2.2.1
      · by_cases hk0 : k = 0
        · subst hk0
          simp only [beq_self_eq_true, ite_true]
          intro i hi
          rw [Array.size_push] at hi
          by_cases hSub : i < st.1.size
          · rw [array_push_getElem!_lt st.1 s2.1.2 i hSub]
            exact RealWire.mono (hOutCurSc i hSub) hPreStep.1
          · have hieq : i = st.1.size := by omega
            subst hieq; rw [array_push_getElem!_eq]; exact hG2.2.2.2.2.2.1
        · have hbf : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
          simp only [hbf, Bool.false_eq_true, ite_false]
          intro i hi; exact RealWire.mono (hOutCurSc i hi) hPreStep.1)
    (fun _ _ _ _ ⟨_, _, _, houtBits⟩ =>
      ⟨by rw [wireVal_noWire]; exact isBitInt_zero, fun _ h => by omega,
       fun _ h => by simp at h, houtBits,
       by simp [wireVal_noWire, listBitsToNat, wordVal, wordPrefixVal]⟩)
    (fun D w hAmb k hk st dk ⟨hPreDk, hdkSz, hHighSc, _, hNextSz, hOutCurSz, _, _⟩ hSemK hPreD => by
      simp only [rowStep, build_run_bind, build_run_pure] at hPreD ⊢
      intro hIn
      obtain ⟨hHighBit, hPrevWV, hNextBits, hOutCurBits, hPrevEq⟩ := hSemK hIn
      obtain ⟨hxBit, hyBits, haccBits, _⟩ := hIn
      obtain ⟨s1, hs1Eq⟩ : ∃ p, (gateOp (plusOp [x, y[k]!])).run dk = p := ⟨_, rfl⟩
      have hG1B := gateOp_plus_sound [x, y[k]!] dk (by omega)
      dsimp only at hG1B; rw [hs1Eq] at hG1B hPreD ⊢
      obtain ⟨s2, hs2Eq⟩ : ∃ p, (gateOp (plusOp [s1.1.1, acc[k]!, st.2.1])).run s1.2 = p := ⟨_, rfl⟩
      have hG2B := gateOp_plus_sound [s1.1.1, acc[k]!, st.2.1] s1.2 (by rw [hG1B.2.2.2.1]; omega)
      dsimp only at hG2B; rw [hs2Eq] at hG2B hPreD ⊢
      have hPre1D : IsPrefix s1.2 D := IsPrefix.trans hG2B.2.2.1 hPreD
      have hSc1 : ∀ u ∈ [x, y[k]!], ScopedWire dk.size u := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ScopedWire.mono hxSc.toScoped hPreDk.1
        · exact ScopedWire.mono (hySc k hk).toScoped hPreDk.1
      have hykBit := hyBits k hk
      have hacckBit := haccBits k hk
      have hxBnd := isBitInt_bounds hxBit
      have hykBnd := isBitInt_bounds hykBit
      have hS1 := hG1B.2.2.2.2.2.2 D w hPre1D hAmb hSc1 (by simp only [wireSum]; omega)
      have hSc2 : ∀ u ∈ [s1.1.1, acc[k]!, st.2.1], ScopedWire s1.2.size u := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact hG1B.2.2.2.2.1.toScoped
        · exact ScopedWire.mono (haccSc k hk).toScoped (Nat.le_trans hPreDk.1 hG1B.2.2.1.1)
        · exact ScopedWire.mono hHighSc hG1B.2.2.1.1
      have hpBnd := isBitInt_bounds hS1.2.2.1
      have hacckBnd := isBitInt_bounds hacckBit
      have hhBnd := isBitInt_bounds hHighBit
      have hS2 := hG2B.2.2.2.2.2.2 D w hPreD hAmb hSc2 (by simp only [wireSum]; omega)
      have hAndNat : (wireVal w (Cone.evaluate D w 1) s1.1.1).toNat =
                     (wireVal w (Cone.evaluate D w 1) x).toNat *
                     (wireVal w (Cone.evaluate D w 1) y[k]!).toNat := by
        have hDiv := hS1.2.2.2.2.1
        simp only [wireSum, Int.add_zero] at hDiv
        rw [hDiv]
        exact and_div2_toNat _ _ hxBit hykBit
      have hFA : 2 * (wireVal w (Cone.evaluate D w 1) s2.1.1).toNat +
                 (wireVal w (Cone.evaluate D w 1) s2.1.2).toNat =
                 (wireVal w (Cone.evaluate D w 1) x).toNat *
                 (wireVal w (Cone.evaluate D w 1) y[k]!).toNat +
                 (wireVal w (Cone.evaluate D w 1) acc[k]!).toNat +
                 (wireVal w (Cone.evaluate D w 1) st.2.1).toNat := by
        have hLin := hS2.2.2.2.2.2.2
        simp only [wireSum] at hLin
        have := isBitInt_ofNat_toNat hS2.2.2.1
        have := isBitInt_ofNat_toNat hS2.2.2.2.1
        have := isBitInt_ofNat_toNat hS1.2.2.1
        have := isBitInt_ofNat_toNat hacckBit
        have := isBitInt_ofNat_toNat hHighBit
        rw [← hAndNat]
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · by_cases hk0 : k = 0
        · have hbf0 : (k == 0) = true := beq_iff_eq.mpr hk0
          simp only [hbf0, ite_true]; exact hS2.2.2.1
        · have hbf : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
          simp only [hbf, Bool.false_eq_true, ite_false]; exact hS2.2.2.1
      · intro t ht
        by_cases htOld : t < 2 * k
        · exact hPrevWV t htOld
        · have hcase : t = 2 * k ∨ t = 2 * k + 1 := by omega
          rcases hcase with rfl | rfl
          · rw [← hdkSz]; exact ⟨hS1.1, hS1.2.1⟩
          · have hIdx : s1.2.size = d.size + (2 * k + 1) := by rw [hG1B.2.2.2.1, hdkSz]; omega
            rw [← hIdx]; exact ⟨hS2.1, hS2.2.1⟩
      · by_cases hk0 : k = 0
        · have hbf0 : (k == 0) = true := beq_iff_eq.mpr hk0
          simp only [hbf0, ite_true]; exact hNextBits
        · have hbf : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
          simp only [hbf, Bool.false_eq_true, ite_false]
          intro j hj
          rw [Array.size_push] at hj
          by_cases hSub : j < st.2.2.size
          · rw [array_push_getElem!_lt st.2.2 s2.1.2 j hSub]; exact hNextBits j hSub
          · have hjeq : j = st.2.2.size := by omega
            subst hjeq; rw [array_push_getElem!_eq]; exact hS2.2.2.2.1
      · by_cases hk0 : k = 0
        · have hbf0 : (k == 0) = true := beq_iff_eq.mpr hk0
          simp only [hbf0, ite_true]
          intro i hi
          rw [Array.size_push] at hi
          by_cases hSub : i < st.1.size
          · rw [array_push_getElem!_lt st.1 s2.1.2 i hSub]; exact hOutCurBits i hSub
          · have hieq : i = st.1.size := by omega
            subst hieq; rw [array_push_getElem!_eq]; exact hS2.2.2.2.1
        · have hbf : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
          simp only [hbf, Bool.false_eq_true, ite_false]; exact hOutCurBits
      · rw [wordPrefixVal_succ, wordPrefixVal_succ]
        by_cases hk0 : k = 0
        · have hbf0 : (k == 0) = true := beq_iff_eq.mpr hk0
          have hOut0 : st.1.size = out.size := by simpa [hk0] using hOutCurSz
          have hNext0 : wordVal w (Cone.evaluate D w 1) st.2.2 = 0 := by
            cases hList : st.2.2.toList with
            | nil => unfold wordVal; rw [hList]; rfl
            | cons _ _ =>
              have := congrArg List.length hList
              simp [hNextSz, hk0] at this
          simp only [hbf0, ite_true]
          rw [wordVal_push, hOut0, hNext0, hk0]
          rw [hk0, hNext0] at hPrevEq
          rw [hk0] at hFA
          simp only [wordPrefixVal_zero, Nat.mul_zero, Nat.zero_mul, Nat.zero_add,
            Nat.pow_zero, Nat.pow_one, Nat.mul_one] at hPrevEq ⊢
          have hMul := congrArg (· * 2 ^ out.size) hFA
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_comm 2 _] at hMul
          rw [Nat.add_mul]
          omega
        · have hbf : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
          have hkPos : 1 ≤ k := by omega
          have hPowK : 2 ^ (k - 1) * 2 = 2 ^ k := by
            conv => rhs; rw [← Nat.sub_add_cancel hkPos, Nat.pow_succ]
          simp only [hbf, Bool.false_eq_true, ite_false]
          rw [wordVal_push, hNextSz, Nat.add_mul _ _ 2, Nat.mul_assoc _ (2 ^ (k - 1)) 2, hPowK,
              Nat.add_mul _ _ (2 ^ out.size), Nat.add_mul _ _ (2 ^ out.size)]
          rw [Nat.add_mul _ _ (2 ^ out.size), Nat.add_mul _ _ (2 ^ out.size)] at hPrevEq
          have hMulFA := congrArg (fun u => u * 2 ^ k * 2 ^ out.size) hFA
          have hPowSucc : 2 * (wireVal w (Cone.evaluate D w 1) s2.1.1).toNat * 2 ^ k =
                          (wireVal w (Cone.evaluate D w 1) s2.1.1).toNat * 2 ^ (k + 1) := by
            rw [Nat.mul_comm 2 _, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k), ← Nat.pow_succ]
          rw [Nat.add_mul, hPowSucc, Nat.add_mul, Nat.add_mul, Nat.add_mul,
              Nat.add_mul, Nat.add_mul] at hMulFA
          rw [Nat.mul_add ((wireVal w (Cone.evaluate D w 1) x).toNat),
              ← Nat.mul_assoc ((wireVal w (Cone.evaluate D w 1) x).toNat),
              Nat.add_mul, Nat.add_mul, Nat.add_mul]
          omega)
  obtain ⟨res, hResEq⟩ :
      ∃ p, (forIn (m := Cone.Build) (List.range' 0 64 1) (out, Cone.noWire, (#[] : Cone.Word))
        (fun j st => do let st' ← rowStep j st; pure (ForInStep.yield st'))).run d = p :=
    ⟨_, rfl⟩
  rw [hResEq] at hInv ⊢
  obtain ⟨hPre, ⟨_, hd'Sz, _, hHighReal, hNextSz, hOut'Sz, hNextSc, hOut'Sc⟩, hSem⟩ := hInv
  have hHighR := hHighReal (by decide)
  simp only [show (64 : Nat) = 0 ↔ False by decide, ite_false] at hOut'Sz
  refine ⟨hPre, hd'Sz, hOut'Sz, by simp [Array.size_push, hNextSz], hOut'Sc, ?_, ?_⟩
  · intro j hj
    by_cases hj63 : j < 63
    · rw [array_push_getElem!_lt _ _ j (by omega)]
      exact hNextSc j (by omega)
    · have hjeq : j = 63 := by omega
      subst hjeq
      have h63 : res.1.2.2.size = 63 := hNextSz
      rw [← h63, array_push_getElem!_eq]
      exact hHighR
  · intro D w hPreD hAmb hxBit hyBits haccBits houtBits
    obtain ⟨hHighBit, hWV, hNextBits, hOut'Bits, hEq64⟩ :=
      hSem D w hPreD hAmb ⟨hxBit, hyBits, haccBits, houtBits⟩
    rw [← hySz, wordPrefixVal_full, hySz, ← haccSz, wordPrefixVal_full, haccSz] at hEq64
    refine ⟨hWV, hOut'Bits, ?_, ?_⟩
    · intro j hj
      by_cases hj63 : j < 63
      · rw [array_push_getElem!_lt _ _ j (by omega)]
        exact hNextBits j (by omega)
      · have hjeq : j = 63 := by omega
        subst hjeq
        have h63 : res.1.2.2.size = 63 := hNextSz
        rw [← h63, array_push_getElem!_eq]
        exact hHighBit
    · have h63 : res.1.2.2.size = 63 := hNextSz
      have hPow64 : 2 ^ 63 * 2 = 2 ^ 64 := rfl
      rw [wordVal_push, h63, Nat.pow_succ 2 out.size, Nat.mul_comm (2 ^ out.size) 2,
          ← Nat.mul_assoc _ 2 (2 ^ out.size), Nat.add_mul _ _ 2,
          Nat.mul_assoc _ (2 ^ 63) 2, hPow64]
      exact hEq64

set_option maxRecDepth 4096 in
/-- Soundness of `mulTileOp` (`16 + 64 + 64 + 2,048 = 2,192` rows):
    forces the 80-bit `ports.product` output word to equal `accVal + xSlice * yVal`
    over `ℕ` with zero wraparound. -/
theorem mulTile_sound (d : Cone.Dag) (hdLt : d.size + 2192 ≤ 32767) :
    let res := mulTileOp.run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 2192 ∧ res.1.size = 80 ∧
    (∀ i < 80, RealWire res.2.size res.1[i]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      let xSlice := listBitsToNat ((List.range 16).map (fun i => w[d.size + i]!))
      let yVal := listBitsToNat ((List.range 64).map (fun i => w[d.size + 16 + i]!))
      let accVal := listBitsToNat ((List.range 64).map (fun i => w[d.size + 80 + i]!))
      xSlice < 2 ^ 16 ∧ yVal < 2 ^ 64 ∧ accVal < 2 ^ 64 ∧
      (∀ t < 2192, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ i < 80, IsBitInt (wireVal w V res.1[i]!)) ∧
      wordVal w V res.1 = accVal + xSlice * yVal) := by
  obtain ⟨xRes, hXEq⟩ : ∃ p, (Cone.inputs 16).run d = p := ⟨_, rfl⟩
  have hInX := inputs_sound 16 d
  dsimp only at hInX; rw [hXEq] at hInX
  obtain ⟨yRes, hYEq⟩ : ∃ p, (Cone.inputs 64).run xRes.2 = p := ⟨_, rfl⟩
  have hInY := inputs_sound 64 xRes.2
  dsimp only at hInY; rw [hYEq] at hInY
  obtain ⟨accRes, hAccEq⟩ : ∃ p, (Cone.inputs 64).run yRes.2 = p := ⟨_, rfl⟩
  have hInAcc := inputs_sound 64 yRes.2
  dsimp only at hInAcc; rw [hAccEq] at hInAcc
  have hxSz : xRes.1.size = 16 := hInX.2.2.1
  have hySz : yRes.1.size = 64 := hInY.2.2.1
  have haccSz : accRes.1.size = 64 := hInAcc.2.2.1
  have hdAccSz : accRes.2.size = d.size + 144 := by
    have h1 : xRes.2.size = d.size + 16 := hInX.2.1
    have h2 : yRes.2.size = xRes.2.size + 64 := hInY.2.1
    have h3 : accRes.2.size = yRes.2.size + 64 := hInAcc.2.1
    omega
  let outerBody : Nat → (Cone.Word × Cone.Word) → Cone.Build (Cone.Word × Cone.Word) :=
    fun m st => do
      let inner ← mulRowLoop xRes.1[m]! yRes.1 st.1 st.2
      pure (inner.2.2.push inner.2.1, inner.1)
  let loopAct := forIn (m := Cone.Build) (List.range' 0 16 1) (accRes.1, (#[] : Cone.Word))
    fun m st => do let st' ← outerBody m st; pure (ForInStep.yield st')
  obtain ⟨finalRun, hFinalEq⟩ : ∃ p, loopAct.run accRes.2 = p := ⟨_, rfl⟩
  have hForMulEq :
      (forIn (m := Cone.Build) xRes.1 (accRes.1, (#[] : Cone.Word)) fun x st => do
        let inner ←
          forIn (m := Cone.Build) [:64] (st.2, Cone.noWire, (#[] : Cone.Word))
            fun j ist => do
              let (p, _) ← gateOp (plusOp [x, yRes.1[j]!])
              let (q, r) ← gateOp (plusOp [p, st.1[j]!, ist.2.1])
              if j == 0 then
                pure (ForInStep.yield (ist.1.push r, q, ist.2.2))
              else
                pure (ForInStep.yield (ist.1, q, ist.2.2.push r))
        pure (ForInStep.yield (inner.2.2.push inner.2.1, inner.1))) = loopAct := by
    dsimp only [loopAct, outerBody]
    rw [forIn_array_eq_range', hxSz]
    apply congrArg (forIn (m := Cone.Build) (List.range' 0 16 1) (accRes.1, (#[] : Cone.Word)))
    funext m st
    rw [build_bind_pure_assoc]
    rfl
  have hMulRunEq : mulTileOp.run d = (finalRun.1.2 ++ finalRun.1.1, finalRun.2) := by
    unfold mulTileOp
    simp only [build_run_bind, build_run_pure]
    rw [hXEq, hYEq, hAccEq, hForMulEq, hFinalEq]
  let Str : Nat → (Cone.Word × Cone.Word) → Cone.Dag → Prop := fun m st dm =>
    IsPrefix accRes.2 dm ∧ dm.size = d.size + 144 + 128 * m ∧
    st.1.size = 64 ∧ st.2.size = m ∧
    (∀ j < 64, RealWire dm.size st.1[j]!) ∧
    (∀ i < m, RealWire dm.size st.2[i]!)
  let Sem : Cone.Dag → Array Int → Nat → (Cone.Word × Cone.Word) → Cone.Dag → Prop :=
    fun D w m st _ =>
      ((∀ i < 16, IsBitInt (wireVal w (Cone.evaluate D w 1) xRes.1[i]!)) ∧
       (∀ j < 64, IsBitInt (wireVal w (Cone.evaluate D w 1) yRes.1[j]!)) ∧
       (∀ j < 64, IsBitInt (wireVal w (Cone.evaluate D w 1) accRes.1[j]!))) →
      (∀ t < 128 * m, IsBitInt w[d.size + 144 + t]! ∧ IsBitInt (Cone.evaluate D w 1)[d.size + 144 + t]!) ∧
      (∀ j < 64, IsBitInt (wireVal w (Cone.evaluate D w 1) st.1[j]!)) ∧
      (∀ i < m, IsBitInt (wireVal w (Cone.evaluate D w 1) st.2[i]!)) ∧
      wordVal w (Cone.evaluate D w 1) st.2 + wordVal w (Cone.evaluate D w 1) st.1 * 2 ^ m =
        wordVal w (Cone.evaluate D w 1) accRes.1 +
        wordPrefixVal w (Cone.evaluate D w 1) xRes.1 m * wordVal w (Cone.evaluate D w 1) yRes.1
  have hOuter := build_forIn_range_zero_inv 16 (accRes.1, (#[] : Cone.Word))
    outerBody Str Sem accRes.2
    ⟨IsPrefix.refl _, by rw [hdAccSz], haccSz, rfl,
     fun j hj => (hInAcc.2.2.2.1 j hj).2, fun _ h => by omega⟩
    (fun m hm st dm ⟨hPreDm, hdmSz, haccCurSz, houtCurSz, haccCurSc, houtCurSc⟩ => by
      simp only [outerBody, build_run_bind, build_run_pure]
      have hxSc : RealWire dm.size xRes.1[m]! :=
        RealWire.mono (hInX.2.2.2.1 m hm).2
          (Nat.le_trans hInY.1.1 (Nat.le_trans hInAcc.1.1 hPreDm.1))
      have hySc : ∀ j < 64, RealWire dm.size yRes.1[j]! := fun j hj =>
        RealWire.mono (hInY.2.2.2.1 j hj).2 (Nat.le_trans hInAcc.1.1 hPreDm.1)
      have hRow := mulTile_row_sound xRes.1[m]! yRes.1 st.1 st.2 hySz haccCurSz dm
        (by rw [hdmSz]; omega) hxSc hySc haccCurSc (by rw [houtCurSz]; exact houtCurSc)
      refine ⟨hRow.1, IsPrefix.trans hPreDm hRow.1, by rw [hRow.2.1, hdmSz]; omega,
              hRow.2.2.2.1, by rw [hRow.2.2.1, houtCurSz],
              hRow.2.2.2.2.2.1, ?_⟩
      intro i hi
      exact hRow.2.2.2.2.1 i (by rw [hRow.2.2.1, houtCurSz]; exact hi))
    (fun _ _ _ _ ⟨_, _, haccBits⟩ =>
      ⟨fun _ h => by omega, haccBits, fun _ h => by omega,
       by simp [listBitsToNat, wordVal, wordPrefixVal]⟩)
    (fun D w hAmb m hm st dm
         ⟨hPreDm, hdmSz, haccCurSz, houtCurSz, haccCurSc, houtCurSc⟩ hSemM hPreD => by
      simp only [outerBody, build_run_bind, build_run_pure] at hPreD ⊢
      intro hAllIn
      obtain ⟨hPrevWV, haccCurBits, houtCurBits, hPrevEq⟩ := hSemM hAllIn
      obtain ⟨hxBits, hyBits, _⟩ := hAllIn
      have hxSc : RealWire dm.size xRes.1[m]! :=
        RealWire.mono (hInX.2.2.2.1 m hm).2
          (Nat.le_trans hInY.1.1 (Nat.le_trans hInAcc.1.1 hPreDm.1))
      have hySc : ∀ j < 64, RealWire dm.size yRes.1[j]! := fun j hj =>
        RealWire.mono (hInY.2.2.2.1 j hj).2 (Nat.le_trans hInAcc.1.1 hPreDm.1)
      have hRow := mulTile_row_sound xRes.1[m]! yRes.1 st.1 st.2 hySz haccCurSz dm
        (by rw [hdmSz]; omega) hxSc hySc haccCurSc (by rw [houtCurSz]; exact houtCurSc)
      have hRowSem := hRow.2.2.2.2.2.2 D w hPreD hAmb (hxBits m hm) hyBits haccCurBits
        (by rw [houtCurSz]; exact houtCurBits)
      obtain ⟨hStepWV, houtNextBits, haccNextBits, hRowEq⟩ := hRowSem
      refine ⟨?_, haccNextBits, ?_, ?_⟩
      · intro t ht
        by_cases htOld : t < 128 * m
        · exact hPrevWV t htOld
        · have hSub := hStepWV (t - 128 * m) (by omega)
          rw [hdmSz] at hSub
          have hIdx : d.size + 144 + 128 * m + (t - 128 * m) = d.size + 144 + t := by omega
          rwa [hIdx] at hSub
      · intro i hi
        exact houtNextBits i (by rw [hRow.2.2.1, houtCurSz]; exact hi)
      · rw [houtCurSz] at hRowEq
        rw [hRowEq, wordPrefixVal_succ, Nat.add_mul, Nat.add_mul,
            Nat.mul_right_comm _ (2 ^ m) (wordVal w (Cone.evaluate D w 1) yRes.1)]
        omega)
  intro res
  suffices ∀ (p : Cone.Word × Cone.Dag), p = (finalRun.1.2 ++ finalRun.1.1, finalRun.2) →
      (IsPrefix d p.2 ∧ p.2.size = d.size + 2192 ∧ p.1.size = 80 ∧
       (∀ i < 80, RealWire p.2.size p.1[i]!) ∧
       (∀ D w, IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         let xSlice := listBitsToNat ((List.range 16).map (fun i => w[d.size + i]!))
         let yVal := listBitsToNat ((List.range 64).map (fun i => w[d.size + 16 + i]!))
         let accVal := listBitsToNat ((List.range 64).map (fun i => w[d.size + 80 + i]!))
         xSlice < 2 ^ 16 ∧ yVal < 2 ^ 64 ∧ accVal < 2 ^ 64 ∧
         (∀ t < 2192, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
         (∀ i < 80, IsBitInt (wireVal w V p.1[i]!)) ∧
         wordVal w V p.1 = accVal + xSlice * yVal)) from
    this res hMulRunEq
  rintro _ rfl
  dsimp only [loopAct] at hFinalEq
  rw [hFinalEq] at hOuter
  obtain ⟨hPreLoop, ⟨_, hd'Sz, haccFSz, houtFSz, haccFSc, houtFSc⟩, hSemLoop⟩ := hOuter
  change ∀ j < 64, RealWire finalRun.2.size finalRun.1.1[j]! at haccFSc
  change ∀ i < 16, RealWire finalRun.2.size finalRun.1.2[i]! at houtFSc
  have hPreTotal : IsPrefix d finalRun.2 :=
    IsPrefix.trans hInX.1 (IsPrefix.trans hInY.1 (IsPrefix.trans hInAcc.1 hPreLoop))
  have hd'Sz2192 : d.size + 144 + 128 * 16 = d.size + 2192 :=
    (Nat.add_assoc d.size 144 (128 * 16)).trans
      (congrArg (d.size + ·) (by decide : 144 + 128 * 16 = 2192))
  rw [hd'Sz2192] at hd'Sz
  have hProdSz : (finalRun.1.2 ++ finalRun.1.1).size = 80 := by
    rw [Array.size_append, houtFSz, haccFSz]
  refine ⟨hPreTotal, hd'Sz, hProdSz, ?_, ?_⟩
  · intro i hi
    by_cases hi16 : i < 16
    · have hLt : i < finalRun.1.2.size := by omega
      rw [getElem!_pos (finalRun.1.2 ++ finalRun.1.1) i (by omega),
          Array.getElem_append_left hLt, ← getElem!_pos finalRun.1.2 i hLt]
      exact houtFSc i hi16
    · have hSub : i - 16 < finalRun.1.1.size := by omega
      have hGe : finalRun.1.2.size ≤ i := by omega
      rw [getElem!_pos (finalRun.1.2 ++ finalRun.1.1) i (by omega),
          Array.getElem_append_right hGe]
      simp only [houtFSz]
      rw [← getElem!_pos finalRun.1.1 (i - 16) hSub]
      exact haccFSc (i - 16) (by omega)
  · intro D w hPreD hAmb
    have hPreAccD : IsPrefix accRes.2 D := IsPrefix.trans hPreLoop hPreD
    have hPreYD : IsPrefix yRes.2 D := IsPrefix.trans hInAcc.1 hPreAccD
    have hPreXD : IsPrefix xRes.2 D := IsPrefix.trans hInY.1 hPreYD
    have hxLeM : xRes.2.size ≤ SPLIFF_M :=
      Nat.le_of_lt (show xRes.2.size < 32768 by rw [hInX.2.1]; omega)
    have hyLeM : yRes.2.size ≤ SPLIFF_M :=
      Nat.le_of_lt (show yRes.2.size < 32768 by have h1 := hInX.2.1; have h2 := hInY.2.1; omega)
    have haccLeM : accRes.2.size ≤ SPLIFF_M :=
      Nat.le_of_lt (show accRes.2.size < 32768 by rw [hdAccSz]; omega)
    have hXS := hInX.2.2.2.2 D w hxLeM hPreXD hAmb
    have hYS := hInY.2.2.2.2 D w hyLeM hPreYD hAmb
    have hAccS := hInAcc.2.2.2.2 D w haccLeM hPreAccD hAmb
    obtain ⟨hGateWV, haccFBits, houtFBits, hFinalEq⟩ := hSemLoop D w hPreD hAmb
      ⟨fun i hi => (hXS.1 i hi).2.2.2,
       fun j hj => (hYS.1 j hj).2.2.2,
       fun j hj => (hAccS.1 j hj).2.2.2⟩
    have hXW : wordPrefixVal w (Cone.evaluate D w 1) xRes.1 16 =
               wordVal w (Cone.evaluate D w 1) xRes.1 := by
      have h1 := wordPrefixVal_full w (Cone.evaluate D w 1) xRes.1
      rwa [hxSz] at h1
    rw [hXW] at hFinalEq
    have hxLt : wordVal w (Cone.evaluate D w 1) xRes.1 < 2 ^ 16 := by
      rw [← hxSz]; exact wordVal_lt w _ xRes.1 (fun i hi => (hXS.1 i (by omega)).2.2.2)
    have hyLt : wordVal w (Cone.evaluate D w 1) yRes.1 < 2 ^ 64 := by
      rw [← hySz]; exact wordVal_lt w _ yRes.1 (fun i hi => (hYS.1 i (by omega)).2.2.2)
    have haccLt : wordVal w (Cone.evaluate D w 1) accRes.1 < 2 ^ 64 := by
      rw [← haccSz]; exact wordVal_lt w _ accRes.1 (fun i hi => (hAccS.1 i (by omega)).2.2.2)
    have hyValEq : wordVal w (Cone.evaluate D w 1) yRes.1 =
                   listBitsToNat ((List.range 64).map (fun i => w[d.size + 16 + i]!)) := by
      rw [hYS.2, hInX.2.1]
    have haccValEq : wordVal w (Cone.evaluate D w 1) accRes.1 =
                     listBitsToNat ((List.range 64).map (fun i => w[d.size + 80 + i]!)) := by
      rw [hAccS.2, hInY.2.1, hInX.2.1]
    rw [hXS.2] at hxLt hFinalEq
    rw [hyValEq] at hyLt hFinalEq
    rw [haccValEq] at haccLt hFinalEq
    refine ⟨hxLt, hyLt, haccLt, ?_, ?_, ?_⟩
    · intro t ht
      by_cases ht16 : t < 16
      · exact ⟨(hXS.1 t ht16).2.2.1, by rw [(hXS.1 t ht16).2.1]; exact (hXS.1 t ht16).2.2.1⟩
      · by_cases ht80 : t < 80
        · have hSub := hYS.1 (t - 16) (by omega)
          rw [hInX.2.1] at hSub
          have hIdx : d.size + 16 + (t - 16) = d.size + t := by omega
          rw [hIdx] at hSub
          exact ⟨hSub.2.2.1, by rw [hSub.2.1]; exact hSub.2.2.1⟩
        · by_cases ht144 : t < 144
          · have hSub := hAccS.1 (t - 80) (by omega)
            rw [hInY.2.1, hInX.2.1] at hSub
            have hIdx : d.size + 16 + 64 + (t - 80) = d.size + t := by omega
            rw [hIdx] at hSub
            exact ⟨hSub.2.2.1, by rw [hSub.2.1]; exact hSub.2.2.1⟩
          · have hSub := hGateWV (t - 144) (by omega)
            have hIdx : d.size + 144 + (t - 144) = d.size + t := by omega
            rwa [hIdx] at hSub
    · intro i hi
      by_cases hi16 : i < 16
      · have hLt : i < finalRun.1.2.size := by omega
        rw [getElem!_pos (finalRun.1.2 ++ finalRun.1.1) i (by omega),
            Array.getElem_append_left hLt, ← getElem!_pos finalRun.1.2 i hLt]
        exact houtFBits i hi16
      · have hSub : i - 16 < finalRun.1.1.size := by omega
        have hGe : finalRun.1.2.size ≤ i := by omega
        rw [getElem!_pos (finalRun.1.2 ++ finalRun.1.1) i (by omega),
            Array.getElem_append_right hGe]
        simp only [houtFSz]
        rw [← getElem!_pos finalRun.1.1 (i - 16) hSub]
        exact haccFBits (i - 16) (by omega)
    · rw [wordVal_append, houtFSz]
      exact hFinalEq

/-- Exact 4-column `64 × 64 → 128`-bit multiplication reconstruction (`shift = 0, 16, 32, 48`):
    chaining four `mulTile` columns with `acc₀ = 0` and `acc_{m+1} = p_m >>> 16`
    reconstructs the exact 128-bit natural product `x * y` with zero wraparound,
    and every intermediate carry accumulator fits in `< 2^64` and agrees identically
    with `SpliffTrace.column`'s closed formula `(x % 2^(16*m) * y) >>> (16*m)`. -/
theorem four_column_mul64x64_sound (x y p0 p1 p2 p3 : Nat)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (hp0 : p0 = 0 + (x % 2 ^ 16) * y)
    (hp1 : p1 = (p0 >>> 16) + ((x >>> 16) % 2 ^ 16) * y)
    (hp2 : p2 = (p1 >>> 16) + ((x >>> 32) % 2 ^ 16) * y)
    (hp3 : p3 = (p2 >>> 16) + ((x >>> 48) % 2 ^ 16) * y) :
    (p0 >>> 16) < 2 ^ 64 ∧
    (p1 >>> 16) < 2 ^ 64 ∧
    (p2 >>> 16) < 2 ^ 64 ∧
    p3 < 2 ^ 80 ∧
    (p1 >>> 16) = ((x % 2 ^ 32) * y) >>> 32 ∧
    (p2 >>> 16) = ((x % 2 ^ 48) * y) >>> 48 ∧
    (p0 % 2 ^ 16) + (p1 % 2 ^ 16) * 2 ^ 16 + (p2 % 2 ^ 16) * 2 ^ 32 + p3 * 2 ^ 48 = x * y ∧
    x * y < 2 ^ 128 := by
  simp only [Nat.shiftRight_eq_div_pow] at hp1 hp2 hp3 ⊢
  let x0 := x % 65536
  let x1 := (x / 65536) % 65536
  let x2 := (x / 4294967296) % 65536
  let x3 := (x / 281474976710656) % 65536
  have hxDecomp : x = x0 + x1 * 65536 + x2 * 4294967296 + x3 * 281474976710656 := by
    dsimp only [x0, x1, x2, x3]; omega
  have hx32 : x % 4294967296 = x0 + x1 * 65536 := by
    dsimp only [x0, x1]; omega
  have hx48 : x % 281474976710656 = x0 + x1 * 65536 + x2 * 4294967296 := by
    dsimp only [x0, x1, x2]; omega
  have hp0Eq : p0 = x0 * y := by simpa [x0] using hp0
  have hp1Eq : p1 = p0 / 65536 + x1 * y := by simpa [x1] using hp1
  have hp2Eq : p2 = p1 / 65536 + x2 * y := by simpa [x2] using hp2
  have hp3Eq : p3 = p2 / 65536 + x3 * y := by simpa [x3] using hp3
  have hx0Le : x0 ≤ 65535 := by dsimp [x0]; omega
  have hx1Le : x1 ≤ 65535 := by dsimp [x1]; omega
  have hx2Le : x2 ≤ 65535 := by dsimp [x2]; omega
  have hx3Le : x3 ≤ 65535 := by dsimp [x3]; omega
  have hyLe : y ≤ 2 ^ 64 - 1 := by omega
  have hB0 : x0 * y ≤ 65535 * (2 ^ 64 - 1) := Nat.mul_le_mul hx0Le hyLe
  have hB1 : x1 * y ≤ 65535 * (2 ^ 64 - 1) := Nat.mul_le_mul hx1Le hyLe
  have hB2 : x2 * y ≤ 65535 * (2 ^ 64 - 1) := Nat.mul_le_mul hx2Le hyLe
  have hB3 : x3 * y ≤ 65535 * (2 ^ 64 - 1) := Nat.mul_le_mul hx3Le hyLe
  have hComb1 : (p0 % 65536) + p1 * 65536 = (x0 + x1 * 65536) * y := by
    rw [hp1Eq, Nat.add_mul, Nat.add_mul (x0) (x1 * 65536) y]
    have hDivMod : p0 % 65536 + p0 / 65536 * 65536 = p0 := by omega
    have hAssoc : x1 * y * 65536 = x1 * 65536 * y := by
      rw [Nat.mul_assoc, Nat.mul_comm y 65536, ← Nat.mul_assoc]
    rw [← Nat.add_assoc, hDivMod, hp0Eq, hAssoc]
  have hComb2 : (p0 % 65536) + (p1 % 65536) * 65536 + p2 * 4294967296 =
                (x0 + x1 * 65536 + x2 * 4294967296) * y := by
    rw [hp2Eq, Nat.add_mul (p1 / 65536), Nat.add_mul (x0 + x1 * 65536)]
    have hSplit1 : (p1 % 65536) * 65536 + (p1 / 65536) * 4294967296 = p1 * 65536 := by omega
    have hAssoc : x2 * y * 4294967296 = x2 * 4294967296 * y := by
      rw [Nat.mul_assoc, Nat.mul_comm y 4294967296, ← Nat.mul_assoc]
    omega
  have hComb3 : (p0 % 65536) + (p1 % 65536) * 65536 + (p2 % 65536) * 4294967296 +
                p3 * 281474976710656 = x * y := by
    rw [hp3Eq, Nat.add_mul (p2 / 65536)]
    have hSplit2 : (p2 % 65536) * 4294967296 + (p2 / 65536) * 281474976710656 =
                   p2 * 4294967296 := by omega
    have hAssoc : x3 * y * 281474976710656 = x3 * 281474976710656 * y := by
      rw [Nat.mul_assoc, Nat.mul_comm y 281474976710656, ← Nat.mul_assoc]
    have hRhs : (x0 + x1 * 65536 + x2 * 4294967296) * y + x3 * 281474976710656 * y = x * y := by
      rw [← Nat.add_mul, ← hxDecomp]
    omega
  have hProdLt : x * y < 2 ^ 128 := by
    have := Nat.mul_le_mul (show x ≤ 2 ^ 64 - 1 by omega) hyLe
    omega
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, hComb3, hProdLt⟩
  · rw [hx32, ← hComb1]; omega
  · rw [hx48, ← hComb2]; omega

def shaRot (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- FIPS 180-4 `Σ₀ / Σ₁ / σ₀ / σ₁` 3-way rotation/shift XOR operator. -/
def shaSigma (x : UInt32) (a b c : Nat) (shift : Bool) : UInt32 :=
  shaRot x a.toUInt32 ^^^ shaRot x b.toUInt32 ^^^
    (if shift then x >>> c.toUInt32 else shaRot x c.toUInt32)

private theorem uint32_shift_mod32 (n : Nat) (hn : 0 < n ∧ n < 32) :
    n.toUInt32.toNat % 32 = n ∧ ((32 : UInt32) - n.toUInt32).toNat % 32 = 32 - n := by
  have h1 : n.toUInt32.toNat = n := Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)
  have h32 : (32 : UInt32).toNat = 32 := rfl
  have hle : n.toUInt32 ≤ (32 : UInt32) := by
    rw [UInt32.le_iff_toNat_le, h1, h32]; omega
  have h2 : ((32 : UInt32) - n.toUInt32).toNat = 32 - n := by
    rw [UInt32.toNat_sub_of_le _ _ hle, h1, h32]
  exact ⟨by rw [h1]; omega, by rw [h2]; omega⟩

private theorem shaRot_testBit (x : UInt32) (n : Nat) (hn : 0 < n ∧ n < 32)
    (i : Nat) (hi : i < 32) :
    ((shaRot x n.toUInt32).toNat).testBit i = x.toNat.testBit ((i + n) % 32) := by
  unfold shaRot
  obtain ⟨hn1, hn2⟩ := uint32_shift_mod32 n hn
  rw [UInt32.toNat_or, Nat.testBit_or, UInt32.toNat_shiftRight, hn1,
      UInt32.toNat_shiftLeft, hn2, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  have hi32 : decide (i < 32) = true := decide_eq_true hi
  rw [hi32, Bool.true_and]
  by_cases hlt : i + n < 32
  · have hmod : (i + n) % 32 = i + n := Nat.mod_eq_of_lt hlt
    have hnge : decide (i ≥ 32 - n) = false := decide_eq_false (by omega)
    rw [hnge, Bool.false_and, Bool.or_false, hmod, Nat.add_comm]
  · have hmod : (i + n) % 32 = i - (32 - n) := by omega
    have hge : decide (i ≥ 32 - n) = true := decide_eq_true (by omega)
    have hhi : x.toNat.testBit (n + i) = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hhi, hge, Bool.true_and, Bool.false_or, hmod]

private theorem shaShr_testBit (x : UInt32) (n : Nat) (hn : 0 < n ∧ n < 32)
    (i : Nat) :
    ((x >>> n.toUInt32).toNat).testBit i =
    if i + n ≥ 32 then false else x.toNat.testBit ((i + n) % 32) := by
  obtain ⟨hn1, _⟩ := uint32_shift_mod32 n hn
  rw [UInt32.toNat_shiftRight, hn1, Nat.testBit_shiftRight, Nat.add_comm n i]
  by_cases hge : i + n ≥ 32
  · simp only [hge, ite_true]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) hge))
  · simp only [hge, ite_false]
    have hlt : i + n < 32 := by omega
    rw [Nat.mod_eq_of_lt hlt]

theorem const_wire_val_eq (w v : Array Int) (c : UInt32) (i : Nat) (hi : i < 32) :
    let kw := if (c >>> i.toUInt32) &&& 1 == 1 then Cone.unitWire else Cone.noWire
    ScopedWire 0 kw ∧
    IsBitInt (wireVal w v kw) ∧
    wireVal w v kw = Int.ofNat ((c.toNat >>> i) % 2) := by
  intro kw
  have hiMod : i.toUInt32.toNat % 32 = i := by
    have h1 : i.toUInt32.toNat = i := Nat.mod_eq_of_lt (by omega : i < 2 ^ 32)
    rw [h1]; omega
  have hToNat : ((c >>> i.toUInt32) &&& 1).toNat = (c.toNat >>> i) % 2 := by
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight, hiMod]
    change (c.toNat >>> i) &&& 1 = (c.toNat >>> i) % 2
    rw [Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (c.toNat >>> i) with h0 | h1
  · have hne : ((c >>> i.toUInt32) &&& 1 == 1) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq
      have := congrArg UInt32.toNat heq
      rw [hToNat, h0] at this
      contradiction
    dsimp only [kw]; rw [hne]; simp only [Bool.false_eq_true, ite_false]
    exact ⟨Or.inr (Or.inl rfl), by rw [wireVal_noWire]; exact isBitInt_zero,
           by rw [wireVal_noWire, h0]; rfl⟩
  · have heq : ((c >>> i.toUInt32) &&& 1 == 1) = true := by
      apply beq_iff_eq.mpr
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change ((c >>> i.toUInt32) &&& 1).toNat = (1 : UInt32).toNat
      rw [hToNat, h1]; rfl
    dsimp only [kw]; rw [heq]; simp only [ite_true]
    exact ⟨Or.inl rfl, by rw [wireVal_unitWire]; exact isBitInt_one,
           by rw [wireVal_unitWire, h1]; rfl⟩

/-- Soundness of `sigmaOp xWord a b c shift` (`32` rows):
    evaluates exact 32-bit `ROTR^a ⊕ ROTR^b ⊕ ROTR^c` when `shift = false`
    and `ROTR^a ⊕ ROTR^b ⊕ SHR^c` when `shift = true`. -/
theorem sigma_sound (xWord : Cone.Word) (hxSz : xWord.size = 32)
    (a b c : Nat) (ha : 0 < a ∧ a < 32) (hb : 0 < b ∧ b < 32) (hc : 0 < c ∧ c < 32)
    (shift : Bool) (d : Cone.Dag) (hdLt : d.size + 32 ≤ 32767)
    (hxSc : ∀ i < 32, RealWire d.size xWord[i]!) :
    let res := (sigmaOp xWord a b c shift).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 32 ∧ res.1.size = 32 ∧
    (∀ i < 32, RealWire res.2.size res.1[i]!) ∧
    (∀ D w (x : UInt32), IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ i < 32, IsBitInt (wireVal w V xWord[i]!)) →
      wordVal w V xWord = x.toNat →
      (∀ i < 32, IsBitInt w[d.size + i]! ∧ IsBitInt V[d.size + i]! ∧
                IsBitInt (wireVal w V res.1[i]!)) ∧
      wordVal w V res.1 = (shaSigma x a b c shift).toNat) := by
  intro res
  have hCap : (Array.emptyWithCapacity 32 : Cone.Word) = #[] := rfl
  have hR : [:32].size = 32 := by simp
  let sigStep : Nat → Cone.Word → Cone.Build Cone.Word := fun i out => do
    let z := if shift && decide (i + c ≥ 32) then Cone.noWire else xWord[(i + c) % 32]!
    let pr ← gateOp (plusOp [xWord[(i + a) % 32]!, xWord[(i + b) % 32]!, z])
    pure (out.push pr.2)
  obtain ⟨loopRes, hLoopEq⟩ :
      ∃ p, (forIn (m := Cone.Build) (List.range' 0 32 1) (#[] : Cone.Word)
        (fun i out => do let out' ← sigStep i out; pure (ForInStep.yield out'))).run d = p :=
    ⟨_, rfl⟩
  have hBodyEq :
      (forIn (m := Cone.Build) (List.range' 0 32 1) (#[] : Cone.Word) fun i out => do
        let z := if shift && decide (i + c ≥ 32) then Cone.noWire else xWord[(i + c) % 32]!
        let (_, r) ← gateOp (plusOp [xWord[(i + a) % 32]!, xWord[(i + b) % 32]!, z])
        pure (ForInStep.yield (out.push r))) =
      (forIn (m := Cone.Build) (List.range' 0 32 1) (#[] : Cone.Word)
        fun i out => do let out' ← sigStep i out; pure (ForInStep.yield out')) := by
    apply congrArg (forIn (m := Cone.Build) (List.range' 0 32 1) (#[] : Cone.Word))
    funext i out
    dsimp only [sigStep]
    rw [build_bind_pure_assoc]
  have hRunEq : res = loopRes := by
    dsimp only [res, sigmaOp]
    rw [hCap]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hR, build_run_bind, build_run_pure]
    rw [hBodyEq, hLoopEq]
    cases loopRes; rfl
  let Str : Nat → Cone.Word → Cone.Dag → Prop := fun k out dk =>
    IsPrefix d dk ∧ dk.size = d.size + k ∧ out.size = k ∧
    ∀ i < k, RealWire dk.size out[i]!
  let Sem : Cone.Dag → Array Int → Nat → Cone.Word → Cone.Dag → Prop := fun D w k out _ =>
    (∀ i < 32, IsBitInt (wireVal w (Cone.evaluate D w 1) xWord[i]!)) →
    ∀ i < k,
      let V := Cone.evaluate D w 1
      let z := if shift && decide (i + c ≥ 32) then Cone.noWire else xWord[(i + c) % 32]!
      IsBitInt w[d.size + i]! ∧ IsBitInt V[d.size + i]! ∧
      IsBitInt (wireVal w V out[i]!) ∧
      wireVal w V out[i]! =
        (wireVal w V xWord[(i + a) % 32]! + wireVal w V xWord[(i + b) % 32]! + wireVal w V z) % 2
  have hInv := build_forIn_range_zero_inv 32 (#[] : Cone.Word) sigStep Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, rfl, fun _ h => by omega⟩
    (fun k hk out dk ⟨hPreDk, hdkSz, houtSz, houtSc⟩ => by
      simp only [sigStep, build_run_bind, build_run_pure]
      let z := if shift && decide (k + c ≥ 32) then Cone.noWire else xWord[(k + c) % 32]!
      have hG := gateOp_plus_sound [xWord[(k + a) % 32]!, xWord[(k + b) % 32]!, z] dk (by omega)
      refine ⟨hG.2.2.1, IsPrefix.trans hPreDk hG.2.2.1, by rw [hG.2.2.2.1, hdkSz]; omega,
              by simp [Array.size_push, houtSz], ?_⟩
      intro i hi
      by_cases hik : i < k
      · rw [array_push_getElem!_lt out _ i (by omega)]
        exact RealWire.mono (houtSc i hik) hG.2.2.1.1
      · have hieq : i = k := by omega
        subst hieq
        rw [← houtSz, array_push_getElem!_eq, houtSz]
        exact hG.2.2.2.2.2.1)
    (fun _ _ _ _ _ _ h => by omega)
    (fun D w hAmb k hk out dk ⟨hPreDk, hdkSz, houtSz, _⟩ hSemK hPreD => by
      simp only [sigStep, build_run_bind, build_run_pure] at hPreD ⊢
      intro hxBits
      have hPrev := hSemK hxBits
      let z := if shift && decide (k + c ≥ 32) then Cone.noWire else xWord[(k + c) % 32]!
      have haMod : (k + a) % 32 < 32 := Nat.mod_lt _ (by decide)
      have hbMod : (k + b) % 32 < 32 := Nat.mod_lt _ (by decide)
      have hcMod : (k + c) % 32 < 32 := Nat.mod_lt _ (by decide)
      have hzSc : ScopedWire dk.size z := by
        dsimp only [z]
        split
        · exact Or.inr (Or.inl rfl)
        · exact ScopedWire.mono (hxSc _ hcMod).toScoped hPreDk.1
      have hzBit : IsBitInt (wireVal w (Cone.evaluate D w 1) z) := by
        dsimp only [z]
        split
        · rw [wireVal_noWire]; exact isBitInt_zero
        · exact hxBits _ hcMod
      have hScList : ∀ u ∈ [xWord[(k + a) % 32]!, xWord[(k + b) % 32]!, z], ScopedWire dk.size u := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact ScopedWire.mono (hxSc _ haMod).toScoped hPreDk.1
        · exact ScopedWire.mono (hxSc _ hbMod).toScoped hPreDk.1
        · exact hzSc
      have haB := isBitInt_bounds (hxBits _ haMod)
      have hbB := isBitInt_bounds (hxBits _ hbMod)
      have hzB := isBitInt_bounds hzBit
      obtain ⟨gRes, hgEq⟩ :
          ∃ p, (gateOp (plusOp [xWord[(k + a) % 32]!, xWord[(k + b) % 32]!, z])).run dk = p :=
        ⟨_, rfl⟩
      have hGB := gateOp_plus_sound [xWord[(k + a) % 32]!, xWord[(k + b) % 32]!, z] dk (by omega)
      dsimp only at hGB; rw [hgEq] at hGB hPreD ⊢
      have hG := hGB.2.2.2.2.2.2 D w hPreD hAmb hScList (by simp only [wireSum]; omega)
      intro i hi
      by_cases hik : i < k
      · rw [array_push_getElem!_lt out _ i (by omega)]
        exact hPrev i hik
      · have hieq : i = k := by omega
        subst hieq
        rw [← houtSz, array_push_getElem!_eq, houtSz, ← hdkSz]
        refine ⟨hG.1, hG.2.1, hG.2.2.2.1, ?_⟩
        have hModEq := hG.2.2.2.2.2.1
        simp only [wireSum, Int.add_zero] at hModEq
        rw [hModEq, Int.add_assoc])
  suffices ∀ (p : Cone.Word × Cone.Dag), p = loopRes →
      (IsPrefix d p.2 ∧ p.2.size = d.size + 32 ∧ p.1.size = 32 ∧
       (∀ i < 32, RealWire p.2.size p.1[i]!) ∧
       (∀ D w (x : UInt32), IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         (∀ i < 32, IsBitInt (wireVal w V xWord[i]!)) →
         wordVal w V xWord = x.toNat →
         (∀ i < 32, IsBitInt w[d.size + i]! ∧ IsBitInt V[d.size + i]! ∧
                   IsBitInt (wireVal w V p.1[i]!)) ∧
         wordVal w V p.1 = (shaSigma x a b c shift).toNat)) from
    this res hRunEq
  rintro p hpEq
  subst p
  rw [hLoopEq] at hInv
  obtain ⟨hPre, ⟨_, hd'Sz, houtSz, houtSc⟩, hSem⟩ := hInv
  refine ⟨hPre, hd'Sz, houtSz, houtSc, ?_⟩
  intro D w x hPreD hAmb V hxBits hxVal
  have hEl := hSem D w hPreD hAmb hxBits
  refine ⟨fun i hi => ⟨(hEl i hi).1, (hEl i hi).2.1, (hEl i hi).2.2.1⟩, ?_⟩
  have hBitAt : ∀ k < 32,
      wireVal w V xWord[k]! = Int.ofNat ((x.toNat.testBit k).toNat) := by
    intro k hk
    have h1 := wordVal_bit w V xWord (by rw [hxSz]; exact hxBits) k (by rw [hxSz]; exact hk)
    rw [hxVal, shr_mod2_eq_testBit_toNat] at h1
    exact h1.symm
  refine (wordVal_eq_of_bits w V loopRes.1 (shaSigma x a b c shift).toNat
    (by rw [houtSz]; exact (shaSigma x a b c shift).toNat_lt) ?_).2
  intro i hi
  have hi32 : i < 32 := by omega
  rw [(hEl i hi32).2.2.2, shr_mod2_eq_testBit_toNat]
  unfold shaSigma
  rw [UInt32.toNat_xor, Nat.testBit_xor, UInt32.toNat_xor, Nat.testBit_xor,
      shaRot_testBit x a ha i hi32, shaRot_testBit x b hb i hi32,
      hBitAt ((i + a) % 32) (Nat.mod_lt _ (by decide)),
      hBitAt ((i + b) % 32) (Nat.mod_lt _ (by decide))]
  cases shift
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    rw [shaRot_testBit x c hc i hi32, hBitAt ((i + c) % 32) (Nat.mod_lt _ (by decide)),
        xor3_bool_mod2]
  · simp only [Bool.true_and, ite_true]
    rw [shaShr_testBit x c hc i]
    by_cases hge : i + c ≥ 32
    · simp only [hge, decide_true, ite_true, wireVal_noWire]
      change (Int.ofNat _ + Int.ofNat _ + Int.ofNat (false.toNat)) % 2 = _
      rw [← xor3_bool_mod2]
    · simp only [hge, decide_false, Bool.false_eq_true, ite_false]
      rw [hBitAt ((i + c) % 32) (Nat.mod_lt _ (by decide)), xor3_bool_mod2]

/-- Weighted natural sum of per-bit wire sums `∑_{i < k} (wireSum w v (xs i)).toNat * 2^i`. -/
def bitWeightedSum (w v : Array Int) (xs : Nat → List Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bitWeightedSum w v xs k + (wireSum w v (xs k)).toNat * 2 ^ k

private theorem int_wide_toNat_decomp (p q r l pr s : Int)
    (hp : IsBitInt p) (hq : IsBitInt q) (hr : IsBitInt r)
    (hl : IsBitInt l) (hpr : IsBitInt pr) (hs : 0 ≤ s)
    (hEq : 4 * q + 2 * p + r = l + (pr + s)) :
    4 * q.toNat + 2 * p.toNat + r.toNat = l.toNat + pr.toNat + s.toNat := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
    rcases hl with rfl | rfl <;> rcases hpr with rfl | rfl <;> omega

private theorem wideWord_step_arith (outVal pNat qNat rNat lNat hNat prevNat sNat bws k : Nat)
    (hDecomp : 4 * qNat + 2 * pNat + rNat = lNat + prevNat + sNat)
    (hPrev : outVal + (lNat + prevNat + 2 * hNat) * 2 ^ k = bws) :
    outVal + rNat * 2 ^ k + (pNat + hNat + 2 * qNat) * 2 ^ (k + 1) = bws + sNat * 2 ^ k := by
  have hFac : rNat + (pNat + hNat + 2 * qNat) * 2 = (lNat + prevNat + 2 * hNat) + sNat := by
    omega
  have hPow : rNat * 2 ^ k + (pNat + hNat + 2 * qNat) * 2 ^ (k + 1) =
              (rNat + (pNat + hNat + 2 * qNat) * 2) * 2 ^ k := by
    rw [Nat.pow_succ, ← Nat.mul_assoc (pNat + hNat + 2 * qNat) (2 ^ k) 2,
        Nat.mul_comm (pNat + hNat + 2 * qNat) (2 ^ k),
        Nat.mul_assoc (2 ^ k) (pNat + hNat + 2 * qNat) 2,
        Nat.mul_comm (2 ^ k) ((pNat + hNat + 2 * qNat) * 2), ← Nat.add_mul]
  rw [Nat.add_assoc, hPow, hFac, Nat.add_mul, ← Nat.add_assoc, hPrev]

/-- Soundness of `wideWordOp xs` (`64` rows):
    across 32 bit positions with 2-position carry delay `(l, h, prev)`, whenever
    each `xs i` is scoped and `0 ≤ wireSum w V (xs i) ≤ 5`, any boolean `(w, V)`
    forces `wordVal w V out = (bitWeightedSum w V xs 32) % 2^32`. -/
theorem wideWord_sound (xs : Nat → List Nat)
    (d : Cone.Dag) (hdLt : d.size + 64 ≤ 32767)
    (hxsSc : ∀ i < 32, ∀ u ∈ xs i, ScopedWire d.size u) :
    let res := (wideWordOp xs).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 64 ∧ res.1.size = 32 ∧
    (∀ i < 32, RealWire res.2.size res.1[i]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ i < 32, 0 ≤ wireSum w V (xs i) ∧ wireSum w V (xs i) ≤ 5) →
      (∀ t < 64, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ i < 32, IsBitInt (wireVal w V res.1[i]!)) ∧
      wordVal w V res.1 = (bitWeightedSum w V xs 32) % 2 ^ 32) := by
  intro res
  have hCap : (Array.emptyWithCapacity 32 : Cone.Word) = #[] := rfl
  have hR : [:32].size = 32 := by simp
  let wStep : Nat → (Cone.Word × Nat × Nat × Nat) → Cone.Build (Cone.Word × Nat × Nat × Nat) :=
    fun i st => do
      let pqr ← wideOp (st.2.1 :: st.2.2.2 :: xs i)
      pure (st.1.push pqr.2.2, pqr.1, pqr.2.1, st.2.2.1)
  obtain ⟨loopRes, hLoopEq⟩ :
      ∃ p, (forIn (m := Cone.Build) (List.range' 0 32 1)
        ((#[] : Cone.Word), Cone.noWire, Cone.noWire, Cone.noWire)
        (fun i st => do let st' ← wStep i st; pure (ForInStep.yield st'))).run d = p :=
    ⟨_, rfl⟩
  have hBodyEq :
      (forIn (m := Cone.Build) (List.range' 0 32 1)
        ((#[] : Cone.Word), Cone.noWire, Cone.noWire, Cone.noWire) fun i st => do
          let (p, q, r) ← wideOp (st.2.1 :: st.2.2.2 :: xs i)
          pure (ForInStep.yield (st.1.push r, p, q, st.2.2.1))) =
      (forIn (m := Cone.Build) (List.range' 0 32 1)
        ((#[] : Cone.Word), Cone.noWire, Cone.noWire, Cone.noWire)
        fun i st => do let st' ← wStep i st; pure (ForInStep.yield st')) := by
    apply congrArg (forIn (m := Cone.Build) (List.range' 0 32 1)
      ((#[] : Cone.Word), Cone.noWire, Cone.noWire, Cone.noWire))
    funext i st
    dsimp only [wStep]
    rw [build_bind_pure_assoc]
  have hRunEq : res = (loopRes.1.1, loopRes.2) := by
    dsimp only [res, wideWordOp]
    rw [hCap]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hR, build_run_bind, build_run_pure]
    rw [hBodyEq, hLoopEq]
  let Str : Nat → (Cone.Word × Nat × Nat × Nat) → Cone.Dag → Prop := fun k st dk =>
    IsPrefix d dk ∧ dk.size = d.size + 2 * k ∧ st.1.size = k ∧
    ScopedWire dk.size st.2.1 ∧ ScopedWire dk.size st.2.2.1 ∧ ScopedWire dk.size st.2.2.2 ∧
    ∀ i < k, RealWire dk.size st.1[i]!
  let Sem : Cone.Dag → Array Int → Nat → (Cone.Word × Nat × Nat × Nat) → Cone.Dag → Prop :=
    fun D w k st _ =>
      (∀ i < 32, 0 ≤ wireSum w (Cone.evaluate D w 1) (xs i) ∧
                 wireSum w (Cone.evaluate D w 1) (xs i) ≤ 5) →
      let V := Cone.evaluate D w 1
      IsBitInt (wireVal w V st.2.1) ∧
      IsBitInt (wireVal w V st.2.2.1) ∧
      IsBitInt (wireVal w V st.2.2.2) ∧
      (∀ t < 2 * k, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ i < k, IsBitInt (wireVal w V st.1[i]!)) ∧
      wordVal w V st.1 +
        ((wireVal w V st.2.1).toNat + (wireVal w V st.2.2.2).toNat +
          2 * (wireVal w V st.2.2.1).toNat) * 2 ^ k =
        bitWeightedSum w V xs k
  have hInv := build_forIn_range_zero_inv 32
    ((#[] : Cone.Word), Cone.noWire, Cone.noWire, Cone.noWire) wStep Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, rfl,
     Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), fun _ h => by omega⟩
    (fun k hk st dk ⟨hPreDk, hdkSz, houtSz, hlSc, hhSc, hpSc, houtSc⟩ => by
      simp only [wStep, build_run_bind, build_run_pure]
      have hW := wideOp_sound (st.2.1 :: st.2.2.2 :: xs k) dk (by omega)
      refine ⟨hW.2.2.2.1, IsPrefix.trans hPreDk hW.2.2.2.1,
              by rw [hW.2.2.2.2.1, hdkSz]; omega,
              by simp [Array.size_push, houtSz],
              hW.2.2.2.2.2.1.toScoped, hW.2.2.2.2.2.2.1.toScoped,
              ScopedWire.mono hhSc hW.2.2.2.1.1, ?_⟩
      intro i hi
      by_cases hik : i < k
      · rw [array_push_getElem!_lt st.1 _ i (by omega)]
        exact RealWire.mono (houtSc i hik) hW.2.2.2.1.1
      · have hieq : i = k := by omega
        subst hieq
        rw [← houtSz, array_push_getElem!_eq, houtSz]
        exact hW.2.2.2.2.2.2.2.1)
    (fun _ _ _ _ _ =>
      ⟨by rw [wireVal_noWire]; exact isBitInt_zero,
       by rw [wireVal_noWire]; exact isBitInt_zero,
       by rw [wireVal_noWire]; exact isBitInt_zero,
       fun _ h => by omega, fun _ h => by omega,
       by simp [wordVal, listBitsToNat, bitWeightedSum]⟩)
    (fun D w hAmb k hk st dk ⟨hPreDk, hdkSz, houtSz, hlSc, _, hpSc, _⟩ hSemK hPreD => by
      simp only [wStep, build_run_bind, build_run_pure] at hPreD ⊢
      intro hXsBnd
      obtain ⟨hlBit, hhBit, hpBit, hPrevWV, houtBits, hPrevEq⟩ := hSemK hXsBnd
      obtain ⟨wRes, hwEq⟩ : ∃ p, (wideOp (st.2.1 :: st.2.2.2 :: xs k)).run dk = p := ⟨_, rfl⟩
      have hWB := wideOp_sound (st.2.1 :: st.2.2.2 :: xs k) dk (by omega)
      dsimp only at hWB; rw [hwEq] at hWB hPreD ⊢
      have hListSc : ∀ u ∈ st.2.1 :: st.2.2.2 :: xs k, ScopedWire dk.size u := by
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | rfl | hmem
        · exact hlSc
        · exact hpSc
        · exact ScopedWire.mono (hxsSc k hk u hmem) hPreDk.1
      have hlB := isBitInt_bounds hlBit
      have hpB := isBitInt_bounds hpBit
      have hxkB := hXsBnd k hk
      have hWS := hWB.2.2.2.2.2.2.2.2 D w hPreD hAmb hListSc (by simp only [wireSum]; omega)
      obtain ⟨hWL, hWH, hVL, hVH, hPBit, hQBit, hRBit, _, _, _, hDecomp⟩ := hWS
      refine ⟨hPBit, hQBit, hhBit, ?_, ?_, ?_⟩
      · intro t ht
        by_cases htOld : t < 2 * k
        · exact hPrevWV t htOld
        · have hcase : t = 2 * k ∨ t = 2 * k + 1 := by omega
          rcases hcase with rfl | rfl
          · rw [← hdkSz]; exact ⟨hWL, hVL⟩
          · have hIdx : dk.size + 1 = d.size + (2 * k + 1) := by omega
            rw [← hIdx]; exact ⟨hWH, hVH⟩
      · intro i hi
        by_cases hik : i < k
        · rw [array_push_getElem!_lt st.1 _ i (by omega)]
          exact houtBits i hik
        · have hieq : i = k := by omega
          subst hieq
          rw [← houtSz, array_push_getElem!_eq]
          exact hRBit
      · rw [wordVal_push, houtSz]
        dsimp only [bitWeightedSum]
        simp only [wireSum] at hDecomp
        have hNatDecomp := int_wide_toNat_decomp _ _ _ _ _ _
          hPBit hQBit hRBit hlBit hpBit hxkB.1 hDecomp
        exact wideWord_step_arith _ _ _ _ _ _ _ _ _ k hNatDecomp hPrevEq)
  suffices ∀ (p : Cone.Word × Cone.Dag), p = (loopRes.1.1, loopRes.2) →
      (IsPrefix d p.2 ∧ p.2.size = d.size + 64 ∧ p.1.size = 32 ∧
       (∀ i < 32, RealWire p.2.size p.1[i]!) ∧
       (∀ D w, IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         (∀ i < 32, 0 ≤ wireSum w V (xs i) ∧ wireSum w V (xs i) ≤ 5) →
         (∀ t < 64, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
         (∀ i < 32, IsBitInt (wireVal w V p.1[i]!)) ∧
         wordVal w V p.1 = (bitWeightedSum w V xs 32) % 2 ^ 32)) from
    this res hRunEq
  rintro p hpEq
  subst p
  rw [hLoopEq] at hInv
  obtain ⟨hPre, ⟨_, hd'Sz, houtSz, _, _, _, houtSc⟩, hSem⟩ := hInv
  refine ⟨hPre, hd'Sz, houtSz, houtSc, ?_⟩
  intro D w hPreD hAmb V hXsBnd
  obtain ⟨_, _, _, hWV, houtBits, hEq32⟩ := hSem D w hPreD hAmb hXsBnd
  have houtLt : wordVal w V loopRes.1.1 < 2 ^ 32 := by
    rw [← houtSz]
    exact wordVal_lt w V loopRes.1.1 (fun i hi => houtBits i (by omega))
  refine ⟨hWV, houtBits, ?_⟩
  rw [← hEq32, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt houtLt]

def u32PrefixVal (x : UInt32) (k : Nat) : Nat :=
  listBitsToNat ((List.range k).map (fun i => Int.ofNat ((x.toNat >>> i) % 2)))

theorem u32PrefixVal_zero (x : UInt32) : u32PrefixVal x 0 = 0 := rfl

theorem u32PrefixVal_succ (x : UInt32) (k : Nat) :
    u32PrefixVal x (k + 1) = u32PrefixVal x k + ((x.toNat >>> k) % 2) * 2 ^ k := by
  unfold u32PrefixVal
  rw [List.range_succ, List.map_append, List.map_singleton, listBitsToNat_append,
      List.length_map, List.length_range]
  rfl

theorem u32PrefixVal_full (x : UInt32) : u32PrefixVal x 32 = x.toNat := by
  let xs := (List.range 32).map (fun i => Int.ofNat ((x.toNat >>> i) % 2))
  change listBitsToNat xs = x.toNat
  have hlen : xs.length = 32 := by simp [xs]
  have hbits : ∀ b ∈ xs, IsBitInt b := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
    rcases Nat.mod_two_eq_zero_or_one (x.toNat >>> i) with h0 | h1
    · rw [h0]; exact isBitInt_zero
    · rw [h1]; exact isBitInt_one
  have hlt : listBitsToNat xs < 2 ^ 32 := by
    rw [← hlen]; exact listBitsToNat_lt xs hbits
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · have h1 := listBitsToNat_bit xs hbits i (by rw [hlen]; exact hi)
    simp only [xs, List.getElem_map, List.getElem_range] at h1
    have hinj := Int.ofNat.inj h1
    simp only [Nat.testBit]
    rw [Nat.and_comm 1 (listBitsToNat xs >>> i), Nat.and_one_is_mod,
        Nat.and_comm 1 (x.toNat >>> i), Nat.and_one_is_mod]
    dsimp only [xs]
    rw [hinj]
  · have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt hpow)]

theorem bitWeightedSum_eq_rec (w v : Array Int) (xs : Nat → List Nat)
    (f : Nat → Nat) (hf0 : f 0 = 0)
    (hfStep : ∀ k < 32, f (k + 1) = f k + (wireSum w v (xs k)).toNat * 2 ^ k) :
    bitWeightedSum w v xs 32 = f 32 := by
  have haux : ∀ k ≤ 32, bitWeightedSum w v xs k = f k := by
    intro k hk
    induction k with
    | zero => exact hf0.symm
    | succ k ih =>
      dsimp only [bitWeightedSum]
      rw [ih (by omega), hfStep k (by omega)]
  exact haux 32 (Nat.le_refl _)

def DataWire (n : Nat) (u : Nat) : Prop :=
  (u < n ∧ u < 32767) ∨ (∃ i, i < n ∧ i < 32767 ∧ u = SPLIFF_M + i)

theorem DataWire.mono {n₁ n₂ u : Nat} (h : DataWire n₁ u) (hle : n₁ ≤ n₂) : DataWire n₂ u := by
  rcases h with ⟨h1, h2⟩ | ⟨i, h1, h2, rfl⟩
  · exact Or.inl ⟨Nat.lt_of_lt_of_le h1 hle, h2⟩
  · exact Or.inr ⟨i, Nat.lt_of_lt_of_le h1 hle, h2, rfl⟩

theorem DataWire.toReal {n u : Nat} (h : DataWire n u) : RealWire n u := by
  rcases h with ⟨h1, _⟩ | h2
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

theorem DataWire.portWire_eq_wireVal {n u : Nat} (h : DataWire n u)
    (tr : BitTrace) (col : Nat) (w v : Array Int)
    (hTr : ∀ j < 32767, tr.w col j = w[j]! ∧ tr.v col j = v[j]!) :
    portWire tr col u = wireVal w v u := by
  rcases h with ⟨_, huB⟩ | ⟨i, _, hiB, rfl⟩
  · have hltM : u < SPLIFF_M := Nat.lt_trans huB (by decide : 32767 < SPLIFF_M)
    unfold portWire
    simp only [hltM, ite_true]
    rw [(hTr u huB).1, (wireVal_characterization w v u huB).2.2.1]
  · have hgeM : ¬ (SPLIFF_M + i < SPLIFF_M) := by omega
    unfold portWire
    simp only [hgeM, ite_false, Nat.add_sub_cancel_left]
    rw [(hTr i hiB).2, (wireVal_characterization w v i hiB).2.2.2]

theorem addWords_dataWires (x y : Cone.Word) (n : Nat) (hxSz : x.size = n)
    (d : Cone.Dag) (hdLt : d.size + n ≤ 32767) :
    let res := (addWordsOp x y).run d
    ∀ i < n, DataWire res.2.size res.1[i]! := by
  intro res
  have hCap : (Array.emptyWithCapacity x.size : Array Nat) = #[] := rfl
  have hR : [:n].size = n := by simp
  let addStep : Nat → (Cone.Word × Nat) → Cone.Build (Cone.Word × Nat) :=
    fun i st => do
      let pr ← gateOp (plusOp [x[i]!, y[i]!, st.2])
      pure (st.1.push pr.2, pr.1)
  obtain ⟨loopRes, hLoopEq⟩ :
      ∃ p, (forIn (m := Cone.Build) (List.range' 0 n 1) ((#[] : Cone.Word), Cone.noWire)
        (fun i st => do let st' ← addStep i st; pure (ForInStep.yield st'))).run d = p :=
    ⟨_, rfl⟩
  have hBodyEq :
      (forIn (m := Cone.Build) (List.range' 0 n 1) ((#[] : Cone.Word), Cone.noWire) fun i st => do
        let (q, r) ← gateOp (plusOp [x[i]!, y[i]!, st.2])
        pure (ForInStep.yield (st.1.push r, q))) =
      (forIn (m := Cone.Build) (List.range' 0 n 1) ((#[] : Cone.Word), Cone.noWire)
        fun i st => do let st' ← addStep i st; pure (ForInStep.yield st')) := by
    apply congrArg (forIn (m := Cone.Build) (List.range' 0 n 1) ((#[] : Cone.Word), Cone.noWire))
    funext i st
    dsimp only [addStep]
    rfl
  have hRunEq : res = (loopRes.1.1, loopRes.2) := by
    dsimp only [res, addWordsOp]
    rw [hCap, hxSz]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hR, build_run_bind, build_run_pure]
    rw [hBodyEq, hLoopEq]
  let Str : Nat → (Cone.Word × Nat) → Cone.Dag → Prop := fun k st dk =>
    dk.size = d.size + k ∧ st.1.size = k ∧ ∀ i < k, DataWire dk.size st.1[i]!
  have hInv := build_forIn_range_zero_inv n ((#[] : Cone.Word), Cone.noWire)
    addStep Str (fun _ _ _ _ _ => True) d
    ⟨Nat.add_zero _, rfl, fun _ h => by omega⟩
    (fun k hk st dk ⟨hdkSz, houtSz, houtDW⟩ => by
      simp only [addStep, build_run_bind, build_run_pure]
      have hG := gateOp_plus_sound [x[k]!, y[k]!, st.2] dk (by omega)
      refine ⟨hG.2.2.1, by rw [hG.2.2.2.1, hdkSz]; omega, by simp [Array.size_push, houtSz], ?_⟩
      intro i hi
      by_cases hik : i < k
      · rw [array_push_getElem!_lt st.1 _ i (by omega)]
        exact DataWire.mono (houtDW i hik) hG.2.2.1.1
      · have hieq : i = k := by omega
        subst hieq
        rw [← houtSz, array_push_getElem!_eq, houtSz, hG.2.1]
        exact Or.inr ⟨dk.size, by rw [hG.2.2.2.1]; omega, by omega, rfl⟩)
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial)
  rw [hLoopEq] at hInv
  rw [hRunEq]
  exact hInv.2.1.2.2

/-- 32-bit boolean word predicate matching a `UInt32` value in little-endian bit order. -/
def WordMatchesU32 (w V : Array Int) (W : Cone.Word) (u : UInt32) : Prop :=
  W.size = 32 ∧ (∀ i < 32, IsBitInt (wireVal w V W[i]!)) ∧ wordVal w V W = u.toNat

theorem wordMatchesU32_bit {w V : Array Int} {W : Cone.Word} {u : UInt32}
    (h : WordMatchesU32 w V W u) (i : Nat) (hi : i < 32) :
    wireVal w V W[i]! = Int.ofNat ((u.toNat >>> i) % 2) ∧
    (wireVal w V W[i]!).toNat = (u.toNat >>> i) % 2 := by
  have h1 := wordVal_bit w V W (by rw [h.1]; exact h.2.1) i (by rw [h.1]; exact hi)
  rw [h.2.2] at h1
  refine ⟨h1.symm, ?_⟩
  rw [← h1]; rfl

theorem addWords32_u32_sound (x y : Cone.Word) (hxSz : x.size = 32) (hySz : y.size = 32)
    (d : Cone.Dag) (hdLt : d.size + 32 ≤ 32767)
    (hxSc : ∀ i < 32, RealWire d.size x[i]!)
    (hySc : ∀ i < 32, RealWire d.size y[i]!) :
    let res := (addWordsOp x y).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 32 ∧ res.1.size = 32 ∧
    (∀ i < 32, DataWire res.2.size res.1[i]!) ∧
    (∀ i < 32, RealWire res.2.size res.1[i]!) ∧
    (∀ D w (ux uy : UInt32), IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      WordMatchesU32 w V x ux → WordMatchesU32 w V y uy →
      (∀ t < 32, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      WordMatchesU32 w V res.1 (ux + uy)) := by
  have hA := addWords_sound x y 32 hxSz hySz d hdLt hxSc hySc
  have hDW := addWords_dataWires x y 32 hxSz d hdLt
  refine ⟨hA.1, hA.2.1, hA.2.2.1, hDW, hA.2.2.2.1, ?_⟩
  intro D w ux uy hPreD hAmb V hxM hyM
  have hS := hA.2.2.2.2 D w hPreD hAmb hxM.2.1 hyM.2.1
  refine ⟨fun t ht => ⟨(hS.1 t ht).1, (hS.1 t ht).2.1⟩,
          hA.2.2.1, fun i hi => (hS.1 i hi).2.2, ?_⟩
  rw [hS.2.2, hxM.2.2, hyM.2.2, UInt32.toNat_add]

private theorem u32_add4_toNat_mod (u1 u2 u3 u4 : UInt32) :
    (u1.toNat + u2.toNat + u3.toNat + u4.toNat) % 2 ^ 32 = (u1 + u2 + u3 + u4).toNat := by
  simp only [UInt32.toNat_add]
  omega

private theorem u32_add3_assoc_toNat_mod (u1 u2 u3 : UInt32) :
    (u1.toNat + u2.toNat + u3.toNat) % 2 ^ 32 = (u1 + (u2 + u3)).toNat := by
  simp only [UInt32.toNat_add]
  omega

private theorem u32_add5_toNat_mod (u1 u2 u3 u4 u5 : UInt32) :
    (u1.toNat + u2.toNat + u3.toNat + u4.toNat + u5.toNat) % 2 ^ 32 =
    (u1 + u2 + u3 + u4 + u5).toNat := by
  simp only [UInt32.toNat_add]
  omega

theorem wideWord_sum4_u32_sound (w1 w2 w3 w4 : Cone.Word)
    (d : Cone.Dag) (hdLt : d.size + 64 ≤ 32767)
    (h1Sc : ∀ i < 32, RealWire d.size w1[i]!)
    (h2Sc : ∀ i < 32, RealWire d.size w2[i]!)
    (h3Sc : ∀ i < 32, RealWire d.size w3[i]!)
    (h4Sc : ∀ i < 32, RealWire d.size w4[i]!) :
    let res := (wideWordOp (fun i => [w1[i]!, w2[i]!, w3[i]!, w4[i]!])).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 64 ∧ res.1.size = 32 ∧
    (∀ i < 32, RealWire res.2.size res.1[i]!) ∧
    (∀ D w (u1 u2 u3 u4 : UInt32), IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      WordMatchesU32 w V w1 u1 → WordMatchesU32 w V w2 u2 →
      WordMatchesU32 w V w3 u3 → WordMatchesU32 w V w4 u4 →
      (∀ t < 64, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      WordMatchesU32 w V res.1 (u1 + u2 + u3 + u4)) := by
  let xs : Nat → List Nat := fun i => [w1[i]!, w2[i]!, w3[i]!, w4[i]!]
  have hW := wideWord_sound xs d hdLt (fun i hi u hu => by
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact (h1Sc i hi).toScoped
    · exact (h2Sc i hi).toScoped
    · exact (h3Sc i hi).toScoped
    · exact (h4Sc i hi).toScoped)
  refine ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, ?_⟩
  intro D w u1 u2 u3 u4 hPreD hAmb V hm1 hm2 hm3 hm4
  have hBnd : ∀ i < 32, 0 ≤ wireSum w V (xs i) ∧ wireSum w V (xs i) ≤ 5 := by
    intro i hi
    have b1 := isBitInt_bounds (hm1.2.1 i hi)
    have b2 := isBitInt_bounds (hm2.2.1 i hi)
    have b3 := isBitInt_bounds (hm3.2.1 i hi)
    have b4 := isBitInt_bounds (hm4.2.1 i hi)
    simp only [xs, wireSum]; omega
  obtain ⟨hWV, houtBits, houtVal⟩ := hW.2.2.2.2 D w hPreD hAmb hBnd
  refine ⟨hWV, hW.2.2.1, houtBits, ?_⟩
  have hRec := bitWeightedSum_eq_rec w V xs
    (fun k => u32PrefixVal u1 k + u32PrefixVal u2 k + u32PrefixVal u3 k + u32PrefixVal u4 k)
    rfl
    (fun k hk => by
      rw [u32PrefixVal_succ, u32PrefixVal_succ, u32PrefixVal_succ, u32PrefixVal_succ]
      have e1 := (wordMatchesU32_bit hm1 k hk).1
      have e2 := (wordMatchesU32_bit hm2 k hk).1
      have e3 := (wordMatchesU32_bit hm3 k hk).1
      have e4 := (wordMatchesU32_bit hm4 k hk).1
      have hSum : (wireSum w V (xs k)).toNat =
          (u1.toNat >>> k) % 2 + (u2.toNat >>> k) % 2 +
          (u3.toNat >>> k) % 2 + (u4.toNat >>> k) % 2 := by
        simp only [xs, wireSum, e1, e2, e3, e4, Int.add_zero, Int.ofNat_eq_natCast]
        norm_cast
        rw [← Nat.add_assoc, ← Nat.add_assoc]
        rfl
      rw [hSum, Nat.add_mul, Nat.add_mul, Nat.add_mul]
      omega)
  rw [houtVal, hRec, u32PrefixVal_full, u32PrefixVal_full, u32PrefixVal_full,
      u32PrefixVal_full, u32_add4_toNat_mod]

theorem wideWord_sum3_u32_sound (w1 w2 w3 : Cone.Word)
    (d : Cone.Dag) (hdLt : d.size + 64 ≤ 32767)
    (h1Sc : ∀ i < 32, RealWire d.size w1[i]!)
    (h2Sc : ∀ i < 32, RealWire d.size w2[i]!)
    (h3Sc : ∀ i < 32, RealWire d.size w3[i]!) :
    let res := (wideWordOp (fun i => [w1[i]!, w2[i]!, w3[i]!])).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 64 ∧ res.1.size = 32 ∧
    (∀ i < 32, RealWire res.2.size res.1[i]!) ∧
    (∀ D w (u1 u2 u3 : UInt32), IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      WordMatchesU32 w V w1 u1 → WordMatchesU32 w V w2 u2 → WordMatchesU32 w V w3 u3 →
      (∀ t < 64, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      WordMatchesU32 w V res.1 (u1 + (u2 + u3))) := by
  let xs : Nat → List Nat := fun i => [w1[i]!, w2[i]!, w3[i]!]
  have hW := wideWord_sound xs d hdLt (fun i hi u hu => by
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact (h1Sc i hi).toScoped
    · exact (h2Sc i hi).toScoped
    · exact (h3Sc i hi).toScoped)
  refine ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, ?_⟩
  intro D w u1 u2 u3 hPreD hAmb V hm1 hm2 hm3
  have hBnd : ∀ i < 32, 0 ≤ wireSum w V (xs i) ∧ wireSum w V (xs i) ≤ 5 := by
    intro i hi
    have b1 := isBitInt_bounds (hm1.2.1 i hi)
    have b2 := isBitInt_bounds (hm2.2.1 i hi)
    have b3 := isBitInt_bounds (hm3.2.1 i hi)
    simp only [xs, wireSum]; omega
  obtain ⟨hWV, houtBits, houtVal⟩ := hW.2.2.2.2 D w hPreD hAmb hBnd
  refine ⟨hWV, hW.2.2.1, houtBits, ?_⟩
  have hRec := bitWeightedSum_eq_rec w V xs
    (fun k => u32PrefixVal u1 k + u32PrefixVal u2 k + u32PrefixVal u3 k)
    rfl
    (fun k hk => by
      rw [u32PrefixVal_succ, u32PrefixVal_succ, u32PrefixVal_succ]
      have e1 := (wordMatchesU32_bit hm1 k hk).1
      have e2 := (wordMatchesU32_bit hm2 k hk).1
      have e3 := (wordMatchesU32_bit hm3 k hk).1
      have hSum : (wireSum w V (xs k)).toNat =
          (u1.toNat >>> k) % 2 + (u2.toNat >>> k) % 2 + (u3.toNat >>> k) % 2 := by
        simp only [xs, wireSum, e1, e2, e3, Int.add_zero, Int.ofNat_eq_natCast]
        norm_cast
        rw [← Nat.add_assoc]
        rfl
      rw [hSum, Nat.add_mul, Nat.add_mul]
      omega)
  rw [houtVal, hRec, u32PrefixVal_full, u32PrefixVal_full, u32PrefixVal_full,
      u32_add3_assoc_toNat_mod]

theorem wideWord_t1_u32_sound (v7 t wj : Cone.Word) (ch : Array (Nat × Nat)) (kj : UInt32)
    (d : Cone.Dag) (hdLt : d.size + 64 ≤ 32767)
    (hv7Sc : ∀ i < 32, RealWire d.size v7[i]!)
    (htSc : ∀ i < 32, RealWire d.size t[i]!)
    (hchSc : ∀ i < 32, RealWire d.size ch[i]!.1 ∧ RealWire d.size ch[i]!.2)
    (hwjSc : ∀ i < 32, RealWire d.size wj[i]!) :
    let xs : Nat → List Nat := fun i =>
      let k := if (kj >>> i.toUInt32) &&& 1 == 1 then Cone.unitWire else Cone.noWire
      [v7[i]!, t[i]!, ch[i]!.1, ch[i]!.2, k, wj[i]!]
    let res := (wideWordOp xs).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 64 ∧ res.1.size = 32 ∧
    (∀ i < 32, RealWire res.2.size res.1[i]!) ∧
    (∀ D w (uh ut uch uw : UInt32), IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      WordMatchesU32 w V v7 uh → WordMatchesU32 w V t ut → WordMatchesU32 w V wj uw →
      (∀ i < 32, wireVal w V ch[i]!.1 + wireVal w V ch[i]!.2 =
                 Int.ofNat (((uch.toNat) >>> i) % 2)) →
      (∀ r < 64, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      WordMatchesU32 w V res.1 (uh + ut + uch + kj + uw)) := by
  intro xs
  have hW := wideWord_sound xs d hdLt (fun i hi u hu => by
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hv7Sc i hi).toScoped
    · exact (htSc i hi).toScoped
    · exact (hchSc i hi).1.toScoped
    · exact (hchSc i hi).2.toScoped
    · exact ScopedWire.mono (const_wire_val_eq #[] #[] kj i hi).1 (Nat.zero_le _)
    · exact (hwjSc i hi).toScoped)
  refine ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, ?_⟩
  intro D w uh ut uch uw hPreD hAmb V hmh hmt hmw hchEq
  have hXsVal : ∀ i < 32,
      wireSum w V (xs i) =
      Int.ofNat (((uh.toNat >>> i) % 2) + ((ut.toNat >>> i) % 2) +
                 ((uch.toNat >>> i) % 2) + ((kj.toNat >>> i) % 2) +
                 ((uw.toNat >>> i) % 2)) := by
    intro i hi
    have eh := (wordMatchesU32_bit hmh i hi).1
    have et := (wordMatchesU32_bit hmt i hi).1
    have ew := (wordMatchesU32_bit hmw i hi).1
    have ek := (const_wire_val_eq w V kj i hi).2.2
    have ech := hchEq i hi
    simp only [xs, wireSum, eh, et, ew, Int.add_zero]
    rw [ek]
    have hChAssoc :
        wireVal w V ch[i]!.1 +
          (wireVal w V ch[i]!.2 + (Int.ofNat (kj.toNat >>> i % 2) + Int.ofNat (uw.toNat >>> i % 2))) =
        (wireVal w V ch[i]!.1 + wireVal w V ch[i]!.2) +
          (Int.ofNat (kj.toNat >>> i % 2) + Int.ofNat (uw.toNat >>> i % 2)) := by omega
    rw [hChAssoc, ech]
    simp only [Int.ofNat_eq_natCast]
    omega
  have hBnd : ∀ i < 32, 0 ≤ wireSum w V (xs i) ∧ wireSum w V (xs i) ≤ 5 := by
    intro i hi
    rw [hXsVal i hi]
    simp only [Int.ofNat_eq_natCast]
    omega
  obtain ⟨hWV, houtBits, houtVal⟩ := hW.2.2.2.2 D w hPreD hAmb hBnd
  refine ⟨hWV, hW.2.2.1, houtBits, ?_⟩
  have hRec := bitWeightedSum_eq_rec w V xs
    (fun k => u32PrefixVal uh k + u32PrefixVal ut k + u32PrefixVal uch k +
              u32PrefixVal kj k + u32PrefixVal uw k)
    rfl
    (fun k hk => by
      rw [u32PrefixVal_succ, u32PrefixVal_succ, u32PrefixVal_succ,
          u32PrefixVal_succ, u32PrefixVal_succ, hXsVal k hk]
      have hToNat : (Int.ofNat (((uh.toNat >>> k) % 2) + ((ut.toNat >>> k) % 2) +
          ((uch.toNat >>> k) % 2) + ((kj.toNat >>> k) % 2) +
          ((uw.toNat >>> k) % 2))).toNat =
          ((uh.toNat >>> k) % 2) + ((ut.toNat >>> k) % 2) +
          ((uch.toNat >>> k) % 2) + ((kj.toNat >>> k) % 2) +
          ((uw.toNat >>> k) % 2) := rfl
      rw [hToNat, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
      omega)
  rw [houtVal, hRec, u32PrefixVal_full, u32PrefixVal_full, u32PrefixVal_full,
      u32PrefixVal_full, u32PrefixVal_full, u32_add5_toNat_mod]

end
end Smashies.ConeSemantics
