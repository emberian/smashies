-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.Cone.Sha256

namespace Smashies.ConeSemantics
open Spliff SpliffAbi PositiveConeGram.Gates PublicWiringBridge

noncomputable section

/-! ## Complete `32,768`-Row `Cone.template` / `Cone.dag` End-to-End Soundness -/

def sumsLoopBuild : Cone.Build (Array Cone.Word) :=
  forIn (m := Cone.Build) [:9] (#[] : Array Cone.Word) fun _ sums => do
    let x ← Cone.inputs 66
    let y ← Cone.inputs 66
    let z ← addWordsOp x y
    pure (ForInStep.yield (sums.push z))

theorem sumsLoopBuild_sound (d : Cone.Dag) (hdLt : d.size + 1782 ≤ 32767) :
    let res := sumsLoopBuild.run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 1782 ∧ res.1.size = 9 ∧
    (∀ s < 9, res.1[s]!.size = 66 ∧ ∀ i < 66, RealWire res.2.size res.1[s]![i]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ r < 1782, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ s < 9,
        let xVal := listBitsToNat ((List.range 66).map (fun i => w[d.size + 198 * s + i]!))
        let yVal := listBitsToNat ((List.range 66).map (fun i => w[d.size + 198 * s + 66 + i]!))
        (∀ i < 66, IsBitInt (wireVal w V res.1[s]![i]!)) ∧
        wordVal w V res.1[s]! = (xVal + yVal) % 2 ^ 66 ∧
        (xVal < 2 ^ 64 → yVal < 2 ^ 64 → wordVal w V res.1[s]! = xVal + yVal))) := by
  unfold sumsLoopBuild
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hR : [:9].size = 9 := by simp
  rw [hR]
  let stepFn : Nat → Array Cone.Word → Cone.Build (Array Cone.Word) := fun _ sums => do
    let x ← Cone.inputs 66
    let y ← Cone.inputs 66
    let z ← addWordsOp x y
    pure (sums.push z)
  let Str : Nat → Array Cone.Word → Cone.Dag → Prop := fun m sums dm =>
    IsPrefix d dm ∧ dm.size = d.size + 198 * m ∧ sums.size = m ∧
    ∀ s < m, sums[s]!.size = 66 ∧ ∀ i < 66, RealWire dm.size sums[s]![i]!
  let Sem : Cone.Dag → Array Int → Nat → Array Cone.Word → Cone.Dag → Prop :=
    fun D w m sums _ =>
      let V := Cone.evaluate D w 1
      (∀ r < 198 * m, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ s < m,
        let xVal := listBitsToNat ((List.range 66).map (fun i => w[d.size + 198 * s + i]!))
        let yVal := listBitsToNat ((List.range 66).map (fun i => w[d.size + 198 * s + 66 + i]!))
        (∀ i < 66, IsBitInt (wireVal w V sums[s]![i]!)) ∧
        wordVal w V sums[s]! = (xVal + yVal) % 2 ^ 66 ∧
        (xVal < 2 ^ 64 → yVal < 2 ^ 64 → wordVal w V sums[s]! = xVal + yVal))
  have hInv := build_forIn_range_zero_inv 9 (#[] : Array Cone.Word) stepFn Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, rfl, fun _ h => by omega⟩
    (fun m hm sums dm ⟨hPreDm, hdmSz, hsumsSz, hsumsSc⟩ => by
      simp only [stepFn, build_run_bind, build_run_pure]
      obtain ⟨xRes, hxEq⟩ : ∃ p : Cone.Word × Cone.Dag, (Cone.inputs 66).run dm = p := ⟨_, rfl⟩
      have hX := inputs_sound 66 dm
      dsimp only at hX; rw [hxEq] at hX ⊢
      obtain ⟨yRes, hyEq⟩ : ∃ p : Cone.Word × Cone.Dag, (Cone.inputs 66).run xRes.2 = p := ⟨_, rfl⟩
      have hY := inputs_sound 66 xRes.2
      dsimp only at hY; rw [hyEq] at hY ⊢
      have hPreXY : IsPrefix dm yRes.2 := IsPrefix.trans hX.1 hY.1
      obtain ⟨zRes, hzEq⟩ : ∃ p : Cone.Word × Cone.Dag, (addWordsOp xRes.1 yRes.1).run yRes.2 = p := ⟨_, rfl⟩
      have hZ := addWords_sound xRes.1 yRes.1 66 hX.2.2.1 hY.2.2.1 yRes.2
        (by rw [hY.2.1, hX.2.1]; omega)
        (fun i hi => RealWire.mono (hX.2.2.2.1 i hi).2 hY.1.1)
        (fun i hi => (hY.2.2.2.1 i hi).2)
      dsimp only at hZ; rw [hzEq] at hZ ⊢
      have hPreStep : IsPrefix dm zRes.2 := IsPrefix.trans hPreXY hZ.1
      refine ⟨hPreStep, IsPrefix.trans hPreDm hPreStep,
              by rw [hZ.2.1, hY.2.1, hX.2.1, hdmSz]; omega,
              by simp [Array.size_push, hsumsSz], ?_⟩
      intro s hs
      by_cases hsOld : s < m
      · rw [array_push_getElem!_lt sums zRes.1 s (by omega)]
        exact ⟨(hsumsSc s hsOld).1,
               fun i hi => RealWire.mono ((hsumsSc s hsOld).2 i hi) hPreStep.1⟩
      · have hseq : s = m := by omega
        subst hseq
        rw [← hsumsSz, array_push_getElem!_eq]
        exact ⟨hZ.2.2.1, hZ.2.2.2.1⟩)
    (fun _ _ _ _ => ⟨fun _ h => by omega, fun _ h => by omega⟩)
    (fun D w hAmb m hm sums dm ⟨hPreDm, hdmSz, hsumsSz, _⟩ hSemM hPreD => by
      simp only [stepFn, build_run_bind, build_run_pure] at hPreD ⊢
      obtain ⟨hPrevWV, hPrevS⟩ := hSemM
      obtain ⟨xRes, hxEq⟩ : ∃ p : Cone.Word × Cone.Dag, (Cone.inputs 66).run dm = p := ⟨_, rfl⟩
      have hX := inputs_sound 66 dm
      dsimp only at hX; rw [hxEq] at hX hPreD ⊢
      obtain ⟨yRes, hyEq⟩ : ∃ p : Cone.Word × Cone.Dag, (Cone.inputs 66).run xRes.2 = p := ⟨_, rfl⟩
      have hY := inputs_sound 66 xRes.2
      dsimp only at hY; rw [hyEq] at hY hPreD ⊢
      obtain ⟨zRes, hzEq⟩ : ∃ p : Cone.Word × Cone.Dag, (addWordsOp xRes.1 yRes.1).run yRes.2 = p := ⟨_, rfl⟩
      have hZ := addWords_sound xRes.1 yRes.1 66 hX.2.2.1 hY.2.2.1 yRes.2
        (by rw [hY.2.1, hX.2.1]; omega)
        (fun i hi => RealWire.mono (hX.2.2.2.1 i hi).2 hY.1.1)
        (fun i hi => (hY.2.2.2.1 i hi).2)
      dsimp only at hZ; rw [hzEq] at hZ hPreD ⊢
      have hPreYD : IsPrefix yRes.2 D := IsPrefix.trans hZ.1 hPreD
      have hPreXD : IsPrefix xRes.2 D := IsPrefix.trans hY.1 hPreYD
      have hXLeM : xRes.2.size ≤ SPLIFF_M :=
        Nat.le_of_lt (Nat.lt_of_le_of_lt (by rw [hX.2.1, hdmSz]; omega : xRes.2.size ≤ 32767)
          (by decide : 32767 < SPLIFF_M))
      have hYLeM : yRes.2.size ≤ SPLIFF_M :=
        Nat.le_of_lt (Nat.lt_of_le_of_lt (by rw [hY.2.1, hX.2.1, hdmSz]; omega : yRes.2.size ≤ 32767)
          (by decide : 32767 < SPLIFF_M))
      have hXSem := hX.2.2.2.2 D w hXLeM hPreXD hAmb
      have hYSem := hY.2.2.2.2 D w hYLeM hPreYD hAmb
      have hZSem := hZ.2.2.2.2 D w hPreD hAmb
        (fun i hi => (hXSem.1 i hi).2.2.2)
        (fun i hi => (hYSem.1 i hi).2.2.2)
      refine ⟨?_, ?_⟩
      · intro r hr
        by_cases hrOld : r < 198 * m
        · exact hPrevWV r hrOld
        · by_cases hr66 : r < 198 * m + 66
          · have hSub := hXSem.1 (r - 198 * m) (by omega)
            rw [hdmSz] at hSub
            have hIdx : d.size + 198 * m + (r - 198 * m) = d.size + r := by omega
            rw [hIdx] at hSub
            exact ⟨hSub.2.2.1, by rw [hSub.2.1]; exact hSub.2.2.1⟩
          · by_cases hr132 : r < 198 * m + 132
            · have hSub := hYSem.1 (r - (198 * m + 66)) (by omega)
              rw [hX.2.1, hdmSz] at hSub
              have hIdx : d.size + 198 * m + 66 + (r - (198 * m + 66)) = d.size + r := by omega
              rw [hIdx] at hSub
              exact ⟨hSub.2.2.1, by rw [hSub.2.1]; exact hSub.2.2.1⟩
            · have hSub := hZSem.1 (r - (198 * m + 132)) (by omega)
              rw [hY.2.1, hX.2.1, hdmSz] at hSub
              have hIdx : d.size + 198 * m + 66 + 66 + (r - (198 * m + 132)) = d.size + r := by omega
              rw [hIdx] at hSub
              exact ⟨hSub.1, hSub.2.1⟩
      · intro s hs
        by_cases hsOld : s < m
        · rw [array_push_getElem!_lt sums zRes.1 s (by omega)]
          exact hPrevS s hsOld
        · have hseq : s = m := by omega
          subst hseq
          rw [← hsumsSz, array_push_getElem!_eq, hsumsSz]
          have hxValEq : wordVal w (Cone.evaluate D w 1) xRes.1 =
              listBitsToNat ((List.range 66).map (fun i => w[d.size + 198 * s + i]!)) := by
            rw [hXSem.2, hdmSz]
          have hyValEq : wordVal w (Cone.evaluate D w 1) yRes.1 =
              listBitsToNat ((List.range 66).map (fun i => w[d.size + 198 * s + 66 + i]!)) := by
            rw [hYSem.2, hX.2.1, hdmSz]
          refine ⟨fun i hi => (hZSem.1 i hi).2.2, ?_, ?_⟩
          · rw [hZSem.2.2, hxValEq, hyValEq]
          · intro hxLt hyLt
            rw [hZSem.2.2, hxValEq, hyValEq, Nat.mod_eq_of_lt (by omega)])
  obtain ⟨hPre, ⟨_, hd'Sz, hsums9Sz, hsums9Sc⟩, hSem⟩ := hInv
  have hd'1782 : d.size + 198 * 9 = d.size + 1782 :=
    congrArg (d.size + ·) (by decide : 198 * 9 = 1782)
  rw [hd'1782] at hd'Sz
  exact ⟨hPre, hd'Sz, hsums9Sz, hsums9Sc, fun D w hPreD hAmb => hSem D w hPreD hAmb⟩

def templateTailBuild (digest product : Cone.Word) (selected : Nat) (sums : Array Cone.Word) :
    Cone.Build Cone.Ports := do
  let n := (← get).size
  discard (Cone.inputs (SPLIFF_M - n))
  return ⟨digest, product, selected, sums⟩

theorem templateTailBuild_run (digest product : Cone.Word) (selected : Nat)
    (sums : Array Cone.Word) (d : Cone.Dag) :
    (templateTailBuild digest product selected sums).run d =
    (⟨digest, product, selected, sums⟩, ((Cone.inputs (SPLIFF_M - d.size)).run d).2) := by
  rfl

def templateBuildMirror : Cone.Build Cone.Ports :=
  Bind.bind Cone.compression fun digest =>
  Bind.bind mulTileOp fun product =>
  Bind.bind lookupOp fun selected =>
  Bind.bind sumsLoopBuild fun sums =>
  templateTailBuild digest product selected sums

theorem cone_template_eq_mirror : Cone.template = templateBuildMirror.run #[] := by
  unfold Cone.template
  apply letFun_id_run _ templateBuildMirror (fun b => StateT.run b #[])
  unfold templateBuildMirror templateTailBuild
  refine bind_congr_eq rfl (fun digest => ?_)
  refine bind_congr_eq ?_ (fun product => ?_)
  · unfold mulTileOp
    refine bind_congr_eq rfl (fun xs => ?_)
    refine bind_congr_eq rfl (fun y => ?_)
    refine bind_congr_eq rfl (fun acc => ?_)
    refine bind_congr_eq ?_ (fun st => rfl)
    apply congrArg (forIn (m := Cone.Build) xs (acc, #[]))
    funext x st
    refine bind_congr_eq ?_ (fun inner => rfl)
    apply congrArg (forIn (m := Cone.Build) [:64] (st.2, Cone.noWire, #[]))
    funext j st2
    rfl
  refine bind_congr_eq ?_ (fun selected => ?_)
  · unfold lookupOp
    refine bind_congr_eq rfl (fun addr => ?_)
    refine bind_congr_eq rfl (fun xs => ?_)
    refine bind_congr_eq ?_ (fun fin => rfl)
    apply congrArg (forIn (m := Cone.Build) addr xs)
    funext s cur
    refine bind_congr_eq ?_ (fun next => rfl)
    apply congrArg (forIn (m := Cone.Build) [:cur.size / 2] #[])
    funext i next
    rfl
  refine bind_congr_eq ?_ (fun sums => rfl)
  unfold sumsLoopBuild
  apply congrArg (forIn (m := Cone.Build) [:9] #[])
  funext _ sums
  refine bind_congr_eq rfl (fun x => ?_)
  refine bind_congr_eq rfl (fun y => ?_)
  refine bind_congr_eq ?_ (fun z => rfl)
  unfold addWordsOp
  refine bind_congr_eq ?_ (fun st => rfl)
  apply congrArg (forIn (m := Cone.Build) [:x.size] (Array.emptyWithCapacity x.size, Cone.noWire))
  funext i st
  rfl

private theorem compression_sound_of_eq (d : Cone.Dag) (hdLt : d.size + 27648 ≤ 32767)
    {res : Cone.Word × Cone.Dag} (hEq : Cone.compression.run d = res) :
    IsPrefix d res.2 ∧ res.2.size = d.size + 27648 ∧ res.1.size = 256 ∧
    (∀ bit < 256, DataWire res.2.size res.1[bit]!) ∧
    (∀ D w (st : ShaState) (blk : ShaBlock),
      IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ bit < 256, w[d.size + bit]! = stateBits st bit) →
      (∀ k : Fin 16, ∀ i < 32,
        w[d.size + 256 + 32 * k.val + i]! = Int.ofNat (((blk k).toNat >>> i) % 2)) →
      (∀ r < 27648, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ bit < 256, IsBitInt (wireVal w V res.1[bit]!) ∧
                    wireVal w V res.1[bit]! = stateBits (sha256Compress st blk) bit)) := by
  cases hEq
  exact compression_sound d hdLt

set_option maxRecDepth 2048 in
private theorem compression_all_rows_bool (d : Cone.Dag) (hdLt : d.size + 27648 ≤ 32767)
    {res : Cone.Word × Cone.Dag} (hEq : Cone.compression.run d = res)
    (D : Cone.Dag) (w : Array Int) (hPreD : IsPrefix res.2 D) (hAmb : AmbientBool D w) :
    ∀ r < 27648, IsBitInt w[d.size + r]! ∧ IsBitInt (Cone.evaluate D w 1)[d.size + r]! := by
  have hC := compression_sound_of_eq d hdLt hEq
  -- Notice rows d.size .. d.size + 767 are empty input rows `[]` created by `inputsWordsLoop 8` and `inputsWordsLoop 16`:
  have hpEq := hEq
  rw [cone_compression_eq_compMirror] at hpEq
  unfold compMirror at hpEq
  obtain ⟨ivRes, hivEq⟩ : ∃ r : Array Cone.Word × Cone.Dag, (inputsWordsLoop 8).run d = r := ⟨_, rfl⟩
  rw [run_bind_step _ _ _ hivEq] at hpEq
  have hIV := inputsWordsLoop_sound 8 d (by omega)
  dsimp only at hIV; rw [hivEq] at hIV
  obtain ⟨w0Res, hw0Eq⟩ : ∃ r : Array Cone.Word × Cone.Dag, (inputsWordsLoop 16).run ivRes.2 = r := ⟨_, rfl⟩
  rw [run_bind_step _ _ _ hw0Eq] at hpEq
  have hW0 := inputsWordsLoop_sound 16 ivRes.2 (by rw [hIV.2.1]; omega)
  dsimp only at hW0; rw [hw0Eq] at hW0
  obtain ⟨wsRes, hwsEq⟩ : ∃ r : Array Cone.Word × Cone.Dag, (msgScheduleBuild w0Res.1).run w0Res.2 = r := ⟨_, rfl⟩
  rw [run_bind_step _ _ _ hwsEq] at hpEq
  have hWS := msgScheduleBuild_sound w0Res.1 hW0.2.2.1 w0Res.2 (by rw [hW0.2.1, hIV.2.1]; omega) hW0.2.2.2.1
  dsimp only at hWS; rw [hwsEq] at hWS
  have hPreIVWS : IsPrefix ivRes.2 wsRes.2 := IsPrefix.trans hW0.1 hWS.1
  obtain ⟨rdRes, hrdEq⟩ : ∃ r : Array Cone.Word × Cone.Dag, (shaRoundsBuild wsRes.1 ivRes.1).run wsRes.2 = r := ⟨_, rfl⟩
  rw [run_bind_step _ _ _ hrdEq] at hpEq
  have hRD := shaRoundsBuild_sound wsRes.1 ivRes.1 hIV.2.2.1 wsRes.2
    (by rw [hWS.2.1, hW0.2.1, hIV.2.1]; omega)
    hWS.2.2.2.1
    (fun k hk => ⟨(hIV.2.2.2.1 k hk).1, fun i hi => RealWire.mono ((hIV.2.2.2.1 k hk).2 i hi) hPreIVWS.1⟩)
  dsimp only at hRD; rw [hrdEq] at hRD
  have hPreIVRD : IsPrefix ivRes.2 rdRes.2 := IsPrefix.trans hPreIVWS hRD.1
  have hFF := feedForwardBuild_sound rdRes.1 ivRes.1 rdRes.2
    (by rw [hRD.2.1, hWS.2.1, hW0.2.1, hIV.2.1]; omega)
    hRD.2.2.2.1
    (fun k hk => ⟨(hIV.2.2.2.1 k hk).1, fun i hi => RealWire.mono ((hIV.2.2.2.1 k hk).2 i hi) hPreIVRD.1⟩)
  dsimp only at hFF; rw [hpEq] at hFF
  have hPreW0Res : IsPrefix w0Res.2 res.2 := IsPrefix.trans hWS.1 (IsPrefix.trans hRD.1 hFF.1)
  have hPreW0D : IsPrefix w0Res.2 D := IsPrefix.trans hPreW0Res hPreD
  have hPreIVD : IsPrefix ivRes.2 D := IsPrefix.trans hW0.1 hPreW0D
  have hIVSem := (hIV.2.2.2.2 D w hPreIVD hAmb).1
  have hW0Sem := (hW0.2.2.2.2 D w hPreW0D hAmb).1
  have h768Bit : ∀ r < 768, IsBitInt w[d.size + r]! := by
    intro r hr
    by_cases hr256 : r < 256
    · exact (hIVSem r hr256).1
    · have hSub := (hW0Sem (r - 256) (by omega)).1
      rw [hIV.2.1] at hSub
      have hIdx : d.size + 32 * 8 + (r - 256) = d.size + r := by omega
      rwa [hIdx] at hSub
  let wordAt : Nat → UInt32 := fun base =>
    UInt32.ofNat (listBitsToNat ((List.range 32).map (fun i => w[base + i]!)))
  let stW : ShaState := fun k => wordAt (d.size + 32 * k.val)
  let blkW : ShaBlock := fun k => wordAt (d.size + 256 + 32 * k.val)
  have hWordAtBit : ∀ base, (∀ i < 32, IsBitInt w[base + i]!) →
      ∀ i < 32, Int.ofNat (((wordAt base).toNat >>> i) % 2) = w[base + i]! := by
    intro base hBits i hi
    have hListBits : ∀ b ∈ (List.range 32).map (fun j => w[base + j]!), IsBitInt b := by
      intro b hb
      rcases List.mem_map.mp hb with ⟨j, hj, rfl⟩
      exact hBits j (List.mem_range.mp hj)
    have hLt32 : listBitsToNat ((List.range 32).map (fun j => w[base + j]!)) < 2 ^ 32 := by
      have := listBitsToNat_lt _ hListBits
      simpa using this
    have hToNat : (wordAt base).toNat = listBitsToNat ((List.range 32).map (fun j => w[base + j]!)) := by
      dsimp only [wordAt]
      exact Nat.mod_eq_of_lt hLt32
    rw [hToNat, listBitsToNat_bit _ hListBits i (by simpa using hi)]
    simp
  refine (hC.2.2.2.2 D w stW blkW hPreD hAmb ?_ ?_).1
  · intro bit hbit
    have hk : bit / 32 < 8 := by omega
    have hi : bit % 32 < 32 := by omega
    unfold stateBits
    simp only [hk, dite_true]
    have hBitEq := hWordAtBit (d.size + 32 * (bit / 32))
      (fun j hj => by
        have hIdx : d.size + 32 * (bit / 32) + j = d.size + (32 * (bit / 32) + j) := by omega
        rw [hIdx]; exact h768Bit _ (by omega))
      (bit % 32) hi
    dsimp only [stW]
    rw [hBitEq]
    congr 1; omega
  · intro k i hi
    have hBitEq := hWordAtBit (d.size + 256 + 32 * k.val)
      (fun j hj => by
        have hIdx : d.size + 256 + 32 * k.val + j = d.size + (256 + 32 * k.val + j) := by omega
        rw [hIdx]; exact h768Bit _ (by omega))
      i hi
    dsimp only [blkW]
    exact hBitEq.symm

private theorem mulTile_sound_of_eq (d : Cone.Dag) (hdLt : d.size + 2192 ≤ 32767)
    {res : Cone.Word × Cone.Dag} (hEq : mulTileOp.run d = res) :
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
  cases hEq
  exact mulTile_sound d hdLt

private theorem lookup_sound_of_eq (d : Cone.Dag) (hdLt : d.size + 1029 ≤ 32767)
    {res : Nat × Cone.Dag} (hEq : lookupOp.run d = res) :
    IsPrefix d res.2 ∧ res.2.size = d.size + 1029 ∧ RealWire res.2.size res.1 ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      let addrVal := listBitsToNat ((List.range 8).map (fun i => w[d.size + i]!))
      addrVal < 256 ∧
      (∀ j < 1029, IsBitInt w[d.size + j]! ∧ IsBitInt V[d.size + j]!) ∧
      IsBitInt (wireVal w V res.1) ∧
      wireVal w V res.1 = w[d.size + 8 + addrVal]!) := by
  cases hEq
  exact lookup_sound d hdLt

private theorem sumsLoopBuild_sound_of_eq (d : Cone.Dag) (hdLt : d.size + 1782 ≤ 32767)
    {res : Array Cone.Word × Cone.Dag} (hEq : sumsLoopBuild.run d = res) :
    IsPrefix d res.2 ∧ res.2.size = d.size + 1782 ∧ res.1.size = 9 ∧
    (∀ s < 9, res.1[s]!.size = 66 ∧ ∀ i < 66, RealWire res.2.size res.1[s]![i]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ r < 1782, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ s < 9,
        let xVal := listBitsToNat ((List.range 66).map (fun i => w[d.size + 198 * s + i]!))
        let yVal := listBitsToNat ((List.range 66).map (fun i => w[d.size + 198 * s + 66 + i]!))
        (∀ i < 66, IsBitInt (wireVal w V res.1[s]![i]!)) ∧
        wordVal w V res.1[s]! = (xVal + yVal) % 2 ^ 66 ∧
        (xVal < 2 ^ 64 → yVal < 2 ^ 64 → wordVal w V res.1[s]! = xVal + yVal))) := by
  cases hEq
  exact sumsLoopBuild_sound d hdLt

private theorem inputs_sound_of_eq (n : Nat) (d : Cone.Dag)
    {res : Cone.Word × Cone.Dag} (hEq : (Cone.inputs n).run d = res) :
    IsPrefix d res.2 ∧ res.2.size = d.size + n ∧ res.1.size = n ∧
    (∀ i < n, res.1[i]! = d.size + i ∧ RealWire res.2.size res.1[i]!) ∧
    (∀ D w, res.2.size ≤ SPLIFF_M → IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ i < n, wireVal w V res.1[i]! = w[d.size + i]! ∧
                V[d.size + i]! = w[d.size + i]! ∧
                IsBitInt w[d.size + i]! ∧ IsBitInt (wireVal w V res.1[i]!)) ∧
      wordVal w V res.1 = listBitsToNat ((List.range n).map (fun i => w[d.size + i]!))) := by
  cases hEq
  exact inputs_sound n d

def ConeTemplateSpec (tpl : Cone.Ports × Cone.Dag) : Prop :=
  tpl.2.size = SPLIFF_M ∧
  tpl.1.digest.size = 256 ∧
  tpl.1.product.size = 80 ∧
  tpl.1.sums.size = 9 ∧
  (∀ s < 9, tpl.1.sums[s]!.size = 66) ∧
  (∀ (w : Array Int),
    let V := Cone.evaluate tpl.2 w 1
    sqNorm V.toList = V.toList.sum →
    (∀ r < SPLIFF_M, IsBitInt w[r]! ∧ IsBitInt V[r]!) ∧
    (∀ (st : ShaState) (blk : ShaBlock),
      (∀ bit < 256, w[bit]! = stateBits st bit) →
      (∀ k : Fin 16, ∀ i < 32,
        w[256 + 32 * k.val + i]! = Int.ofNat (((blk k).toNat >>> i) % 2)) →
      ∀ bit < 256, IsBitInt (wireVal w V tpl.1.digest[bit]!) ∧
                   wireVal w V tpl.1.digest[bit]! = stateBits (sha256Compress st blk) bit) ∧
    (let xSlice := listBitsToNat ((List.range 16).map (fun i => w[27648 + i]!))
     let yVal := listBitsToNat ((List.range 64).map (fun i => w[27648 + 16 + i]!))
     let accVal := listBitsToNat ((List.range 64).map (fun i => w[27648 + 80 + i]!))
     xSlice < 2 ^ 16 ∧ yVal < 2 ^ 64 ∧ accVal < 2 ^ 64 ∧
     (∀ i < 80, IsBitInt (wireVal w V tpl.1.product[i]!)) ∧
     wordVal w V tpl.1.product = accVal + xSlice * yVal) ∧
    (let addrVal := listBitsToNat ((List.range 8).map (fun i => w[29840 + i]!))
     addrVal < 256 ∧
     IsBitInt (wireVal w V tpl.1.selected) ∧
     wireVal w V tpl.1.selected = w[29848 + addrVal]!) ∧
    (∀ s < 9,
      let xVal := listBitsToNat ((List.range 66).map (fun i => w[30869 + 198 * s + i]!))
      let yVal := listBitsToNat ((List.range 66).map (fun i => w[30869 + 198 * s + 66 + i]!))
      (∀ i < 66, IsBitInt (wireVal w V tpl.1.sums[s]![i]!)) ∧
      wordVal w V tpl.1.sums[s]! = (xVal + yVal) % 2 ^ 66 ∧
      (xVal < 2 ^ 64 → yVal < 2 ^ 64 → wordVal w V tpl.1.sums[s]! = xVal + yVal)))

set_option maxRecDepth 2048 in
theorem templateBuildMirror_sound (d : Cone.Dag) (hd0 : d.size = 0)
    {tpl : Cone.Ports × Cone.Dag} (hTplEq : templateBuildMirror.run d = tpl) :
    ConeTemplateSpec tpl := by
  unfold templateBuildMirror at hTplEq
  obtain ⟨cRes, hcEq⟩ : ∃ r : Cone.Word × Cone.Dag, Cone.compression.run d = r := ⟨_, rfl⟩
  rw [run_bind_step _ _ _ hcEq] at hTplEq
  have hC := compression_sound_of_eq d (by rw [hd0]; decide) hcEq
  have hcSz : cRes.2.size = 27648 := by rw [hC.2.1, hd0, Nat.zero_add]
  obtain ⟨mRes, hmEq⟩ : ∃ r : Cone.Word × Cone.Dag, mulTileOp.run cRes.2 = r := ⟨_, rfl⟩
  rw [run_bind_step _ _ _ hmEq] at hTplEq
  have hM := mulTile_sound_of_eq cRes.2 (by rw [hcSz]; decide) hmEq
  have hmSz : mRes.2.size = 29840 := by rw [hM.2.1, hcSz]
  obtain ⟨lRes, hlEq⟩ : ∃ r : Nat × Cone.Dag, lookupOp.run mRes.2 = r := ⟨_, rfl⟩
  rw [run_bind_step _ _ _ hlEq] at hTplEq
  have hL := lookup_sound_of_eq mRes.2 (by rw [hmSz]; decide) hlEq
  have hlSz : lRes.2.size = 30869 := by rw [hL.2.1, hmSz]
  obtain ⟨sRes, hsEq⟩ : ∃ r : Array Cone.Word × Cone.Dag, sumsLoopBuild.run lRes.2 = r := ⟨_, rfl⟩
  rw [run_bind_step _ _ _ hsEq] at hTplEq
  have hS := sumsLoopBuild_sound_of_eq lRes.2 (by rw [hlSz]; decide) hsEq
  have hsSz : sRes.2.size = 32651 := by rw [hS.2.1, hlSz]
  rw [templateTailBuild_run] at hTplEq
  obtain ⟨tRes, htEq⟩ : ∃ r : Cone.Word × Cone.Dag, (Cone.inputs (SPLIFF_M - sRes.2.size)).run sRes.2 = r := ⟨_, rfl⟩
  rw [htEq] at hTplEq
  have hT := inputs_sound_of_eq (SPLIFF_M - sRes.2.size) sRes.2 htEq
  have htSz : tRes.2.size = SPLIFF_M := by
    rw [hT.2.1, hsSz]; decide
  cases hTplEq
  have hPreST : IsPrefix sRes.2 tRes.2 := hT.1
  have hPreLT : IsPrefix lRes.2 tRes.2 := IsPrefix.trans hS.1 hPreST
  have hPreMT : IsPrefix mRes.2 tRes.2 := IsPrefix.trans hL.1 hPreLT
  have hPreCT : IsPrefix cRes.2 tRes.2 := IsPrefix.trans hM.1 hPreMT
  refine ⟨htSz, hC.2.2.1, hM.2.2.1, hS.2.2.1, fun s hs => (hS.2.2.2.1 s hs).1, ?_⟩
  intro w V hDiag
  have hAmb : AmbientBool tRes.2 w := ambientBool_of_diagonal (by rw [htSz]; exact Nat.le_refl _) hDiag
  have hCBool := compression_all_rows_bool d (by rw [hd0]; decide) hcEq tRes.2 w hPreCT hAmb
  have hMSem := hM.2.2.2.2 tRes.2 w hPreMT hAmb
  have hLSem := hL.2.2.2 tRes.2 w hPreLT hAmb
  have hSSem := hS.2.2.2.2 tRes.2 w hPreST hAmb
  have hTSem := hT.2.2.2.2 tRes.2 w (by rw [htSz]; exact Nat.le_refl _) (IsPrefix.refl _) hAmb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    by_cases hr1 : r < 27648
    · simpa [hd0] using hCBool r hr1
    · by_cases hr2 : r < 29840
      · have hSub := hMSem.2.2.2.1 (r - 27648) (by omega)
        rw [hcSz] at hSub
        have hIdx : 27648 + (r - 27648) = r := by omega
        rwa [hIdx] at hSub
      · by_cases hr3 : r < 30869
        · have hSub := hLSem.2.1 (r - 29840) (by omega)
          rw [hmSz] at hSub
          have hIdx : 29840 + (r - 29840) = r := by omega
          rwa [hIdx] at hSub
        · by_cases hr4 : r < 32651
          · have hSub := hSSem.1 (r - 30869) (by omega)
            rw [hlSz] at hSub
            have hIdx : 30869 + (r - 30869) = r := by omega
            rwa [hIdx] at hSub
          · have hLtTail : r - 32651 < SPLIFF_M - sRes.2.size := by
              rw [hsSz]; dsimp [SPLIFF_M] at hr ⊢; omega
            have hSub := (hTSem.1 (r - 32651) hLtTail)
            rw [hsSz] at hSub
            have hIdx : 32651 + (r - 32651) = r := by omega
            rw [hIdx] at hSub
            exact ⟨hSub.2.2.1, by rw [hSub.2.1]; exact hSub.2.2.1⟩
  · intro st blk hivLoad hblkLoad
    exact (hC.2.2.2.2 tRes.2 w st blk hPreCT hAmb
      (fun bit hbit => by simpa [hd0] using hivLoad bit hbit)
      (fun k i hi => by simpa [hd0] using hblkLoad k i hi)).2
  · dsimp only at hMSem ⊢
    rw [hcSz] at hMSem
    exact ⟨hMSem.1, hMSem.2.1, hMSem.2.2.1, hMSem.2.2.2.2.1, hMSem.2.2.2.2.2⟩
  · dsimp only at hLSem ⊢
    rw [hmSz] at hLSem
    exact ⟨hLSem.1, hLSem.2.2.1, hLSem.2.2.2⟩
  · intro s hs
    have hSub := hSSem.2 s hs
    dsimp only at hSub ⊢
    rw [hlSz] at hSub
    exact hSub

/-- End-to-end positive-cone circuit soundness for the complete `32,768`-row
    production `Cone.template` (`Cone.dag = Cone.template.2`, `SPLIFF_M = 32,768`). -/
theorem positive_cone_column_end_to_end_sound : ConeTemplateSpec Cone.template :=
  templateBuildMirror_sound #[] rfl cone_template_eq_mirror.symm

end
end Smashies.ConeSemantics
