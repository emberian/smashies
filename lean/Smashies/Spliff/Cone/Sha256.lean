-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.Cone.Words

namespace Smashies.ConeSemantics
open Spliff SpliffAbi PositiveConeGram.Gates PublicWiringBridge

noncomputable section

/-! ## FIPS 180-4 SHA-256 `Cone.compression` Soundness (`27,648` Rows) -/

/-! ### Equivalence of `PublicWiringBridge.multiBlockFold` and `Smashies.sha256` -/

private def padDataBytes (msg : ByteArray) : ByteArray := Id.run do
  let bits := msg.size.toUInt64 * 8
  let pad := (119 - msg.size % 64) % 64
  let mut data := msg.push 128
  for _ in [:pad] do data := data.push 0
  for i in [:8] do data := data.push (bits >>> (56 - i.toUInt64 * 8)).toUInt8
  return data

private def extractBlockWords (data : ByteArray) (pos : Nat) : Array UInt32 := Id.run do
  let mut blk := Array.emptyWithCapacity 16
  for j in [:16] do
    let idx := pos + j * 4
    blk := blk.push ((data[idx]!.toUInt32 <<< 24) ||| (data[idx + 1]!.toUInt32 <<< 16) |||
      (data[idx + 2]!.toUInt32 <<< 8) ||| data[idx + 3]!.toUInt32)
  return blk

theorem forIn_id_singleton {α β : Type} (x : α) (b : β) (step : α → β → β) :
    Id.run (forIn (m := Id) [x] b fun a acc => pure (ForInStep.yield (step a acc))) =
    step x b := rfl

private theorem forIn_id_push_byte_size (n : Nat) (init : ByteArray) (f : Nat → UInt8) :
    (Id.run (forIn (m := Id) (List.range' 0 n 1) init
      fun i acc => pure (ForInStep.yield (acc.push (f i))))).size = init.size + n := by
  induction n with
  | zero => exact (Nat.add_zero _).symm
  | succ k ih =>
    rw [List.range'_concat, Nat.zero_add, Nat.one_mul,
        forIn_id_append (List.range' 0 k 1) [k] init (fun i acc => acc.push (f i)),
        forIn_id_singleton, ByteArray.size_push, ih]
    omega

private theorem padDataBytes_size_div64_pos (msg : ByteArray) :
    1 ≤ (padDataBytes msg).size / 64 := by
  let s1 := Id.run (forIn (m := Id) [:(119 - msg.size % 64) % 64] (msg.push 128)
    fun _ acc => pure (ForInStep.yield (acc.push 0)))
  have hs1 : s1.size = (msg.push 128).size + (119 - msg.size % 64) % 64 := by
    dsimp only [s1]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hR : [:(119 - msg.size % 64) % 64].size = (119 - msg.size % 64) % 64 := by simp
    rw [hR]
    exact forIn_id_push_byte_size _ _ _
  have hs2 : (padDataBytes msg).size = s1.size + 8 := by
    change (Id.run (forIn (m := Id) [:8] s1 _)).size = s1.size + 8
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hR : [:8].size = 8 := by simp
    rw [hR]
    exact forIn_id_push_byte_size _ _ _
  rw [hs2, hs1, ByteArray.size_push]
  omega

private theorem extractBlockWords_size (data : ByteArray) (pos : Nat) :
    (extractBlockWords data pos).size = 16 := by
  have haux : ∀ k (init : Array UInt32),
      (Id.run (forIn (m := Id) (List.range' 0 k 1) init
        fun j acc => pure (ForInStep.yield (acc.push
          ((data[pos + j * 4]!.toUInt32 <<< 24) ||| (data[pos + j * 4 + 1]!.toUInt32 <<< 16) |||
            (data[pos + j * 4 + 2]!.toUInt32 <<< 8) ||| data[pos + j * 4 + 3]!.toUInt32))))).size =
      init.size + k := by
    intro k init
    induction k with
    | zero => exact (Nat.add_zero _).symm
    | succ m ih =>
      rw [List.range'_concat, Nat.zero_add, Nat.one_mul,
          forIn_id_append (List.range' 0 m 1) [m] init _,
          forIn_id_singleton, Array.size_push, ih]
      omega
  unfold extractBlockWords
  have hCap : (Array.emptyWithCapacity 16 : Array UInt32) = #[] := rfl
  have hR : [:16].size = 16 := by simp
  simp only [hCap, Std.Legacy.Range.forIn_eq_forIn_range', hR]
  exact haux 16 #[]

theorem array_ofFn_fin_getElem! {α : Type} {n : Nat} [Inhabited α] (arr : Array α)
    (hsz : arr.size = n) : Array.ofFn (fun i : Fin n => arr[i.val]!) = arr := by
  apply Array.ext
  · simp [hsz]
  · intro i _ hi2
    simp only [Array.getElem_ofFn]
    exact getElem!_pos arr i hi2

private theorem sha256CompressWords_size (st blk : Array UInt32) :
    (sha256CompressWords st blk).size = 8 := rfl

private def compressMirror (s : Array UInt32) (msg : ByteArray) (pos : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.emptyWithCapacity 64
  for j in [:16] do
    let i := pos + j * 4
    w := w.push ((msg[i]!.toUInt32 <<< 24) ||| (msg[i + 1]!.toUInt32 <<< 16) |||
      (msg[i + 2]!.toUInt32 <<< 8) ||| msg[i + 3]!.toUInt32)
  for i in [16:64] do
    let x := w[i - 15]!
    let y := w[i - 2]!
    w := w.push (w[i - 16]! + (shaRot x 7 ^^^ shaRot x 18 ^^^ (x >>> 3)) +
      w[i - 7]! + (shaRot y 17 ^^^ shaRot y 19 ^^^ (y >>> 10)))
  let mut a := s[0]!; let mut b := s[1]!; let mut c := s[2]!; let mut d := s[3]!
  let mut e := s[4]!; let mut f := s[5]!; let mut g := s[6]!; let mut h := s[7]!
  for i in [:64] do
    let t := h + (shaRot e 6 ^^^ shaRot e 11 ^^^ shaRot e 25) +
      (g ^^^ (e &&& (f ^^^ g))) + Sha256.constants[i]! + w[i]!
    let u := (shaRot a 2 ^^^ shaRot a 13 ^^^ shaRot a 22) + ((a &&& b) ^^^ ((a ^^^ b) &&& c))
    h := g; g := f; f := e; e := d + t; d := c; c := b; b := a; a := t + u
  return #[s[0]! + a, s[1]! + b, s[2]! + c, s[3]! + d,
           s[4]! + e, s[5]! + f, s[6]! + g, s[7]! + h]

private theorem compressMirror_eq_sha256CompressWords (s : Array UInt32)
    (data : ByteArray) (pos : Nat) :
    compressMirror s data pos = sha256CompressWords s (extractBlockWords data pos) := rfl

private def finalStateMirror (msg : ByteArray) : Array UInt32 := Id.run do
  let bits := msg.size.toUInt64 * 8
  let pad := (119 - msg.size % 64) % 64
  let mut data := msg.push 128
  for _ in [:pad] do data := data.push 0
  for i in [:8] do data := data.push (bits >>> (56 - i.toUInt64 * 8)).toUInt8
  let mut state := Sha256.initial
  for i in [:data.size / 64] do state := compressMirror state data (64 * i)
  return state

private theorem finalStateMirror_eq (msg : ByteArray) :
    finalStateMirror msg =
    Id.run (forIn (m := Id) [:(padDataBytes msg).size / 64] Sha256.initial
      fun i state => pure (ForInStep.yield
        (sha256CompressWords state (extractBlockWords (padDataBytes msg) (64 * i))))) := by
  have h1 : finalStateMirror msg =
      Id.run (forIn (m := Id) [:(padDataBytes msg).size / 64] Sha256.initial
        fun i state => pure (ForInStep.yield
          (compressMirror state (padDataBytes msg) (64 * i)))) := rfl
  rw [h1]
  apply congrArg (forIn (m := Id) [:(padDataBytes msg).size / 64] Sha256.initial)
  funext i state
  rw [compressMirror_eq_sha256CompressWords]

private theorem padMessageWords_eq_map_range (msg : ByteArray) :
    padMessageWords msg =
    (List.range ((padDataBytes msg).size / 64)).map
      (fun b => extractBlockWords (padDataBytes msg) (64 * b)) := by
  let data := padDataBytes msg
  have hRaw : padMessageWords msg =
      (Id.run (forIn (m := Id) [:data.size / 64] ([] : List (Array UInt32))
        fun b out => pure (ForInStep.yield (extractBlockWords data (64 * b) :: out)))).reverse := rfl
  rw [hRaw, Std.Legacy.Range.forIn_eq_forIn_range']
  have hSz : [:data.size / 64].size = data.size / 64 := by simp
  rw [hSz]
  have haux : ∀ k,
      (Id.run (forIn (m := Id) (List.range' 0 k 1) ([] : List (Array UInt32))
        fun b out => pure (ForInStep.yield (extractBlockWords data (64 * b) :: out)))).reverse =
      (List.range k).map (fun b => extractBlockWords data (64 * b)) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [List.range'_concat, Nat.zero_add, Nat.one_mul,
          forIn_id_append (List.range' 0 m 1) [m] []
            (fun b out => extractBlockWords data (64 * b) :: out),
          List.range_succ, List.map_append, List.map_singleton]
      change (extractBlockWords data (64 * m) ::
        Id.run (forIn (m := Id) (List.range' 0 m 1) [] _)).reverse = _
      rw [List.reverse_cons, ih]
  exact haux (data.size / 64)

/-- Exact equivalence between `PublicWiringBridge`'s declarative multi-block Merkle–Damgård
    fold (`multiBlockFold sha256Compress initialShaState (padMessageBlocks msg)`) and
    the executable `Smashies.sha256 msg` implementation for every `msg : ByteArray`. -/
theorem multiblock_fold_eq_sha256 (msg : ByteArray) :
    padMessageBlocks msg ≠ [] ∧
    stateToBytes (multiBlockFold sha256Compress initialShaState (padMessageBlocks msg)) =
      Smashies.sha256 msg := by
  let data := padDataBytes msg
  have hBlocksEq : padMessageBlocks msg =
      (List.range (data.size / 64)).map
        (fun b (j : Fin 16) => (extractBlockWords data (64 * b))[j.val]!) := by
    unfold padMessageBlocks
    rw [padMessageWords_eq_map_range, List.map_map]
    rfl
  have hPos : 1 ≤ data.size / 64 := padDataBytes_size_div64_pos msg
  have hNonEmpty : padMessageBlocks msg ≠ [] := by
    intro hNil
    have := congrArg List.length (hBlocksEq.symm.trans hNil)
    simp at this
    omega
  refine ⟨hNonEmpty, ?_⟩
  have hShaEq : Smashies.sha256 msg =
      (let state := finalStateMirror msg
       ByteArray.mk <| Array.ofFn fun i : Fin 32 =>
         (state[i.val / 4]! >>> (24 - (i.val % 4).toUInt32 * 8)).toUInt8) := rfl
  rw [hShaEq, hBlocksEq]
  dsimp only
  rw [finalStateMirror_eq msg, Std.Legacy.Range.forIn_eq_forIn_range']
  have hSz : [:(padDataBytes msg).size / 64].size = data.size / 64 := by simp [data]
  rw [hSz]
  have hFoldAux : ∀ k,
      Id.run (forIn (m := Id) (List.range' 0 k 1) Sha256.initial
        fun i state => pure (ForInStep.yield
          (sha256CompressWords state (extractBlockWords data (64 * i))))) =
      Array.ofFn (multiBlockFold sha256Compress initialShaState
        ((List.range k).map (fun b (j : Fin 16) => (extractBlockWords data (64 * b))[j.val]!))) := by
    intro k
    induction k with
    | zero =>
      change Sha256.initial = Array.ofFn initialShaState
      decide
    | succ m ih =>
      rw [List.range'_concat, Nat.zero_add, Nat.one_mul,
          forIn_id_append (List.range' 0 m 1) [m] Sha256.initial _,
          forIn_id_singleton, List.range_succ, List.map_append, List.map_singleton]
      have hFoldApp : ∀ (xs : List ShaBlock) (b : ShaBlock) (st : ShaState),
          multiBlockFold sha256Compress st (xs ++ [b]) =
          sha256Compress (multiBlockFold sha256Compress st xs) b := by
        intro xs b st
        induction xs generalizing st with
        | nil => rfl
        | cons x rest ihx => exact ihx (sha256Compress st x)
      rw [hFoldApp, ih]
      unfold sha256Compress
      dsimp only
      rw [array_ofFn_fin_getElem! (extractBlockWords data (64 * m)) (extractBlockWords_size data (64 * m)),
          array_ofFn_fin_getElem! _ (sha256CompressWords_size _ _)]
  rw [hFoldAux (data.size / 64)]
  let stFin := multiBlockFold sha256Compress initialShaState
    ((List.range (data.size / 64)).map
      (fun b (j : Fin 16) => (extractBlockWords data (64 * b))[j.val]!))
  unfold stateToBytes
  apply congrArg ByteArray.mk
  apply congrArg Array.ofFn
  funext i
  have hwLt : i.val / 4 < (Array.ofFn stFin).size := by simp; omega
  rw [getElem!_pos (Array.ofFn stFin) (i.val / 4) hwLt, Array.getElem_ofFn]

/-! ### `Cone.compression` Sub-Loops -/

def inputsWordsLoop (n : Nat) : Cone.Build (Array Cone.Word) :=
  forIn (m := Cone.Build) [:n] (#[] : Array Cone.Word) fun _ acc => do
    let w ← Cone.inputs 32
    pure (ForInStep.yield (acc.push w))

theorem inputsWordsLoop_sound (n : Nat) (d : Cone.Dag)
    (hdLt : d.size + 32 * n ≤ 32767) :
    let res := (inputsWordsLoop n).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 32 * n ∧ res.1.size = n ∧
    (∀ k < n, res.1[k]!.size = 32 ∧ ∀ i < 32, RealWire res.2.size res.1[k]![i]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ t < 32 * n, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ k < n, (∀ i < 32, IsBitInt (wireVal w V res.1[k]![i]!) ∧
                           wireVal w V res.1[k]![i]! = w[d.size + 32 * k + i]!) ∧
                wordVal w V res.1[k]! =
                  listBitsToNat ((List.range 32).map (fun i => w[d.size + 32 * k + i]!)))) := by
  unfold inputsWordsLoop
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hR : [:n].size = n := by simp
  rw [hR]
  let stepFn : Nat → Array Cone.Word → Cone.Build (Array Cone.Word) := fun _ acc => do
    let w ← Cone.inputs 32
    pure (acc.push w)
  let Str : Nat → Array Cone.Word → Cone.Dag → Prop := fun m acc dm =>
    IsPrefix d dm ∧ dm.size = d.size + 32 * m ∧ acc.size = m ∧
    ∀ k < m, acc[k]!.size = 32 ∧ ∀ i < 32, RealWire dm.size acc[k]![i]!
  let Sem : Cone.Dag → Array Int → Nat → Array Cone.Word → Cone.Dag → Prop :=
    fun D w m acc _ =>
      let V := Cone.evaluate D w 1
      (∀ t < 32 * m, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ k < m, (∀ i < 32, IsBitInt (wireVal w V acc[k]![i]!) ∧
                           wireVal w V acc[k]![i]! = w[d.size + 32 * k + i]!) ∧
                wordVal w V acc[k]! =
                  listBitsToNat ((List.range 32).map (fun i => w[d.size + 32 * k + i]!)))
  have hInv := build_forIn_range_zero_inv n (#[] : Array Cone.Word) stepFn Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, rfl, fun _ h => by omega⟩
    (fun m hm acc dm ⟨hPreDm, hdmSz, haccSz, haccSc⟩ => by
      simp only [stepFn, build_run_bind, build_run_pure]
      have hIn := inputs_sound 32 dm
      refine ⟨hIn.1, IsPrefix.trans hPreDm hIn.1, by rw [hIn.2.1, hdmSz]; omega,
              by simp [Array.size_push, haccSz], ?_⟩
      intro k hk
      by_cases hkm : k < m
      · rw [array_push_getElem!_lt acc _ k (by omega)]
        exact ⟨(haccSc k hkm).1, fun i hi => RealWire.mono ((haccSc k hkm).2 i hi) hIn.1.1⟩
      · have hkeq : k = m := by omega
        subst hkeq
        rw [← haccSz, array_push_getElem!_eq]
        exact ⟨hIn.2.2.1, fun i hi => (hIn.2.2.2.1 i hi).2⟩)
    (fun _ _ _ _ => ⟨fun _ h => by omega, fun _ h => by omega⟩)
    (fun D w hAmb m hm acc dm ⟨hPreDm, hdmSz, haccSz, _⟩ hSemM hPreD => by
      simp only [stepFn, build_run_bind, build_run_pure] at hPreD ⊢
      obtain ⟨hPrevWV, hPrevK⟩ := hSemM
      obtain ⟨inRes, hinEq⟩ : ∃ p, (Cone.inputs 32).run dm = p := ⟨_, rfl⟩
      have hIn := inputs_sound 32 dm
      dsimp only at hIn; rw [hinEq] at hIn hPreD ⊢
      have hLeM : inRes.2.size ≤ SPLIFF_M :=
        Nat.le_of_lt (Nat.lt_of_le_of_lt (by rw [hIn.2.1, hdmSz]; omega : inRes.2.size ≤ 32767)
          (by decide : 32767 < SPLIFF_M))
      have hInS := hIn.2.2.2.2 D w hLeM hPreD hAmb
      refine ⟨?_, ?_⟩
      · intro t ht
        by_cases htOld : t < 32 * m
        · exact hPrevWV t htOld
        · have hSub := hInS.1 (t - 32 * m) (by omega)
          rw [hdmSz] at hSub
          have hIdx : d.size + 32 * m + (t - 32 * m) = d.size + t := by omega
          rw [hIdx] at hSub
          exact ⟨hSub.2.2.1, by rw [hSub.2.1]; exact hSub.2.2.1⟩
      · intro k hk
        by_cases hkm : k < m
        · rw [array_push_getElem!_lt acc _ k (by omega)]
          exact hPrevK k hkm
        · have hkeq : k = m := by omega
          subst hkeq
          rw [← haccSz, array_push_getElem!_eq, haccSz]
          refine ⟨fun i hi => ?_, ?_⟩
          · have hEl := hInS.1 i hi
            rw [hdmSz] at hEl
            exact ⟨hEl.2.2.2, hEl.1⟩
          · rw [hInS.2, hdmSz])
  exact ⟨hInv.1, hInv.2.1.2.1, hInv.2.1.2.2.1, hInv.2.1.2.2.2, hInv.2.2⟩

/-- Pure message-schedule expansion loop (`j ∈ 16..63`) matching `sha256CompressWords`. -/
def shaScheduleWords (blk : Array UInt32) : Array UInt32 :=
  Id.run <| forIn (m := Id) [16:64] blk fun i w =>
    let x := w[i - 15]!
    let y := w[i - 2]!
    pure (ForInStep.yield (w.push (w[i - 16]! + (shaRot x 7 ^^^ shaRot x 18 ^^^ (x >>> 3)) +
      w[i - 7]! + (shaRot y 17 ^^^ shaRot y 19 ^^^ (y >>> 10)))))

def msgScheduleBuild (wInit : Array Cone.Word) : Cone.Build (Array Cone.Word) :=
  forIn (m := Cone.Build) [16:64] wInit fun j w => do
    let s ← sigmaOp w[j - 15]! 7 18 3 true
    let t ← sigmaOp w[j - 2]! 17 19 10 true
    let u ← wideWordOp fun i => [w[j - 16]![i]!, s[i]!, w[j - 7]![i]!, t[i]!]
    pure (ForInStep.yield (w.push u))

theorem msgScheduleBuild_sound (wInit : Array Cone.Word) (hwSz : wInit.size = 16)
    (d : Cone.Dag) (hdLt : d.size + 6144 ≤ 32767)
    (hwSc : ∀ k < 16, wInit[k]!.size = 32 ∧ ∀ i < 32, RealWire d.size wInit[k]![i]!) :
    let res := (msgScheduleBuild wInit).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 6144 ∧ res.1.size = 64 ∧
    (∀ k < 64, res.1[k]!.size = 32 ∧ ∀ i < 32, RealWire res.2.size res.1[k]![i]!) ∧
    (∀ D w (blk : Array UInt32), blk.size = 16 → IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ k < 16, WordMatchesU32 w V wInit[k]! blk[k]!) →
      (∀ t < 6144, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ k < 64, WordMatchesU32 w V res.1[k]! (shaScheduleWords blk)[k]!)) := by
  unfold msgScheduleBuild
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hCount : [16:64].size = 48 := by decide
  rw [hCount]
  let pureStep : Nat → Array UInt32 → Array UInt32 := fun j uArr =>
    let x := uArr[j - 15]!
    let y := uArr[j - 2]!
    uArr.push (uArr[j - 16]! + shaSigma x 7 18 3 true + uArr[j - 7]! + shaSigma y 17 19 10 true)
  let purePrefix : Array UInt32 → Nat → Array UInt32 := fun blk k =>
    Id.run (forIn (m := Id) (List.range' 16 k 1) blk
      fun j uArr => pure (ForInStep.yield (pureStep j uArr)))
  have hPurePrefixSz : ∀ blk, blk.size = 16 → ∀ k ≤ 48, (purePrefix blk k).size = 16 + k := by
    intro blk hblkSz k _
    induction k with
    | zero => exact hblkSz
    | succ m ih =>
      dsimp only [purePrefix]
      rw [List.range'_concat, Nat.one_mul,
          forIn_id_append (List.range' 16 m 1) [16 + m] blk pureStep,
          forIn_id_singleton]
      dsimp only [pureStep]
      rw [Array.size_push, ih (by omega)]; omega
  have hPureScheduleEq : ∀ blk, purePrefix blk 48 = shaScheduleWords blk := by
    intro blk
    unfold shaScheduleWords
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hCount]
    rfl
  let schStep : Nat → Array Cone.Word → Cone.Build (Array Cone.Word) := fun j wArr => do
    let s ← sigmaOp wArr[j - 15]! 7 18 3 true
    let t ← sigmaOp wArr[j - 2]! 17 19 10 true
    let u ← wideWordOp fun i => [wArr[j - 16]![i]!, s[i]!, wArr[j - 7]![i]!, t[i]!]
    pure (wArr.push u)
  let Str : Nat → Array Cone.Word → Cone.Dag → Prop := fun m wArr dm =>
    IsPrefix d dm ∧ dm.size = d.size + 128 * m ∧ wArr.size = 16 + m ∧
    ∀ k < 16 + m, wArr[k]!.size = 32 ∧ ∀ i < 32, RealWire dm.size wArr[k]![i]!
  let Sem : Cone.Dag → Array Int → Nat → Array Cone.Word → Cone.Dag → Prop :=
    fun D w m wArr _ =>
      ∀ (blk : Array UInt32), blk.size = 16 →
        (∀ k < 16, WordMatchesU32 w (Cone.evaluate D w 1) wInit[k]! blk[k]!) →
        (∀ r < 128 * m, IsBitInt w[d.size + r]! ∧ IsBitInt (Cone.evaluate D w 1)[d.size + r]!) ∧
        (∀ k < 16 + m, WordMatchesU32 w (Cone.evaluate D w 1) wArr[k]! (purePrefix blk m)[k]!)
  have hInv := build_forIn_range'_inv 16 48 wInit schStep Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, hwSz, hwSc⟩
    (fun m hm wArr dm ⟨hPreDm, hdmSz, hwArrSz, hwArrSc⟩ => by
      let j := 16 + m
      simp only [schStep, build_run_bind, build_run_pure]
      have h15 : j - 15 < 16 + m := by dsimp [j]; omega
      have h2 : j - 2 < 16 + m := by dsimp [j]; omega
      have h16 : j - 16 < 16 + m := by dsimp [j]; omega
      have h7 : j - 7 < 16 + m := by dsimp [j]; omega
      obtain ⟨sRes, hsEq⟩ : ∃ p, (sigmaOp wArr[j - 15]! 7 18 3 true).run dm = p := ⟨_, rfl⟩
      have hS1 := sigma_sound wArr[j - 15]! (hwArrSc _ h15).1 7 18 3
        (by decide) (by decide) (by decide) true dm (by omega) (hwArrSc _ h15).2
      dsimp only at hS1; rw [hsEq] at hS1 ⊢
      obtain ⟨tRes, htEq⟩ : ∃ p, (sigmaOp wArr[j - 2]! 17 19 10 true).run sRes.2 = p := ⟨_, rfl⟩
      have hS2 := sigma_sound wArr[j - 2]! (hwArrSc _ h2).1 17 19 10
        (by decide) (by decide) (by decide) true sRes.2
        (by rw [hS1.2.1]; omega)
        (fun i hi => RealWire.mono ((hwArrSc _ h2).2 i hi) hS1.1.1)
      dsimp only at hS2; rw [htEq] at hS2 ⊢
      have hPreDmT : IsPrefix dm tRes.2 := IsPrefix.trans hS1.1 hS2.1
      obtain ⟨uRes, huEq⟩ :
          ∃ p, (wideWordOp (fun i => [wArr[j - 16]![i]!, sRes.1[i]!, wArr[j - 7]![i]!, tRes.1[i]!])).run tRes.2 = p :=
        ⟨_, rfl⟩
      have hW := wideWord_sum4_u32_sound wArr[j - 16]! sRes.1 wArr[j - 7]! tRes.1 tRes.2
        (by rw [hS2.2.1, hS1.2.1]; omega)
        (fun i hi => RealWire.mono ((hwArrSc _ h16).2 i hi) hPreDmT.1)
        (fun i hi => RealWire.mono (hS1.2.2.2.1 i hi) hS2.1.1)
        (fun i hi => RealWire.mono ((hwArrSc _ h7).2 i hi) hPreDmT.1)
        hS2.2.2.2.1
      dsimp only at hW; rw [huEq] at hW ⊢
      have hPreStep : IsPrefix dm uRes.2 := IsPrefix.trans hPreDmT hW.1
      refine ⟨hPreStep, IsPrefix.trans hPreDm hPreStep,
              by rw [hW.2.1, hS2.2.1, hS1.2.1, hdmSz]; omega,
              by simp [Array.size_push, hwArrSz]; omega, ?_⟩
      intro k hk
      by_cases hkOld : k < 16 + m
      · rw [array_push_getElem!_lt wArr uRes.1 k (by omega)]
        exact ⟨(hwArrSc k hkOld).1,
               fun i hi => RealWire.mono ((hwArrSc k hkOld).2 i hi) hPreStep.1⟩
      · have hkeq : k = 16 + m := by omega
        subst hkeq
        rw [← hwArrSz, array_push_getElem!_eq]
        exact ⟨hW.2.2.1, hW.2.2.2.1⟩)
    (fun _ _ _ _ _ _ hInit => ⟨fun _ h => by omega, hInit⟩)
    (fun D w hAmb m hm wArr dm ⟨hPreDm, hdmSz, hwArrSz, hwArrSc⟩ hSemM hPreD => by
      let j := 16 + m
      simp only [schStep, build_run_bind, build_run_pure] at hPreD ⊢
      intro blk hblkSz hInit
      obtain ⟨hPrevWV, hPrevWords⟩ := hSemM blk hblkSz hInit
      have h15 : j - 15 < 16 + m := by dsimp [j]; omega
      have h2 : j - 2 < 16 + m := by dsimp [j]; omega
      have h16 : j - 16 < 16 + m := by dsimp [j]; omega
      have h7 : j - 7 < 16 + m := by dsimp [j]; omega
      obtain ⟨sRes, hsEq⟩ : ∃ p, (sigmaOp wArr[j - 15]! 7 18 3 true).run dm = p := ⟨_, rfl⟩
      have hS1 := sigma_sound wArr[j - 15]! (hwArrSc _ h15).1 7 18 3
        (by decide) (by decide) (by decide) true dm (by omega) (hwArrSc _ h15).2
      dsimp only at hS1; rw [hsEq] at hS1 hPreD ⊢
      obtain ⟨tRes, htEq⟩ : ∃ p, (sigmaOp wArr[j - 2]! 17 19 10 true).run sRes.2 = p := ⟨_, rfl⟩
      have hS2 := sigma_sound wArr[j - 2]! (hwArrSc _ h2).1 17 19 10
        (by decide) (by decide) (by decide) true sRes.2
        (by rw [hS1.2.1]; omega)
        (fun i hi => RealWire.mono ((hwArrSc _ h2).2 i hi) hS1.1.1)
      dsimp only at hS2; rw [htEq] at hS2 hPreD ⊢
      have hPreDmT : IsPrefix dm tRes.2 := IsPrefix.trans hS1.1 hS2.1
      obtain ⟨uRes, huEq⟩ :
          ∃ p, (wideWordOp (fun i => [wArr[j - 16]![i]!, sRes.1[i]!, wArr[j - 7]![i]!, tRes.1[i]!])).run tRes.2 = p :=
        ⟨_, rfl⟩
      have hW := wideWord_sum4_u32_sound wArr[j - 16]! sRes.1 wArr[j - 7]! tRes.1 tRes.2
        (by rw [hS2.2.1, hS1.2.1]; omega)
        (fun i hi => RealWire.mono ((hwArrSc _ h16).2 i hi) hPreDmT.1)
        (fun i hi => RealWire.mono (hS1.2.2.2.1 i hi) hS2.1.1)
        (fun i hi => RealWire.mono ((hwArrSc _ h7).2 i hi) hPreDmT.1)
        hS2.2.2.2.1
      dsimp only at hW; rw [huEq] at hW hPreD ⊢
      have hPreTD : IsPrefix tRes.2 D := IsPrefix.trans hW.1 hPreD
      have hPreSD : IsPrefix sRes.2 D := IsPrefix.trans hS2.1 hPreTD
      let pArr := purePrefix blk m
      have hpSz : pArr.size = 16 + m := hPurePrefixSz blk hblkSz m (by omega)
      have hm15 := hPrevWords (j - 15) h15
      have hm2 := hPrevWords (j - 2) h2
      have hm16 := hPrevWords (j - 16) h16
      have hm7 := hPrevWords (j - 7) h7
      have hS1Sem := hS1.2.2.2.2 D w pArr[j - 15]! hPreSD hAmb hm15.2.1 hm15.2.2
      have hS2Sem := hS2.2.2.2.2 D w pArr[j - 2]! hPreTD hAmb hm2.2.1 hm2.2.2
      have hmS : WordMatchesU32 w (Cone.evaluate D w 1) sRes.1 (shaSigma pArr[j - 15]! 7 18 3 true) :=
        ⟨hS1.2.2.1, fun i hi => (hS1Sem.1 i hi).2.2, hS1Sem.2⟩
      have hmT : WordMatchesU32 w (Cone.evaluate D w 1) tRes.1 (shaSigma pArr[j - 2]! 17 19 10 true) :=
        ⟨hS2.2.2.1, fun i hi => (hS2Sem.1 i hi).2.2, hS2Sem.2⟩
      have hWSem := hW.2.2.2.2 D w pArr[j - 16]!
        (shaSigma pArr[j - 15]! 7 18 3 true) pArr[j - 7]!
        (shaSigma pArr[j - 2]! 17 19 10 true) hPreD hAmb hm16 hmS hm7 hmT
      have hPureNext : purePrefix blk (m + 1) =
          pArr.push (pArr[j - 16]! + shaSigma pArr[j - 15]! 7 18 3 true +
            pArr[j - 7]! + shaSigma pArr[j - 2]! 17 19 10 true) := by
        dsimp only [purePrefix]
        rw [List.range'_concat, Nat.one_mul,
            forIn_id_append (List.range' 16 m 1) [16 + m] blk pureStep,
            forIn_id_singleton]
      refine ⟨?_, ?_⟩
      · intro r hr
        by_cases hrOld : r < 128 * m
        · exact hPrevWV r hrOld
        · by_cases hr32 : r < 128 * m + 32
          · have hSub := hS1Sem.1 (r - 128 * m) (by omega)
            rw [hdmSz] at hSub
            have hIdx : d.size + 128 * m + (r - 128 * m) = d.size + r := by omega
            rw [hIdx] at hSub; exact ⟨hSub.1, hSub.2.1⟩
          · by_cases hr64 : r < 128 * m + 64
            · have hSub := hS2Sem.1 (r - (128 * m + 32)) (by omega)
              rw [hS1.2.1, hdmSz] at hSub
              have hIdx : d.size + 128 * m + 32 + (r - (128 * m + 32)) = d.size + r := by omega
              rw [hIdx] at hSub; exact ⟨hSub.1, hSub.2.1⟩
            · have hSub := hWSem.1 (r - (128 * m + 64)) (by omega)
              rw [hS2.2.1, hS1.2.1, hdmSz] at hSub
              have hIdx : d.size + 128 * m + 32 + 32 + (r - (128 * m + 64)) = d.size + r := by omega
              rwa [hIdx] at hSub
      · rw [hPureNext]
        intro k hk
        by_cases hkOld : k < 16 + m
        · rw [array_push_getElem!_lt wArr uRes.1 k (by omega),
              array_push_getElem!_lt pArr _ k (by omega)]
          exact hPrevWords k hkOld
        · have hkeq : k = 16 + m := by omega
          subst hkeq
          rw [← hwArrSz, array_push_getElem!_eq, hwArrSz, ← hpSz, array_push_getElem!_eq]
          exact hWSem.2)
  obtain ⟨hPre, ⟨_, hd'Sz, hw64Sz, hw64Sc⟩, hSem⟩ := hInv
  have hd'Sz6144 : d.size + 128 * 48 = d.size + 6144 :=
    congrArg (d.size + ·) (by decide : 128 * 48 = 6144)
  rw [hd'Sz6144] at hd'Sz
  have h64 : 16 + 48 = 64 := rfl
  rw [h64] at hw64Sz hw64Sc
  refine ⟨hPre, hd'Sz, hw64Sz, hw64Sc, ?_⟩
  intro D w blk hblkSz hPreD hAmb hInit
  have hRes := hSem D w hPreD hAmb blk hblkSz hInit
  rw [hPureScheduleEq blk] at hRes
  exact hRes

def chMajLoop (a e v1 v2 v5 v6 : Cone.Word) : Cone.Build (Array (Nat × Nat) × Cone.Word) :=
  forIn (m := Cone.Build) [:32] ((#[] : Array (Nat × Nat)), (#[] : Cone.Word)) fun i st => do
    let (f, _) ← gateOp (plusOp [e[i]!, v5[i]!])
    let (g, _) ← gateOp [(Cone.unitWire, 1), (e[i]!, -1), (v6[i]!, 1)]
    let ch := st.1.push (f, g)
    let (m, _) ← gateOp (plusOp [a[i]!, v1[i]!, v2[i]!])
    let maj := st.2.push m
    pure (ForInStep.yield (ch, maj))

theorem chMajLoop_sound (a e v1 v2 v5 v6 : Cone.Word)
    (d : Cone.Dag) (hdLt : d.size + 96 ≤ 32767)
    (haSc : ∀ i < 32, RealWire d.size a[i]!)
    (heSc : ∀ i < 32, RealWire d.size e[i]!)
    (h1Sc : ∀ i < 32, RealWire d.size v1[i]!)
    (h2Sc : ∀ i < 32, RealWire d.size v2[i]!)
    (h5Sc : ∀ i < 32, RealWire d.size v5[i]!)
    (h6Sc : ∀ i < 32, RealWire d.size v6[i]!) :
    let res := (chMajLoop a e v1 v2 v5 v6).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 96 ∧
    res.1.1.size = 32 ∧ res.1.2.size = 32 ∧
    (∀ i < 32, RealWire res.2.size res.1.1[i]!.1 ∧ RealWire res.2.size res.1.1[i]!.2) ∧
    (∀ i < 32, RealWire res.2.size res.1.2[i]!) ∧
    (∀ D w (ua ub uc ue uf ug : UInt32), IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      WordMatchesU32 w V a ua → WordMatchesU32 w V v1 ub → WordMatchesU32 w V v2 uc →
      WordMatchesU32 w V e ue → WordMatchesU32 w V v5 uf → WordMatchesU32 w V v6 ug →
      (∀ r < 96, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ i < 32, wireVal w V res.1.1[i]!.1 + wireVal w V res.1.1[i]!.2 =
                 Int.ofNat (((shaCh ue uf ug).toNat >>> i) % 2)) ∧
      WordMatchesU32 w V res.1.2 (shaMaj ua ub uc)) := by
  intro res
  have hR : [:32].size = 32 := by simp
  let cmStep : Nat → (Array (Nat × Nat) × Cone.Word) → Cone.Build (Array (Nat × Nat) × Cone.Word) :=
    fun i st => do
      let pr1 ← gateOp (plusOp [e[i]!, v5[i]!])
      let pr2 ← gateOp [(Cone.unitWire, 1), (e[i]!, -1), (v6[i]!, 1)]
      let pr3 ← gateOp (plusOp [a[i]!, v1[i]!, v2[i]!])
      pure (st.1.push (pr1.1, pr2.1), st.2.push pr3.1)
  obtain ⟨loopRes, hLoopEq⟩ :
      ∃ p, (forIn (m := Cone.Build) (List.range' 0 32 1)
        ((#[] : Array (Nat × Nat)), (#[] : Cone.Word))
        (fun i st => do let st' ← cmStep i st; pure (ForInStep.yield st'))).run d = p :=
    ⟨_, rfl⟩
  have hBodyEq :
      (forIn (m := Cone.Build) (List.range' 0 32 1)
        ((#[] : Array (Nat × Nat)), (#[] : Cone.Word)) fun i st => do
          let (f, _) ← gateOp (plusOp [e[i]!, v5[i]!])
          let (g, _) ← gateOp [(Cone.unitWire, 1), (e[i]!, -1), (v6[i]!, 1)]
          let (m, _) ← gateOp (plusOp [a[i]!, v1[i]!, v2[i]!])
          pure (ForInStep.yield (st.1.push (f, g), st.2.push m))) =
      (forIn (m := Cone.Build) (List.range' 0 32 1)
        ((#[] : Array (Nat × Nat)), (#[] : Cone.Word))
        fun i st => do let st' ← cmStep i st; pure (ForInStep.yield st')) := by
    apply congrArg (forIn (m := Cone.Build) (List.range' 0 32 1)
      ((#[] : Array (Nat × Nat)), (#[] : Cone.Word)))
    funext i st
    rfl
  have hRunEq : res = loopRes := by
    dsimp only [res, chMajLoop]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hR]
    rw [hBodyEq, hLoopEq]
  let Str : Nat → (Array (Nat × Nat) × Cone.Word) → Cone.Dag → Prop := fun k st dk =>
    IsPrefix d dk ∧ dk.size = d.size + 3 * k ∧ st.1.size = k ∧ st.2.size = k ∧
    (∀ i < k, RealWire dk.size st.1[i]!.1 ∧ RealWire dk.size st.1[i]!.2) ∧
    (∀ i < k, RealWire dk.size st.2[i]!)
  let Sem : Cone.Dag → Array Int → Nat → (Array (Nat × Nat) × Cone.Word) → Cone.Dag → Prop :=
    fun D w k st _ =>
      ∀ (ua ub uc ue uf ug : UInt32),
        WordMatchesU32 w (Cone.evaluate D w 1) a ua →
        WordMatchesU32 w (Cone.evaluate D w 1) v1 ub →
        WordMatchesU32 w (Cone.evaluate D w 1) v2 uc →
        WordMatchesU32 w (Cone.evaluate D w 1) e ue →
        WordMatchesU32 w (Cone.evaluate D w 1) v5 uf →
        WordMatchesU32 w (Cone.evaluate D w 1) v6 ug →
        (∀ r < 3 * k, IsBitInt w[d.size + r]! ∧ IsBitInt (Cone.evaluate D w 1)[d.size + r]!) ∧
        (∀ i < k, wireVal w (Cone.evaluate D w 1) st.1[i]!.1 +
                  wireVal w (Cone.evaluate D w 1) st.1[i]!.2 =
                  Int.ofNat (((shaCh ue uf ug).toNat >>> i) % 2)) ∧
        (∀ i < k, IsBitInt (wireVal w (Cone.evaluate D w 1) st.2[i]!) ∧
                  wireVal w (Cone.evaluate D w 1) st.2[i]! =
                    Int.ofNat (((shaMaj ua ub uc).toNat >>> i) % 2))
  have hInv := build_forIn_range_zero_inv 32 ((#[] : Array (Nat × Nat)), (#[] : Cone.Word))
    cmStep Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, rfl, rfl, fun _ h => by omega, fun _ h => by omega⟩
    (fun k hk st dk ⟨hPreDk, hdkSz, hchSz, hmajSz, hchSc, hmajSc⟩ => by
      simp only [cmStep, build_run_bind, build_run_pure]
      obtain ⟨s1, hs1Eq⟩ : ∃ p, (gateOp (plusOp [e[k]!, v5[k]!])).run dk = p := ⟨_, rfl⟩
      have hG1 := gateOp_plus_sound [e[k]!, v5[k]!] dk (by omega)
      dsimp only at hG1; rw [hs1Eq] at hG1 ⊢
      obtain ⟨s2, hs2Eq⟩ : ∃ p, (gateOp [(Cone.unitWire, 1), (e[k]!, -1), (v6[k]!, 1)]).run s1.2 = p :=
        ⟨_, rfl⟩
      have hG2 := gateOp_neg_and_sound e[k]! v6[k]! s1.2 (by rw [hG1.2.2.2.1]; omega)
      dsimp only at hG2; rw [hs2Eq] at hG2 ⊢
      obtain ⟨s3, hs3Eq⟩ : ∃ p, (gateOp (plusOp [a[k]!, v1[k]!, v2[k]!])).run s2.2 = p := ⟨_, rfl⟩
      have hG3 := gateOp_plus_sound [a[k]!, v1[k]!, v2[k]!] s2.2
        (by rw [hG2.2.2.2.1, hG1.2.2.2.1]; omega)
      dsimp only at hG3; rw [hs3Eq] at hG3 ⊢
      have hPreStep : IsPrefix dk s3.2 :=
        IsPrefix.trans hG1.2.2.1 (IsPrefix.trans hG2.2.2.1 hG3.2.2.1)
      refine ⟨hPreStep, IsPrefix.trans hPreDk hPreStep,
              by rw [hG3.2.2.2.1, hG2.2.2.2.1, hG1.2.2.2.1, hdkSz]; omega,
              by simp [Array.size_push, hchSz],
              by simp [Array.size_push, hmajSz], ?_, ?_⟩
      · intro i hi
        by_cases hik : i < k
        · rw [array_push_getElem!_lt st.1 _ i (by omega)]
          exact ⟨RealWire.mono (hchSc i hik).1 hPreStep.1,
                 RealWire.mono (hchSc i hik).2 hPreStep.1⟩
        · have hieq : i = k := by omega
          subst hieq
          rw [← hchSz, array_push_getElem!_eq]
          exact ⟨RealWire.mono hG1.2.2.2.2.1 (Nat.le_trans hG2.2.2.1.1 hG3.2.2.1.1),
                 RealWire.mono hG2.2.2.2.2.1 hG3.2.2.1.1⟩
      · intro i hi
        by_cases hik : i < k
        · rw [array_push_getElem!_lt st.2 _ i (by omega)]
          exact RealWire.mono (hmajSc i hik) hPreStep.1
        · have hieq : i = k := by omega
          subst hieq
          rw [← hmajSz, array_push_getElem!_eq]
          exact hG3.2.2.2.2.1)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩)
    (fun D w hAmb k hk st dk ⟨hPreDk, hdkSz, hchSz, hmajSz, _, _⟩ hSemK hPreD => by
      simp only [cmStep, build_run_bind, build_run_pure] at hPreD ⊢
      intro ua ub uc ue uf ug hma hmb hmc hme hmf hmg
      obtain ⟨hPrevWV, hPrevCh, hPrevMaj⟩ := hSemK ua ub uc ue uf ug hma hmb hmc hme hmf hmg
      obtain ⟨s1, hs1Eq⟩ : ∃ p, (gateOp (plusOp [e[k]!, v5[k]!])).run dk = p := ⟨_, rfl⟩
      have hG1 := gateOp_plus_sound [e[k]!, v5[k]!] dk (by omega)
      dsimp only at hG1; rw [hs1Eq] at hG1 hPreD ⊢
      obtain ⟨s2, hs2Eq⟩ : ∃ p, (gateOp [(Cone.unitWire, 1), (e[k]!, -1), (v6[k]!, 1)]).run s1.2 = p :=
        ⟨_, rfl⟩
      have hG2 := gateOp_neg_and_sound e[k]! v6[k]! s1.2 (by rw [hG1.2.2.2.1]; omega)
      dsimp only at hG2; rw [hs2Eq] at hG2 hPreD ⊢
      obtain ⟨s3, hs3Eq⟩ : ∃ p, (gateOp (plusOp [a[k]!, v1[k]!, v2[k]!])).run s2.2 = p := ⟨_, rfl⟩
      have hG3 := gateOp_plus_sound [a[k]!, v1[k]!, v2[k]!] s2.2
        (by rw [hG2.2.2.2.1, hG1.2.2.2.1]; omega)
      dsimp only at hG3; rw [hs3Eq] at hG3 hPreD ⊢
      have hPre2D : IsPrefix s2.2 D := IsPrefix.trans hG3.2.2.1 hPreD
      have hPre1D : IsPrefix s1.2 D := IsPrefix.trans hG2.2.2.1 hPre2D
      have heBnd := isBitInt_bounds (hme.2.1 k hk)
      have hfBnd := isBitInt_bounds (hmf.2.1 k hk)
      have haBnd := isBitInt_bounds (hma.2.1 k hk)
      have hbBnd := isBitInt_bounds (hmb.2.1 k hk)
      have hcBnd := isBitInt_bounds (hmc.2.1 k hk)
      have hSc1 : ∀ u ∈ [e[k]!, v5[k]!], ScopedWire dk.size u := by
        intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ScopedWire.mono (heSc k hk).toScoped hPreDk.1
        · exact ScopedWire.mono (h5Sc k hk).toScoped hPreDk.1
      have hS1 := hG1.2.2.2.2.2.2 D w hPre1D hAmb hSc1 (by simp only [wireSum]; omega)
      have hS2 := hG2.2.2.2.2.2.2 D w hPre2D hAmb
        (RealWire.mono (heSc k hk) (Nat.le_trans hPreDk.1 hG1.2.2.1.1))
        (RealWire.mono (h6Sc k hk) (Nat.le_trans hPreDk.1 hG1.2.2.1.1))
        (hme.2.1 k hk) (hmg.2.1 k hk)
      have hSc3 : ∀ u ∈ [a[k]!, v1[k]!, v2[k]!], ScopedWire s2.2.size u := by
        intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact ScopedWire.mono (haSc k hk).toScoped
            (Nat.le_trans hPreDk.1 (Nat.le_trans hG1.2.2.1.1 hG2.2.2.1.1))
        · exact ScopedWire.mono (h1Sc k hk).toScoped
            (Nat.le_trans hPreDk.1 (Nat.le_trans hG1.2.2.1.1 hG2.2.2.1.1))
        · exact ScopedWire.mono (h2Sc k hk).toScoped
            (Nat.le_trans hPreDk.1 (Nat.le_trans hG1.2.2.1.1 hG2.2.2.1.1))
      have hS3 := hG3.2.2.2.2.2.2 D w hPreD hAmb hSc3 (by simp only [wireSum]; omega)
      refine ⟨?_, ?_, ?_⟩
      · intro r hr
        by_cases hrOld : r < 3 * k
        · exact hPrevWV r hrOld
        · have hcase : r = 3 * k ∨ r = 3 * k + 1 ∨ r = 3 * k + 2 := by omega
          rcases hcase with rfl | rfl | rfl
          · rw [← hdkSz]; exact ⟨hS1.1, hS1.2.1⟩
          · have hIdx : s1.2.size = d.size + (3 * k + 1) := by rw [hG1.2.2.2.1, hdkSz]; omega
            rw [← hIdx]; exact ⟨hS2.1, hS2.2.1⟩
          · have hIdx : s2.2.size = d.size + (3 * k + 2) := by
              rw [hG2.2.2.2.1, hG1.2.2.2.1, hdkSz]; omega
            rw [← hIdx]; exact ⟨hS3.1, hS3.2.1⟩
      · intro i hi
        by_cases hik : i < k
        · rw [array_push_getElem!_lt st.1 _ i (by omega)]
          exact hPrevCh i hik
        · have hieq : i = k := by omega
          subst hieq
          rw [← hchSz, array_push_getElem!_eq, hchSz]
          dsimp only
          have hValF := hS1.2.2.2.2.1
          have hValG := hS2.2.2.2
          simp only [wireSum, Int.add_zero] at hValF
          rw [hValF, hValG,
              (wordMatchesU32_bit hme i hk).1,
              (wordMatchesU32_bit hmf i hk).1,
              (wordMatchesU32_bit hmg i hk).1,
              ← shaCh_bit_eq ue uf ug i]
      · intro i hi
        by_cases hik : i < k
        · rw [array_push_getElem!_lt st.2 _ i (by omega)]
          exact hPrevMaj i hik
        · have hieq : i = k := by omega
          subst hieq
          rw [← hmajSz, array_push_getElem!_eq, hmajSz]
          refine ⟨hS3.2.2.1, ?_⟩
          have hValM := hS3.2.2.2.2.1
          simp only [wireSum, Int.add_zero] at hValM
          rw [hValM, ← Int.add_assoc,
              (wordMatchesU32_bit hma i hk).1,
              (wordMatchesU32_bit hmb i hk).1,
              (wordMatchesU32_bit hmc i hk).1,
              ← shaMaj_bit_eq ua ub uc i])
  suffices ∀ (p : (Array (Nat × Nat) × Cone.Word) × Cone.Dag), p = loopRes →
      (IsPrefix d p.2 ∧ p.2.size = d.size + 96 ∧
       p.1.1.size = 32 ∧ p.1.2.size = 32 ∧
       (∀ i < 32, RealWire p.2.size p.1.1[i]!.1 ∧ RealWire p.2.size p.1.1[i]!.2) ∧
       (∀ i < 32, RealWire p.2.size p.1.2[i]!) ∧
       (∀ D w (ua ub uc ue uf ug : UInt32), IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         WordMatchesU32 w V a ua → WordMatchesU32 w V v1 ub → WordMatchesU32 w V v2 uc →
         WordMatchesU32 w V e ue → WordMatchesU32 w V v5 uf → WordMatchesU32 w V v6 ug →
         (∀ r < 96, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
         (∀ i < 32, wireVal w V p.1.1[i]!.1 + wireVal w V p.1.1[i]!.2 =
                    Int.ofNat (((shaCh ue uf ug).toNat >>> i) % 2)) ∧
         WordMatchesU32 w V p.1.2 (shaMaj ua ub uc))) from
    this res hRunEq
  rintro p hpEq
  subst p
  rw [hLoopEq] at hInv
  obtain ⟨hPre, ⟨_, hd'Sz, hch32Sz, hmaj32Sz, hch32Sc, hmaj32Sc⟩, hSem⟩ := hInv
  refine ⟨hPre, hd'Sz, hch32Sz, hmaj32Sz, hch32Sc, hmaj32Sc, ?_⟩
  intro D w ua ub uc ue uf ug hPreD hAmb V hma hmb hmc hme hmf hmg
  obtain ⟨hWV, hChEq, hMajBits⟩ := hSem D w hPreD hAmb ua ub uc ue uf ug hma hmb hmc hme hmf hmg
  refine ⟨hWV, hChEq, hmaj32Sz, fun i hi => (hMajBits i hi).1, ?_⟩
  exact (wordVal_eq_of_bits w V loopRes.1.2 (shaMaj ua ub uc).toNat
    (by rw [hmaj32Sz]; exact (shaMaj ua ub uc).toNat_lt)
    (fun i hi => (hMajBits i (by omega)).2)).2

/-- Pure 8-tuple round state matching `PublicWiringBridge.sha256CompressWords`. -/
abbrev ShaRoundTuple := UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32

def shaTupleWord (t : ShaRoundTuple) : Nat → UInt32
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | 3 => t.2.2.2.1
  | 4 => t.2.2.2.2.1
  | 5 => t.2.2.2.2.2.1
  | 6 => t.2.2.2.2.2.2.1
  | _ => t.2.2.2.2.2.2.2

def shaPureRoundStep (wSched : Array UInt32) (j : Nat) (t : ShaRoundTuple) : ShaRoundTuple :=
  let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2.1
  let e := t.2.2.2.2.1; let f := t.2.2.2.2.2.1; let g := t.2.2.2.2.2.2.1; let h := t.2.2.2.2.2.2.2
  let t1 := h + shaSigma e 6 11 25 false + shaCh e f g + Sha256.constants[j]! + wSched[j]!
  let u := shaSigma a 2 13 22 false + shaMaj a b c
  (t1 + u, a, b, c, d + t1, e, f, g)

def shaRoundStepBuild (wWords : Array Cone.Word) (j : Nat)
    (v : Array Cone.Word) : Cone.Build (Array Cone.Word) := do
  let a := v[0]!
  let e := v[4]!
  let s ← sigmaOp a 2 13 22
  let t ← sigmaOp e 6 11 25
  let cm ← chMajLoop a e v[1]! v[2]! v[5]! v[6]!
  let ch := cm.1
  let maj := cm.2
  let t1 ← wideWordOp fun i =>
    let k := if (Sha256.constants[j]! >>> i.toUInt32) &&& 1 == 1 then Cone.unitWire else Cone.noWire
    [v[7]![i]!, t[i]!, ch[i]!.1, ch[i]!.2, k, wWords[j]![i]!]
  let nextE ← addWordsOp v[3]! t1
  let nextA ← wideWordOp fun i => [t1[i]!, s[i]!, maj[i]!]
  pure #[nextA, a, v[1]!, v[2]!, nextE, e, v[5]!, v[6]!]

theorem shaRoundStepBuild_sound (wWords : Array Cone.Word) (j : Nat) (_hj : j < 64)
    (v : Array Cone.Word) (_hvSz : v.size = 8)
    (d : Cone.Dag) (hdLt : d.size + 320 ≤ 32767)
    (hwjSc : wWords[j]!.size = 32 ∧ ∀ i < 32, RealWire d.size wWords[j]![i]!)
    (hvSc : ∀ k < 8, v[k]!.size = 32 ∧ ∀ i < 32, RealWire d.size v[k]![i]!) :
    let res := (shaRoundStepBuild wWords j v).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 320 ∧ res.1.size = 8 ∧
    (∀ k < 8, res.1[k]!.size = 32 ∧ ∀ i < 32, RealWire res.2.size res.1[k]![i]!) ∧
    (∀ D w (wSched : Array UInt32) (tup : ShaRoundTuple),
      IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      WordMatchesU32 w V wWords[j]! wSched[j]! →
      (∀ k < 8, WordMatchesU32 w V v[k]! (shaTupleWord tup k)) →
      (∀ r < 320, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ k < 8, WordMatchesU32 w V res.1[k]! (shaTupleWord (shaPureRoundStep wSched j tup) k))) := by
  intro res
  obtain ⟨sRes, hsEq⟩ : ∃ p, (sigmaOp v[0]! 2 13 22 false).run d = p := ⟨_, rfl⟩
  have hS := sigma_sound v[0]! (hvSc 0 (by decide)).1 2 13 22
    (by decide) (by decide) (by decide) false d (by omega) (hvSc 0 (by decide)).2
  dsimp only at hS; rw [hsEq] at hS
  obtain ⟨tRes, htEq⟩ : ∃ p, (sigmaOp v[4]! 6 11 25 false).run sRes.2 = p := ⟨_, rfl⟩
  have hT := sigma_sound v[4]! (hvSc 4 (by decide)).1 6 11 25
    (by decide) (by decide) (by decide) false sRes.2 (by rw [hS.2.1]; omega)
    (fun i hi => RealWire.mono ((hvSc 4 (by decide)).2 i hi) hS.1.1)
  dsimp only at hT; rw [htEq] at hT
  have hPreDT : IsPrefix d tRes.2 := IsPrefix.trans hS.1 hT.1
  obtain ⟨cmRes, hcmEq⟩ : ∃ p, (chMajLoop v[0]! v[4]! v[1]! v[2]! v[5]! v[6]!).run tRes.2 = p :=
    ⟨_, rfl⟩
  have hCM := chMajLoop_sound v[0]! v[4]! v[1]! v[2]! v[5]! v[6]! tRes.2
    (by rw [hT.2.1, hS.2.1]; omega)
    (fun i hi => RealWire.mono ((hvSc 0 (by decide)).2 i hi) hPreDT.1)
    (fun i hi => RealWire.mono ((hvSc 4 (by decide)).2 i hi) hPreDT.1)
    (fun i hi => RealWire.mono ((hvSc 1 (by decide)).2 i hi) hPreDT.1)
    (fun i hi => RealWire.mono ((hvSc 2 (by decide)).2 i hi) hPreDT.1)
    (fun i hi => RealWire.mono ((hvSc 5 (by decide)).2 i hi) hPreDT.1)
    (fun i hi => RealWire.mono ((hvSc 6 (by decide)).2 i hi) hPreDT.1)
  dsimp only at hCM; rw [hcmEq] at hCM
  have hPreDCM : IsPrefix d cmRes.2 := IsPrefix.trans hPreDT hCM.1
  obtain ⟨t1Res, ht1Eq⟩ :
      ∃ p, (wideWordOp (fun i =>
        let k := if (Sha256.constants[j]! >>> i.toUInt32) &&& 1 == 1 then Cone.unitWire else Cone.noWire
        [v[7]![i]!, tRes.1[i]!, cmRes.1.1[i]!.1, cmRes.1.1[i]!.2, k, wWords[j]![i]!])).run cmRes.2 = p :=
    ⟨_, rfl⟩
  have hT1 := wideWord_t1_u32_sound v[7]! tRes.1 wWords[j]! cmRes.1.1 Sha256.constants[j]! cmRes.2
    (by rw [hCM.2.1, hT.2.1, hS.2.1]; omega)
    (fun i hi => RealWire.mono ((hvSc 7 (by decide)).2 i hi) hPreDCM.1)
    (fun i hi => RealWire.mono (hT.2.2.2.1 i hi) hCM.1.1)
    hCM.2.2.2.2.1
    (fun i hi => RealWire.mono (hwjSc.2 i hi) hPreDCM.1)
  dsimp only at hT1; rw [ht1Eq] at hT1
  have hPreDT1 : IsPrefix d t1Res.2 := IsPrefix.trans hPreDCM hT1.1
  obtain ⟨neRes, hneEq⟩ : ∃ p, (addWordsOp v[3]! t1Res.1).run t1Res.2 = p := ⟨_, rfl⟩
  have hNE := addWords32_u32_sound v[3]! t1Res.1 (hvSc 3 (by decide)).1 hT1.2.2.1 t1Res.2
    (by rw [hT1.2.1, hCM.2.1, hT.2.1, hS.2.1]; omega)
    (fun i hi => RealWire.mono ((hvSc 3 (by decide)).2 i hi) hPreDT1.1)
    hT1.2.2.2.1
  dsimp only at hNE; rw [hneEq] at hNE
  have hPreDNE : IsPrefix d neRes.2 := IsPrefix.trans hPreDT1 hNE.1
  obtain ⟨naRes, hnaEq⟩ :
      ∃ p, (wideWordOp (fun i => [t1Res.1[i]!, sRes.1[i]!, cmRes.1.2[i]!])).run neRes.2 = p :=
    ⟨_, rfl⟩
  have hNA := wideWord_sum3_u32_sound t1Res.1 sRes.1 cmRes.1.2 neRes.2
    (by rw [hNE.2.1, hT1.2.1, hCM.2.1, hT.2.1, hS.2.1]; omega)
    (fun i hi => RealWire.mono (hT1.2.2.2.1 i hi) hNE.1.1)
    (fun i hi => RealWire.mono (hS.2.2.2.1 i hi)
      (Nat.le_trans hT.1.1 (Nat.le_trans hCM.1.1 (Nat.le_trans hT1.1.1 hNE.1.1))))
    (fun i hi => RealWire.mono (hCM.2.2.2.2.2.1 i hi) (Nat.le_trans hT1.1.1 hNE.1.1))
  dsimp only at hNA; rw [hnaEq] at hNA
  have hRunEq :
      res = (#[naRes.1, v[0]!, v[1]!, v[2]!, neRes.1, v[4]!, v[5]!, v[6]!], naRes.2) := by
    dsimp only [res, shaRoundStepBuild]
    simp only [build_run_bind, build_run_pure]
    rw [hsEq, htEq, hcmEq, ht1Eq, hneEq, hnaEq]
  suffices ∀ (p : Array Cone.Word × Cone.Dag),
      p = (#[naRes.1, v[0]!, v[1]!, v[2]!, neRes.1, v[4]!, v[5]!, v[6]!], naRes.2) →
      (IsPrefix d p.2 ∧ p.2.size = d.size + 320 ∧ p.1.size = 8 ∧
       (∀ k < 8, p.1[k]!.size = 32 ∧ ∀ i < 32, RealWire p.2.size p.1[k]![i]!) ∧
       (∀ D w (wSched : Array UInt32) (tup : ShaRoundTuple),
         IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         WordMatchesU32 w V wWords[j]! wSched[j]! →
         (∀ k < 8, WordMatchesU32 w V v[k]! (shaTupleWord tup k)) →
         (∀ r < 320, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
         (∀ k < 8, WordMatchesU32 w V p.1[k]! (shaTupleWord (shaPureRoundStep wSched j tup) k)))) from
    this res hRunEq
  rintro p hpEq
  subst p
  have hPreTotal : IsPrefix d naRes.2 := IsPrefix.trans hPreDNE hNA.1
  have hSz320 : naRes.2.size = d.size + 320 := by
    rw [hNA.2.1, hNE.2.1, hT1.2.1, hCM.2.1, hT.2.1, hS.2.1]
  refine ⟨hPreTotal, hSz320, rfl, ?_, ?_⟩
  · intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hNA.2.2.1, hNA.2.2.2.1⟩
    · exact ⟨(hvSc 0 (by decide)).1, fun i hi => RealWire.mono ((hvSc 0 (by decide)).2 i hi) hPreTotal.1⟩
    · exact ⟨(hvSc 1 (by decide)).1, fun i hi => RealWire.mono ((hvSc 1 (by decide)).2 i hi) hPreTotal.1⟩
    · exact ⟨(hvSc 2 (by decide)).1, fun i hi => RealWire.mono ((hvSc 2 (by decide)).2 i hi) hPreTotal.1⟩
    · exact ⟨hNE.2.2.1, fun i hi => RealWire.mono (hNE.2.2.2.2.1 i hi) hNA.1.1⟩
    · exact ⟨(hvSc 4 (by decide)).1, fun i hi => RealWire.mono ((hvSc 4 (by decide)).2 i hi) hPreTotal.1⟩
    · exact ⟨(hvSc 5 (by decide)).1, fun i hi => RealWire.mono ((hvSc 5 (by decide)).2 i hi) hPreTotal.1⟩
    · exact ⟨(hvSc 6 (by decide)).1, fun i hi => RealWire.mono ((hvSc 6 (by decide)).2 i hi) hPreTotal.1⟩
  · intro D w wSched tup hPreD hAmb V hmw hvMatch
    have hPreNED : IsPrefix neRes.2 D := IsPrefix.trans hNA.1 hPreD
    have hPreT1D : IsPrefix t1Res.2 D := IsPrefix.trans hNE.1 hPreNED
    have hPreCMD : IsPrefix cmRes.2 D := IsPrefix.trans hT1.1 hPreT1D
    have hPreTD : IsPrefix tRes.2 D := IsPrefix.trans hCM.1 hPreCMD
    have hPreSD : IsPrefix sRes.2 D := IsPrefix.trans hT.1 hPreTD
    have hm0 := hvMatch 0 (by decide)
    have hm1 := hvMatch 1 (by decide)
    have hm2 := hvMatch 2 (by decide)
    have hm3 := hvMatch 3 (by decide)
    have hm4 := hvMatch 4 (by decide)
    have hm5 := hvMatch 5 (by decide)
    have hm6 := hvMatch 6 (by decide)
    have hm7 := hvMatch 7 (by decide)
    have hSSem := hS.2.2.2.2 D w tup.1 hPreSD hAmb hm0.2.1 hm0.2.2
    have hTSem := hT.2.2.2.2 D w tup.2.2.2.2.1 hPreTD hAmb hm4.2.1 hm4.2.2
    have hmS : WordMatchesU32 w (Cone.evaluate D w 1) sRes.1 (shaSigma tup.1 2 13 22 false) :=
      ⟨hS.2.2.1, fun i hi => (hSSem.1 i hi).2.2, hSSem.2⟩
    have hmT : WordMatchesU32 w (Cone.evaluate D w 1) tRes.1 (shaSigma tup.2.2.2.2.1 6 11 25 false) :=
      ⟨hT.2.2.1, fun i hi => (hTSem.1 i hi).2.2, hTSem.2⟩
    have hCMSem := hCM.2.2.2.2.2.2 D w tup.1 tup.2.1 tup.2.2.1
      tup.2.2.2.2.1 tup.2.2.2.2.2.1 tup.2.2.2.2.2.2.1 hPreCMD hAmb
      hm0 hm1 hm2 hm4 hm5 hm6
    have hT1Sem := hT1.2.2.2.2 D w tup.2.2.2.2.2.2.2
      (shaSigma tup.2.2.2.2.1 6 11 25 false)
      (shaCh tup.2.2.2.2.1 tup.2.2.2.2.2.1 tup.2.2.2.2.2.2.1)
      wSched[j]! hPreT1D hAmb hm7 hmT hmw hCMSem.2.1
    have hNESem := hNE.2.2.2.2.2 D w tup.2.2.2.1 _ hPreNED hAmb hm3 hT1Sem.2
    have hNASem := hNA.2.2.2.2 D w _ _ _ hPreD hAmb hT1Sem.2 hmS hCMSem.2.2
    refine ⟨?_, ?_⟩
    · intro r hr
      by_cases hr32 : r < 32
      · exact ⟨(hSSem.1 r hr32).1, (hSSem.1 r hr32).2.1⟩
      · by_cases hr64 : r < 64
        · have hSub := hTSem.1 (r - 32) (by omega)
          rw [hS.2.1] at hSub
          have hIdx : d.size + 32 + (r - 32) = d.size + r := by omega
          rw [hIdx] at hSub; exact ⟨hSub.1, hSub.2.1⟩
        · by_cases hr160 : r < 160
          · have hSub := hCMSem.1 (r - 64) (by omega)
            rw [hT.2.1, hS.2.1] at hSub
            have hIdx : d.size + 32 + 32 + (r - 64) = d.size + r := by omega
            rwa [hIdx] at hSub
          · by_cases hr224 : r < 224
            · have hSub := hT1Sem.1 (r - 160) (by omega)
              rw [hCM.2.1, hT.2.1, hS.2.1] at hSub
              have hIdx : d.size + 32 + 32 + 96 + (r - 160) = d.size + r := by omega
              rwa [hIdx] at hSub
            · by_cases hr256 : r < 256
              · have hSub := hNESem.1 (r - 224) (by omega)
                rw [hT1.2.1, hCM.2.1, hT.2.1, hS.2.1] at hSub
                have hIdx : d.size + 32 + 32 + 96 + 64 + (r - 224) = d.size + r := by omega
                rwa [hIdx] at hSub
              · have hSub := hNASem.1 (r - 256) (by omega)
                rw [hNE.2.1, hT1.2.1, hCM.2.1, hT.2.1, hS.2.1] at hSub
                have hIdx : d.size + 32 + 32 + 96 + 64 + 32 + (r - 256) = d.size + r := by omega
                rwa [hIdx] at hSub
    · intro k hk
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hNASem.2
      · exact hm0
      · exact hm1
      · exact hm2
      · exact hNESem.2
      · exact hm4
      · exact hm5
      · exact hm6

/-! ### 64-Round Loop, 8-Word Feed-Forward, & `compression_sound` -/

def shaInitTuple (st : Array UInt32) : ShaRoundTuple :=
  (st[0]!, st[1]!, st[2]!, st[3]!, st[4]!, st[5]!, st[6]!, st[7]!)

def shaPureRoundsPrefix (wSched : Array UInt32) (init : ShaRoundTuple) (k : Nat) : ShaRoundTuple :=
  Id.run <| forIn (m := Id) (List.range' 0 k 1) init
    fun j tup => pure (ForInStep.yield (shaPureRoundStep wSched j tup))

def shaRoundsBuild (wWords ivWords : Array Cone.Word) : Cone.Build (Array Cone.Word) :=
  forIn (m := Cone.Build) [:64] ivWords fun j v => do
    let v' ← shaRoundStepBuild wWords j v
    pure (ForInStep.yield v')

theorem shaRoundsBuild_sound (wWords ivWords : Array Cone.Word)
    (hivSz : ivWords.size = 8)
    (d : Cone.Dag) (hdLt : d.size + 20480 ≤ 32767)
    (hwSc : ∀ j < 64, wWords[j]!.size = 32 ∧ ∀ i < 32, RealWire d.size wWords[j]![i]!)
    (hivSc : ∀ k < 8, ivWords[k]!.size = 32 ∧ ∀ i < 32, RealWire d.size ivWords[k]![i]!) :
    let res := (shaRoundsBuild wWords ivWords).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 20480 ∧ res.1.size = 8 ∧
    (∀ k < 8, res.1[k]!.size = 32 ∧ ∀ i < 32, RealWire res.2.size res.1[k]![i]!) ∧
    (∀ D w (wSched : Array UInt32) (initTup : ShaRoundTuple),
      IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ j < 64, WordMatchesU32 w V wWords[j]! wSched[j]!) →
      (∀ k < 8, WordMatchesU32 w V ivWords[k]! (shaTupleWord initTup k)) →
      (∀ r < 20480, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ k < 8, WordMatchesU32 w V res.1[k]!
        (shaTupleWord (shaPureRoundsPrefix wSched initTup 64) k))) := by
  intro res
  have hR : [:64].size = 64 := by simp
  obtain ⟨loopRes, hLoopEq⟩ :
      ∃ p, (forIn (m := Cone.Build) (List.range' 0 64 1) ivWords
        (fun j v => do let v' ← shaRoundStepBuild wWords j v; pure (ForInStep.yield v'))).run d = p :=
    ⟨_, rfl⟩
  have hRunEq : res = loopRes := by
    dsimp only [res, shaRoundsBuild]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hR]
    rw [hLoopEq]
  let Str : Nat → Array Cone.Word → Cone.Dag → Prop := fun m v dm =>
    IsPrefix d dm ∧ dm.size = d.size + 320 * m ∧ v.size = 8 ∧
    ∀ k < 8, v[k]!.size = 32 ∧ ∀ i < 32, RealWire dm.size v[k]![i]!
  let Sem : Cone.Dag → Array Int → Nat → Array Cone.Word → Cone.Dag → Prop :=
    fun D w m v _ =>
      ∀ (wSched : Array UInt32) (initTup : ShaRoundTuple),
        (∀ j < 64, WordMatchesU32 w (Cone.evaluate D w 1) wWords[j]! wSched[j]!) →
        (∀ k < 8, WordMatchesU32 w (Cone.evaluate D w 1) ivWords[k]! (shaTupleWord initTup k)) →
        (∀ r < 320 * m, IsBitInt w[d.size + r]! ∧ IsBitInt (Cone.evaluate D w 1)[d.size + r]!) ∧
        (∀ k < 8, WordMatchesU32 w (Cone.evaluate D w 1) v[k]!
          (shaTupleWord (shaPureRoundsPrefix wSched initTup m) k))
  have hInv := build_forIn_range_zero_inv 64 ivWords (shaRoundStepBuild wWords) Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, hivSz, hivSc⟩
    (fun m hm v dm ⟨hPreDm, hdmSz, hvSz, hvSc⟩ => by
      have hStep := shaRoundStepBuild_sound wWords m hm v hvSz dm (by omega)
        ⟨(hwSc m hm).1, fun i hi => RealWire.mono ((hwSc m hm).2 i hi) hPreDm.1⟩ hvSc
      exact ⟨hStep.1, IsPrefix.trans hPreDm hStep.1,
             by rw [hStep.2.1, hdmSz]; omega, hStep.2.2.1, hStep.2.2.2.1⟩)
    (fun _ _ _ _ _ _ _ hInit => ⟨fun _ h => by omega, hInit⟩)
    (fun D w hAmb m hm v dm ⟨hPreDm, hdmSz, hvSz, hvSc⟩ hSemM hPreD => by
      intro wSched initTup hwMatch hivMatch
      obtain ⟨hPrevWV, hPrevTup⟩ := hSemM wSched initTup hwMatch hivMatch
      have hStep := shaRoundStepBuild_sound wWords m hm v hvSz dm (by omega)
        ⟨(hwSc m hm).1, fun i hi => RealWire.mono ((hwSc m hm).2 i hi) hPreDm.1⟩ hvSc
      have hStepSem := hStep.2.2.2.2 D w wSched (shaPureRoundsPrefix wSched initTup m)
        hPreD hAmb (hwMatch m hm) hPrevTup
      have hPureNext : shaPureRoundsPrefix wSched initTup (m + 1) =
          shaPureRoundStep wSched m (shaPureRoundsPrefix wSched initTup m) := by
        unfold shaPureRoundsPrefix
        rw [List.range'_concat, Nat.zero_add, Nat.one_mul,
            forIn_id_append (List.range' 0 m 1) [m] initTup (shaPureRoundStep wSched),
            forIn_id_singleton]
      refine ⟨?_, ?_⟩
      · intro r hr
        by_cases hrOld : r < 320 * m
        · exact hPrevWV r hrOld
        · have hSub := hStepSem.1 (r - 320 * m) (by omega)
          rw [hdmSz] at hSub
          have hIdx : d.size + 320 * m + (r - 320 * m) = d.size + r := by omega
          rwa [hIdx] at hSub
      · rw [hPureNext]; exact hStepSem.2)
  suffices ∀ (p : Array Cone.Word × Cone.Dag), p = loopRes →
      (IsPrefix d p.2 ∧ p.2.size = d.size + 20480 ∧ p.1.size = 8 ∧
       (∀ k < 8, p.1[k]!.size = 32 ∧ ∀ i < 32, RealWire p.2.size p.1[k]![i]!) ∧
       (∀ D w (wSched : Array UInt32) (initTup : ShaRoundTuple),
         IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         (∀ j < 64, WordMatchesU32 w V wWords[j]! wSched[j]!) →
         (∀ k < 8, WordMatchesU32 w V ivWords[k]! (shaTupleWord initTup k)) →
         (∀ r < 20480, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
         (∀ k < 8, WordMatchesU32 w V p.1[k]!
           (shaTupleWord (shaPureRoundsPrefix wSched initTup 64) k)))) from
    this res hRunEq
  rintro p hpEq
  subst p
  rw [hLoopEq] at hInv
  obtain ⟨hPre, ⟨_, hd'Sz, hv64Sz, hv64Sc⟩, hSem⟩ := hInv
  have hd'20480 : d.size + 320 * 64 = d.size + 20480 :=
    congrArg (d.size + ·) (by decide : 320 * 64 = 20480)
  rw [hd'20480] at hd'Sz
  refine ⟨hPre, hd'Sz, hv64Sz, hv64Sc, ?_⟩
  intro D w wSched initTup hPreD hAmb _ hwMatch hivMatch
  exact hSem D w hPreD hAmb wSched initTup hwMatch hivMatch

private theorem forIn_push_word_eq_append (word out : Cone.Word) (d : Cone.Dag) :
    (forIn (m := Cone.Build) word out (fun wire acc => pure (ForInStep.yield (acc.push wire)))).run d =
    (out ++ word, d) := by
  rw [← Array.forIn_toList]
  have haux : ∀ (xs : List Nat) (acc : Cone.Word),
      (forIn (m := Cone.Build) xs acc (fun wire a => pure (ForInStep.yield (a.push wire)))).run d =
      (Array.mk (acc.toList ++ xs), d) := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      simp
    | cons x rest ih =>
      intro acc
      simp only [List.forIn_cons, build_run_bind, build_run_pure]
      rw [ih (acc.push x)]
      simp [Array.toList_push, List.append_assoc]
  rw [haux word.toList out]
  congr 1
  exact Array.ext' (by simp [Array.toList_append])

def feedForwardBuild (vWords ivWords : Array Cone.Word) : Cone.Build Cone.Word :=
  forIn (m := Cone.Build) [:8] (#[] : Cone.Word) fun i out => do
    let sumWord ← addWordsOp vWords[i]! ivWords[i]!
    let out' ← forIn (m := Cone.Build) sumWord out fun wire acc =>
      pure (ForInStep.yield (acc.push wire))
    pure (ForInStep.yield out')

theorem feedForwardBuild_sound (vWords ivWords : Array Cone.Word)
    (d : Cone.Dag) (hdLt : d.size + 256 ≤ 32767)
    (hvSc : ∀ k < 8, vWords[k]!.size = 32 ∧ ∀ i < 32, RealWire d.size vWords[k]![i]!)
    (hivSc : ∀ k < 8, ivWords[k]!.size = 32 ∧ ∀ i < 32, RealWire d.size ivWords[k]![i]!) :
    let res := (feedForwardBuild vWords ivWords).run d
    IsPrefix d res.2 ∧ res.2.size = d.size + 256 ∧ res.1.size = 256 ∧
    (∀ bit < 256, DataWire res.2.size res.1[bit]!) ∧
    (∀ D w (vTup : ShaRoundTuple) (stArr : Array UInt32),
      IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ k < 8, WordMatchesU32 w V vWords[k]! (shaTupleWord vTup k)) →
      (∀ k < 8, WordMatchesU32 w V ivWords[k]! stArr[k]!) →
      (∀ r < 256, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ bit < 256, IsBitInt (wireVal w V res.1[bit]!) ∧
        wireVal w V res.1[bit]! =
          Int.ofNat ((((stArr[bit / 32]! + shaTupleWord vTup (bit / 32)).toNat) >>> (bit % 32)) % 2))) := by
  intro res
  have hR : [:8].size = 8 := by simp
  let ffStep : Nat → Cone.Word → Cone.Build Cone.Word := fun i out => do
    let sumWord ← addWordsOp vWords[i]! ivWords[i]!
    forIn (m := Cone.Build) sumWord out fun wire acc =>
      pure (ForInStep.yield (acc.push wire))
  obtain ⟨loopRes, hLoopEq⟩ :
      ∃ p, (forIn (m := Cone.Build) (List.range' 0 8 1) (#[] : Cone.Word)
        (fun i out => do let out' ← ffStep i out; pure (ForInStep.yield out'))).run d = p :=
    ⟨_, rfl⟩
  have hBodyEq :
      (forIn (m := Cone.Build) (List.range' 0 8 1) (#[] : Cone.Word) fun i out => do
        let sumWord ← addWordsOp vWords[i]! ivWords[i]!
        let out' ← forIn (m := Cone.Build) sumWord out fun wire acc =>
          pure (ForInStep.yield (acc.push wire))
        pure (ForInStep.yield out')) =
      (forIn (m := Cone.Build) (List.range' 0 8 1) (#[] : Cone.Word)
        fun i out => do let out' ← ffStep i out; pure (ForInStep.yield out')) := by
    apply congrArg (forIn (m := Cone.Build) (List.range' 0 8 1) (#[] : Cone.Word))
    funext i out
    dsimp only [ffStep]
    rw [bind_assoc]
  have hRunEq : res = loopRes := by
    dsimp only [res, feedForwardBuild]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', hR]
    rw [hBodyEq, hLoopEq]
  let Str : Nat → Cone.Word → Cone.Dag → Prop := fun m out dm =>
    IsPrefix d dm ∧ dm.size = d.size + 32 * m ∧ out.size = 32 * m ∧
    ∀ bit < 32 * m, DataWire dm.size out[bit]!
  let Sem : Cone.Dag → Array Int → Nat → Cone.Word → Cone.Dag → Prop :=
    fun D w m out _ =>
      ∀ (vTup : ShaRoundTuple) (stArr : Array UInt32),
        (∀ k < 8, WordMatchesU32 w (Cone.evaluate D w 1) vWords[k]! (shaTupleWord vTup k)) →
        (∀ k < 8, WordMatchesU32 w (Cone.evaluate D w 1) ivWords[k]! stArr[k]!) →
        (∀ r < 32 * m, IsBitInt w[d.size + r]! ∧ IsBitInt (Cone.evaluate D w 1)[d.size + r]!) ∧
        (∀ bit < 32 * m,
          IsBitInt (wireVal w (Cone.evaluate D w 1) out[bit]!) ∧
          wireVal w (Cone.evaluate D w 1) out[bit]! =
            Int.ofNat ((((stArr[bit / 32]! + shaTupleWord vTup (bit / 32)).toNat) >>> (bit % 32)) % 2))
  have hInv := build_forIn_range_zero_inv 8 (#[] : Cone.Word) ffStep Str Sem d
    ⟨IsPrefix.refl d, Nat.add_zero _, rfl, fun _ h => by omega⟩
    (fun m hm out dm ⟨hPreDm, hdmSz, houtSz, houtDW⟩ => by
      simp only [ffStep, build_run_bind, forIn_push_word_eq_append]
      obtain ⟨addRes, hAddEq⟩ : ∃ p, (addWordsOp vWords[m]! ivWords[m]!).run dm = p := ⟨_, rfl⟩
      have hA := addWords32_u32_sound vWords[m]! ivWords[m]! (hvSc m hm).1 (hivSc m hm).1 dm
        (by omega)
        (fun i hi => RealWire.mono ((hvSc m hm).2 i hi) hPreDm.1)
        (fun i hi => RealWire.mono ((hivSc m hm).2 i hi) hPreDm.1)
      dsimp only at hA; rw [hAddEq] at hA ⊢
      refine ⟨hA.1, IsPrefix.trans hPreDm hA.1,
              by rw [hA.2.1, hdmSz]; omega,
              by rw [Array.size_append, houtSz, hA.2.2.1]; omega, ?_⟩
      intro bit hbit
      by_cases hbOld : bit < 32 * m
      · have hLt : bit < out.size := by omega
        rw [getElem!_pos (out ++ addRes.1) bit (by rw [Array.size_append, houtSz, hA.2.2.1]; omega),
            Array.getElem_append_left hLt, ← getElem!_pos out bit hLt]
        exact DataWire.mono (houtDW bit hbOld) hA.1.1
      · have hGe : out.size ≤ bit := by omega
        have hSub : bit - 32 * m < addRes.1.size := by omega
        rw [getElem!_pos (out ++ addRes.1) bit (by rw [Array.size_append, houtSz, hA.2.2.1]; omega),
            Array.getElem_append_right hGe]
        simp only [houtSz]
        rw [← getElem!_pos addRes.1 (bit - 32 * m) hSub]
        exact hA.2.2.2.1 (bit - 32 * m) (by omega))
    (fun _ _ _ _ _ _ _ _ => ⟨fun _ h => by omega, fun _ h => by omega⟩)
    (fun D w hAmb m hm out dm ⟨hPreDm, hdmSz, houtSz, _⟩ hSemM hPreD => by
      simp only [ffStep, build_run_bind, forIn_push_word_eq_append] at hPreD ⊢
      intro vTup stArr hvM hivM
      obtain ⟨hPrevWV, hPrevBits⟩ := hSemM vTup stArr hvM hivM
      obtain ⟨addRes, hAddEq⟩ : ∃ p, (addWordsOp vWords[m]! ivWords[m]!).run dm = p := ⟨_, rfl⟩
      have hA := addWords32_u32_sound vWords[m]! ivWords[m]! (hvSc m hm).1 (hivSc m hm).1 dm
        (by omega)
        (fun i hi => RealWire.mono ((hvSc m hm).2 i hi) hPreDm.1)
        (fun i hi => RealWire.mono ((hivSc m hm).2 i hi) hPreDm.1)
      dsimp only at hA; rw [hAddEq] at hA hPreD ⊢
      have hASem := hA.2.2.2.2.2 D w (shaTupleWord vTup m) stArr[m]! hPreD hAmb
        (hvM m hm) (hivM m hm)
      refine ⟨?_, ?_⟩
      · intro r hr
        by_cases hrOld : r < 32 * m
        · exact hPrevWV r hrOld
        · have hSub := hASem.1 (r - 32 * m) (by omega)
          rw [hdmSz] at hSub
          have hIdx : d.size + 32 * m + (r - 32 * m) = d.size + r := by omega
          rwa [hIdx] at hSub
      · intro bit hbit
        by_cases hbOld : bit < 32 * m
        · have hLt : bit < out.size := by omega
          rw [getElem!_pos (out ++ addRes.1) bit (by rw [Array.size_append, houtSz, hA.2.2.1]; omega),
              Array.getElem_append_left hLt, ← getElem!_pos out bit hLt]
          exact hPrevBits bit hbOld
        · have hGe : out.size ≤ bit := by omega
          have hSub : bit - 32 * m < 32 := by omega
          have hSubSz : bit - 32 * m < addRes.1.size := by omega
          rw [getElem!_pos (out ++ addRes.1) bit (by rw [Array.size_append, houtSz, hA.2.2.1]; omega),
              Array.getElem_append_right hGe]
          simp only [houtSz]
          rw [← getElem!_pos addRes.1 (bit - 32 * m) hSubSz]
          have hDiv : bit / 32 = m := by omega
          have hMod : bit % 32 = bit - 32 * m := by omega
          have hAddComm : shaTupleWord vTup m + stArr[m]! = stArr[m]! + shaTupleWord vTup m :=
            UInt32.add_comm _ _
          have hMatchComm : WordMatchesU32 w (Cone.evaluate D w 1) addRes.1
              (stArr[m]! + shaTupleWord vTup m) := by
            rw [← hAddComm]; exact hASem.2
          rw [hDiv, hMod]
          exact ⟨hMatchComm.2.1 _ hSub, (wordMatchesU32_bit hMatchComm _ hSub).1⟩)
  suffices ∀ (p : Cone.Word × Cone.Dag), p = loopRes →
      (IsPrefix d p.2 ∧ p.2.size = d.size + 256 ∧ p.1.size = 256 ∧
       (∀ bit < 256, DataWire p.2.size p.1[bit]!) ∧
       (∀ D w (vTup : ShaRoundTuple) (stArr : Array UInt32),
         IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         (∀ k < 8, WordMatchesU32 w V vWords[k]! (shaTupleWord vTup k)) →
         (∀ k < 8, WordMatchesU32 w V ivWords[k]! stArr[k]!) →
         (∀ r < 256, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
         (∀ bit < 256, IsBitInt (wireVal w V p.1[bit]!) ∧
           wireVal w V p.1[bit]! =
             Int.ofNat ((((stArr[bit / 32]! + shaTupleWord vTup (bit / 32)).toNat) >>> (bit % 32)) % 2)))) from
    this res hRunEq
  rintro p hpEq
  subst p
  rw [hLoopEq] at hInv
  obtain ⟨hPre, ⟨_, hd'Sz, hout256Sz, hout256DW⟩, hSem⟩ := hInv
  refine ⟨hPre, hd'Sz, hout256Sz, hout256DW, ?_⟩
  intro D w vTup stArr hPreD hAmb _ hvM hivM
  exact hSem D w hPreD hAmb vTup stArr hvM hivM

theorem sha256CompressWords_eq_pure (stArr blkArr : Array UInt32) :
    let wSched := shaScheduleWords blkArr
    let finTup := shaPureRoundsPrefix wSched (shaInitTuple stArr) 64
    ∀ k < 8, (sha256CompressWords stArr blkArr)[k]! = stArr[k]! + shaTupleWord finTup k := by
  intro wSched finTup
  have hStepEq : ∀ (w : Array UInt32) (i : Nat) (tup : ShaRoundTuple),
      (let rot := fun (x n : UInt32) => (x >>> n) ||| (x <<< (32 - n))
       let a := tup.1; let b := tup.2.1; let c := tup.2.2.1; let d := tup.2.2.2.1
       let e := tup.2.2.2.2.1; let f := tup.2.2.2.2.2.1; let g := tup.2.2.2.2.2.2.1
       let h := tup.2.2.2.2.2.2.2
       let t := h + (rot e 6 ^^^ rot e 11 ^^^ rot e 25) +
         (g ^^^ (e &&& (f ^^^ g))) + Sha256.constants[i]! + w[i]!
       let u := (rot a 2 ^^^ rot a 13 ^^^ rot a 22) + ((a &&& b) ^^^ ((a ^^^ b) &&& c))
       pure (ForInStep.yield (t + u, a, b, c, d + t, e, f, g)) : Id (ForInStep ShaRoundTuple)) =
      pure (ForInStep.yield (shaPureRoundStep w i tup)) := by
    intro w i tup
    rfl
  have hLoopsEq : ∀ (w : Array UInt32),
      Id.run (forIn (m := Id) [:64] (shaInitTuple stArr) fun i tup =>
        let rot := fun (x n : UInt32) => (x >>> n) ||| (x <<< (32 - n))
        let a := tup.1; let b := tup.2.1; let c := tup.2.2.1; let d := tup.2.2.2.1
        let e := tup.2.2.2.2.1; let f := tup.2.2.2.2.2.1; let g := tup.2.2.2.2.2.2.1
        let h := tup.2.2.2.2.2.2.2
        let t := h + (rot e 6 ^^^ rot e 11 ^^^ rot e 25) +
          (g ^^^ (e &&& (f ^^^ g))) + Sha256.constants[i]! + w[i]!
        let u := (rot a 2 ^^^ rot a 13 ^^^ rot a 22) + ((a &&& b) ^^^ ((a ^^^ b) &&& c))
        pure (ForInStep.yield (t + u, a, b, c, d + t, e, f, g))) =
      shaPureRoundsPrefix w (shaInitTuple stArr) 64 := by
    intro w
    have hCongr :
        forIn (m := Id) [:64] (shaInitTuple stArr) (fun i tup =>
          let rot := fun (x n : UInt32) => (x >>> n) ||| (x <<< (32 - n))
          let a := tup.1; let b := tup.2.1; let c := tup.2.2.1; let d := tup.2.2.2.1
          let e := tup.2.2.2.2.1; let f := tup.2.2.2.2.2.1; let g := tup.2.2.2.2.2.2.1
          let h := tup.2.2.2.2.2.2.2
          let t := h + (rot e 6 ^^^ rot e 11 ^^^ rot e 25) +
            (g ^^^ (e &&& (f ^^^ g))) + Sha256.constants[i]! + w[i]!
          let u := (rot a 2 ^^^ rot a 13 ^^^ rot a 22) + ((a &&& b) ^^^ ((a ^^^ b) &&& c))
          pure (ForInStep.yield (t + u, a, b, c, d + t, e, f, g))) =
        forIn (m := Id) [:64] (shaInitTuple stArr) (fun i tup =>
          pure (ForInStep.yield (shaPureRoundStep w i tup))) :=
      congrArg (forIn (m := Id) [:64] (shaInitTuple stArr))
        (funext fun i => funext fun tup => hStepEq w i tup)
    change Id.run _ = shaPureRoundsPrefix w (shaInitTuple stArr) 64
    rw [hCongr]
    unfold shaPureRoundsPrefix
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have h64 : [:64].size = 64 := by simp
    rw [h64]
  have hDef : sha256CompressWords stArr blkArr =
      (let s := finTup
       #[stArr[0]! + s.1, stArr[1]! + s.2.1,
         stArr[2]! + s.2.2.1, stArr[3]! + s.2.2.2.1,
         stArr[4]! + s.2.2.2.2.1, stArr[5]! + s.2.2.2.2.2.1,
         stArr[6]! + s.2.2.2.2.2.2.1, stArr[7]! + s.2.2.2.2.2.2.2]) := by
    let rotFn := fun (x n : UInt32) => (x >>> n) ||| (x <<< (32 - n))
    have hSchedEq :
        Id.run (forIn (m := Id) [16:64] blkArr fun i w =>
          let x := w[i - 15]!
          let y := w[i - 2]!
          pure (ForInStep.yield (w.push (w[i - 16]! + (rotFn x 7 ^^^ rotFn x 18 ^^^ (x >>> 3)) +
            w[i - 7]! + (rotFn y 17 ^^^ rotFn y 19 ^^^ (y >>> 10)))))) = wSched := by
      dsimp only [wSched, shaScheduleWords]
      apply congrArg (forIn (m := Id) [16:64] blkArr)
      funext i w
      rfl
    unfold sha256CompressWords
    change Id.run (do
      let w ← forIn (m := Id) [16:64] blkArr fun i w =>
        let x := w[i - 15]!
        let y := w[i - 2]!
        pure (ForInStep.yield (w.push (w[i - 16]! + (rotFn x 7 ^^^ rotFn x 18 ^^^ (x >>> 3)) +
          w[i - 7]! + (rotFn y 17 ^^^ rotFn y 19 ^^^ (y >>> 10)))))
      let s ← forIn (m := Id) [:64] (shaInitTuple stArr) fun i tup =>
        let a := tup.1; let b := tup.2.1; let c := tup.2.2.1; let d := tup.2.2.2.1
        let e := tup.2.2.2.2.1; let f := tup.2.2.2.2.2.1; let g := tup.2.2.2.2.2.2.1
        let h := tup.2.2.2.2.2.2.2
        let t := h + (rotFn e 6 ^^^ rotFn e 11 ^^^ rotFn e 25) +
          (g ^^^ (e &&& (f ^^^ g))) + Sha256.constants[i]! + w[i]!
        let u := (rotFn a 2 ^^^ rotFn a 13 ^^^ rotFn a 22) + ((a &&& b) ^^^ ((a ^^^ b) &&& c))
        pure (ForInStep.yield (t + u, a, b, c, d + t, e, f, g))
      pure #[stArr[0]! + s.1, stArr[1]! + s.2.1,
             stArr[2]! + s.2.2.1, stArr[3]! + s.2.2.2.1,
             stArr[4]! + s.2.2.2.2.1, stArr[5]! + s.2.2.2.2.2.1,
             stArr[6]! + s.2.2.2.2.2.2.1, stArr[7]! + s.2.2.2.2.2.2.2]) = _
    change (let w := Id.run (forIn (m := Id) [16:64] blkArr fun i w =>
              let x := w[i - 15]!
              let y := w[i - 2]!
              pure (ForInStep.yield (w.push (w[i - 16]! + (rotFn x 7 ^^^ rotFn x 18 ^^^ (x >>> 3)) +
                w[i - 7]! + (rotFn y 17 ^^^ rotFn y 19 ^^^ (y >>> 10))))))
            let s := Id.run (forIn (m := Id) [:64] (shaInitTuple stArr) fun i tup =>
              let a := tup.1; let b := tup.2.1; let c := tup.2.2.1; let d := tup.2.2.2.1
              let e := tup.2.2.2.2.1; let f := tup.2.2.2.2.2.1; let g := tup.2.2.2.2.2.2.1
              let h := tup.2.2.2.2.2.2.2
              let t := h + (rotFn e 6 ^^^ rotFn e 11 ^^^ rotFn e 25) +
                (g ^^^ (e &&& (f ^^^ g))) + Sha256.constants[i]! + w[i]!
              let u := (rotFn a 2 ^^^ rotFn a 13 ^^^ rotFn a 22) + ((a &&& b) ^^^ ((a ^^^ b) &&& c))
              pure (ForInStep.yield (t + u, a, b, c, d + t, e, f, g)))
            #[stArr[0]! + s.1, stArr[1]! + s.2.1,
              stArr[2]! + s.2.2.1, stArr[3]! + s.2.2.2.1,
              stArr[4]! + s.2.2.2.2.1, stArr[5]! + s.2.2.2.2.2.1,
              stArr[6]! + s.2.2.2.2.2.2.1, stArr[7]! + s.2.2.2.2.2.2.2]) = _
    rw [hSchedEq]
    dsimp only [rotFn]
    rw [hLoopsEq wSched]
  obtain ⟨sFin, hsFinEq⟩ : ∃ s, finTup = s := ⟨_, rfl⟩
  rw [hsFinEq] at hDef ⊢
  intro k hk
  rw [hDef]
  dsimp only
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def compMirror : Cone.Build Cone.Word :=
  Bind.bind (inputsWordsLoop 8) fun iv =>
  Bind.bind (inputsWordsLoop 16) fun w0 =>
  Bind.bind (msgScheduleBuild w0) fun wSched =>
  Bind.bind (shaRoundsBuild wSched iv) fun vFin =>
  feedForwardBuild vFin iv

theorem cone_compression_eq_compMirror : Cone.compression = compMirror := by
  unfold Cone.compression compMirror
  refine bind_congr_eq ?_ (fun iv => ?_)
  · unfold inputsWordsLoop; apply congrArg (forIn (m := Cone.Build) [:8] #[]); funext _ acc; rfl
  refine bind_congr_eq ?_ (fun w0 => ?_)
  · unfold inputsWordsLoop; apply congrArg (forIn (m := Cone.Build) [:16] #[]); funext _ acc; rfl
  refine bind_congr_eq ?_ (fun wSched => ?_)
  · unfold msgScheduleBuild; apply congrArg (forIn (m := Cone.Build) [16:64] w0); funext j w; rfl
  refine bind_congr_eq ?_ (fun vFin => ?_)
  · unfold shaRoundsBuild; apply congrArg (forIn (m := Cone.Build) [:64] iv); funext j v
    unfold shaRoundStepBuild chMajLoop; simp only [bind_assoc, pure_bind]
    apply congrArg (Bind.bind (sigmaOp v[0]! 2 13 22)); funext s
    apply congrArg (Bind.bind (sigmaOp v[4]! 6 11 25)); funext t
    refine bind_congr_eq ?_ (fun cm => rfl)
    apply congrArg (forIn (m := Cone.Build) [:32] (#[], #[])); funext i st; rfl
  · unfold feedForwardBuild; simp only [bind_pure]
    apply congrArg (forIn (m := Cone.Build) [:8] #[]); funext i out
    apply congrArg (Bind.bind (addWordsOp vFin[i]! iv[i]!)); funext sumWord; rfl

private theorem inputsWordsLoop_sound_of_eq (n : Nat) (d : Cone.Dag)
    (hdLt : d.size + 32 * n ≤ 32767) {res : Array Cone.Word × Cone.Dag}
    (hEq : (inputsWordsLoop n).run d = res) :
    IsPrefix d res.2 ∧ res.2.size = d.size + 32 * n ∧ res.1.size = n ∧
    (∀ k < n, res.1[k]!.size = 32 ∧ ∀ i < 32, RealWire res.2.size res.1[k]![i]!) ∧
    (∀ D w, IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ t < 32 * n, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ k < n, (∀ i < 32, IsBitInt (wireVal w V res.1[k]![i]!) ∧
                           wireVal w V res.1[k]![i]! = w[d.size + 32 * k + i]!) ∧
                wordVal w V res.1[k]! =
                  listBitsToNat ((List.range 32).map (fun i => w[d.size + 32 * k + i]!)))) := by
  cases hEq
  exact inputsWordsLoop_sound n d hdLt

private theorem msgScheduleBuild_sound_of_eq (wInit : Array Cone.Word) (hwSz : wInit.size = 16)
    (d : Cone.Dag) (hdLt : d.size + 6144 ≤ 32767)
    (hwSc : ∀ k < 16, wInit[k]!.size = 32 ∧ ∀ i < 32, RealWire d.size wInit[k]![i]!)
    {res : Array Cone.Word × Cone.Dag} (hEq : (msgScheduleBuild wInit).run d = res) :
    IsPrefix d res.2 ∧ res.2.size = d.size + 6144 ∧ res.1.size = 64 ∧
    (∀ k < 64, res.1[k]!.size = 32 ∧ ∀ i < 32, RealWire res.2.size res.1[k]![i]!) ∧
    (∀ D w (blk : Array UInt32), blk.size = 16 → IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ k < 16, WordMatchesU32 w V wInit[k]! blk[k]!) →
      (∀ t < 6144, IsBitInt w[d.size + t]! ∧ IsBitInt V[d.size + t]!) ∧
      (∀ k < 64, WordMatchesU32 w V res.1[k]! (shaScheduleWords blk)[k]!)) := by
  cases hEq
  exact msgScheduleBuild_sound wInit hwSz d hdLt hwSc

private theorem shaRoundsBuild_sound_of_eq (wWords ivWords : Array Cone.Word)
    (hivSz : ivWords.size = 8)
    (d : Cone.Dag) (hdLt : d.size + 20480 ≤ 32767)
    (hwSc : ∀ j < 64, wWords[j]!.size = 32 ∧ ∀ i < 32, RealWire d.size wWords[j]![i]!)
    (hivSc : ∀ k < 8, ivWords[k]!.size = 32 ∧ ∀ i < 32, RealWire d.size ivWords[k]![i]!)
    {res : Array Cone.Word × Cone.Dag} (hEq : (shaRoundsBuild wWords ivWords).run d = res) :
    IsPrefix d res.2 ∧ res.2.size = d.size + 20480 ∧ res.1.size = 8 ∧
    (∀ k < 8, res.1[k]!.size = 32 ∧ ∀ i < 32, RealWire res.2.size res.1[k]![i]!) ∧
    (∀ D w (wSched : Array UInt32) (initTup : ShaRoundTuple),
      IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ j < 64, WordMatchesU32 w V wWords[j]! wSched[j]!) →
      (∀ k < 8, WordMatchesU32 w V ivWords[k]! (shaTupleWord initTup k)) →
      (∀ r < 20480, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ k < 8, WordMatchesU32 w V res.1[k]!
        (shaTupleWord (shaPureRoundsPrefix wSched initTup 64) k))) := by
  cases hEq
  exact shaRoundsBuild_sound wWords ivWords hivSz d hdLt hwSc hivSc

private theorem feedForwardBuild_sound_of_eq (vWords ivWords : Array Cone.Word)
    (d : Cone.Dag) (hdLt : d.size + 256 ≤ 32767)
    (hvSc : ∀ k < 8, vWords[k]!.size = 32 ∧ ∀ i < 32, RealWire d.size vWords[k]![i]!)
    (hivSc : ∀ k < 8, ivWords[k]!.size = 32 ∧ ∀ i < 32, RealWire d.size ivWords[k]![i]!)
    {res : Cone.Word × Cone.Dag} (hEq : (feedForwardBuild vWords ivWords).run d = res) :
    IsPrefix d res.2 ∧ res.2.size = d.size + 256 ∧ res.1.size = 256 ∧
    (∀ bit < 256, DataWire res.2.size res.1[bit]!) ∧
    (∀ D w (vTup : ShaRoundTuple) (stArr : Array UInt32),
      IsPrefix res.2 D → AmbientBool D w →
      let V := Cone.evaluate D w 1
      (∀ k < 8, WordMatchesU32 w V vWords[k]! (shaTupleWord vTup k)) →
      (∀ k < 8, WordMatchesU32 w V ivWords[k]! stArr[k]!) →
      (∀ r < 256, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
      (∀ bit < 256, IsBitInt (wireVal w V res.1[bit]!) ∧
        wireVal w V res.1[bit]! =
          Int.ofNat ((((stArr[bit / 32]! + shaTupleWord vTup (bit / 32)).toNat) >>> (bit % 32)) % 2))) := by
  cases hEq
  exact feedForwardBuild_sound vWords ivWords d hdLt hvSc hivSc

private theorem sha256CompressWords_eq_pure_of_eq (stArr blkArr wSched : Array UInt32)
    (finTup : ShaRoundTuple)
    (hwEq : shaScheduleWords blkArr = wSched)
    (hfEq : shaPureRoundsPrefix wSched (shaInitTuple stArr) 64 = finTup) :
    ∀ k < 8, (sha256CompressWords stArr blkArr)[k]! = stArr[k]! + shaTupleWord finTup k := by
  subst hfEq; subst hwEq
  exact sha256CompressWords_eq_pure stArr blkArr

set_option maxRecDepth 2048 in
theorem compression_sound (d : Cone.Dag) (hdLt : d.size + 27648 ≤ 32767) :
    let res := Cone.compression.run d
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
  suffices ∀ {p : Cone.Word × Cone.Dag}, Cone.compression.run d = p →
      (IsPrefix d p.2 ∧ p.2.size = d.size + 27648 ∧ p.1.size = 256 ∧
       (∀ bit < 256, DataWire p.2.size p.1[bit]!) ∧
       (∀ D w (st : ShaState) (blk : ShaBlock),
         IsPrefix p.2 D → AmbientBool D w →
         let V := Cone.evaluate D w 1
         (∀ bit < 256, w[d.size + bit]! = stateBits st bit) →
         (∀ k : Fin 16, ∀ i < 32,
           w[d.size + 256 + 32 * k.val + i]! = Int.ofNat (((blk k).toNat >>> i) % 2)) →
         (∀ r < 27648, IsBitInt w[d.size + r]! ∧ IsBitInt V[d.size + r]!) ∧
         (∀ bit < 256, IsBitInt (wireVal w V p.1[bit]!) ∧
                       wireVal w V p.1[bit]! = stateBits (sha256Compress st blk) bit))) from
    this rfl
  intro p hpEq
  rw [cone_compression_eq_compMirror] at hpEq
  unfold compMirror at hpEq
  obtain ⟨ivRes, hivEq⟩ : ∃ r : Array Cone.Word × Cone.Dag, (inputsWordsLoop 8).run d = r := ⟨_, rfl⟩
  rw [run_bind_step _ _ _ hivEq] at hpEq
  have hIV := inputsWordsLoop_sound_of_eq 8 d (by omega) hivEq
  obtain ⟨w0Res, hw0Eq⟩ : ∃ r : Array Cone.Word × Cone.Dag, (inputsWordsLoop 16).run ivRes.2 = r := ⟨_, rfl⟩
  rw [run_bind_step _ _ _ hw0Eq] at hpEq
  have hW0 := inputsWordsLoop_sound_of_eq 16 ivRes.2 (by rw [hIV.2.1]; omega) hw0Eq
  obtain ⟨wsRes, hwsEq⟩ : ∃ r : Array Cone.Word × Cone.Dag, (msgScheduleBuild w0Res.1).run w0Res.2 = r := ⟨_, rfl⟩
  rw [run_bind_step _ _ _ hwsEq] at hpEq
  have hWS := msgScheduleBuild_sound_of_eq w0Res.1 hW0.2.2.1 w0Res.2
    (by rw [hW0.2.1, hIV.2.1]; omega) hW0.2.2.2.1 hwsEq
  have hPreIVWS : IsPrefix ivRes.2 wsRes.2 := IsPrefix.trans hW0.1 hWS.1
  obtain ⟨rdRes, hrdEq⟩ : ∃ r : Array Cone.Word × Cone.Dag, (shaRoundsBuild wsRes.1 ivRes.1).run wsRes.2 = r := ⟨_, rfl⟩
  rw [run_bind_step _ _ _ hrdEq] at hpEq
  have hRD := shaRoundsBuild_sound_of_eq wsRes.1 ivRes.1 hIV.2.2.1 wsRes.2
    (by rw [hWS.2.1, hW0.2.1, hIV.2.1]; omega)
    hWS.2.2.2.1
    (fun k hk => ⟨(hIV.2.2.2.1 k hk).1,
                  fun i hi => RealWire.mono ((hIV.2.2.2.1 k hk).2 i hi) hPreIVWS.1⟩)
    hrdEq
  have hPreIVRD : IsPrefix ivRes.2 rdRes.2 := IsPrefix.trans hPreIVWS hRD.1
  have hFF := feedForwardBuild_sound_of_eq rdRes.1 ivRes.1 rdRes.2
    (by rw [hRD.2.1, hWS.2.1, hW0.2.1, hIV.2.1]; omega)
    hRD.2.2.2.1
    (fun k hk => ⟨(hIV.2.2.2.1 k hk).1,
                  fun i hi => RealWire.mono ((hIV.2.2.2.1 k hk).2 i hi) hPreIVRD.1⟩)
    hpEq
  have hPreTotal : IsPrefix d p.2 :=
    IsPrefix.trans hIV.1 (IsPrefix.trans hPreIVRD hFF.1)
  have hSz27648 : p.2.size = d.size + 27648 := by
    have h1 := hIV.2.1
    have h2 := hW0.2.1
    have h3 := hWS.2.1
    have h4 := hRD.2.1
    have h5 := hFF.2.1
    omega
  refine ⟨hPreTotal, hSz27648, hFF.2.2.1, hFF.2.2.2.1, ?_⟩
  intro D w st blk hPreD hAmb V hivLoad hblkLoad
  have hPreRDD : IsPrefix rdRes.2 D := IsPrefix.trans hFF.1 hPreD
  have hPreWSD : IsPrefix wsRes.2 D := IsPrefix.trans hRD.1 hPreRDD
  have hPreW0D : IsPrefix w0Res.2 D := IsPrefix.trans hWS.1 hPreWSD
  have hPreIVD : IsPrefix ivRes.2 D := IsPrefix.trans hW0.1 hPreW0D
  have hIVSem := hIV.2.2.2.2 D w hPreIVD hAmb
  have hW0Sem := hW0.2.2.2.2 D w hPreW0D hAmb
  let stArr := Array.ofFn st
  let blkArr := Array.ofFn blk
  have hstArrGet : ∀ k (hk : k < 8), stArr[k]! = st ⟨k, hk⟩ := by
    intro k hk
    dsimp only [stArr]
    rw [getElem!_pos (Array.ofFn st) k (by simp [hk]), Array.getElem_ofFn]
  have hblkArrGet : ∀ k (hk : k < 16), blkArr[k]! = blk ⟨k, hk⟩ := by
    intro k hk
    dsimp only [blkArr]
    rw [getElem!_pos (Array.ofFn blk) k (by simp [hk]), Array.getElem_ofFn]
  have hivMatch : ∀ k < 8, WordMatchesU32 w V ivRes.1[k]! stArr[k]! := by
    intro k hk
    have hSzK := (hIV.2.2.2.1 k hk).1
    have hBitsK : ∀ i < 32,
        wireVal w V ivRes.1[k]![i]! = Int.ofNat (((stArr[k]!.toNat) >>> i) % 2) := by
      intro i hi
      rw [((hIVSem.2 k hk).1 i hi).2, Nat.add_assoc, hivLoad (32 * k + i) (by omega),
          hstArrGet k hk]
      have hDiv : (32 * k + i) / 32 = k := by omega
      have hMod : (32 * k + i) % 32 = i := by omega
      simp [stateBits, hDiv, hMod, hk]
    have hValK := wordVal_eq_of_bits w V ivRes.1[k]! stArr[k]!.toNat
      (by rw [hSzK]; exact stArr[k]!.toNat_lt) (by rw [hSzK]; exact hBitsK)
    exact ⟨hSzK, by rw [← hSzK]; exact hValK.1, hValK.2⟩
  have hw0Match : ∀ k < 16, WordMatchesU32 w V w0Res.1[k]! blkArr[k]! := by
    intro k hk
    have hSzK := (hW0.2.2.2.1 k hk).1
    have hBitsK : ∀ i < 32,
        wireVal w V w0Res.1[k]![i]! = Int.ofNat (((blkArr[k]!.toNat) >>> i) % 2) := by
      intro i hi
      rw [((hW0Sem.2 k hk).1 i hi).2, hIV.2.1]
      have hLoad := hblkLoad ⟨k, hk⟩ i hi
      rwa [hblkArrGet k hk]
    have hValK := wordVal_eq_of_bits w V w0Res.1[k]! blkArr[k]!.toNat
      (by rw [hSzK]; exact blkArr[k]!.toNat_lt) (by rw [hSzK]; exact hBitsK)
    exact ⟨hSzK, by rw [← hSzK]; exact hValK.1, hValK.2⟩
  have hivMatchTup : ∀ k < 8, WordMatchesU32 w V ivRes.1[k]! (shaTupleWord (shaInitTuple stArr) k) := by
    intro k hk
    have hEq : shaTupleWord (shaInitTuple stArr) k = stArr[k]! := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hEq]; exact hivMatch k hk
  obtain ⟨wSched, hwSchedEq⟩ : ∃ w, shaScheduleWords blkArr = w := ⟨_, rfl⟩
  obtain ⟨finTup, hFinTupEq⟩ : ∃ t, shaPureRoundsPrefix wSched (shaInitTuple stArr) 64 = t := ⟨_, rfl⟩
  have hPureEqAll := sha256CompressWords_eq_pure_of_eq stArr blkArr wSched finTup hwSchedEq hFinTupEq
  have hWSSem := hWS.2.2.2.2 D w blkArr (by simp [blkArr]) hPreWSD hAmb hw0Match
  rw [hwSchedEq] at hWSSem
  have hRDSem := hRD.2.2.2.2 D w wSched (shaInitTuple stArr)
    hPreRDD hAmb hWSSem.2 hivMatchTup
  rw [hFinTupEq] at hRDSem
  have hFFSem := hFF.2.2.2.2 D w finTup stArr hPreD hAmb hRDSem.2 hivMatch
  refine ⟨?_, ?_⟩
  · intro r hr
    by_cases hr256 : r < 256
    · exact hIVSem.1 r hr256
    · by_cases hr768 : r < 768
      · have hSub := hW0Sem.1 (r - 256) (by omega)
        rw [hIV.2.1] at hSub
        have hIdx : d.size + 32 * 8 + (r - 256) = d.size + r := by omega
        rwa [hIdx] at hSub
      · by_cases hr6912 : r < 6912
        · have hSub := hWSSem.1 (r - 768) (by omega)
          rw [hW0.2.1, hIV.2.1] at hSub
          have hIdx : d.size + 32 * 8 + 32 * 16 + (r - 768) = d.size + r := by omega
          rwa [hIdx] at hSub
        · by_cases hr27392 : r < 27392
          · have hSub := hRDSem.1 (r - 6912) (by omega)
            rw [hWS.2.1, hW0.2.1, hIV.2.1] at hSub
            have hIdx : d.size + 32 * 8 + 32 * 16 + 6144 + (r - 6912) = d.size + r := by omega
            rwa [hIdx] at hSub
          · have hSub := hFFSem.1 (r - 27392) (by omega)
            rw [hRD.2.1, hWS.2.1, hW0.2.1, hIV.2.1] at hSub
            have hIdx : d.size + 32 * 8 + 32 * 16 + 6144 + 20480 + (r - 27392) = d.size + r := by omega
            rwa [hIdx] at hSub
  · intro bit hbit
    obtain ⟨hBitOut, hValOut⟩ := hFFSem.2 bit hbit
    refine ⟨hBitOut, ?_⟩
    rw [hValOut]
    have hDiv8 : bit / 32 < 8 := by omega
    have hWordEq := hPureEqAll (bit / 32) hDiv8
    unfold stateBits sha256Compress
    simp only [hDiv8, dite_true]
    dsimp only [stArr, blkArr] at hWordEq
    rw [← hWordEq]

end
end Smashies.ConeSemantics
