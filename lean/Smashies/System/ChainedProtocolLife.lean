-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Protocol.EpochPir
import Smashies.System.FinancialCoalgebra

/-!
  Multi-transaction cryptographic commitment-chaining across protocol histories.

  1. Byte-exact canonical roundtrip and salted SHA-256 preimage uniqueness
     modulo explicit `Located.Collision` witnesses for `Note`, `Terms`,
     `PropAmm.Curve`, `PropAmm.PropState`, `Perp.PerpMarketState`,
     `Perp.Position` (two-stage note + position preimage), and AMM pool state.
  2. Whole-history inductions over commitment-chained `checkWitness` runs:
     - `PropAmm` vault chains (`w_{k+1}.propState = w_k.propNext s_k`,
       immutable `propCurve`, coalgebraic run, and per-share high-water-mark
       drawdown floor across arbitrary interleaved LP mints, partial burns,
       and fills),
     - `Perp` market and active-lease chains (`Coalgebra.PerpBookInv` and
       simultaneous zero-bad-debt mass payout solvency at arbitrary
       crash/spike mark prices across `LP / OPEN / SETTLE / EXPIRE`),
     - `SPLFORD1` DCA order chains (exact `K` slices of size `slice` separated
       by `≥ interval` slots, each delivering `≥ minOut` to `terms.inbox`,
       conserving `g * slice + remainingEscrow = locked`),
     - `World.Life` foreign-step commitment invariance and multi-transaction
       `ShieldedBook` reserve backing.
-/

namespace Smashies.ChainedProtocolLife

open Smashies.Spliff
open Smashies.SpliffAbi
open Smashies.Located
open Smashies.World
open Smashies.Layout
open Smashies.ProgramProofs
open Smashies.Coalgebra

/-! ## 1. Canonical Encodings & Salted Venue Preimage Uniqueness-or-Located-Collision -/

private theorem band_l {a b : Bool} (h : (a && b) = true) : a = true :=
  ((Bool.and_eq_true a b).mp h).1

private theorem band_r {a b : Bool} (h : (a && b) = true) : b = true :=
  ((Bool.and_eq_true a b).mp h).2

private theorem ite_bool_false {α : Type} {c : Bool} (h : c = false) (t e : α) :
    (if c = true then t else e) = e :=
  ite_eq_right (by rw [h]; decide)

private theorem push_append_extract (xs ys : Array UInt8) (j : Nat) (hj : j < ys.size) :
    xs.push ys[j] ++ ys.extract (j + 1) ys.size = xs ++ ys.extract j ys.size := by
  have h1 : xs.push ys[j] = xs ++ #[ys[j]] := Array.push_eq_append
  rw [h1, Array.append_assoc]
  congr 1
  apply Array.ext
  · simp; omega
  · intro i hi1 hi2
    cases i with
    | zero =>
      rw [Array.getElem_append_left (by simp), Array.getElem_extract]
      simp
    | succ i' =>
      rw [Array.getElem_append_right (by simp), Array.getElem_extract, Array.getElem_extract]
      congr 1
      simp; omega

private theorem byte_loop_data (b : ByteArray) (k : Nat) (hk : k ≤ b.size) (acc : ByteArray) :
    (ByteArray.forIn.loop (m := Id) b (fun byte s => ForInStep.yield (s.push byte)) k hk acc).data =
      acc.data ++ b.data.extract (b.size - k) b.size := by
  induction k generalizing acc with
  | zero =>
    unfold ByteArray.forIn.loop
    change acc.data = acc.data ++ b.data.extract (b.size - 0) b.size
    have hempty : b.data.extract (b.size - 0) b.size = #[] := by
      apply Array.ext
      · simp [ByteArray.size_data]
      · intro i hi _; simp [ByteArray.size_data] at hi
    rw [hempty, Array.append_empty]
  | succ k ih =>
    unfold ByteArray.forIn.loop
    change (ByteArray.forIn.loop (m := Id) b (fun byte s => ForInStep.yield (s.push byte)) k _
      (acc.push b[b.size - 1 - k])).data = _
    rw [ih]
    have hj : b.size - 1 - k < b.data.size := by rw [ByteArray.size_data]; omega
    have hpush : (acc.push b[b.size - 1 - k]).data = acc.data.push (b.data[b.size - 1 - k]'hj) := rfl
    rw [hpush]
    have hstep := push_append_extract acc.data b.data (b.size - 1 - k) hj
    simpa [ByteArray.size_data, show b.size - 1 - k + 1 = b.size - k by omega,
      show b.size - (k + 1) = b.size - 1 - k by omega] using hstep

private theorem byte_forIn_push (part acc : ByteArray) :
    (forIn (m := Id) part acc (fun byte s => pure (ForInStep.yield (s.push byte)))).run =
      acc ++ part := by
  apply ByteArray.ext
  rw [ByteArray.data_append]
  change (ByteArray.forIn.loop (m := Id) part (fun byte s => ForInStep.yield (s.push byte))
    part.size (Nat.le_refl _) acc).data = acc.data ++ part.data
  rw [byte_loop_data, Nat.sub_self]
  have hex : part.data.extract 0 part.size = part.data := by
    rw [← ByteArray.size_data]
    exact Array.extract_eq_self_of_le (Nat.le_refl _)
  rw [hex]

private theorem empty_append_bytes (b : ByteArray) : ByteArray.empty ++ b = b := by
  apply ByteArray.ext
  rw [ByteArray.data_append]
  exact Array.empty_append

private theorem append_empty_bytes (b : ByteArray) : b ++ ByteArray.empty = b := by
  apply ByteArray.ext
  rw [ByteArray.data_append]
  exact Array.append_empty

private theorem bytes_append_assoc (a b c : ByteArray) : a ++ b ++ c = a ++ (b ++ c) := by
  apply ByteArray.ext
  simp [ByteArray.data_append, Array.append_assoc]

private theorem emptyWithCapacity_eq_empty (c : Nat) :
    ByteArray.emptyWithCapacity c = ByteArray.empty := rfl

private theorem list_forIn_frame (parts : List ByteArray) (init : ByteArray) :
    (do
      let s ← forIn (m := Id) parts init fun part s => do
        let s' ← forIn (m := Id) part s fun byte acc => pure (ForInStep.yield (acc.push byte))
        pure (ForInStep.yield s')
      pure s).run = parts.foldl (· ++ ·) init := by
  induction parts generalizing init with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.forIn_cons, List.foldl_cons]
    change (do
      let s ← forIn (m := Id) ps
        ((forIn (m := Id) p init fun byte acc => pure (ForInStep.yield (acc.push byte))).run)
        fun part s => do
          let s' ← forIn (m := Id) part s fun byte acc => pure (ForInStep.yield (acc.push byte))
          pure (ForInStep.yield s')
      pure s).run = List.foldl (· ++ ·) (init ++ p) ps
    rw [byte_forIn_push]
    exact ih (init ++ p)

theorem frame_eq_list_foldl (parts : Array ByteArray) :
    frame parts = parts.toList.foldl (· ++ ·) ByteArray.empty := by
  unfold frame
  simp only [← Array.forIn_toList, emptyWithCapacity_eq_empty]
  exact list_forIn_frame parts.toList ByteArray.empty

theorem tag_size (v : UInt8) : (Spliff.tag v).size = 1 := rfl

theorem tag_inj {u v : UInt8} (h : Spliff.tag u = Spliff.tag v) : u = v := by
  have hd : #[u] = #[v] := congrArg ByteArray.data h
  have h0 := congrArg (fun a : Array UInt8 => a[0]!) hd
  simpa using h0

private theorem toUInt8_inj_of_lt {a b : Nat} (ha : a < 256) (hb : b < 256)
    (h : a.toUInt8 = b.toUInt8) : a = b := by
  have hu : a % 256 = b % 256 := congrArg UInt8.toNat h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hu
  exact hu

private theorem singleton_append_toArray (x : UInt8) (xs : List UInt8) :
    #[x] ++ xs.toArray = (x :: xs).toArray := by
  apply Array.toList_inj.mp
  simp

private theorem foldl_range'_bytes (n s w : Nat) (acc : ByteArray) :
    ((List.range' s w).foldl (fun b a => b.push (UInt8.ofNat (n >>> (8 * a)))) acc).data =
      acc.data ++ ((List.range' s w).map fun a => UInt8.ofNat (n >>> (8 * a))).toArray := by
  induction w generalizing s acc with
  | zero => simp
  | succ w ih =>
    simp only [List.range'_succ, List.foldl_cons, List.map_cons]
    rw [ih (s + 1) (acc.push (UInt8.ofNat (n >>> (8 * s))))]
    have hp : (acc.push (UInt8.ofNat (n >>> (8 * s)))).data =
        acc.data ++ #[UInt8.ofNat (n >>> (8 * s))] := Array.push_eq_append
    rw [hp, Array.append_assoc, singleton_append_toArray]

theorem putLE_data (out : ByteArray) (n width : Nat) :
    (putLE out n width).data =
      out.data ++ ((List.range' 0 width).map fun a => UInt8.ofNat (n >>> (8 * a))).toArray := by
  simp only [putLE, Nat.toUInt8_eq, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, bind_pure, Id.run_pure]
  exact foldl_range'_bytes n 0 width out

theorem le_data (n width : Nat) :
    (le n width).data = ((List.range' 0 width).map fun a => UInt8.ofNat (n >>> (8 * a))).toArray := by
  unfold le
  rw [putLE_data, emptyWithCapacity_eq_empty]
  exact Array.empty_append

theorem putLE_eq_append_le (out : ByteArray) (n width : Nat) :
    putLE out n width = out ++ le n width := by
  apply ByteArray.ext
  rw [putLE_data, ByteArray.data_append, le_data]

theorem le_size (n width : Nat) : (le n width).size = width := by
  rw [← ByteArray.size_data, le_data, List.size_toArray, List.length_map, List.length_range']

private theorem shift_succ_byte (n s : Nat) :
    n >>> (8 * (s + 1)) = (n / 256) >>> (8 * s) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (8 * s) 8,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.pow_add, ← Nat.div_div_eq_div_mul]

private theorem range'_bytes_shift (n s w : Nat) :
    ((List.range' (s + 1) w).map fun a => UInt8.ofNat (n >>> (8 * a))) =
    ((List.range' s w).map fun a => UInt8.ofNat ((n / 256) >>> (8 * a))) := by
  induction w generalizing s with
  | zero => rfl
  | succ w ih =>
    simp only [List.range'_succ, List.map_cons, shift_succ_byte, ih (s + 1)]

private theorem range'_bytes_inj {a b width : Nat} (ha : a < 2 ^ (8 * width)) (hb : b < 2 ^ (8 * width))
    (hlist : ((List.range' 0 width).map fun i => UInt8.ofNat (a >>> (8 * i))) =
             ((List.range' 0 width).map fun i => UInt8.ofNat (b >>> (8 * i)))) : a = b := by
  induction width generalizing a b with
  | zero =>
    simp at ha hb
    omega
  | succ w ih =>
    simp only [List.range'_succ, List.map_cons, Nat.mul_zero, Nat.shiftRight_zero,
      List.cons.injEq, Nat.zero_add, range'_bytes_shift] at hlist
    have hmod : a % 256 = b % 256 := congrArg UInt8.toNat hlist.1
    have hpow : 2 ^ (8 * (w + 1)) = 2 ^ (8 * w) * 256 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [hpow] at ha hb
    have hdiv : a / 256 = b / 256 :=
      ih (Nat.div_lt_of_lt_mul (by omega)) (Nat.div_lt_of_lt_mul (by omega)) hlist.2
    have da := Nat.div_add_mod a 256
    have db := Nat.div_add_mod b 256
    omega

theorem le_inj {a b width : Nat} (ha : a < 2 ^ (8 * width)) (hb : b < 2 ^ (8 * width))
    (heq : le a width = le b width) : a = b := by
  apply range'_bytes_inj ha hb
  have harr : ((List.range' 0 width).map fun i => UInt8.ofNat (a >>> (8 * i))).toArray =
              ((List.range' 0 width).map fun i => UInt8.ofNat (b >>> (8 * i))).toArray := by
    rw [← le_data, ← le_data, heq]
  exact congrArg Array.toList harr

private theorem foldl_putLE_eq_foldr (xs : List Nat) (init : ByteArray) :
    xs.foldl (fun b x => putLE b x 8) init =
      init ++ (xs.map fun x => le x 8).foldr (· ++ ·) ByteArray.empty := by
  induction xs generalizing init with
  | nil =>
    simp only [List.foldl_nil, List.map_nil, List.foldr_nil, append_empty_bytes]
  | cons x xs ih =>
    rw [List.foldl_cons, putLE_eq_append_le, ih (init ++ le x 8),
        List.map_cons, List.foldr_cons, bytes_append_assoc]

private theorem foldr_le8_inj {xs ys : List Nat} {s₁ s₂ : ByteArray}
    (hlen : xs.length = ys.length)
    (hx : ∀ x ∈ xs, x < 2 ^ 64) (hy : ∀ y ∈ ys, y < 2 ^ 64)
    (heq : (xs.map fun x => le x 8).foldr (· ++ ·) ByteArray.empty ++ s₁ =
           (ys.map fun y => le y 8).foldr (· ++ ·) ByteArray.empty ++ s₂) :
    xs = ys ∧ s₁ = s₂ := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      simp only [List.map_nil, List.foldr_nil, empty_append_bytes] at heq
      exact ⟨rfl, heq⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.map_cons, List.foldr_cons, bytes_append_assoc] at heq
      obtain ⟨hxy_le, hrest⟩ := separate heq (by rw [le_size, le_size])
      have hxy : x = y := le_inj (hx x (.head _)) (hy y (.head _)) hxy_le
      obtain ⟨hxs, hs⟩ := ih (Nat.succ.inj hlen)
        (fun a ha => hx a (.tail _ ha)) (fun b hb => hy b (.tail _ hb)) hrest
      exact ⟨hxy ▸ hxs ▸ rfl, hs⟩

theorem i64_size (x : Int) : (Perp.i64 x).size = 8 := by
  unfold Perp.i64
  exact le_size _ 8

theorem i64_inj {x y : Int}
    (hx_lo : -(2 ^ 63 : Int) ≤ x) (hx_hi : x < (2 ^ 63 : Int))
    (hy_lo : -(2 ^ 63 : Int) ≤ y) (hy_hi : y < (2 ^ 63 : Int))
    (heq : Perp.i64 x = Perp.i64 y) : x = y := by
  unfold Perp.i64 at heq
  have hm_pos : (0 : Int) < (2 ^ 64 : Int) := by decide
  have hxm_nn : 0 ≤ x % (2 ^ 64 : Int) := Int.emod_nonneg x (by decide)
  have hym_nn : 0 ≤ y % (2 ^ 64 : Int) := Int.emod_nonneg y (by decide)
  have hxm_lt : x % (2 ^ 64 : Int) < (2 ^ 64 : Int) := Int.emod_lt_of_pos x hm_pos
  have hym_lt : y % (2 ^ 64 : Int) < (2 ^ 64 : Int) := Int.emod_lt_of_pos y hm_pos
  have hnat : (x % (2 ^ 64 : Int)).toNat = (y % (2 ^ 64 : Int)).toNat :=
    le_inj (width := 8) (by omega) (by omega) heq
  have hmod_eq : x % (2 ^ 64 : Int) = y % (2 ^ 64 : Int) := by omega
  omega

private theorem getLE_fold_lt (b : ByteArray) (pos w : Nat) :
    ∀ (k : Nat) (acc : Nat), k ≤ w → acc < 2 ^ (8 * (w - k)) →
      (List.range' (w - k) k).foldl
        (fun x i => (x <<< 8) + b[pos + w - 1 - i]!.toNat) acc < 2 ^ (8 * w) := by
  intro k
  induction k with
  | zero =>
    intro acc _ hacc
    simpa using hacc
  | succ k ih =>
    intro acc hk hacc
    rw [List.range'_succ, List.foldl_cons, show w - (k + 1) + 1 = w - k by omega]
    have hbyte : b[pos + w - 1 - (w - (k + 1))]!.toNat < 256 := UInt8.toNat_lt _
    have hshift : (acc <<< 8) = acc * 256 := by simp [Nat.shiftLeft_eq]
    have hpow : 2 ^ (8 * (w - k)) = 2 ^ (8 * (w - (k + 1))) * 256 := by
      have hw : w - k = (w - (k + 1)) + 1 := by omega
      rw [hw, Nat.mul_add, Nat.pow_add]
    exact ih _ (by omega) (by omega)

theorem getLE_lt (b : ByteArray) (pos width : Nat) :
    getLE b pos width < 2 ^ (8 * width) := by
  simp only [getLE, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    bind_pure, Id.run_pure]
  simpa using getLE_fold_lt b pos width width 0 (Nat.le_refl _) (by simp)

private theorem getLE_fold_inj (b₁ b₂ : ByteArray) (w : Nat) :
    ∀ (k acc₁ acc₂ : Nat), k ≤ w →
      (List.range' (w - k) k).foldl (fun x i => (x <<< 8) + b₁[0 + w - 1 - i]!.toNat) acc₁ =
      (List.range' (w - k) k).foldl (fun x i => (x <<< 8) + b₂[0 + w - 1 - i]!.toNat) acc₂ →
      acc₁ = acc₂ ∧ ∀ j, w - k ≤ j → j < w → b₁[w - 1 - j]! = b₂[w - 1 - j]! := by
  intro k
  induction k with
  | zero =>
    intro acc₁ acc₂ _ heq
    exact ⟨heq, fun j hj1 hj2 => by omega⟩
  | succ k ih =>
    intro acc₁ acc₂ hk heq
    rw [List.range'_succ, List.foldl_cons, List.foldl_cons,
        show w - (k + 1) + 1 = w - k by omega] at heq
    obtain ⟨hacc, hrest⟩ := ih _ _ (by omega) heq
    have hb1 : b₁[0 + w - 1 - (w - (k + 1))]!.toNat < 256 := UInt8.toNat_lt _
    have hb2 : b₂[0 + w - 1 - (w - (k + 1))]!.toNat < 256 := UInt8.toNat_lt _
    simp only [Nat.shiftLeft_eq, Nat.zero_add] at hacc hb1 hb2
    have hprev : acc₁ = acc₂ := by omega
    have hcur_nat : b₁[w - 1 - (w - (k + 1))]!.toNat = b₂[w - 1 - (w - (k + 1))]!.toNat := by omega
    have hcur : b₁[w - 1 - (w - (k + 1))]! = b₂[w - 1 - (w - (k + 1))]! := UInt8.toNat_inj.mp hcur_nat
    refine ⟨hprev, fun j hj1 hj2 => ?_⟩
    by_cases hj : j = w - (k + 1)
    · subst hj; exact hcur
    · exact hrest j (by omega) hj2

theorem getLE_inj_of_size {b₁ b₂ : ByteArray} {w : Nat}
    (h₁ : b₁.size = w) (h₂ : b₂.size = w) (heq : getLE b₁ 0 w = getLE b₂ 0 w) :
    b₁ = b₂ := by
  simp only [getLE, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    bind_pure, Id.run_pure] at heq
  have hbytes := (getLE_fold_inj b₁ b₂ w w 0 0 (Nat.le_refl _) (by simpa using heq)).2
  apply ByteArray.ext
  apply Array.ext
  · rw [ByteArray.size_data, ByteArray.size_data, h₁, h₂]
  · intro i hi1 hi2
    rw [ByteArray.size_data, h₁] at hi1
    have hstep := hbytes (w - 1 - i) (by omega) (by omega)
    have hidx : w - 1 - (w - 1 - i) = i := by omega
    rw [hidx] at hstep
    have hg1 : b₁[i]! = b₁.data[i]'(by rw [ByteArray.size_data, h₁]; exact hi1) :=
      getElem!_pos b₁ i (by omega)
    have hg2 : b₂[i]! = b₂.data[i]'(by rw [ByteArray.size_data, h₂]; exact hi1) :=
      getElem!_pos b₂ i (by omega)
    rw [← hg1, ← hg2, hstep]

theorem signed_bounds (b : ByteArray) (pos : Nat) :
    -(2 ^ 63 : Int) ≤ Perp.signed b pos ∧ Perp.signed b pos < (2 ^ 63 : Int) := by
  unfold Perp.signed
  have hlt : getLE b pos 8 < 2 ^ 64 := getLE_lt b pos 8
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  split <;> omega

private theorem sha256_eq_or_located_collision (a b : ByteArray) (h : sha256 a = sha256 b) :
    a = b ∨ Collision [a] [b] := by
  by_cases hab : a = b
  · exact .inl hab
  · exact .inr ⟨a, .head _, b, .head _, hab, h⟩

theorem collision_subset {l₁ r₁ l₂ r₂ : List ByteArray}
    (hl : ∀ x ∈ l₁, x ∈ l₂) (hr : ∀ y ∈ r₁, y ∈ r₂) (c : Collision l₁ r₁) :
    Collision l₂ r₂ := by
  obtain ⟨m, hm, n, hn, hne, hsha⟩ := c
  exact ⟨m, hl m hm, n, hr n hn, hne, hsha⟩

theorem collision_singleton_subset {a b : ByteArray} {l r : List ByteArray}
    (ha : a ∈ l) (hb : b ∈ r) (c : Collision [a] [b]) : Collision l r :=
  collision_subset
    (fun _ hx => (List.mem_singleton.mp hx) ▸ ha)
    (fun _ hy => (List.mem_singleton.mp hy) ▸ hb) c

theorem collision_cons2_subset {a b : ByteArray} {tail l : List ByteArray}
    (ha : a ∈ l) (hb : b ∈ l) (ht : ∀ z ∈ tail, z ∈ l)
    (c : Collision (a :: b :: tail) (a :: b :: tail)) : Collision l l :=
  let step : ∀ x ∈ a :: b :: tail, x ∈ l := fun x hx =>
    match List.mem_cons.mp hx with
    | .inl h => h ▸ ha
    | .inr hx1 => match List.mem_cons.mp hx1 with
      | .inl h => h ▸ hb
      | .inr hx2 => ht x hx2
  collision_subset step step c

/-! ### 1.1 Shielded `Note` Commitment Uniqueness -/

def CanonicalNote (n : Note) : Prop :=
  n.asset < 256 ∧ n.value < 2 ^ 64 ∧ n.pk.size = 32 ∧ n.salt.size = 32

theorem Note.valid_canonical {n : Note} (h : n.valid = true) : CanonicalNote n := by
  unfold Note.valid at h
  have h3 := band_l h; have c4 := band_r h
  have h2 := band_l h3; have c3 := band_r h3
  have c1 := band_l h2; have c2 := band_r h2
  exact ⟨Nat.lt_trans (of_decide_eq_true c1) (by decide),
    of_decide_eq_true c2, beq_iff_eq.mp c3, beq_iff_eq.mp c4⟩

def notePreimage (domain : ByteArray) (n : Note) : ByteArray :=
  noteMessage domain n.asset n.value n.pk n.salt

theorem note_commit_unique_or_located_collision
    {domain : ByteArray} {n₁ n₂ : Note}
    (h₁ : CanonicalNote n₁) (h₂ : CanonicalNote n₂)
    (heq : n₁.cm domain = n₂.cm domain) :
    n₁ = n₂ ∨ Collision [notePreimage domain n₁] [notePreimage domain n₂] := by
  rcases sha256_eq_or_located_collision _ _ heq with hmsg | hcol
  · left
    simp only [noteMessage, frame_eq_list_foldl, List.foldl_cons,
      List.foldl_nil, empty_append_bytes, bytes_append_assoc] at hmsg
    have s1 := (separate hmsg rfl).2
    have s2 := (separate s1 rfl).2
    obtain ⟨hasset_tag, s3⟩ := separate s2 (by rw [tag_size, tag_size])
    obtain ⟨hval_le, s4⟩ := separate s3 (by rw [le_size, le_size])
    obtain ⟨hpk, hsalt⟩ := separate s4 (h₁.2.2.1.trans h₂.2.2.1.symm)
    have hasset : n₁.asset = n₂.asset := toUInt8_inj_of_lt h₁.1 h₂.1 (tag_inj hasset_tag)
    have hval : n₁.value = n₂.value := le_inj h₁.2.1 h₂.2.1 hval_le
    cases n₁; cases n₂; simp only [Note.mk.injEq] at *; exact ⟨hasset, hval, hpk, hsalt⟩
  · exact .inr hcol

/-! ### 1.2 Order `Terms` Policy Commitment Uniqueness -/

def CanonicalTerms (t : Terms) : Prop :=
  t.kind < 256 ∧ (∀ x ∈ t.fields, x < 2 ^ 64) ∧
  t.inbox.size = 32 ∧ t.allow.size = 32 ∧ t.alternative.size = 32

theorem Terms.valid_canonical {t : Terms} (h : t.valid = true) : CanonicalTerms t := by
  unfold Terms.valid at h
  have a13 := band_l h
  have a12 := band_l a13
  have a11 := band_l a12
  have a10 := band_l a11
  have a9 := band_l a10; have hszs := band_r a10
  have a2 := band_l (band_l (band_l (band_l (band_l (band_l (band_l a9))))))
  have hk := of_decide_eq_true (band_l a2)
  have hf := List.all_eq_true.mp (band_r a2)
  have hs := List.all_eq_true.mp hszs
  exact ⟨Nat.lt_of_le_of_lt hk (by decide),
    fun x hx => of_decide_eq_true (hf x hx),
    beq_iff_eq.mp (hs t.inbox (.head _)),
    beq_iff_eq.mp (hs t.allow (.tail _ (.head _))),
    beq_iff_eq.mp (hs t.alternative (.tail _ (.tail _ (.head _))))⟩

def termsPreimage (t : Terms) (opening : ByteArray) : ByteArray :=
  frame #[Spliff.tag TAG_ORDER_POL, opening, t.encode]

private theorem terms_fields_eq {t₁ t₂ : Terms} (h : t₁.fields = t₂.fields)
    (hk : t₁.kind = t₂.kind) (hi : t₁.inbox = t₂.inbox)
    (ha : t₁.allow = t₂.allow) (halt : t₁.alternative = t₂.alternative) : t₁ = t₂ := by
  cases t₁; cases t₂
  simp only [Terms.fields, List.cons.injEq] at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, _⟩ := h
  simp only [Terms.mk.injEq] at *
  exact ⟨hk, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hi, ha, halt⟩

theorem terms_commit_unique_or_located_collision
    {t₁ t₂ : Terms} {open₁ open₂ : ByteArray}
    (ht₁ : CanonicalTerms t₁) (ht₂ : CanonicalTerms t₂)
    (ho₁ : open₁.size = 32) (ho₂ : open₂.size = 32)
    (heq : t₁.commit open₁ = t₂.commit open₂) :
    (t₁ = t₂ ∧ open₁ = open₂) ∨
    Collision [termsPreimage t₁ open₁] [termsPreimage t₂ open₂] := by
  rcases sha256_eq_or_located_collision _ _ heq with hmsg | hcol
  · left
    simp only [Terms.encode, frame_eq_list_foldl, List.foldl_cons, List.foldl_nil,
      empty_append_bytes, foldl_putLE_eq_foldr, bytes_append_assoc] at hmsg
    have s0 := (separate hmsg rfl).2
    obtain ⟨hopen, s1⟩ := separate s0 (ho₁.trans ho₂.symm)
    obtain ⟨hkind_tag, s2⟩ := separate s1 (by rw [tag_size, tag_size])
    have hflen : t₁.fields.length = t₂.fields.length := rfl
    obtain ⟨hfields, s3⟩ := foldr_le8_inj hflen ht₁.2.1 ht₂.2.1 s2
    obtain ⟨hinbox, s4⟩ := separate s3 (ht₁.2.2.1.trans ht₂.2.2.1.symm)
    obtain ⟨hallow, halt⟩ := separate s4 (ht₁.2.2.2.1.trans ht₂.2.2.2.1.symm)
    have hkind : t₁.kind = t₂.kind := toUInt8_inj_of_lt ht₁.1 ht₂.1 (tag_inj hkind_tag)
    exact ⟨terms_fields_eq hfields hkind hinbox hallow halt, hopen⟩
  · exact .inr hcol

/-! ### 1.3 `PropAmm.Curve` and `PropAmm.PropState` Preimage Uniqueness -/

def CanonicalPropCurve (c : PropAmm.Curve) : Prop :=
  c.anchorBps < 2 ^ 64 ∧ c.impactBps < 2 ^ 64 ∧ c.skewBps < 2 ^ 64 ∧
  c.secretLut.size = 32 ∧ c.curveSalt.size = 32

def CanonicalPropState (s : PropAmm.PropState) : Prop :=
  s.reserveA < 2 ^ 64 ∧ s.reserveB < 2 ^ 64 ∧ s.lpSupply < 2 ^ 64 ∧
  s.highWaterNavE6 < 2 ^ 128 ∧ s.windowSlot < 2 ^ 64 ∧
  s.cumBuyFlow < 2 ^ 64 ∧ s.cumSellFlow < 2 ^ 64 ∧
  s.curveCommit.size = 32 ∧ s.stateSalt.size = 32

theorem propCurve_commit_unique_or_located_collision
    {c₁ c₂ : PropAmm.Curve}
    (h₁ : CanonicalPropCurve c₁) (h₂ : CanonicalPropCurve c₂)
    (heq : sha256 c₁.encode = sha256 c₂.encode) :
    c₁ = c₂ ∨ Collision [c₁.encode] [c₂.encode] := by
  rcases sha256_eq_or_located_collision _ _ heq with hmsg | hcol
  · left
    simp only [PropAmm.Curve.encode, frame_eq_list_foldl,
      List.foldl_cons, List.foldl_nil, empty_append_bytes, bytes_append_assoc] at hmsg
    obtain ⟨f0, s1⟩ := separate hmsg (by rw [le_size, le_size])
    obtain ⟨f1, s2⟩ := separate s1 (by rw [le_size, le_size])
    obtain ⟨f2, s3⟩ := separate s2 (by rw [le_size, le_size])
    obtain ⟨hlut, hsalt⟩ := separate s3 (h₁.2.2.2.1.trans h₂.2.2.2.1.symm)
    have e0 := le_inj h₁.1 h₂.1 f0
    have e1 := le_inj h₁.2.1 h₂.2.1 f1
    have e2 := le_inj h₁.2.2.1 h₂.2.2.1 f2
    cases c₁; cases c₂; simp only [PropAmm.Curve.mk.injEq] at *
    exact ⟨e0, e1, e2, hlut, hsalt⟩
  · exact .inr hcol

theorem propState_commit_unique_or_located_collision
    {s₁ s₂ : PropAmm.PropState}
    (h₁ : CanonicalPropState s₁) (h₂ : CanonicalPropState s₂)
    (heq : s₁.commit = s₂.commit) :
    s₁ = s₂ ∨ Collision [s₁.message] [s₂.message] := by
  rcases sha256_eq_or_located_collision _ _ heq with hmsg | hcol
  · left
    simp only [PropAmm.PropState.message, PropAmm.PropState.encode, frame_eq_list_foldl,
      List.foldl_cons, List.foldl_nil, empty_append_bytes,
      bytes_append_assoc] at hmsg
    have s0 := (separate hmsg rfl).2
    obtain ⟨f0, r1⟩ := separate s0 (by rw [le_size, le_size])
    obtain ⟨f1, r2⟩ := separate r1 (by rw [le_size, le_size])
    obtain ⟨f2, r3⟩ := separate r2 (by rw [le_size, le_size])
    obtain ⟨f3, r4⟩ := separate r3 (by rw [le_size, le_size])
    obtain ⟨f4, r5⟩ := separate r4 (by rw [le_size, le_size])
    obtain ⟨f5, r6⟩ := separate r5 (by rw [le_size, le_size])
    obtain ⟨f6, r7⟩ := separate r6 (by rw [le_size, le_size])
    obtain ⟨hcurve, hsalt⟩ := separate r7 (h₁.2.2.2.2.2.2.2.1.trans h₂.2.2.2.2.2.2.2.1.symm)
    have e0 := le_inj h₁.1 h₂.1 f0
    have e1 := le_inj h₁.2.1 h₂.2.1 f1
    have e2 := le_inj h₁.2.2.1 h₂.2.2.1 f2
    have e3 := le_inj h₁.2.2.2.1 h₂.2.2.2.1 f3
    have e4 := le_inj h₁.2.2.2.2.1 h₂.2.2.2.2.1 f4
    have e5 := le_inj h₁.2.2.2.2.2.1 h₂.2.2.2.2.2.1 f5
    have e6 := le_inj h₁.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.1 f6
    cases s₁; cases s₂; simp only [PropAmm.PropState.mk.injEq] at *
    exact ⟨e0, e1, e2, e3, e4, e5, e6, hcurve, hsalt⟩
  · exact .inr hcol

/-! ### 1.4 `Perp.PerpMarketState`, `Perp.Position`, and Constant-Product AMM State -/

def CanonicalPerpMarket (m : Perp.PerpMarketState) : Prop :=
  m.lpTotal < 2 ^ 64 ∧ m.reservedCap < 2 ^ 64 ∧ m.lpSupply < 2 ^ 64 ∧
  -(2 ^ 63 : Int) ≤ m.cumFundLong ∧ m.cumFundLong < (2 ^ 63 : Int) ∧
  -(2 ^ 63 : Int) ≤ m.cumFundShort ∧ m.cumFundShort < (2 ^ 63 : Int) ∧
  m.lastSlot < 2 ^ 64 ∧ m.stateSalt.size = 32

def CanonicalPosition (p : Perp.Position) : Prop :=
  p.longSize < 2 ^ 64 ∧ p.shortSize < 2 ^ 64 ∧
  p.collateral < 2 ^ 64 ∧ p.maxGain < 2 ^ 64 ∧
  p.entryLongE6 < 2 ^ 64 ∧ p.entryShortE6 < 2 ^ 64 ∧
  -(2 ^ 63 : Int) ≤ p.fundSnapLong ∧ p.fundSnapLong < (2 ^ 63 : Int) ∧
  -(2 ^ 63 : Int) ≤ p.fundSnapShort ∧ p.fundSnapShort < (2 ^ 63 : Int) ∧
  p.maturitySlot < 2 ^ 64 ∧ p.posSalt.size = 32

theorem perpMarket_genesis_canonical : CanonicalPerpMarket Perp.genesis :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩

theorem perpMarket_read_canonical (b : ByteArray) (i : Nat) (hi : i + 80 ≤ b.size) :
    CanonicalPerpMarket (Perp.PerpMarketState.read b i) := by
  unfold CanonicalPerpMarket Perp.PerpMarketState.read
  have fl := signed_bounds b (i + 24)
  have fs := signed_bounds b (i + 32)
  have hsz : (b.extract (i + 48) (i + 80)).size = 32 := by
    rw [ByteArray.size_extract]; omega
  exact ⟨getLE_lt b i 8, getLE_lt b (i + 8) 8, getLE_lt b (i + 16) 8,
    fl.1, fl.2, fs.1, fs.2, getLE_lt b (i + 40) 8, hsz⟩

theorem position_read_canonical (b : ByteArray) (i : Nat) (hi : i + 104 ≤ b.size) :
    CanonicalPosition (Perp.Position.read b i) := by
  unfold CanonicalPosition Perp.Position.read
  have fl := signed_bounds b (i + 48)
  have fs := signed_bounds b (i + 56)
  have hsz : (b.extract (i + 72) (i + 104)).size = 32 := by
    rw [ByteArray.size_extract]; omega
  exact ⟨getLE_lt b (i + 0) 8, getLE_lt b (i + 8) 8, getLE_lt b (i + 16) 8,
    getLE_lt b (i + 24) 8, getLE_lt b (i + 32) 8, getLE_lt b (i + 40) 8,
    fl.1, fl.2, fs.1, fs.2, getLE_lt b (i + 64) 8, hsz⟩

theorem perpMarket_encode_inj {m₁ m₂ : Perp.PerpMarketState}
    (h₁ : CanonicalPerpMarket m₁) (h₂ : CanonicalPerpMarket m₂)
    (heq : m₁.encode = m₂.encode) : m₁ = m₂ := by
  simp only [Perp.PerpMarketState.encode, frame_eq_list_foldl,
    List.foldl_cons, List.foldl_nil, empty_append_bytes, bytes_append_assoc] at heq
  obtain ⟨f0, r1⟩ := separate heq (by rw [le_size, le_size])
  obtain ⟨f1, r2⟩ := separate r1 (by rw [le_size, le_size])
  obtain ⟨f2, r3⟩ := separate r2 (by rw [le_size, le_size])
  obtain ⟨f3, r4⟩ := separate r3 (by rw [i64_size, i64_size])
  obtain ⟨f4, r5⟩ := separate r4 (by rw [i64_size, i64_size])
  obtain ⟨f5, hsalt⟩ := separate r5 (by rw [le_size, le_size])
  have e0 := le_inj h₁.1 h₂.1 f0
  have e1 := le_inj h₁.2.1 h₂.2.1 f1
  have e2 := le_inj h₁.2.2.1 h₂.2.2.1 f2
  have e3 := i64_inj h₁.2.2.2.1 h₁.2.2.2.2.1 h₂.2.2.2.1 h₂.2.2.2.2.1 f3
  have e4 := i64_inj h₁.2.2.2.2.2.1 h₁.2.2.2.2.2.2.1 h₂.2.2.2.2.2.1 h₂.2.2.2.2.2.2.1 f4
  have e5 := le_inj h₁.2.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.2.1 f5
  cases m₁; cases m₂; simp only [Perp.PerpMarketState.mk.injEq] at *
  exact ⟨e0, e1, e2, e3, e4, e5, hsalt⟩

theorem perpState_commit_unique_or_located_collision
    {vault : ByteArray} {m₁ m₂ : Perp.PerpMarketState}
    (h₁ : CanonicalPerpMarket m₁) (h₂ : CanonicalPerpMarket m₂)
    (heq : Perp.perpStateCommit vault m₁ = Perp.perpStateCommit vault m₂) :
    m₁ = m₂ ∨ Collision [Perp.stateMessage vault m₁] [Perp.stateMessage vault m₂] := by
  rcases sha256_eq_or_located_collision _ _ heq with hmsg | hcol
  · left
    simp only [Perp.stateMessage, frame_eq_list_foldl,
      List.foldl_cons, List.foldl_nil, empty_append_bytes, bytes_append_assoc] at hmsg
    have s1 := (separate hmsg rfl).2
    have henc := (separate s1 rfl).2
    exact perpMarket_encode_inj h₁ h₂ henc
  · exact .inr hcol

theorem position_encode_inj {p₁ p₂ : Perp.Position}
    (h₁ : CanonicalPosition p₁) (h₂ : CanonicalPosition p₂)
    (heq : p₁.encode = p₂.encode) : p₁ = p₂ := by
  simp only [Perp.Position.encode, frame_eq_list_foldl,
    List.foldl_cons, List.foldl_nil, empty_append_bytes, bytes_append_assoc] at heq
  obtain ⟨f0, r1⟩ := separate heq (by rw [le_size, le_size])
  obtain ⟨f1, r2⟩ := separate r1 (by rw [le_size, le_size])
  obtain ⟨f2, r3⟩ := separate r2 (by rw [le_size, le_size])
  obtain ⟨f3, r4⟩ := separate r3 (by rw [le_size, le_size])
  obtain ⟨f4, r5⟩ := separate r4 (by rw [le_size, le_size])
  obtain ⟨f5, r6⟩ := separate r5 (by rw [le_size, le_size])
  obtain ⟨f6, r7⟩ := separate r6 (by rw [i64_size, i64_size])
  obtain ⟨f7, r8⟩ := separate r7 (by rw [i64_size, i64_size])
  obtain ⟨f8, hsalt⟩ := separate r8 (by rw [le_size, le_size])
  have e0 := le_inj h₁.1 h₂.1 f0
  have e1 := le_inj h₁.2.1 h₂.2.1 f1
  have e2 := le_inj h₁.2.2.1 h₂.2.2.1 f2
  have e3 := le_inj h₁.2.2.2.1 h₂.2.2.2.1 f3
  have e4 := le_inj h₁.2.2.2.2.1 h₂.2.2.2.2.1 f4
  have e5 := le_inj h₁.2.2.2.2.2.1 h₂.2.2.2.2.2.1 f5
  have e6 := i64_inj h₁.2.2.2.2.2.2.1 h₁.2.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.2.1 f6
  have e7 := i64_inj h₁.2.2.2.2.2.2.2.2.1 h₁.2.2.2.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.2.2.2.1 f7
  have e8 := le_inj h₁.2.2.2.2.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.2.2.2.2.1 f8
  cases p₁; cases p₂; simp only [Perp.Position.mk.injEq] at *
  exact ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, hsalt⟩

def posNotePreimage (domain leaseId : ByteArray) (p : Perp.Position) : ByteArray :=
  noteMessage domain ASSET_PERP_POS p.claim (Spliff.ownerPk leaseId) (sha256 p.message)

/-- Distinct canonical positions committed into `(p.note leaseId).cm domain`
    collide only via an explicit two-stage `Located.Collision` (either on the
    outer `noteMessage` or on the inner `Position.message`). -/
theorem position_commit_unique_or_located_collision
    {domain leaseId : ByteArray} {p₁ p₂ : Perp.Position}
    (h₁ : CanonicalPosition p₁) (h₂ : CanonicalPosition p₂)
    (heq : (p₁.note leaseId).cm domain = (p₂.note leaseId).cm domain) :
    p₁ = p₂ ∨
    Collision [posNotePreimage domain leaseId p₁] [posNotePreimage domain leaseId p₂] ∨
    Collision [p₁.message] [p₂.message] := by
  change sha256 (posNotePreimage domain leaseId p₁) = sha256 (posNotePreimage domain leaseId p₂) at heq
  rcases sha256_eq_or_located_collision _ _ heq with hnote | hcol1
  · simp only [posNotePreimage, noteMessage, frame_eq_list_foldl,
      List.foldl_cons, List.foldl_nil, empty_append_bytes, bytes_append_assoc] at hnote
    have s1 := (separate hnote rfl).2
    have s2 := (separate s1 rfl).2
    have s3 := (separate s2 rfl).2
    have s4 := (separate s3 (by rw [le_size, le_size])).2
    have hsha_pos := (separate s4 rfl).2
    rcases sha256_eq_or_located_collision _ _ hsha_pos with hpmsg | hcol2
    · left
      simp only [Perp.Position.message, frame_eq_list_foldl,
        List.foldl_cons, List.foldl_nil, empty_append_bytes] at hpmsg
      exact position_encode_inj h₁ h₂ (separate hpmsg rfl).2
    · exact .inr (.inr hcol2)
  · exact .inr (.inl hcol1)

theorem amm_state_commit_unique_or_located_collision
    {vault : ByteArray} {x₁ y₁ x₂ y₂ : Nat}
    (hx₁ : x₁ < 2 ^ 64) (hy₁ : y₁ < 2 ^ 64)
    (hx₂ : x₂ < 2 ^ 64) (hy₂ : y₂ < 2 ^ 64)
    (heq : sha256 (Spliff.stateMessage vault x₁ y₁) = sha256 (Spliff.stateMessage vault x₂ y₂)) :
    (x₁ = x₂ ∧ y₁ = y₂) ∨
    Collision [Spliff.stateMessage vault x₁ y₁] [Spliff.stateMessage vault x₂ y₂] := by
  rcases sha256_eq_or_located_collision _ _ heq with hmsg | hcol
  · left
    simp only [Spliff.stateMessage, frame_eq_list_foldl,
      List.foldl_cons, List.foldl_nil, empty_append_bytes, bytes_append_assoc] at hmsg
    have s1 := (separate hmsg rfl).2
    obtain ⟨fx, s2⟩ := separate s1 (by rw [le_size, le_size])
    obtain ⟨fy, _⟩ := separate s2 (by rw [le_size, le_size])
    exact ⟨le_inj hx₁ hx₂ fx, le_inj hy₁ hy₂ fy⟩
  · exact .inr hcol

/-- Master theorem bundling uniqueness-or-located-collision across all salted
    and fixed-layout venue preimages (`PerpMarketState`, `PropState`, `Curve`,
    `Position` two-stage note commitment, `Terms`, and `Note`). -/
theorem venue_openings_unique_or_located_collision
    {vault domain leaseId : ByteArray}
    {m₁ m₂ : Perp.PerpMarketState} {s₁ s₂ : PropAmm.PropState}
    {c₁ c₂ : PropAmm.Curve} {p₁ p₂ : Perp.Position}
    {t₁ t₂ : Terms} {open₁ open₂ : ByteArray} {n₁ n₂ : Note} :
    (CanonicalPerpMarket m₁ → CanonicalPerpMarket m₂ →
      Perp.perpStateCommit vault m₁ = Perp.perpStateCommit vault m₂ →
      m₁ = m₂ ∨ Collision [Perp.stateMessage vault m₁] [Perp.stateMessage vault m₂]) ∧
    (CanonicalPropState s₁ → CanonicalPropState s₂ →
      s₁.commit = s₂.commit →
      s₁ = s₂ ∨ Collision [s₁.message] [s₂.message]) ∧
    (CanonicalPropCurve c₁ → CanonicalPropCurve c₂ →
      sha256 c₁.encode = sha256 c₂.encode →
      c₁ = c₂ ∨ Collision [c₁.encode] [c₂.encode]) ∧
    (CanonicalPosition p₁ → CanonicalPosition p₂ →
      (p₁.note leaseId).cm domain = (p₂.note leaseId).cm domain →
      p₁ = p₂ ∨
      Collision [posNotePreimage domain leaseId p₁] [posNotePreimage domain leaseId p₂] ∨
      Collision [p₁.message] [p₂.message]) ∧
    (CanonicalTerms t₁ → CanonicalTerms t₂ → open₁.size = 32 → open₂.size = 32 →
      t₁.commit open₁ = t₂.commit open₂ →
      (t₁ = t₂ ∧ open₁ = open₂) ∨
      Collision [termsPreimage t₁ open₁] [termsPreimage t₂ open₂]) ∧
    (CanonicalNote n₁ → CanonicalNote n₂ →
      n₁.cm domain = n₂.cm domain →
      n₁ = n₂ ∨ Collision [notePreimage domain n₁] [notePreimage domain n₂]) :=
  ⟨perpState_commit_unique_or_located_collision,
   propState_commit_unique_or_located_collision,
   propCurve_commit_unique_or_located_collision,
   position_commit_unique_or_located_collision,
   terms_commit_unique_or_located_collision,
   note_commit_unique_or_located_collision⟩


/-! ## 2. Multi-Transaction Commitment-Chained `PropAmm` Vault History -/

def propStepPreimages (s : SpliffStatement) (w : Witness) : List ByteArray :=
  [w.propState.message, (w.propNext s).message, w.propCurve.encode]

def propHistoryPreimages (steps : List (SpliffStatement × Witness)) : List ByteArray :=
  steps.flatMap fun (s, w) => propStepPreimages s w

private theorem mem_propStep_state (s : SpliffStatement) (w : Witness) :
    w.propState.message ∈ propStepPreimages s w := .head _
private theorem mem_propStep_next (s : SpliffStatement) (w : Witness) :
    (w.propNext s).message ∈ propStepPreimages s w := .tail _ (.head _)
private theorem mem_propStep_curve (s : SpliffStatement) (w : Witness) :
    w.propCurve.encode ∈ propStepPreimages s w := .tail _ (.tail _ (.head _))

private theorem mem_propHist_head {s : SpliffStatement} {w : Witness}
    {rest : List (SpliffStatement × Witness)} {x : ByteArray}
    (hx : x ∈ propStepPreimages s w) :
    x ∈ propHistoryPreimages ((s, w) :: rest) := by
  unfold propHistoryPreimages
  rw [List.flatMap_cons]
  exact List.mem_append_left _ hx

private theorem mem_propHist_tail {s : SpliffStatement} {w : Witness}
    {rest : List (SpliffStatement × Witness)} {x : ByteArray}
    (hx : x ∈ propHistoryPreimages rest) :
    x ∈ propHistoryPreimages ((s, w) :: rest) := by
  unfold propHistoryPreimages at hx ⊢
  rw [List.flatMap_cons]
  exact List.mem_append_right _ hx

/-- Multi-transaction commitment chain for a `SPLFPRM1` `PropAmm` vault account
    whose 32-byte `VENUE_STATE` commitment persists across transactions. -/
def ChainedPropSteps : ByteArray → List (SpliffStatement × Witness) → ByteArray → Prop
  | c, [], cFinal => c = cFinal
  | c, (s, w) :: rest, cFinal =>
      s.action = ACT_PROP_AMM ∧
      checkWitness s w = true ∧
      w.context.extract 32 64 = c ∧
      ChainedPropSteps (w.context.extract 64 96) rest cFinal

/-- Observation extracted from a verified `ACT_PROP_AMM` witness step. -/
def propObsOf (s : SpliffStatement) (w : Witness) : VaultObs :=
  ⟨s.priceE6, s.slot, w.propCurve,
   getLE w.context 96 8, getLE w.context 104 8,
   s.confE6, getLE w.context 112 8, getLE w.context 152 8⟩

/-- Action extracted from a verified `ACT_PROP_AMM` witness step. -/
def propActOf (s : SpliffStatement) (w : Witness) : VaultAct :=
  if s.branch == 1 then .fillTrade (s.asset == 0) w.sold w.received
  else if s.asset == ASSET_PROP_LP then .lpBurn w.propShares
  else .lpMint w.sold w.received

/-- Executable `PropAmm` vault state matching the circuit's exact `PropState.next`
    transitions while recording every historical `(nav, lpSupply)` mark across
    arbitrary interleaved LP mints, partial LP burns, and fills. -/
structure ExecPropVault where
  pool : PropAmm.PropState
  history : List (Nat × Nat)

def execGenesisPropVault : ExecPropVault :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, zero32, zero32⟩, []⟩

def execRecordProp (v : ExecPropVault) (s : SpliffStatement) (w : Witness) : ExecPropVault :=
  let pre := if v.pool.lpSupply = 0 then []
             else (PropAmm.nav v.pool.reserveA v.pool.reserveB s.priceE6, v.pool.lpSupply) :: v.history
  let post := w.propNext s
  let marks := if post.lpSupply = 0 then []
               else if s.branch = 0 then
                 (PropAmm.nav post.reserveA post.reserveB s.priceE6, post.lpSupply) :: pre
               else pre
  ⟨post, marks⟩

def ExecPropVaultInv (v : ExecPropVault) : Prop :=
  (v.pool.lpSupply = 0 → v.history = []) ∧
  ∀ h ∈ v.history, 0 < h.2 ∧ h.1 * v.pool.lpSupply ≤ v.pool.highWaterNavE6 * h.2

private theorem exec_peak_chain {a b c x y z : Nat} (pos : 0 < y)
    (ab : a * y ≤ b * x) (bc : b * z ≤ c * y) : a * z ≤ c * x := by
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_right_comm a, Nat.mul_right_comm c]
  exact Nat.le_trans (Nat.mul_le_mul_right _ ab) (by
    rw [Nat.mul_right_comm b]
    exact Nat.mul_le_mul_right _ bc)

private theorem propBounds_canonical {a : PropAmm.PropState}
    (hb : propBounds a = true) (hcc : a.curveCommit.size = 32) :
    CanonicalPropState a ∧
    (0 < a.lpSupply ∨ (a.lpSupply = 0 ∧ a.reserveA = 0 ∧ a.reserveB = 0 ∧ a.highWaterNavE6 = 0)) := by
  unfold propBounds at hb
  have t3 := band_l hb; have dich := band_r hb
  have t2 := band_l t3
  have t1 := band_l t2; have hssz := beq_iff_eq.mp (band_r t2)
  have hall := List.all_eq_true.mp (band_l t1)
  have hhw := of_decide_eq_true (band_r t1)
  have c0 := of_decide_eq_true (hall a.reserveA (.head _))
  have c1 := of_decide_eq_true (hall a.reserveB (.tail _ (.head _)))
  have c2 := of_decide_eq_true (hall a.lpSupply (.tail _ (.tail _ (.head _))))
  have c3 := of_decide_eq_true (hall a.windowSlot (.tail _ (.tail _ (.tail _ (.head _)))))
  have c4 := of_decide_eq_true (hall a.cumBuyFlow (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have c5 := of_decide_eq_true (hall a.cumSellFlow (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  refine ⟨⟨c0, c1, c2, hhw, c3, c4, c5, hcc, hssz⟩, ?_⟩
  by_cases hlp0 : a.lpSupply = 0
  · have hbt : (a.lpSupply == 0) = true := beq_iff_eq.mpr hlp0
    rw [ite_eq_left hbt] at dich
    exact .inr ⟨hlp0, beq_iff_eq.mp (band_l (band_l dich)),
      beq_iff_eq.mp (band_r (band_l dich)), beq_iff_eq.mp (band_r dich)⟩
  · exact .inl (Nat.pos_of_ne_zero hlp0)

private theorem prop_witness_facts {s : SpliffStatement} {w : Witness}
    (act : s.action = ACT_PROP_AMM) (ok : checkWitness s w = true) :
    w.prop s = true ∧
    s.confE6 < s.priceE6 ∧ w.propState.windowSlot ≤ s.slot ∧
    CanonicalPropState w.propState ∧ CanonicalPropState (w.propNext s) ∧ CanonicalPropCurve w.propCurve ∧
    w.propState.curveCommit = sha256 w.propCurve.encode ∧
    (w.propNext s).curveCommit = sha256 w.propCurve.encode ∧
    (w.propNext s).commit = w.context.extract 64 96 ∧ w.context.extract 64 96 ≠ zero32 ∧
    (0 < w.propState.lpSupply ∨
      (w.propState.lpSupply = 0 ∧ w.propState.reserveA = 0 ∧ w.propState.reserveB = 0 ∧ w.propState.highWaterNavE6 = 0)) ∧
    (w.context.extract 32 64 = zero32 →
      w.propState.reserveA = 0 ∧ w.propState.reserveB = 0 ∧ w.propState.lpSupply = 0 ∧ w.propState.highWaterNavE6 = 0 ∧
      w.propState.windowSlot = 0 ∧ w.propState.cumBuyFlow = 0 ∧ w.propState.cumSellFlow = 0 ∧ s.branch = 0) ∧
    (w.context.extract 32 64 ≠ zero32 → w.propState.commit = w.context.extract 32 64) := by
  have hpred : w.prop s = true := by
    have hp := band_r ok
    unfold Witness.predicate at hp
    rw [act] at hp
    exact hp
  have h0 := hpred
  unfold Witness.prop at h0
  have hres_sz := beq_iff_eq.mp (band_r (band_l h0))
  have hbody := band_r h0
  have m1 := band_l hbody
  have m2 := band_l m1; have hprior := band_r m1
  have m3 := band_l m2; have hb_commit := beq_iff_eq.mp (band_r m2)
  have m4 := band_l m3; have hcurve_eq := beq_iff_eq.mp (band_r m3)
  have m8 := band_l (band_l (band_l (band_l m4)))
  have m9 := band_l m8; have hb_bounds := band_r m8
  have m10 := band_l m9; have ha_bounds := band_r m9
  have m11 := band_l m10; have hslot := of_decide_eq_true (band_r m10)
  have m12 := band_l m11; have hconf := of_decide_eq_true (band_r m11)
  have m16 := band_l (band_l (band_l (band_l m12)))
  have hnew_nz := bne_iff_ne.mp (band_r m16)
  have ha_cc_sz : w.propState.curveCommit.size = 32 := by
    dsimp [Witness.propState]; rw [ByteArray.size_extract]; omega
  have hb_cc : (w.propNext s).curveCommit = sha256 w.propCurve.encode := rfl
  have hb_cc_sz : (w.propNext s).curveCommit.size = 32 := by rw [hb_cc]; simp
  obtain ⟨ha_can, hlp_dich⟩ := propBounds_canonical ha_bounds ha_cc_sz
  obtain ⟨hb_can, _⟩ := propBounds_canonical hb_bounds hb_cc_sz
  have hc_can : CanonicalPropCurve w.propCurve := by
    dsimp [Witness.propCurve]
    refine ⟨getLE_lt _ _ 8, getLE_lt _ _ 8, getLE_lt _ _ 8, ?_, ?_⟩ <;>
      (rw [ByteArray.size_extract]; omega)
  refine ⟨hpred, hconf, hslot, ha_can, hb_can, hc_can, hcurve_eq.trans hb_cc, hb_cc,
    hb_commit, hnew_nz, hlp_dich, ?_, ?_⟩
  · intro hz
    have hzt : (w.context.extract 32 64 == zero32) = true := beq_iff_eq.mpr hz
    rw [ite_eq_left hzt] at hprior
    have p4 := band_l hprior; have p_br := beq_iff_eq.mp (band_r hprior)
    have p3 := band_l (band_l p4); have p_sell := beq_iff_eq.mp (band_r (band_l p4))
    have p2 := band_l p3; have p_buy := beq_iff_eq.mp (band_r p3)
    have p_lp := beq_iff_eq.mp (band_l p2); have p_win := beq_iff_eq.mp (band_r p2)
    rcases hlp_dich with hpos | ⟨_, hrA, hrB, hhw⟩
    · exfalso; omega
    · exact ⟨hrA, hrB, p_lp, hhw, p_win, p_buy, p_sell, p_br⟩
  · intro hnz
    have hzf : (w.context.extract 32 64 == zero32) = false := beq_false_of_ne hnz
    rw [ite_bool_false hzf] at hprior
    exact beq_iff_eq.mp (band_l hprior)

private theorem extract_prop_fill_fields {s : SpliffStatement} {w : Witness}
    (hprop : w.prop s = true) (hb1 : s.branch = 1) :
    s.asset ≤ 1 ∧ w.propShares = 0 ∧ 0 < w.sold ∧ 0 < w.received ∧
    w.received < (if s.asset = 0 then w.propState.reserveB else w.propState.reserveA) ∧
    PropAmm.quote w.propCurve
      (if s.asset = 0 then w.propState.sell s.slot else w.propState.buy s.slot)
      w.received (if s.asset = 0 then 1000000 else s.priceE6)
      (w.sold * (if s.asset = 0 then s.priceE6 else 1000000))
      s.priceE6 s.confE6 (getLE w.context 112 8) (getLE w.context 152 8)
      (if s.asset = 0 then decide (w.propState.reserveB * 1000000 ≤ w.propState.reserveA * s.priceE6)
       else decide (w.propState.reserveA * s.priceE6 ≤ w.propState.reserveB * 1000000)) = true ∧
    PropAmm.riskCheck (getLE w.context 96 8) (getLE w.context 104 8)
      w.propState.highWaterNavE6
      (PropAmm.nav w.propState.reserveA w.propState.reserveB s.priceE6)
      (PropAmm.nav (w.propNext s).reserveA (w.propNext s).reserveB s.priceE6)
      (w.sold * (if s.asset = 0 then s.priceE6 else 1000000))
      (w.received * (if s.asset = 0 then 1000000 else s.priceE6)) = true := by
  have h0 := hprop
  unfold Witness.prop at h0
  have hbr := band_r (band_r h0)
  have hbf : (s.branch == 0) = false := by rw [hb1]; decide
  rw [ite_bool_false hbf] at hbr
  have hf := band_r hbr
  unfold Witness.propFill at hf
  have f12 := band_l hf; have hrk := band_r hf
  have f11 := band_l f12; have hq := band_r f12
  have f4 := band_l (band_l (band_l (band_l (band_l (band_l (band_l f11))))))
  have f3 := band_l f4; have hlt_res := of_decide_eq_true (band_r f4)
  have f2 := band_l f3; have hrec := of_decide_eq_true (band_r f3)
  have f1 := band_l f2; have hsold := of_decide_eq_true (band_r f2)
  have ha := of_decide_eq_true (band_l f1)
  have hsh0 := beq_iff_eq.mp (band_r f1)
  dsimp only [Witness.propNext] at hrk ⊢
  rw [hb1] at hrk ⊢
  by_cases h0_as : s.asset = 0
  · simp only [h0_as, beq_self_eq_true, ite_true] at hlt_res hq hrk ⊢
    exact ⟨by omega, hsh0, hsold, hrec, hlt_res, hq, hrk⟩
  · have h0f : (s.asset == 0) = false := beq_false_of_ne h0_as
    simp only [h0_as, h0f, Bool.false_eq_true, ite_false] at hlt_res hq hrk ⊢
    exact ⟨ha, hsh0, hsold, hrec, hlt_res, hq, hrk⟩

private theorem prop_lp_induces_step {s : SpliffStatement} {w : Witness}
    (hconf : s.confE6 < s.priceE6) (hslot : w.propState.windowSlot ≤ s.slot)
    (hb0 : s.branch = 0) (hlp_pred : w.propLP s w.propState = true)
    (hist : List (Nat × Nat)) (last : Option (Nat × Nat)) :
    ∃ vNext : PropVault,
      PropVaultSys.step (propObsOf s w) ⟨w.propState, hist, last⟩ (propActOf s w) () vNext := by
  unfold Witness.propLP at hlp_pred
  have hm_pos := of_decide_eq_true (band_l hlp_pred)
  have hlp := band_r hlp_pred
  by_cases hburn : s.asset = ASSET_PROP_LP
  · have hbt : (s.asset == ASSET_PROP_LP) = true := beq_iff_eq.mpr hburn
    rw [ite_eq_left hbt] at hlp
    have hle := of_decide_eq_true (band_l (band_l (band_l (band_l (band_l (band_l hlp))))))
    have hact_eq : propActOf s w = .lpBurn w.propShares := by simp [propActOf, hb0, hburn]
    rw [hact_eq]
    exact ⟨_, hconf, hslot, VaultMove.burn w.propShares hm_pos hle⟩
  · have hbf : (s.asset == ASSET_PROP_LP) = false := beq_false_of_ne hburn
    rw [ite_bool_false hbf] at hlp
    have hmint_eq := beq_iff_eq.mp (band_r (band_l (band_l hlp)))
    have hact_eq : propActOf s w = .lpMint w.sold w.received := by simp [propActOf, hb0, hbf]
    rw [hact_eq]
    exact ⟨_, hconf, hslot, VaultMove.deposit w.sold w.received (hmint_eq ▸ hm_pos)⟩

/-- Every single verified `ACT_PROP_AMM` witness step induces an admitted
    `Coalgebra.PropVaultSys.step` from its private `w.propState` pool. -/
theorem prop_witness_induces_coalgebra_step {s : SpliffStatement} {w : Witness}
    (act : s.action = ACT_PROP_AMM) (ok : checkWitness s w = true)
    (hist : List (Nat × Nat)) (last : Option (Nat × Nat)) :
    ∃ vNext : PropVault,
      PropVaultSys.step (propObsOf s w) ⟨w.propState, hist, last⟩ (propActOf s w) () vNext := by
  obtain ⟨hprop, hconf, hslot, _, _, _, _, _, _, _, hlp_dich, _, _⟩ := prop_witness_facts act ok
  have hp0 := hprop
  unfold Witness.prop at hp0
  have hbr := band_r (band_r hp0)
  by_cases hb0 : s.branch = 0
  · have hbt : (s.branch == 0) = true := beq_iff_eq.mpr hb0
    rw [ite_eq_left hbt] at hbr
    exact prop_lp_induces_step hconf hslot hb0 hbr hist last
  · have hbf : (s.branch == 0) = false := beq_false_of_ne hb0
    rw [ite_bool_false hbf] at hbr
    have hb1 : s.branch = 1 := beq_iff_eq.mp (band_l hbr)
    obtain ⟨ha_le1, _, hsold, hrec, hlt_res, hq, hrk⟩ := extract_prop_fill_fields hprop hb1
    have hlp_pos : 0 < w.propState.lpSupply := by
      rcases hlp_dich with hpos | ⟨_, hrA, hrB, _⟩
      · exact hpos
      · exfalso; rw [hrA, hrB] at hlt_res; split at hlt_res <;> omega
    have hall : tradeAllowed (propObsOf s w) w.propState (s.asset == 0) w.sold w.received := by
      unfold tradeAllowed propObsOf markedNav tradePool heavySide
      rcases (show s.asset = 0 ∨ s.asset = 1 by omega) with h0 | h1
      · simp only [h0, beq_self_eq_true, ite_true] at hlt_res hq hrk ⊢
        have hnav_eq :
            PropAmm.nav (w.propNext s).reserveA (w.propNext s).reserveB s.priceE6 =
            PropAmm.nav (w.propState.next 1 0 w.sold w.received 0 s.slot s.priceE6 w.propCurve ByteArray.empty).reserveA
              (w.propState.next 1 0 w.sold w.received 0 s.slot s.priceE6 w.propCurve ByteArray.empty).reserveB s.priceE6 := by
          simp [Witness.propNext, PropAmm.PropState.next, hb1, h0]
        exact ⟨hlp_pos, hsold, hrec, hlt_res, hq, hnav_eq ▸ hrk⟩
      · simp only [h1, show (1 == 0) = false by decide, show (1 = 0) = False by decide,
          Bool.false_eq_true, ite_false] at hlt_res hq hrk ⊢
        have hnav_eq :
            PropAmm.nav (w.propNext s).reserveA (w.propNext s).reserveB s.priceE6 =
            PropAmm.nav (w.propState.next 1 1 w.sold w.received 0 s.slot s.priceE6 w.propCurve ByteArray.empty).reserveA
              (w.propState.next 1 1 w.sold w.received 0 s.slot s.priceE6 w.propCurve ByteArray.empty).reserveB s.priceE6 := by
          simp [Witness.propNext, PropAmm.PropState.next, hb1, h1]
        exact ⟨hlp_pos, hsold, hrec, hlt_res, hq, hnav_eq ▸ hrk⟩
    have hact_eq : propActOf s w = .fillTrade (s.asset == 0) w.sold w.received := by
      simp [propActOf, hb1]
    rw [hact_eq]
    exact ⟨_, hconf, hslot, VaultMove.fill (s.asset == 0) w.sold w.received hall⟩

private theorem exec_prop_step_preserves_inv {v : ExecPropVault} {s : SpliffStatement} {w : Witness}
    (act : s.action = ACT_PROP_AMM) (ok : checkWitness s w = true)
    (hpool : v.pool.reserveA = w.propState.reserveA ∧
             v.pool.reserveB = w.propState.reserveB ∧
             v.pool.lpSupply = w.propState.lpSupply ∧
             v.pool.highWaterNavE6 = w.propState.highWaterNavE6)
    (inv : ExecPropVaultInv v) :
    ExecPropVaultInv (execRecordProp v s w) := by
  obtain ⟨hA, hB, hL, hHW⟩ := hpool
  have hprop := (prop_witness_facts act ok).1
  unfold ExecPropVaultInv execRecordProp
  dsimp only
  constructor
  · intro hpost0
    rw [ite_eq_left hpost0]
  · intro h hmem
    split at hmem
    · cases hmem
    rename_i hpost_nz
    have hpost_pos : 0 < (w.propNext s).lpSupply := Nat.pos_of_ne_zero hpost_nz
    by_cases hb0 : s.branch = 0
    · rw [ite_eq_left hb0] at hmem
      have hlp_bal := PropAmm.lp_balances w.propState s.asset w.sold w.received
        w.propShares s.slot s.priceE6 w.propCurve (w.reserves.extract 216 248)
      have hpost_hw : (w.propNext s).highWaterNavE6 =
          PropAmm.rebase w.propState.highWaterNavE6
            (PropAmm.nav w.propState.reserveA w.propState.reserveB s.priceE6)
            (PropAmm.nav (w.propNext s).reserveA (w.propNext s).reserveB s.priceE6)
            w.propState.lpSupply (w.propNext s).lpSupply := by
        simpa [Witness.propNext, hb0] using hlp_bal.2.2.2
      rcases List.mem_cons.mp hmem with rfl | hmem_pre
      · refine ⟨hpost_pos, Nat.mul_le_mul_right _ ?_⟩
        rw [hpost_hw]
        by_cases hold0 : w.propState.lpSupply = 0
        · simp [PropAmm.rebase, hold0]
        · exact (PropAmm.rebase_preserves_peak _ _ _ _ _ (Nat.pos_of_ne_zero hold0)).2
      · split at hmem_pre
        · cases hmem_pre
        rename_i hold_nz
        have hold_pos : 0 < w.propState.lpSupply := hL ▸ Nat.pos_of_ne_zero hold_nz
        have hpeak := (PropAmm.rebase_preserves_peak w.propState.highWaterNavE6
          (PropAmm.nav w.propState.reserveA w.propState.reserveB s.priceE6)
          (PropAmm.nav (w.propNext s).reserveA (w.propNext s).reserveB s.priceE6)
          w.propState.lpSupply (w.propNext s).lpSupply hold_pos).1
        rw [← hpost_hw] at hpeak
        rcases List.mem_cons.mp hmem_pre with rfl | hmem_old
        · refine ⟨hL.symm ▸ hold_pos, ?_⟩
          rw [hA, hB, hL]
          exact exec_peak_chain hold_pos
            (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) hpeak
        · obtain ⟨hh_pos, hh_le⟩ := inv.2 h hmem_old
          rw [hL, hHW] at hh_le
          refine ⟨hh_pos, exec_peak_chain hold_pos ?_ hpeak⟩
          exact Nat.le_trans hh_le (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
    · rw [ite_eq_right hb0] at hmem
      have hbf : (s.branch == 0) = false := beq_false_of_ne hb0
      have hp0 := hprop
      unfold Witness.prop at hp0
      have hbr := band_r (band_r hp0)
      rw [ite_bool_false hbf] at hbr
      have hb1 : s.branch = 1 := beq_iff_eq.mp (band_l hbr)
      obtain ⟨_, hsh0, _, _, _, _, _⟩ := extract_prop_fill_fields hprop hb1
      have hfb := PropAmm.fill_balances w.propState s.asset w.sold w.received
        s.slot s.priceE6 w.propCurve (w.reserves.extract 216 248)
      have hpost_lp : (w.propNext s).lpSupply = w.propState.lpSupply := by
        simpa [Witness.propNext, hb1, hsh0] using hfb.2.2.1
      have hpost_hw : (w.propNext s).highWaterNavE6 =
          max w.propState.highWaterNavE6
            (PropAmm.nav w.propState.reserveA w.propState.reserveB s.priceE6) := by
        simpa [Witness.propNext, hb1, hsh0, PropAmm.nav] using hfb.2.2.2
      split at hmem
      · cases hmem
      rcases List.mem_cons.mp hmem with rfl | hmem_old
      · refine ⟨hL ▸ hpost_lp ▸ hpost_pos, ?_⟩
        rw [hA, hB, hL, hpost_lp, hpost_hw]
        exact Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
      · obtain ⟨hh_pos, hh_le⟩ := inv.2 h hmem_old
        rw [hL, hHW] at hh_le
        rw [hpost_lp, hpost_hw]
        exact ⟨hh_pos, Nat.le_trans hh_le (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))⟩

/-- Every fill increases or preserves pool NAV at the fill oracle price (`outVal ≤ inVal`). -/
theorem prop_fill_nondecreasing_nav {s : SpliffStatement} {w : Witness}
    (act : s.action = ACT_PROP_AMM) (ok : checkWitness s w = true) (fill : s.branch = 1) :
    let a := w.propState
    let b := w.propNext s
    let inVal := w.sold * (if s.asset = 0 then s.priceE6 else 1000000)
    let outVal := w.received * (if s.asset = 0 then 1000000 else s.priceE6)
    outVal ≤ inVal ∧
    PropAmm.nav a.reserveA a.reserveB s.priceE6 ≤ PropAmm.nav b.reserveA b.reserveB s.priceE6 := by
  intro a b inVal outVal
  have hprop := (prop_witness_facts act ok).1
  obtain ⟨ha_le1, hsh0, _, _, hlt_res, hq, _⟩ := extract_prop_fill_fields hprop fill
  have hquote := (PropAmm.quote_floor _ _ _ _ _ _ _ _ _ _).mp hq
  have hout_le_in : outVal ≤ inVal := by
    have h1 : (if s.asset = 0 then 1000000 else s.priceE6) * (w.received * 1000000) ≤
        (w.sold * (if s.asset = 0 then s.priceE6 else 1000000)) * 1000000 :=
      Nat.le_trans (Nat.mul_le_mul_left _
        (Nat.le_trans (Nat.mul_le_mul_left w.received (Nat.le_add_right 1000000 _))
          (Nat.le_add_right _ _))) hquote
    rw [← Nat.mul_assoc, Nat.mul_comm _ w.received] at h1
    exact Nat.le_of_mul_le_mul_right h1 (by decide : 0 < 1000000)
  refine ⟨hout_le_in, ?_⟩
  have hfb := PropAmm.fill_balances w.propState s.asset w.sold w.received
    s.slot s.priceE6 w.propCurve (w.reserves.extract 216 248)
  have hrA : b.reserveA = (if s.asset = 0 then a.reserveA + w.sold else a.reserveA - w.received) := by
    simpa [b, a, Witness.propNext, fill, hsh0] using hfb.1
  have hrB : b.reserveB = (if s.asset = 0 then a.reserveB - w.received else a.reserveB + w.sold) := by
    simpa [b, a, Witness.propNext, fill, hsh0] using hfb.2.1
  rw [PropAmm.nav, PropAmm.nav, hrA, hrB]
  rcases (show s.asset = 0 ∨ s.asset = 1 by omega) with h0 | h1
  · simp only [h0, ite_true] at hlt_res ⊢
    dsimp only [outVal, inVal] at hout_le_in
    simp only [h0, ite_true] at hout_le_in
    rw [Nat.add_mul, Nat.sub_mul]
    have hle_b : w.received * 1000000 ≤ a.reserveB * 1000000 :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hlt_res)
    omega
  · simp only [h1, show (1 = 0) = False by decide, ite_false] at hlt_res ⊢
    dsimp only [outVal, inVal] at hout_le_in
    simp only [h1, show (1 = 0) = False by decide, ite_false] at hout_le_in
    rw [Nat.sub_mul, Nat.add_mul]
    have hle_a : w.received * s.priceE6 ≤ a.reserveA * s.priceE6 :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hlt_res)
    omega

/-- Run `execRecordProp` across a prefix of `steps`. -/
def replayPropVault : ExecPropVault → List (SpliffStatement × Witness) → ExecPropVault
  | v, [] => v
  | v, (s, w) :: rest => replayPropVault (execRecordProp v s w) rest

private theorem prop_chain_from_live
    (c₀ : PropAmm.Curve) (hc₀_can : CanonicalPropCurve c₀)
    {cFinal : ByteArray}
    (steps : List (SpliffStatement × Witness))
    (prevState : PropAmm.PropState) (prevCommit : ByteArray)
    (v : ExecPropVault)
    (hprev_can : CanonicalPropState prevState)
    (hprev_cc : prevState.curveCommit = sha256 c₀.encode)
    (hprev_comm : prevCommit = prevState.commit)
    (hprev_nz : prevCommit ≠ zero32)
    (hv_pool : v.pool = prevState) (hv_inv : ExecPropVaultInv v)
    (chain : ChainedPropSteps prevCommit steps cFinal) :
    Collision (prevState.message :: c₀.encode :: propHistoryPreimages steps)
              (prevState.message :: c₀.encode :: propHistoryPreimages steps) ∨
    (ExecPropVaultInv (replayPropVault v steps) ∧
      (∀ (i : Nat) (hi : i < steps.length),
        let sw := steps[i]
        sw.2.propCurve = c₀ ∧
        (i = 0 → sw.2.propState = prevState) ∧
        (∀ (hprev : 0 < i),
          sw.2.propState = (steps[i - 1]'(by omega)).2.propNext (steps[i - 1]'(by omega)).1) ∧
        (∃ vNext, PropVaultSys.step (propObsOf sw.1 sw.2)
          ⟨sw.2.propState, (replayPropVault v (steps.take i)).history, none⟩
          (propActOf sw.1 sw.2) () vNext) ∧
        (sw.1.branch = 1 →
          let post := sw.2.propNext sw.1
          let inVal := sw.2.sold * (if sw.1.asset = 0 then sw.1.priceE6 else 1000000)
          let outVal := sw.2.received * (if sw.1.asset = 0 then 1000000 else sw.1.priceE6)
          let fair := getLE sw.2.context 96 8
          let dd := getLE sw.2.context 104 8
          let afterNav := PropAmm.nav post.reserveA post.reserveB sw.1.priceE6
          outVal ≤ inVal ∧
          10000 * max (outVal - inVal) (inVal - outVal) ≤ fair * outVal ∧
          ∀ h ∈ (execRecordProp (replayPropVault v (steps.take i)) sw.1 sw.2).history,
            0 < h.2 ∧ (10000 - dd) * h.1 * post.lpSupply ≤ 10000 * afterNav * h.2))) := by
  induction steps generalizing prevState prevCommit v with
  | nil =>
    exact .inr ⟨hv_inv, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | cons sw rest ih =>
    obtain ⟨s, w⟩ := sw
    obtain ⟨act, ok, link, tail⟩ := chain
    obtain ⟨_, _, _, ha_can, hb_can, hc_can, ha_cc, hb_cc, hb_commit, hnew_nz, _, _, hlive⟩ :=
      prop_witness_facts act ok
    have ha_commit : w.propState.commit = prevState.commit :=
      (hlive (link.symm ▸ hprev_nz)).trans (link.trans hprev_comm)
    rcases propState_commit_unique_or_located_collision ha_can hprev_can ha_commit with ha_eq | hcol_s
    · have hc_sha : sha256 w.propCurve.encode = sha256 c₀.encode :=
        ha_cc.symm.trans ((congrArg PropAmm.PropState.curveCommit ha_eq).trans hprev_cc)
      rcases propCurve_commit_unique_or_located_collision hc_can hc₀_can hc_sha with hc_eq | hcol_c
      · have hv' : ExecPropVaultInv (execRecordProp v s w) :=
          exec_prop_step_preserves_inv act ok
            (by rw [hv_pool, ha_eq]; exact ⟨rfl, rfl, rfl, rfl⟩) hv_inv
        have hb_cc_c₀ : (w.propNext s).curveCommit = sha256 c₀.encode :=
          hb_cc.trans (congrArg (fun (crv : PropAmm.Curve) => sha256 crv.encode) hc_eq)
        rcases ih (w.propNext s) (w.context.extract 64 96) (execRecordProp v s w)
            hb_can hb_cc_c₀ hb_commit.symm hnew_nz rfl hv' tail with hcol_tail | ⟨hfinal_inv, hsteps⟩
        · exact .inl (collision_cons2_subset
            (.tail _ (.tail _ (mem_propHist_head (mem_propStep_next s w))))
            (.tail _ (.head _))
            (fun _ hz => .tail _ (.tail _ (mem_propHist_tail hz)))
            hcol_tail)
        · right
          refine ⟨hfinal_inv, fun i hi => ?_⟩
          cases i with
          | zero =>
            dsimp only [List.getElem_cons_zero, List.take]
            refine ⟨hc_eq, And.intro (fun _ => ha_eq)
              (And.intro (fun hp => False.elim (Nat.not_lt_zero 0 hp))
                (And.intro (prop_witness_induces_coalgebra_step act ok v.history none) ?_))⟩
            intro hfill
            have hnd := prop_fill_nondecreasing_nav act ok hfill
            have hpf := prop_fill_witness ok act hfill
            refine ⟨hnd.1, hpf.2.2.2.2.2.2.1, ?_⟩
            intro h hmem
            obtain ⟨hh_pos, hh_peak⟩ := hv'.2 h hmem
            refine ⟨hh_pos, ?_⟩
            have hfloor := hpf.2.2.2.2.2.2.2.1
            rw [Nat.mul_assoc]
            exact Nat.le_trans (Nat.mul_le_mul_left _ hh_peak)
              (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hfloor)
          | succ j =>
            have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
            have hstep_j := hsteps j hj
            simp only [List.getElem_cons_succ, List.take_succ_cons, replayPropVault]
            refine ⟨hstep_j.1, And.intro (fun h0 => False.elim (Nat.succ_ne_zero j h0))
              (And.intro ?_ (And.intro hstep_j.2.2.2.1 hstep_j.2.2.2.2))⟩
            intro _
            cases j with
            | zero =>
              exact hstep_j.2.1 rfl
            | succ k =>
              exact hstep_j.2.2.1 (Nat.zero_lt_succ k)
      · exact .inl (collision_singleton_subset
          (.tail _ (.tail _ (mem_propHist_head (mem_propStep_curve s w))))
          (.tail _ (.head _)) hcol_c)
    · exact .inl (collision_singleton_subset
        (.tail _ (.tail _ (mem_propHist_head (mem_propStep_state s w))))
        (.head _) hcol_s)

/-- **Whole-History Commitment-Chained `PropAmm` Soundness**:
    Across any sequence `steps` starting from uninitialized `zero32` and chained
    by on-chain `VENUE_STATE` persistence with `checkWitness s_k w_k = true`:
    either `steps` exhibits an explicit `Located.Collision` on `SHA-256`, OR
    (1) `w_{k+1}.propState = w_k.propNext s_k` identically for every step,
    (2) `w_k.propCurve` is immutable (`w_k.propCurve = w_0.propCurve`) across the
        entire lifetime of the vault,
    (3) every step induces a valid `Coalgebra.PropVaultSys.step` and preserves
        `ExecPropVaultInv`, and
    (4) every fill across arbitrary interleaved LP mints and partial LP burns
        satisfies `outVal ≤ inVal`, the fairness bound, and the per-share
        high-water-mark drawdown floor `(10000 - dd) * histNav * curSupply ≤ 10000 * afterNav * histSupply`. -/
theorem chained_prop_vault_history_sound
    {steps : List (SpliffStatement × Witness)} {cFinal : ByteArray}
    (chain : ChainedPropSteps zero32 steps cFinal) :
    Collision (propHistoryPreimages steps) (propHistoryPreimages steps) ∨
    (ExecPropVaultInv (replayPropVault execGenesisPropVault steps) ∧
      ∀ (i : Nat) (hi : i < steps.length),
        let sw := steps[i]
        sw.2.propCurve = (steps[0]'(Nat.lt_of_le_of_lt (Nat.zero_le _) hi)).2.propCurve ∧
        (∀ (hprev : 0 < i),
          sw.2.propState = (steps[i - 1]'(by omega)).2.propNext (steps[i - 1]'(by omega)).1) ∧
        (∃ vNext, PropVaultSys.step (propObsOf sw.1 sw.2)
          ⟨sw.2.propState, (replayPropVault execGenesisPropVault (steps.take i)).history, none⟩
          (propActOf sw.1 sw.2) () vNext) ∧
        (sw.1.branch = 1 →
          let post := sw.2.propNext sw.1
          let inVal := sw.2.sold * (if sw.1.asset = 0 then sw.1.priceE6 else 1000000)
          let outVal := sw.2.received * (if sw.1.asset = 0 then 1000000 else sw.1.priceE6)
          let fair := getLE sw.2.context 96 8
          let dd := getLE sw.2.context 104 8
          let afterNav := PropAmm.nav post.reserveA post.reserveB sw.1.priceE6
          outVal ≤ inVal ∧
          10000 * max (outVal - inVal) (inVal - outVal) ≤ fair * outVal ∧
          ∀ h ∈ (execRecordProp (replayPropVault execGenesisPropVault (steps.take i)) sw.1 sw.2).history,
            0 < h.2 ∧ (10000 - dd) * h.1 * post.lpSupply ≤ 10000 * afterNav * h.2)) := by
  cases steps with
  | nil =>
    exact .inr ⟨⟨fun _ => rfl, fun _ h => nomatch h⟩, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | cons sw₀ rest =>
    obtain ⟨s₀, w₀⟩ := sw₀
    obtain ⟨act₀, ok₀, link₀, tail₀⟩ := chain
    obtain ⟨_, _, _, _, hb₀_can, hc₀_can, _, hb₀_cc, hb₀_commit, hnew₀_nz, _, hinit₀, _⟩ :=
      prop_witness_facts act₀ ok₀
    obtain ⟨hA0, hB0, hL0, hHW0, _, _, _, hbr0⟩ := hinit₀ link₀
    have hv₀ : ExecPropVaultInv execGenesisPropVault :=
      ⟨fun _ => rfl, fun _ h => nomatch h⟩
    have hv₁ : ExecPropVaultInv (execRecordProp execGenesisPropVault s₀ w₀) :=
      exec_prop_step_preserves_inv act₀ ok₀
        ⟨hA0.symm, hB0.symm, hL0.symm, hHW0.symm⟩ hv₀
    rcases prop_chain_from_live w₀.propCurve hc₀_can rest
        (w₀.propNext s₀) (w₀.context.extract 64 96)
        (execRecordProp execGenesisPropVault s₀ w₀)
        hb₀_can hb₀_cc hb₀_commit.symm hnew₀_nz rfl hv₁ tail₀ with hcol | ⟨hinv, hrest⟩
    · exact .inl (collision_cons2_subset
        (mem_propHist_head (mem_propStep_next s₀ w₀))
        (mem_propHist_head (mem_propStep_curve s₀ w₀))
        (fun _ hz => mem_propHist_tail hz) hcol)
    · right
      refine ⟨hinv, fun i hi => ?_⟩
      cases i with
      | zero =>
        dsimp only [List.getElem_cons_zero, List.take]
        exact ⟨rfl, ⟨fun hp => False.elim (Nat.not_lt_zero 0 hp),
          ⟨prop_witness_induces_coalgebra_step act₀ ok₀ [] none,
           fun hfill => by omega⟩⟩⟩
      | succ j =>
        have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
        have hsj := hrest j hj
        simp only [List.getElem_cons_succ, List.take_succ_cons, replayPropVault]
        refine ⟨hsj.1, ?_, hsj.2.2.2.1, hsj.2.2.2.2⟩
        intro _
        cases j with
        | zero => exact hsj.2.1 rfl
        | succ k => exact hsj.2.2.1 (Nat.zero_lt_succ k)

theorem chained_prop_history_implies_coalgebra_trace
    {steps : List (SpliffStatement × Witness)} {cFinal : ByteArray}
    (chain : ChainedPropSteps zero32 steps cFinal)
    (noCollision : ¬ Collision (propHistoryPreimages steps) (propHistoryPreimages steps)) :
    ExecPropVaultInv (replayPropVault execGenesisPropVault steps) ∧
    ∀ (i : Nat) (hi : i < steps.length),
      let sw := steps[i]
      sw.2.propCurve = (steps[0]'(Nat.lt_of_le_of_lt (Nat.zero_le _) hi)).2.propCurve ∧
      (∀ (hprev : 0 < i),
        sw.2.propState = (steps[i - 1]'(by omega)).2.propNext (steps[i - 1]'(by omega)).1) ∧
      (∃ vNext, PropVaultSys.step (propObsOf sw.1 sw.2)
        ⟨sw.2.propState, (replayPropVault execGenesisPropVault (steps.take i)).history, none⟩
        (propActOf sw.1 sw.2) () vNext) := by
  rcases chained_prop_vault_history_sound chain with hcol | ⟨hinv, hsteps⟩
  · exact False.elim (noCollision hcol)
  · exact ⟨hinv, fun i hi => ⟨(hsteps i hi).1, (hsteps i hi).2.1, (hsteps i hi).2.2.1⟩⟩


/-! ## 3. Multi-Transaction Commitment-Chained `Perp` Market & Lease Table -/

/-- Public on-chain persistence state for `SPLFPRP1` and all `SPLFLSE1` lease
    records (`(leaseId, posCommit, maturitySlot)` for active `L_STATUS = 1`
    leases, plus `closedIds` for settled/expired `L_STATUS = 2` leases). -/
structure OnChainPerpState where
  marketCommit : ByteArray
  activeLeases : List (ByteArray × ByteArray × Nat)
  closedIds : List ByteArray

def genesisOnChainPerp : OnChainPerpState := ⟨zero32, [], []⟩

def updateActiveLease (id newCm : ByteArray) (newMat : Nat)
    (xs : List (ByteArray × ByteArray × Nat)) : List (ByteArray × ByteArray × Nat) :=
  xs.map fun entry => if entry.1 == id then (id, newCm, newMat) else entry

def removeActiveLease (id : ByteArray)
    (xs : List (ByteArray × ByteArray × Nat)) : List (ByteArray × ByteArray × Nat) :=
  xs.filter fun entry => entry.1 != id

/-- Exact on-chain account transition relation enforced by `PerpGuest.transition`
    across `ACT_PERP_LP`, `ACT_PERP_OPEN`, `ACT_PERP_SETTLE`, and `ACT_PERP_EXPIRE`. -/
def PerpOnChainStep (pool : ByteArray) (st : OnChainPerpState)
    (s : SpliffStatement) (w : Witness) (next : OnChainPerpState) : Prop :=
  checkWitness s w = true ∧ w.pool = pool ∧ w.context.extract 32 64 = st.marketCommit ∧
  ((s.action = ACT_PERP_LP ∧
    next = ⟨w.context.extract 64 96, st.activeLeases, st.closedIds⟩) ∨
   (s.action = ACT_PERP_OPEN ∧ st.marketCommit ≠ zero32 ∧
    w.context.extract 96 128 ∉ st.activeLeases.map Prod.fst ∧
    w.context.extract 96 128 ∉ st.closedIds ∧
    next = ⟨w.context.extract 64 96,
      (w.context.extract 96 128, s.cm0, getLE w.context 200 8) :: st.activeLeases,
      st.closedIds⟩) ∨
   (s.action = ACT_PERP_SETTLE ∧ s.branch = 1 ∧ st.marketCommit ≠ zero32 ∧
    (w.context.extract 96 128, w.context.extract 128 160, getLE w.context 192 8) ∈ st.activeLeases ∧
    next = ⟨w.context.extract 64 96,
      updateActiveLease (w.context.extract 96 128) s.cm0 (getLE w.context 200 8) st.activeLeases,
      st.closedIds⟩) ∨
   ((s.action = ACT_PERP_SETTLE ∨ s.action = ACT_PERP_EXPIRE) ∧ s.branch = 0 ∧
    st.marketCommit ≠ zero32 ∧
    (w.context.extract 96 128, w.context.extract 128 160, getLE w.context 192 8) ∈ st.activeLeases ∧
    next = ⟨w.context.extract 64 96,
      removeActiveLease (w.context.extract 96 128) st.activeLeases,
      w.context.extract 96 128 :: st.closedIds⟩))

def ChainedPerpSteps (pool : ByteArray) :
    OnChainPerpState → List (SpliffStatement × Witness) → OnChainPerpState → Prop
  | st, [], final => st = final
  | st, (s, w) :: rest, final =>
      ∃ mid, PerpOnChainStep pool st s w mid ∧ ChainedPerpSteps pool mid rest final

def perpStepPreimages (pool : ByteArray) (w : Witness) : List ByteArray :=
  let vault := pool.extract 32 64
  let d := sha256 pool
  let id := w.context.extract 96 128
  let m := Perp.PerpMarketState.read w.reserves 0
  let n := Perp.PerpMarketState.read w.reserves 80
  let p := Perp.Position.read w.reserves 160
  let q := Perp.Position.read w.reserves 264
  [Perp.stateMessage vault m, Perp.stateMessage vault n,
   posNotePreimage d id p, p.message,
   posNotePreimage d id q, q.message]

private theorem mem_perpStep_m (pool : ByteArray) (w : Witness) :
    Perp.stateMessage (pool.extract 32 64) (Perp.PerpMarketState.read w.reserves 0) ∈
      perpStepPreimages pool w := .head _
private theorem mem_perpStep_n (pool : ByteArray) (w : Witness) :
    Perp.stateMessage (pool.extract 32 64) (Perp.PerpMarketState.read w.reserves 80) ∈
      perpStepPreimages pool w := .tail _ (.head _)
private theorem mem_perpStep_p_note (pool : ByteArray) (w : Witness) :
    posNotePreimage (sha256 pool) (w.context.extract 96 128) (Perp.Position.read w.reserves 160) ∈
      perpStepPreimages pool w := .tail _ (.tail _ (.head _))
private theorem mem_perpStep_p_msg (pool : ByteArray) (w : Witness) :
    (Perp.Position.read w.reserves 160).message ∈
      perpStepPreimages pool w := .tail _ (.tail _ (.tail _ (.head _)))
private theorem mem_perpStep_q_note (pool : ByteArray) (w : Witness) :
    posNotePreimage (sha256 pool) (w.context.extract 96 128) (Perp.Position.read w.reserves 264) ∈
      perpStepPreimages pool w := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private theorem mem_perpStep_q_msg (pool : ByteArray) (w : Witness) :
    (Perp.Position.read w.reserves 264).message ∈
      perpStepPreimages pool w := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def perpHistoryPreimages (pool : ByteArray) (steps : List (SpliffStatement × Witness)) :
    List ByteArray :=
  Perp.stateMessage (pool.extract 32 64) Perp.genesis ::
    steps.flatMap fun (_, w) => perpStepPreimages pool w

def leaseKeyNat (id : ByteArray) : Nat := getLE id 0 32

private structure PerpOpenedState (pool : ByteArray) (st : OnChainPerpState) where
  market : Perp.PerpMarketState
  leases : List (ByteArray × Perp.Position)
  preimages : List ByteArray
  market_can : CanonicalPerpMarket market
  market_bind : (st.marketCommit = zero32 ∧ market = Perp.genesis) ∨
                (st.marketCommit ≠ zero32 ∧ st.marketCommit = Perp.perpStateCommit (pool.extract 32 64) market)
  market_pre : Perp.stateMessage (pool.extract 32 64) market ∈ preimages
  leases_nodup : (leases.map Prod.fst).Nodup
  leases_disjoint : ∀ id ∈ leases.map Prod.fst, id ∉ st.closedIds
  leases_sz : ∀ e ∈ leases, e.1.size = 32 ∧ CanonicalPosition e.2 ∧
    posNotePreimage (sha256 pool) e.1 e.2 ∈ preimages ∧ e.2.message ∈ preimages
  leases_sync : st.activeLeases =
    leases.map fun (id, pos) => (id, (pos.note id).cm (sha256 pool), pos.maturitySlot)
  book_inv : PerpBookInv ⟨market, leases.map fun (id, pos) => (leaseKeyNat id, pos)⟩

private def PerpOpenedState.toBook {pool : ByteArray} {st : OnChainPerpState}
    (o : PerpOpenedState pool st) : PerpBook :=
  ⟨o.market, o.leases.map fun (id, pos) => (leaseKeyNat id, pos)⟩

private theorem nodup_leaseKeyNat {leases : List (ByteArray × Perp.Position)}
    (hnd : (leases.map Prod.fst).Nodup)
    (hsz : ∀ e ∈ leases, e.1.size = 32) :
    ((leases.map fun (id, pos) => (leaseKeyNat id, pos)).map Prod.fst).Nodup := by
  induction leases with
  | nil => exact .nil
  | cons e es ih =>
    obtain ⟨hfresh, htail⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih htail (fun x hx => hsz x (.tail _ hx))⟩
    intro hmem
    simp only [List.mem_map] at hmem
    obtain ⟨_, ⟨x, hx, rfl⟩, heq⟩ := hmem
    have hid : x.1 = e.1 := getLE_inj_of_size
      (hsz x (.tail _ hx)) (hsz e (.head _)) heq
    exact hfresh (List.mem_map.mpr ⟨x, hx, hid⟩)

private theorem perp_check_extract {s : SpliffStatement} {w : Witness}
    (hact : Perp.isAction s.action = true) (ok : checkWitness s w = true) :
    w.reserves.size = 368 ∧
    w.context.size = Perp.contextBytes s.action ∧
    w.out0.cm w.domain = s.cm0 ∧
    Perp.check (w.pool.extract 32 64) w.domain w.context w.reserves s.action s.asset s.branch
      s.priceE6 s.confE6 s.slot w.left.note w.right.note w.out0 w.out1 = true := by
  have hact_bounds : 11 ≤ s.action ∧ s.action ≤ 14 := by
    unfold Perp.isAction ACT_PERP_LP ACT_PERP_EXPIRE at hact
    exact ⟨of_decide_eq_true (band_l hact), of_decide_eq_true (band_r hact)⟩
  unfold checkWitness at ok
  have hleft := band_l ok; have hpred := band_r ok
  have hc0 := beq_iff_eq.mp (band_r (band_l hleft))
  have l13 := band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l hleft))))))))))))
  have hctx := beq_iff_eq.mp (band_r l13)
  have hres := beq_iff_eq.mp (band_r (band_l l13))
  have hnot5 : s.action ≠ ACT_FILL_ORDER := by unfold ACT_FILL_ORDER; omega
  have hres' : w.reserves.size = 368 := by
    simpa [Lang.privateTailBytes_eq, hnot5, hact, Perp.tailBytes] using hres
  have hctx' : w.context.size = Perp.contextBytes s.action := by
    rcases (show s.action = 11 ∨ s.action = 12 ∨ s.action = 13 ∨ s.action = 14 by omega) with h | h | h | h <;>
      rw [h] at hctx ⊢ <;> exact hctx
  have hp : Perp.check (w.pool.extract 32 64) w.domain w.context w.reserves s.action s.asset
      s.branch s.priceE6 s.confE6 s.slot w.left.note w.right.note w.out0 w.out1 = true := by
    rcases (show s.action = 11 ∨ s.action = 12 ∨ s.action = 13 ∨ s.action = 14 by omega) with h | h | h | h <;> {
      unfold Witness.predicate at hpred
      rw [h] at hpred ⊢
      exact band_r hpred
    }
  have noProp : s.action ≠ ACT_PROP_AMM := by unfold ACT_PROP_AMM; omega
  exact ⟨hres', hctx', by simpa [Witness.out0Domain, noProp] using hc0, hp⟩

private theorem map_replace_key_fst (xs : List (ByteArray × Perp.Position))
    (target : ByteArray) (q : Perp.Position) :
    (xs.map (fun e => if e.1 == target then (target, q) else e)).map Prod.fst = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨?_, ih⟩
    by_cases h : (a.1 == target) = true
    · rw [ite_eq_left h]; exact (beq_iff_eq.mp h).symm
    · rw [ite_eq_right h]

private theorem nodup_lookup_unique {xs : List (ByteArray × Perp.Position)}
    {target : ByteArray} {p : Perp.Position}
    (hnd : (xs.map Prod.fst).Nodup) (hmem : (target, p) ∈ xs) :
    ∀ a ∈ xs, a.1 = target → a.2 = p := by
  induction xs with
  | nil => cases hmem
  | cons b bs ih =>
    obtain ⟨hb_fresh, hbs_nd⟩ := List.nodup_cons.mp hnd
    intro a ha ha_id
    rcases List.mem_cons.mp ha with rfl | ha_bs
    · rcases List.mem_cons.mp hmem with hbp | hp_bs
      · exact (Prod.mk.inj hbp).2.symm
      · exfalso; exact hb_fresh (List.mem_map.mpr ⟨(target, p), hp_bs, ha_id.symm⟩)
    · rcases List.mem_cons.mp hmem with hbp | hp_bs
      · exfalso
        have hb_id : b.1 = target := (congrArg Prod.fst hbp).symm
        exact hb_fresh (List.mem_map.mpr ⟨a, ha_bs, ha_id.trans hb_id.symm⟩)
      · exact ih hbs_nd hp_bs a ha_bs ha_id

private theorem remove_lease_claim_sum (xs : List (ByteArray × Perp.Position))
    (target : ByteArray) (p : Perp.Position)
    (hnd : (xs.map Prod.fst).Nodup) (hmem : (target, p) ∈ xs) :
    totalLeaseClaims ((xs.filter fun e => e.1 != target).map fun (k, pos) => (leaseKeyNat k, pos)) + p.claim =
    totalLeaseClaims (xs.map fun (k, pos) => (leaseKeyNat k, pos)) := by
  induction xs with
  | nil => cases hmem
  | cons a as ih =>
    obtain ⟨hf, ht⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hmem with rfl | hm_as
    · have hkeep : as.filter (fun e => e.1 != target) = as := by
        apply List.filter_eq_self.mpr
        intro b hb
        exact bne_iff_ne.mpr fun h => hf (List.mem_map.mpr ⟨b, hb, h⟩)
      simp [hkeep, totalLeaseClaims, Nat.add_comm]
    · have hne : (a.1 != target) = true :=
        bne_iff_ne.mpr fun h => hf (List.mem_map.mpr ⟨(target, p), hm_as, h.symm⟩)
      have hskip : (a :: as).filter (fun e => e.1 != target) = a :: as.filter (fun e => e.1 != target) := by
        simp [List.filter, hne]
      rw [hskip]
      have step_sum := ih ht hm_as
      simp only [totalLeaseClaims, List.map_cons, List.sum_cons] at step_sum ⊢
      omega

private theorem matches_note_cm {p : Perp.Position} {id d : ByteArray} {n : Note}
    (hm : p.matches id n = true) :
    n.cm d = (p.note id).cm d := by
  unfold Perp.Position.matches at hm
  have m4 := band_l hm
  have m3 := band_l m4; have hsalt := beq_iff_eq.mp (band_r m4)
  have m2 := band_l m3; have hpk := beq_iff_eq.mp (band_r m3)
  have m1 := band_l m2
  have ha := beq_iff_eq.mp (band_l m1); have hv := beq_iff_eq.mp (band_r m1)
  unfold Note.cm Perp.Position.note
  rw [ha, hv, hpk, hsalt]

private theorem perp_market_link_sound {pool : ByteArray} {st : OnChainPerpState}
    {s : SpliffStatement} {w : Witness} {m n : Perp.PerpMarketState}
    (opened : PerpOpenedState pool st)
    (hm_can : CanonicalPerpMarket m)
    (hn_can : CanonicalPerpMarket n)
    (hm_mem : Perp.stateMessage (pool.extract 32 64) m ∈ perpStepPreimages pool w)
    (hprior : w.context.extract 32 64 = st.marketCommit)
    (hmkt : Perp.marketOK (pool.extract 32 64) w.context s.action s.slot m n = true) :
    Collision (opened.preimages ++ perpStepPreimages pool w)
              (opened.preimages ++ perpStepPreimages pool w) ∨
    (m = opened.market ∧ CanonicalPerpMarket n ∧ n.reservedCap ≤ n.lpTotal ∧
     w.context.extract 64 96 ≠ zero32 ∧
     w.context.extract 64 96 = Perp.perpStateCommit (pool.extract 32 64) n) := by
  unfold Perp.marketOK at hmkt
  have k1 := band_l hmkt
  have hbranch := band_r hmkt
  have k2 := band_l k1; have hafter_eq := beq_iff_eq.mp (band_r k1)
  have k3 := band_l k2
  have hafter_nz := bne_iff_ne.mp (band_r k3)
  have hn_cap := of_decide_eq_true (band_r (band_l (band_l (band_l (band_l k3)))))
  rcases opened.market_bind with ⟨hz, hgen⟩ | ⟨hnz, hcomm⟩
  · have hzt : (w.context.extract 32 64 == zero32) = true := beq_iff_eq.mpr (hprior.trans hz)
    rw [ite_eq_left hzt] at hbranch
    have henc : m.encode = Perp.genesis.encode := beq_iff_eq.mp (band_r (band_l (band_l hbranch)))
    exact .inr ⟨(perpMarket_encode_inj hm_can perpMarket_genesis_canonical henc).trans hgen.symm,
      hn_can, hn_cap, hafter_nz, hafter_eq⟩
  · have hzf : (w.context.extract 32 64 == zero32) = false :=
      beq_false_of_ne (fun h => hnz (hprior.symm.trans h))
    rw [ite_bool_false hzf] at hbranch
    have hpr_eq : w.context.extract 32 64 = Perp.perpStateCommit (pool.extract 32 64) m :=
      beq_iff_eq.mp (band_r (band_l (band_l hbranch)))
    have hm_comm : Perp.perpStateCommit (pool.extract 32 64) m =
        Perp.perpStateCommit (pool.extract 32 64) opened.market :=
      hpr_eq.symm.trans (hprior.trans hcomm)
    rcases perpState_commit_unique_or_located_collision hm_can opened.market_can hm_comm with heq | hcol
    · exact .inr ⟨heq, hn_can, hn_cap, hafter_nz, hafter_eq⟩
    · exact .inl (collision_singleton_subset
        (List.mem_append_right _ hm_mem)
        (List.mem_append_left _ opened.market_pre) hcol)

private theorem perp_open_step_sound {pool : ByteArray} {st : OnChainPerpState}
    {s : SpliffStatement} {w : Witness}
    (opened : PerpOpenedState pool st)
    (act : s.action = ACT_PERP_OPEN)
    (hres_sz : w.reserves.size = 368)
    (hctx_sz : w.context.size = Perp.contextBytes s.action)
    (hcm0 : w.out0.cm (sha256 pool) = s.cm0)
    (hm_eq : Perp.PerpMarketState.read w.reserves 0 = opened.market)
    (hn_can : CanonicalPerpMarket (Perp.PerpMarketState.read w.reserves 80))
    (hn_cap : (Perp.PerpMarketState.read w.reserves 80).reservedCap ≤
              (Perp.PerpMarketState.read w.reserves 80).lpTotal)
    (hafter_nz : w.context.extract 64 96 ≠ zero32)
    (hafter_eq : w.context.extract 64 96 =
      Perp.perpStateCommit (pool.extract 32 64) (Perp.PerpMarketState.read w.reserves 80))
    (hfresh_act : w.context.extract 96 128 ∉ st.activeLeases.map Prod.fst)
    (hfresh_closed : w.context.extract 96 128 ∉ st.closedIds)
    (hpos : Perp.positionOK w.context (sha256 pool) s.action s.branch s.priceE6 s.slot
      (Perp.PerpMarketState.read w.reserves 0) (Perp.PerpMarketState.read w.reserves 80)
      (Perp.Position.read w.reserves 160) (Perp.Position.read w.reserves 264)
      w.left.note w.right.note w.out0 = true) :
    ∃ nextOpened : PerpOpenedState pool
        ⟨w.context.extract 64 96,
         (w.context.extract 96 128, s.cm0, getLE w.context 200 8) :: st.activeLeases,
         st.closedIds⟩,
      nextOpened.market = Perp.PerpMarketState.read w.reserves 80 ∧
      (∀ x ∈ nextOpened.preimages, x ∈ opened.preimages ++ perpStepPreimages pool w) := by
  let d := sha256 pool
  let m := Perp.PerpMarketState.read w.reserves 0
  let n := Perp.PerpMarketState.read w.reserves 80
  let q := Perp.Position.read w.reserves 264
  have hq_can : CanonicalPosition q := position_read_canonical w.reserves 264 (by omega)
  unfold Perp.positionOK at hpos
  have hopen_br := band_r hpos
  have hact_t : (s.action == ACT_PERP_OPEN) = true := beq_iff_eq.mpr act
  rw [ite_eq_left hact_t] at hopen_br
  have hres_add := beq_iff_eq.mp (band_r hopen_br)
  have hwrite := band_r (band_l (band_l hopen_br))
  have hq_mark := band_l (band_l hwrite)
  have hq_match := band_r (band_l hwrite)
  have hq_mat : q.maturitySlot = getLE w.context 200 8 :=
    beq_iff_eq.mp (band_r (band_l hq_mark))
  have hq_cm : (q.note (w.context.extract 96 128)).cm d = s.cm0 :=
    (matches_note_cm (d := d) hq_match).symm.trans hcm0
  have hid_sz : (w.context.extract 96 128).size = 32 := by
    have hlen : w.context.size = 208 := by
      simpa [Perp.contextBytes, act, ACT_PERP_OPEN, ACT_PERP_LP] using hctx_sz
    rw [ByteArray.size_extract]; omega
  have hid_not_in : w.context.extract 96 128 ∉ opened.leases.map Prod.fst := by
    intro hin
    apply hfresh_act
    rw [opened.leases_sync, List.map_map]
    obtain ⟨e, he, he_id⟩ := List.mem_map.mp hin
    exact List.mem_map.mpr ⟨e, he, he_id⟩
  have hnew_leases_sz : ∀ e ∈ (w.context.extract 96 128, q) :: opened.leases,
      e.1.size = 32 ∧ CanonicalPosition e.2 ∧
      posNotePreimage d e.1 e.2 ∈ opened.preimages ++ perpStepPreimages pool w ∧
      e.2.message ∈ opened.preimages ++ perpStepPreimages pool w := by
    intro e he
    rcases List.mem_cons.mp he with rfl | htail
    · exact ⟨hid_sz, hq_can,
        List.mem_append_right _ (mem_perpStep_q_note pool w),
        List.mem_append_right _ (mem_perpStep_q_msg pool w)⟩
    · obtain ⟨s1, s2, s3, s4⟩ := opened.leases_sz e htail
      exact ⟨s1, s2, List.mem_append_left _ s3, List.mem_append_left _ s4⟩
  have hnew_nd : (((w.context.extract 96 128, q) :: opened.leases).map Prod.fst).Nodup :=
    List.nodup_cons.mpr ⟨hid_not_in, opened.leases_nodup⟩
  refine ⟨⟨n, (w.context.extract 96 128, q) :: opened.leases,
    opened.preimages ++ perpStepPreimages pool w,
    hn_can, .inr ⟨hafter_nz, hafter_eq⟩,
    List.mem_append_right _ (mem_perpStep_n pool w),
    hnew_nd,
    fun id hid => by
      rcases List.mem_cons.mp hid with rfl | ht
      · exact hfresh_closed
      · exact opened.leases_disjoint id ht,
    hnew_leases_sz,
    by
      rw [opened.leases_sync, List.map_cons]
      exact congrArg (· :: _) (Prod.ext rfl (Prod.ext hq_cm.symm hq_mat.symm)),
    ?_⟩, rfl, fun _ h => h⟩
  refine ⟨nodup_leaseKeyNat hnew_nd (fun e he => (hnew_leases_sz e he).1), ?_, hn_cap⟩
  have hsum := opened.book_inv.2.1
  simp only [totalLeaseClaims, List.map_cons, List.sum_cons] at hsum ⊢
  dsimp only [m, q] at hm_eq hres_add ⊢
  rw [hres_add, hm_eq, ← hsum, Nat.add_comm]

private theorem perp_consume_pos_sound {pool : ByteArray} {st : OnChainPerpState}
    {s : SpliffStatement} {w : Witness}
    (opened : PerpOpenedState pool st)
    (hres_sz : w.reserves.size = 368)
    (hnot_open : (s.action == ACT_PERP_OPEN) = false)
    (hmem : (w.context.extract 96 128, w.context.extract 128 160, getLE w.context 192 8) ∈ st.activeLeases)
    (hpos : Perp.positionOK w.context (sha256 pool) s.action s.branch s.priceE6 s.slot
      (Perp.PerpMarketState.read w.reserves 0) (Perp.PerpMarketState.read w.reserves 80)
      (Perp.Position.read w.reserves 160) (Perp.Position.read w.reserves 264)
      w.left.note w.right.note w.out0 = true) :
    Collision (opened.preimages ++ perpStepPreimages pool w)
              (opened.preimages ++ perpStepPreimages pool w) ∨
    ((w.context.extract 96 128).size = 32 ∧
     (w.context.extract 96 128, Perp.Position.read w.reserves 160) ∈ opened.leases) := by
  let d := sha256 pool
  let id := w.context.extract 96 128
  let p := Perp.Position.read w.reserves 160
  have hp_can : CanonicalPosition p := position_read_canonical w.reserves 160 (by omega)
  unfold Perp.positionOK at hpos
  have helse := band_r hpos
  rw [ite_bool_false hnot_open] at helse
  have hpre := band_l (band_l helse)
  have hp_match := band_l (band_l (band_l hpre))
  have hcm_eq := beq_iff_eq.mp (band_r (band_l (band_l hpre)))
  have hp_cm : (p.note id).cm d = w.context.extract 128 160 :=
    (matches_note_cm (d := d) hp_match).symm.trans hcm_eq.symm
  rw [opened.leases_sync] at hmem
  obtain ⟨⟨id', posOld⟩, hmem_old, hentry_eq⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at hentry_eq
  obtain ⟨hid_eq, hcm_old, _⟩ := hentry_eq
  subst id'
  obtain ⟨hid_sz, hposOld_can, hpre_note_old, hpre_msg_old⟩ := opened.leases_sz (id, posOld) hmem_old
  have hboth_cm : (p.note id).cm d = (posOld.note id).cm d := hp_cm.trans hcm_old.symm
  rcases position_commit_unique_or_located_collision hp_can hposOld_can hboth_cm with hp_eq | hcol1 | hcol2
  · exact .inr ⟨hid_sz, by dsimp only [id, p] at hp_eq ⊢; rw [hp_eq]; exact hmem_old⟩
  · exact .inl (collision_singleton_subset
      (List.mem_append_right _ (mem_perpStep_p_note pool w))
      (List.mem_append_left _ hpre_note_old) hcol1)
  · exact .inl (collision_singleton_subset
      (List.mem_append_right _ (mem_perpStep_p_msg pool w))
      (List.mem_append_left _ hpre_msg_old) hcol2)

private theorem perp_rollover_step_sound {pool : ByteArray} {st : OnChainPerpState}
    {s : SpliffStatement} {w : Witness}
    (opened : PerpOpenedState pool st)
    (act : s.action = ACT_PERP_SETTLE) (hbranch : s.branch = 1) (hok : checkWitness s w = true)
    (hres_sz : w.reserves.size = 368)
    (hcm0 : w.out0.cm (sha256 pool) = s.cm0)
    (hm_eq : Perp.PerpMarketState.read w.reserves 0 = opened.market)
    (hn_can : CanonicalPerpMarket (Perp.PerpMarketState.read w.reserves 80))
    (hn_cap : (Perp.PerpMarketState.read w.reserves 80).reservedCap ≤
              (Perp.PerpMarketState.read w.reserves 80).lpTotal)
    (hafter_nz : w.context.extract 64 96 ≠ zero32)
    (hafter_eq : w.context.extract 64 96 =
      Perp.perpStateCommit (pool.extract 32 64) (Perp.PerpMarketState.read w.reserves 80))
    (hid_sz : (w.context.extract 96 128).size = 32)
    (hmem_p : (w.context.extract 96 128, Perp.Position.read w.reserves 160) ∈ opened.leases)
    (hpos : Perp.positionOK w.context (sha256 pool) s.action s.branch s.priceE6 s.slot
      (Perp.PerpMarketState.read w.reserves 0) (Perp.PerpMarketState.read w.reserves 80)
      (Perp.Position.read w.reserves 160) (Perp.Position.read w.reserves 264)
      w.left.note w.right.note w.out0 = true) :
    ∃ nextOpened : PerpOpenedState pool
        ⟨w.context.extract 64 96,
         updateActiveLease (w.context.extract 96 128) s.cm0 (getLE w.context 200 8) st.activeLeases,
         st.closedIds⟩,
      nextOpened.market = Perp.PerpMarketState.read w.reserves 80 ∧
      (∀ x ∈ nextOpened.preimages, x ∈ opened.preimages ++ perpStepPreimages pool w) := by
  let d := sha256 pool
  let id := w.context.extract 96 128
  let m := Perp.PerpMarketState.read w.reserves 0
  let n := Perp.PerpMarketState.read w.reserves 80
  let p := Perp.Position.read w.reserves 160
  let q := Perp.Position.read w.reserves 264
  have hq_can : CanonicalPosition q := position_read_canonical w.reserves 264 (by omega)
  have hroll := Perp.witness_rollover hok act hbranch
  have hq_claim : q.claim = p.claim := hroll.1
  have hn_res : n.reservedCap = m.reservedCap := hroll.2.2.1
  unfold Perp.positionOK at hpos
  have helse := band_r hpos
  have hnot_open : (s.action == ACT_PERP_OPEN) = false := by simp [act, ACT_PERP_SETTLE, ACT_PERP_OPEN]
  rw [ite_bool_false hnot_open] at helse
  have hbr_part := band_r helse
  have hbr_t : (s.branch == 1) = true := beq_iff_eq.mpr hbranch
  rw [ite_eq_left hbr_t] at hbr_part
  have hwrite := band_r (band_l (band_l (band_l (band_l (band_l (band_l hbr_part))))))
  have hq_mark := band_l (band_l hwrite)
  have hq_match := band_r (band_l hwrite)
  have hq_mat : q.maturitySlot = getLE w.context 200 8 :=
    beq_iff_eq.mp (band_r (band_l hq_mark))
  have hq_cm : (q.note id).cm d = s.cm0 :=
    (matches_note_cm (d := d) hq_match).symm.trans hcm0
  let newLeases := opened.leases.map fun e => if e.1 == id then (id, q) else e
  have hfst_eq : newLeases.map Prod.fst = opened.leases.map Prod.fst :=
    map_replace_key_fst opened.leases id q
  have hnew_leases_sz : ∀ e ∈ newLeases,
      e.1.size = 32 ∧ CanonicalPosition e.2 ∧
      posNotePreimage d e.1 e.2 ∈ opened.preimages ++ perpStepPreimages pool w ∧
      e.2.message ∈ opened.preimages ++ perpStepPreimages pool w := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    by_cases heq_id : e₀.1 == id
    · simp only [heq_id, ite_true]
      exact ⟨hid_sz, hq_can,
        List.mem_append_right _ (mem_perpStep_q_note pool w),
        List.mem_append_right _ (mem_perpStep_q_msg pool w)⟩
    · simp only [heq_id, Bool.false_eq_true, ite_false]
      obtain ⟨s1, s2, s3, s4⟩ := opened.leases_sz e₀ he₀
      exact ⟨s1, s2, List.mem_append_left _ s3, List.mem_append_left _ s4⟩
  have hnew_nd : (newLeases.map Prod.fst).Nodup := hfst_eq ▸ opened.leases_nodup
  refine ⟨⟨n, newLeases, opened.preimages ++ perpStepPreimages pool w,
    hn_can, .inr ⟨hafter_nz, hafter_eq⟩,
    List.mem_append_right _ (mem_perpStep_n pool w),
    hnew_nd,
    fun k hk => opened.leases_disjoint k (hfst_eq ▸ hk),
    hnew_leases_sz,
    by
      rw [opened.leases_sync]
      unfold updateActiveLease
      dsimp only [newLeases]
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro a _
      dsimp only [Function.comp_apply]
      by_cases h : (a.1 == id) = true
      · rw [ite_eq_left h, ite_eq_left h]
        exact Prod.ext rfl (Prod.ext hq_cm.symm hq_mat.symm)
      · rw [ite_eq_right h, ite_eq_right h],
    ?_⟩, rfl, fun _ h => h⟩
  refine ⟨nodup_leaseKeyNat hnew_nd (fun e he => (hnew_leases_sz e he).1), ?_, hn_cap⟩
  have hsum_same :
      totalLeaseClaims (newLeases.map fun (k, pos) => (leaseKeyNat k, pos)) =
      totalLeaseClaims (opened.leases.map fun (k, pos) => (leaseKeyNat k, pos)) := by
    have hmem_claim := nodup_lookup_unique opened.leases_nodup hmem_p
    dsimp only [newLeases, totalLeaseClaims]
    rw [List.map_map, List.map_map, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    dsimp only [Function.comp_apply]
    by_cases h : (a.1 == id) = true
    · rw [ite_eq_left h]; dsimp only; rw [hq_claim, hmem_claim a ha (beq_iff_eq.mp h)]
    · rw [ite_eq_right h]
  dsimp only [m, n] at hm_eq hn_res ⊢
  rw [hsum_same, opened.book_inv.2.1, ← hm_eq, hn_res]

private theorem perp_close_step_sound {pool : ByteArray} {st : OnChainPerpState}
    {s : SpliffStatement} {w : Witness}
    (opened : PerpOpenedState pool st)
    (act : s.action = ACT_PERP_SETTLE ∨ s.action = ACT_PERP_EXPIRE)
    (hbranch : s.branch = 0) (hok : checkWitness s w = true)
    (hm_eq : Perp.PerpMarketState.read w.reserves 0 = opened.market)
    (hn_can : CanonicalPerpMarket (Perp.PerpMarketState.read w.reserves 80))
    (hn_cap : (Perp.PerpMarketState.read w.reserves 80).reservedCap ≤
              (Perp.PerpMarketState.read w.reserves 80).lpTotal)
    (hafter_nz : w.context.extract 64 96 ≠ zero32)
    (hafter_eq : w.context.extract 64 96 =
      Perp.perpStateCommit (pool.extract 32 64) (Perp.PerpMarketState.read w.reserves 80))
    (hmem_p : (w.context.extract 96 128, Perp.Position.read w.reserves 160) ∈ opened.leases) :
    ∃ nextOpened : PerpOpenedState pool
        ⟨w.context.extract 64 96,
         removeActiveLease (w.context.extract 96 128) st.activeLeases,
         w.context.extract 96 128 :: st.closedIds⟩,
      nextOpened.market = Perp.PerpMarketState.read w.reserves 80 ∧
      (∀ x ∈ nextOpened.preimages, x ∈ opened.preimages ++ perpStepPreimages pool w) := by
  let d := sha256 pool
  let id := w.context.extract 96 128
  let m := Perp.PerpMarketState.read w.reserves 0
  let n := Perp.PerpMarketState.read w.reserves 80
  let p := Perp.Position.read w.reserves 160
  have hcash := Perp.witness_cash_payout hok act hbranch
  have hn_res : n.reservedCap + p.claim = m.reservedCap := hcash.2.2.2.2.2.1
  let remLeases := opened.leases.filter fun e => e.1 != id
  have hrem_nd : (remLeases.map Prod.fst).Nodup :=
    ((List.filter_sublist).map Prod.fst).nodup opened.leases_nodup
  have hrem_sz : ∀ e ∈ remLeases,
      e.1.size = 32 ∧ CanonicalPosition e.2 ∧
      posNotePreimage d e.1 e.2 ∈ opened.preimages ++ perpStepPreimages pool w ∧
      e.2.message ∈ opened.preimages ++ perpStepPreimages pool w := by
    intro e he
    obtain ⟨s1, s2, s3, s4⟩ := opened.leases_sz e (List.mem_filter.mp he).1
    exact ⟨s1, s2, List.mem_append_left _ s3, List.mem_append_left _ s4⟩
  have hrem_claim :
      totalLeaseClaims (remLeases.map fun (k, pos) => (leaseKeyNat k, pos)) + p.claim =
      totalLeaseClaims (opened.leases.map fun (k, pos) => (leaseKeyNat k, pos)) :=
    remove_lease_claim_sum opened.leases id p opened.leases_nodup hmem_p
  refine ⟨⟨n, remLeases, opened.preimages ++ perpStepPreimages pool w,
    hn_can, .inr ⟨hafter_nz, hafter_eq⟩,
    List.mem_append_right _ (mem_perpStep_n pool w),
    hrem_nd,
    fun k hk => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
      obtain ⟨he_in, he_ne⟩ := List.mem_filter.mp he
      intro hbad
      rcases List.mem_cons.mp hbad with hhead | htail
      · exact (bne_iff_ne.mp he_ne) hhead
      · exact opened.leases_disjoint e.1 (List.mem_map.mpr ⟨e, he_in, rfl⟩) htail,
    hrem_sz,
    by
      rw [opened.leases_sync]
      unfold removeActiveLease
      dsimp [remLeases]
      rw [List.filter_map]
      rfl,
    ?_⟩, rfl, fun _ h => h⟩
  refine ⟨nodup_leaseKeyNat hrem_nd (fun e he => (hrem_sz e he).1), ?_, hn_cap⟩
  have hprev_sum : totalLeaseClaims (opened.leases.map fun (k, pos) => (leaseKeyNat k, pos)) =
      opened.market.reservedCap := opened.book_inv.2.1
  have hchain_sum :
      totalLeaseClaims (remLeases.map fun (k, pos) => (leaseKeyNat k, pos)) + p.claim =
      n.reservedCap + p.claim :=
    hrem_claim.trans (hprev_sum.trans
      ((congrArg Perp.PerpMarketState.reservedCap hm_eq.symm).trans hn_res.symm))
  exact Nat.add_right_cancel hchain_sum

private theorem perp_single_step_sound {pool : ByteArray} {st next : OnChainPerpState}
    {s : SpliffStatement} {w : Witness}
    (opened : PerpOpenedState pool st)
    (step : PerpOnChainStep pool st s w next) :
    Collision (opened.preimages ++ perpStepPreimages pool w)
              (opened.preimages ++ perpStepPreimages pool w) ∨
    (Perp.PerpMarketState.read w.reserves 0 = opened.market ∧
     ∃ nextOpened : PerpOpenedState pool next,
       nextOpened.market = Perp.PerpMarketState.read w.reserves 80 ∧
       (∀ x ∈ nextOpened.preimages, x ∈ opened.preimages ++ perpStepPreimages pool w)) := by
  obtain ⟨hok, hpool, hprior, hcases⟩ := step
  have his_act : Perp.isAction s.action = true := by
    rcases hcases with ⟨act, _⟩ | ⟨act, _⟩ | ⟨act, _⟩ | ⟨act, _⟩
    · simp [Perp.isAction, act, ACT_PERP_LP, ACT_PERP_EXPIRE]
    · simp [Perp.isAction, act, ACT_PERP_LP, ACT_PERP_OPEN, ACT_PERP_EXPIRE]
    · simp [Perp.isAction, act, ACT_PERP_LP, ACT_PERP_SETTLE, ACT_PERP_EXPIRE]
    · rcases act with act | act <;>
        simp [Perp.isAction, act, ACT_PERP_LP, ACT_PERP_SETTLE, ACT_PERP_EXPIRE]
  obtain ⟨hres_sz, hctx_sz, hcm0, hchk⟩ := perp_check_extract his_act hok
  have hdom : w.domain = sha256 pool := congrArg sha256 hpool
  have hvlt : w.pool.extract 32 64 = pool.extract 32 64 := congrArg (fun b => b.extract 32 64) hpool
  rw [hvlt, hdom] at hchk
  rw [hdom] at hcm0
  unfold Perp.check at hchk
  have hmkt := band_r (band_l hchk)
  have hbody := band_r hchk
  rcases perp_market_link_sound opened
      (perpMarket_read_canonical w.reserves 0 (by omega))
      (perpMarket_read_canonical w.reserves 80 (by omega))
      (mem_perpStep_m pool w) hprior hmkt with hcol | ⟨hm_eq, hn_can, hn_cap, hafter_nz, hafter_eq⟩
  · exact .inl hcol
  · rcases hcases with ⟨act, rfl⟩ | ⟨act, _, hfresh_act, hfresh_closed, rfl⟩ |
        ⟨act, hbranch, _, hmem, rfl⟩ | ⟨act, hbranch, _, hmem, rfl⟩
    · right
      refine ⟨hm_eq, ?_⟩
      have hact_t : (s.action == ACT_PERP_LP) = true := beq_iff_eq.mpr act
      rw [ite_eq_left hact_t] at hbody
      have hlp := band_r hbody
      unfold Perp.lpOK at hlp
      have hres_eq := beq_iff_eq.mp (band_l (band_l (band_l (band_l (band_l hlp)))))
      refine ⟨⟨Perp.PerpMarketState.read w.reserves 80, opened.leases,
        opened.preimages ++ perpStepPreimages pool w,
        hn_can, .inr ⟨hafter_nz, hafter_eq⟩,
        List.mem_append_right _ (mem_perpStep_n pool w),
        opened.leases_nodup, opened.leases_disjoint,
        fun e he => ⟨(opened.leases_sz e he).1, (opened.leases_sz e he).2.1,
          List.mem_append_left _ (opened.leases_sz e he).2.2.1,
          List.mem_append_left _ (opened.leases_sz e he).2.2.2⟩,
        opened.leases_sync,
        ⟨opened.book_inv.1, opened.book_inv.2.1.trans (hm_eq ▸ hres_eq), hn_cap⟩⟩, rfl, fun _ h => h⟩
    · right
      have hnot_lp : (s.action == ACT_PERP_LP) = false := by simp [act, ACT_PERP_OPEN, ACT_PERP_LP]
      rw [ite_bool_false hnot_lp] at hbody
      exact ⟨hm_eq, perp_open_step_sound opened act hres_sz hctx_sz hcm0 hm_eq hn_can hn_cap
        hafter_nz hafter_eq hfresh_act hfresh_closed (band_r hbody)⟩
    · have hnot_lp : (s.action == ACT_PERP_LP) = false := by simp [act, ACT_PERP_SETTLE, ACT_PERP_LP]
      have hnot_open : (s.action == ACT_PERP_OPEN) = false := by simp [act, ACT_PERP_SETTLE, ACT_PERP_OPEN]
      rw [ite_bool_false hnot_lp] at hbody
      have hpos := band_r hbody
      rcases perp_consume_pos_sound opened hres_sz hnot_open hmem hpos with hcol | ⟨hid_sz, hmem_p⟩
      · exact .inl hcol
      · exact .inr ⟨hm_eq, perp_rollover_step_sound opened act hbranch hok hres_sz hcm0 hm_eq
          hn_can hn_cap hafter_nz hafter_eq hid_sz hmem_p hpos⟩
    · have hnot_lp : (s.action == ACT_PERP_LP) = false := by
        rcases act with act | act <;> simp [act, ACT_PERP_SETTLE, ACT_PERP_EXPIRE, ACT_PERP_LP]
      have hnot_open : (s.action == ACT_PERP_OPEN) = false := by
        rcases act with act | act <;> simp [act, ACT_PERP_SETTLE, ACT_PERP_EXPIRE, ACT_PERP_OPEN]
      rw [ite_bool_false hnot_lp] at hbody
      rcases perp_consume_pos_sound opened hres_sz hnot_open hmem (band_r hbody) with hcol | ⟨_, hmem_p⟩
      · exact .inl hcol
      · exact .inr ⟨hm_eq, perp_close_step_sound opened act hbranch hok hm_eq hn_can hn_cap
          hafter_nz hafter_eq hmem_p⟩

private def genesisPerpOpened (pool : ByteArray) : PerpOpenedState pool genesisOnChainPerp where
  market := Perp.genesis
  leases := []
  preimages := [Perp.stateMessage (pool.extract 32 64) Perp.genesis]
  market_can := perpMarket_genesis_canonical
  market_bind := .inl ⟨rfl, rfl⟩
  market_pre := .head _
  leases_nodup := .nil
  leases_disjoint := fun _ h => nomatch h
  leases_sz := fun _ h => nomatch h
  leases_sync := rfl
  book_inv := ⟨.nil, rfl, Nat.le_refl _⟩

private theorem perp_chain_from_opened {pool : ByteArray}
    (steps : List (SpliffStatement × Witness))
    {st final : OnChainPerpState}
    (opened : PerpOpenedState pool st)
    (chain : ChainedPerpSteps pool st steps final) :
    Collision (opened.preimages ++ steps.flatMap (fun (_, w) => perpStepPreimages pool w))
              (opened.preimages ++ steps.flatMap (fun (_, w) => perpStepPreimages pool w)) ∨
    ∃ finalOpened : PerpOpenedState pool final,
      (steps = [] → finalOpened.market = opened.market) ∧
      (∀ (i : Nat) (hi : i < steps.length),
        (i = 0 → Perp.PerpMarketState.read (steps[i]).2.reserves 0 = opened.market) ∧
        (∀ (hp : 0 < i),
          Perp.PerpMarketState.read (steps[i]).2.reserves 0 =
            Perp.PerpMarketState.read (steps[i - 1]'(by omega)).2.reserves 80)) ∧
      (∀ (hnonempty : 0 < steps.length),
        finalOpened.market =
          Perp.PerpMarketState.read (steps[steps.length - 1]'(by omega)).2.reserves 80) := by
  induction steps generalizing st with
  | nil =>
    subst chain
    exact .inr ⟨opened, And.intro (fun _ => rfl)
      (And.intro (fun i hi => False.elim (Nat.not_lt_zero i hi))
        (fun h => False.elim (Nat.not_lt_zero 0 h)))⟩
  | cons sw rest ih =>
    obtain ⟨s, w⟩ := sw
    obtain ⟨mid, step, tail⟩ := chain
    rcases perp_single_step_sound opened step with hcol | ⟨hm0, nextOpened, hnext_mkt, hnext_sub⟩
    · left
      refine collision_subset ?_ ?_ hcol <;> {
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (by rw [List.flatMap_cons]; exact List.mem_append_left _ h2)
      }
    · rcases ih nextOpened tail with hcol_tail | ⟨finalOpened, hnil_mkt, hchain_idx, hlast⟩
      · left
        refine collision_subset ?_ ?_ hcol_tail <;> {
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · rcases List.mem_append.mp (hnext_sub x h1) with ha | hb
            · exact List.mem_append_left _ ha
            · exact List.mem_append_right _ (by rw [List.flatMap_cons]; exact List.mem_append_left _ hb)
          · exact List.mem_append_right _ (by rw [List.flatMap_cons]; exact List.mem_append_right _ h2)
        }
      · right
        refine ⟨finalOpened, And.intro (fun hnil => False.elim (List.cons_ne_nil _ _ hnil)) (And.intro ?_ ?_)⟩
        · intro i hi
          cases i with
          | zero =>
            exact ⟨fun _ => hm0, fun hp => False.elim (Nat.not_lt_zero 0 hp)⟩
          | succ j =>
            have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
            refine ⟨fun h0 => False.elim (Nat.succ_ne_zero j h0), fun _ => ?_⟩
            cases j with
            | zero =>
              exact ((hchain_idx 0 hj).1 rfl).trans hnext_mkt
            | succ k =>
              exact (hchain_idx (k + 1) hj).2 (Nat.zero_lt_succ k)
        · intro _
          cases rest with
          | nil =>
            exact (hnil_mkt rfl).trans hnext_mkt
          | cons r rs =>
            exact hlast (Nat.zero_lt_succ _)

/-- **Whole-History Commitment-Chained `Perp` Market & Active-Leases Solvency**:
    Across any sequence of `ACT_PERP_LP / OPEN / SETTLE / EXPIRE` steps whose
    on-chain `SPLFPRP1.state` commitment and `SPLFLSE1` `(L_POSITION, L_MATURITY, L_STATUS)`
    records persist across transactions:
    either `steps` exhibits an explicit `Located.Collision` on `SHA-256`, OR
    every step's private old `PerpMarketState` (and consumed `Position`) chains
    identically from the prior committed state, inducing a live `Coalgebra.PerpBook`
    satisfying `Coalgebra.PerpBookInv` (`totalLeaseClaims = market.reservedCap ≤ market.lpTotal`)
    and simultaneous zero-bad-debt coverage across all open traders at arbitrary
    crash/spike prices `marks : Nat → Nat`! -/
theorem chained_perp_market_and_leases_sound
    {pool : ByteArray} {steps : List (SpliffStatement × Witness)} {final : OnChainPerpState}
    (chain : ChainedPerpSteps pool genesisOnChainPerp steps final) :
    Collision (perpHistoryPreimages pool steps) (perpHistoryPreimages pool steps) ∨
    ∃ b : PerpBook,
      PerpBookInv b ∧
      b.leases.length = final.activeLeases.length ∧
      (∀ marks : Nat → Nat,
        massPayout b.market marks b.leases ≤ b.market.reservedCap ∧
        massPayout b.market marks b.leases ≤ b.market.lpTotal) ∧
      (∀ (i : Nat) (hi : i < steps.length),
        (i = 0 → Perp.PerpMarketState.read (steps[i]).2.reserves 0 = Perp.genesis) ∧
        (∀ (hp : 0 < i),
          Perp.PerpMarketState.read (steps[i]).2.reserves 0 =
            Perp.PerpMarketState.read (steps[i - 1]'(by omega)).2.reserves 80)) ∧
      (∀ (hnonempty : 0 < steps.length),
        b.market =
          Perp.PerpMarketState.read (steps[steps.length - 1]'(by omega)).2.reserves 80) := by
  rcases perp_chain_from_opened steps (genesisPerpOpened pool) chain with hcol | ⟨finalOpened, _, hidx, hlast⟩
  · exact .inl hcol
  · right
    have hlen : finalOpened.toBook.leases.length = final.activeLeases.length := by
      dsimp only [PerpOpenedState.toBook]
      rw [finalOpened.leases_sync, List.length_map, List.length_map]
    refine ⟨finalOpened.toBook, And.intro finalOpened.book_inv
      (And.intro hlen (And.intro ?_ (And.intro hidx hlast)))⟩
    intro marks
    have hsolv := perp_simultaneous_crash_spike_mass_payout_solvent
      finalOpened.toBook finalOpened.book_inv marks
    exact ⟨hsolv.1, hsolv.2.1⟩

theorem chained_perp_history_implies_book_solvency
    {pool : ByteArray} {steps : List (SpliffStatement × Witness)} {final : OnChainPerpState}
    (chain : ChainedPerpSteps pool genesisOnChainPerp steps final)
    (noCollision : ¬ Collision (perpHistoryPreimages pool steps) (perpHistoryPreimages pool steps))
    (marks : Nat → Nat) :
    ∃ b : PerpBook,
      PerpBookInv b ∧
      massPayout b.market marks b.leases ≤ b.market.reservedCap ∧
      massPayout b.market marks b.leases ≤ b.market.lpTotal := by
  rcases chained_perp_market_and_leases_sound chain with hcol | ⟨b, hinv, _, hmass, _, _⟩
  · exact False.elim (noCollision hcol)
  · exact ⟨b, hinv, (hmass marks).1, (hmass marks).2⟩


/-! ## 4. Multi-Generation `SPLFORD1` DCA Order Commitment Chaining -/

/-- Public on-chain `SPLFORD1` record fields chained across generations. -/
structure OnChainDcaOrder where
  policyRoot : ByteArray
  escrowCm : ByteArray
  generation : Nat
  lastSlot : Nat
  status : Nat

def initOnChainDcaOrder (s₀ : SpliffStatement) : OnChainDcaOrder :=
  ⟨s₀.policyCommit, s₀.cm1, 0, 0, ORDER_STATUS_ACTIVE⟩

/-- Single fill step on an active `SPLFORD1` order as enforced by
    `Mini.liveOrder` and `Mini.finishOrder`. -/
def DcaOnChainStep (pool : ByteArray) (ord : OnChainDcaOrder)
    (s : SpliffStatement) (w : Witness) (next : OnChainDcaOrder) : Prop :=
  ord.status = ORDER_STATUS_ACTIVE ∧
  (s.action = ACT_FILL_ORDER ∨ s.action = ACT_CROSS_PAIR) ∧
  checkWitness s w = true ∧
  w.pool = pool ∧
  s.policyCommit = ord.policyRoot ∧
  w.context.extract 32 64 = ord.escrowCm ∧
  getLE w.context 64 8 = ord.generation ∧
  getLE w.context 72 8 = ord.lastSlot ∧
  next = ⟨ord.policyRoot,
          if s.branch == 128 then s.cm1 else ord.escrowCm,
          ord.generation + 1,
          s.slot,
          if s.branch == 128 then ORDER_STATUS_ACTIVE else ORDER_STATUS_SMASHED⟩

def ChainedDcaFills (pool : ByteArray) :
    OnChainDcaOrder → List (SpliffStatement × Witness) → OnChainDcaOrder → Prop
  | ord, [], final => ord = final
  | ord, (s, w) :: rest, final =>
      ∃ mid, DcaOnChainStep pool ord s w mid ∧ ChainedDcaFills pool mid rest final

def dcaStepPreimages (pool : ByteArray) (w : Witness) : List ByteArray :=
  let d := sha256 pool
  [termsPreimage w.terms w.opening, notePreimage d w.left.note, notePreimage d w.out1]

private theorem mem_dcaStep_terms (pool : ByteArray) (w : Witness) :
    termsPreimage w.terms w.opening ∈ dcaStepPreimages pool w := .head _
private theorem mem_dcaStep_left (pool : ByteArray) (w : Witness) :
    notePreimage (sha256 pool) w.left.note ∈ dcaStepPreimages pool w := .tail _ (.head _)
private theorem mem_dcaStep_out1 (pool : ByteArray) (w : Witness) :
    notePreimage (sha256 pool) w.out1 ∈ dcaStepPreimages pool w := .tail _ (.tail _ (.head _))

def dcaHistoryPreimages (pool : ByteArray) (w₀ : Witness)
    (fills : List (SpliffStatement × Witness)) : List ByteArray :=
  dcaStepPreimages pool w₀ ++ fills.flatMap fun (_, w) => dcaStepPreimages pool w

private theorem extract_order_create {s₀ : SpliffStatement} {w₀ : Witness}
    (hcreate : s₀.action = ACT_CREATE_ORDER) (has₀ : s₀.asset = 0)
    (hkind : w₀.terms.kind = 2) (hok₀ : checkWitness s₀ w₀ = true) :
    w₀.terms.valid = true ∧ w₀.opening.size = 32 ∧
    s₀.policyCommit = w₀.terms.commit w₀.opening ∧
    CanonicalNote w₀.out1 ∧ w₀.out1.cm w₀.domain = s₀.cm1 ∧
    w₀.out1.asset = 0 ∧ w₀.out1.value = w₀.terms.locked ∧
    0 < w₀.terms.slice ∧ w₀.terms.slice < w₀.terms.locked ∧
    w₀.terms.locked % w₀.terms.slice = 0 ∧
    0 < w₀.terms.interval ∧ 0 < w₀.terms.minOut := by
  unfold checkWitness at hok₀
  have hleft := band_l hok₀; have hpred := band_r hok₀
  have hout1_cm := beq_iff_eq.mp (band_r hleft)
  have hout1_v := band_r (band_l (band_l (band_l (band_l hleft))))
  have hopen_sz := beq_iff_eq.mp (band_r (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l hleft))))))))))
  have hout1_can := Note.valid_canonical hout1_v
  unfold Witness.predicate at hpred
  rw [hcreate] at hpred
  dsimp only [ACT_CREATE_ORDER] at hpred
  have p1 := band_l hpred
  have p2 := band_l p1; have hout1_val := beq_iff_eq.mp (band_r p1)
  have hord := band_l p2; have hout1_as := beq_iff_eq.mp (band_r p2)
  have ht_val := band_l hord; have hpol := beq_iff_eq.mp (band_r hord)
  have tv := ht_val
  unfold Terms.valid at tv
  have hdca := band_r tv
  have hkt : (w₀.terms.kind == 2) = true := beq_iff_eq.mpr hkind
  rw [ite_eq_left hkt] at hdca
  have d2 := band_l hdca; have hint_pos := of_decide_eq_true (band_r hdca)
  have d1 := band_l d2; have hmod0 := beq_iff_eq.mp (band_r d2)
  have hslice_pos := of_decide_eq_true (band_l d1)
  have hslice_lt := of_decide_eq_true (band_r d1)
  have hmin_pos := of_decide_eq_true (band_r (band_l (band_l (band_l (band_l (band_l (band_l (band_l tv))))))))
  exact ⟨ht_val, hopen_sz, hpol, hout1_can, hout1_cm, hout1_as.trans has₀, hout1_val,
    hslice_pos, hslice_lt, hmod0, hint_pos, hmin_pos⟩

private theorem extract_fill_step {s : SpliffStatement} {w : Witness}
    (hact : s.action = ACT_FILL_ORDER ∨ s.action = ACT_CROSS_PAIR)
    (hok : checkWitness s w = true) :
    w.terms.valid = true ∧ w.opening.size = 32 ∧
    s.policyCommit = w.terms.commit w.opening ∧
    CanonicalNote w.left.note ∧ CanonicalNote w.out1 ∧
    w.out1.cm w.domain = s.cm1 ∧
    w.context.extract 32 64 = w.left.note.cm w.domain ∧
    w.orderState = true ∧
    w.left.note.asset = s.asset ∧
    w.out0.pk = w.terms.inbox ∧ w.out0.asset = 1 - s.asset ∧
    w.out0.value = w.received ∧ w.out1.asset = s.asset ∧
    w.out1.value + w.sold = w.left.note.value ∧
    (s.asset = 0 →
      w.terms.eligible s.branch s.priceE6 s.confE6 s.slot w.earliest
        w.left.note.value w.sold w.received w.scaleA w.scaleB = true) := by
  unfold checkWitness at hok
  have hleft := band_l hok; have hpred := band_r hok
  have hout1_cm := beq_iff_eq.mp (band_r hleft)
  have hout1_v := band_r (band_l (band_l (band_l (band_l hleft))))
  have hleft_sp := band_r (band_l (band_l (band_l (band_l (band_l (band_l (band_l hleft)))))))
  have hopen_sz := beq_iff_eq.mp (band_r (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l (band_l hleft))))))))))
  unfold Spend.valid at hleft_sp
  have hln_can := Note.valid_canonical (band_l (band_l (band_l (band_l (band_l (band_l hleft_sp))))))
  have hout1_can := Note.valid_canonical hout1_v
  have hfill_core :
      (w.left.note.asset == s.asset && w.right.note.value == 0) &&
      (w.orderState && w.context.extract 32 64 == w.left.note.cm w.domain) &&
      (w.terms.valid && s.policyCommit == w.terms.commit w.opening) &&
      s.asset ≤ 1 && w.out0.pk == w.terms.inbox &&
      w.out0.asset == 1 - s.asset && w.out0.value == w.received &&
      w.out1.asset == s.asset && w.out1.value + w.sold == w.left.note.value &&
      (if s.asset == 0 then
         w.terms.eligible s.branch s.priceE6 s.confE6 s.slot w.earliest
           w.left.note.value w.sold w.received w.scaleA w.scaleB
       else
         w.terms.permits (s.branch % 128) s.priceE6 s.confE6 s.slot && w.earliest ≤ s.slot &&
         w.received ≥ w.terms.minOut && w.sold == w.left.note.value &&
         w.left.note.value == w.terms.locked && s.branch ≤ 1 &&
         w.sold * w.scaleB * 1000000 * (10000 - w.terms.slipBps) ≤ w.received * w.scaleA * s.priceE6 * 10000) := by
    rcases hact with h5 | h7
    · unfold Witness.predicate at hpred
      rw [h5] at hpred; dsimp only [ACT_FILL_ORDER] at hpred
      exact band_l (band_l hpred)
    · unfold Witness.predicate at hpred
      rw [h7] at hpred; dsimp only [ACT_CROSS_PAIR] at hpred
      exact band_l (band_l (band_l hpred))
  have f9 := band_l hfill_core; have helig := band_r hfill_core
  have f8 := band_l f9; have hrem := beq_iff_eq.mp (band_r f9)
  have f7 := band_l f8; have ho1_as := beq_iff_eq.mp (band_r f8)
  have f6 := band_l f7; have ho0_val := beq_iff_eq.mp (band_r f7)
  have f5 := band_l f6; have ho0_as := beq_iff_eq.mp (band_r f6)
  have f4 := band_l f5; have hpk := beq_iff_eq.mp (band_r f5)
  have f3 := band_l f4
  have f2 := band_l f3; have hord := band_r f3
  have hprim := band_l f2; have hesc := band_r f2
  refine ⟨band_l hord, hopen_sz, beq_iff_eq.mp (band_r hord), hln_can, hout1_can, hout1_cm,
    beq_iff_eq.mp (band_r hesc), band_l hesc, beq_iff_eq.mp (band_l hprim),
    hpk, ho0_as, ho0_val, ho1_as, hrem, fun ha0 => ?_⟩
  have hat : (s.asset == 0) = true := beq_iff_eq.mpr ha0
  rwa [ite_eq_left hat] at helig

private theorem dca_single_fill_sound
    {pool : ByteArray} {t : Terms} {open₀ : ByteArray}
    (ht_can : CanonicalTerms t) (hopen₀ : open₀.size = 32)
    (hkind : t.kind = 2) (hslice_pos : 0 < t.slice)
    {K : Nat} (hlocked : t.locked = K * t.slice)
    {ord mid : OnChainDcaOrder} {escrowNote : Note}
    (hesc_can : CanonicalNote escrowNote)
    (hpol_root : ord.policyRoot = t.commit open₀)
    (hesc_cm : ord.status = ORDER_STATUS_ACTIVE → ord.escrowCm = escrowNote.cm (sha256 pool))
    (hesc_as : ord.status = ORDER_STATUS_ACTIVE → escrowNote.asset = 0)
    (hesc_val : ord.status = ORDER_STATUS_ACTIVE → ord.generation * t.slice + escrowNote.value = t.locked)
    {pre : List ByteArray}
    (hpre_terms : termsPreimage t open₀ ∈ pre)
    (hpre_esc : ord.status = ORDER_STATUS_ACTIVE → notePreimage (sha256 pool) escrowNote ∈ pre)
    {s : SpliffStatement} {w : Witness}
    (step : DcaOnChainStep pool ord s w mid) :
    Collision (pre ++ dcaStepPreimages pool w) (pre ++ dcaStepPreimages pool w) ∨
    (w.terms = t ∧ w.opening = open₀ ∧
     s.asset = 0 ∧ w.sold = t.slice ∧
     w.out0.pk = t.inbox ∧ w.out0.asset = 1 ∧ t.minOut ≤ w.out0.value ∧
     s.slot ≤ t.expiry ∧
     ord.generation * t.slice + w.left.note.value = t.locked ∧
     (ord.generation + 1) * t.slice + w.out1.value = t.locked ∧
     (0 < ord.generation → ord.lastSlot + t.interval ≤ s.slot) ∧
     CanonicalNote w.out1 ∧ mid.policyRoot = t.commit open₀ ∧
     mid.generation = ord.generation + 1 ∧ mid.lastSlot = s.slot ∧
     mid.generation ≤ K ∧
     ((mid.status = ORDER_STATUS_ACTIVE ∧ mid.generation < K ∧
       mid.escrowCm = w.out1.cm (sha256 pool) ∧ w.out1.asset = 0 ∧ 0 < w.out1.value) ∨
      (mid.status = ORDER_STATUS_SMASHED ∧ mid.generation = K))) := by
  obtain ⟨hactive, hact, hok, hpool, hpol, hescrow, hgen, hlast, hmid⟩ := step
  obtain ⟨ht_w_val, hopen_w_sz, hpol_w, hln_can, ho1_can, ho1_cm_raw, hctx_esc_raw,
          hord_st, hln_as, ho0_pk, ho0_as, ho0_val, ho1_as, hrem, helig_fn⟩ :=
    extract_fill_step hact hok
  have hdom_eq : w.domain = sha256 pool := congrArg sha256 hpool
  have ho1_cm : w.out1.cm (sha256 pool) = s.cm1 := hdom_eq ▸ ho1_cm_raw
  have hctx_esc : w.context.extract 32 64 = w.left.note.cm (sha256 pool) := hdom_eq ▸ hctx_esc_raw
  have ht_commit_eq : w.terms.commit w.opening = t.commit open₀ :=
    hpol_w.symm.trans (hpol.trans hpol_root)
  rcases terms_commit_unique_or_located_collision
      (Terms.valid_canonical ht_w_val) ht_can hopen_w_sz hopen₀ ht_commit_eq with ⟨ht_eq, hopen_eq⟩ | hcol_t
  · have hln_cm_eq : w.left.note.cm (sha256 pool) = escrowNote.cm (sha256 pool) :=
      hctx_esc.symm.trans (hescrow.trans (hesc_cm hactive))
    rcases note_commit_unique_or_located_collision hln_can hesc_can hln_cm_eq with hln_eq | hcol_n
    · right
      have has0 : s.asset = 0 := hln_as.symm.trans (hln_eq ▸ hesc_as hactive)
      have helig := helig_fn has0
      rw [ht_eq] at helig
      unfold Terms.eligible at helig
      have e4 := band_l helig; have hdca := band_r helig
      have hkt : (t.kind == 2) = true := beq_iff_eq.mpr hkind
      rw [ite_eq_left hkt] at hdca
      have e3 := band_l (band_l e4)
      have e2 := band_l e3; have hmin_out := of_decide_eq_true (band_r e3)
      have hperm := band_l e2; have hearliest := of_decide_eq_true (band_r e2)
      have hexp : s.slot ≤ t.expiry := by
        unfold Terms.permits at hperm
        exact of_decide_eq_true (band_r (band_l (band_l hperm)))
      have hsold_le_bef := of_decide_eq_true (band_r (band_l hdca))
      have hsold_eq := beq_iff_eq.mp (band_l (band_l (band_l hdca)))
      have hbr_split := band_r hdca
      have hbef_cons : ord.generation * t.slice + w.left.note.value = t.locked := by
        rw [hln_eq]; exact hesc_val hactive
      have htiming0 : 0 < ord.generation → ord.lastSlot + t.interval ≤ s.slot := by
        intro hg_pos
        unfold Witness.orderState at hord_st
        have hod := band_r hord_st
        rw [ht_eq, ite_eq_left hkt] at hod
        have hgt := band_r hod
        rw [hgen, hlast] at hgt
        have hnz : (ord.generation == 0) = false := beq_false_of_ne (Nat.ne_of_gt hg_pos)
        rw [ite_bool_false hnz] at hgt
        exact Nat.le_trans (of_decide_eq_true hgt) hearliest
      have hafter_cons : (ord.generation + 1) * t.slice + w.out1.value = t.locked := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      subst hmid
      refine ⟨ht_eq, hopen_eq, has0, hsold_eq, ho0_pk.trans (congrArg Terms.inbox ht_eq),
        ho0_as.trans (by rw [has0]), ho0_val ▸ hmin_out, hexp, hbef_cons, hafter_cons,
        htiming0, ho1_can, hpol_root, rfl, rfl, ?_, ?_⟩
      · rw [hlocked] at hafter_cons
        have : (ord.generation + 1) * t.slice ≤ K * t.slice := by omega
        exact Nat.le_of_mul_le_mul_right this hslice_pos
      · by_cases hmore : t.slice < w.left.note.value
        · rw [hsold_eq, ite_eq_left hmore] at hbr_split
          have hbr128 : (s.branch == 128) = true := band_l hbr_split
          have hnext_lt_K : ord.generation + 1 < K := by
            rw [hlocked] at hbef_cons
            have : (ord.generation + 1) * t.slice < K * t.slice := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            exact Nat.lt_of_mul_lt_mul_right this
          left
          dsimp only
          rw [ite_eq_left hbr128, ite_eq_left hbr128]
          exact ⟨rfl, hnext_lt_K, ho1_cm.symm, ho1_as.trans has0, by omega⟩
        · rw [hsold_eq, ite_eq_right hmore] at hbr_split
          have hbr0 : s.branch = 0 := beq_iff_eq.mp hbr_split
          have hbr_f : (s.branch == 128) = false := by rw [hbr0]; decide
          have hbef_eq : w.left.note.value = t.slice := by omega
          have hnext_eq_K : ord.generation + 1 = K := by
            rw [hlocked, hbef_eq] at hbef_cons
            have : (ord.generation + 1) * t.slice = K * t.slice := by
              rw [Nat.add_mul, Nat.one_mul]; exact hbef_cons
            exact Nat.eq_of_mul_eq_mul_right hslice_pos this
          right
          dsimp only
          rw [ite_bool_false hbr_f]
          exact ⟨rfl, hnext_eq_K⟩
    · exact .inl (collision_singleton_subset
        (List.mem_append_right _ (mem_dcaStep_left pool w))
        (List.mem_append_left _ (hpre_esc hactive)) hcol_n)
  · exact .inl (collision_singleton_subset
      (List.mem_append_right _ (mem_dcaStep_terms pool w))
      (List.mem_append_left _ hpre_terms) hcol_t)

private def DcaFillRow (t : Terms) (open₀ : ByteArray) (ordGen ordLastSlot : Nat)
    (fills : List (SpliffStatement × Witness)) (i : Nat) (hi : i < fills.length) : Prop :=
  let sw := fills[i]
  let g := ordGen + i
  sw.2.terms = t ∧ sw.2.opening = open₀ ∧
  sw.1.asset = 0 ∧ sw.2.sold = t.slice ∧
  sw.2.out0.pk = t.inbox ∧ sw.2.out0.asset = 1 ∧ t.minOut ≤ sw.2.out0.value ∧
  sw.1.slot ≤ t.expiry ∧
  g * t.slice + sw.2.left.note.value = t.locked ∧
  (g + 1) * t.slice + sw.2.out1.value = t.locked ∧
  (0 < g → i = 0 → ordLastSlot + t.interval ≤ sw.1.slot) ∧
  (∀ (hp : 0 < i), (fills[i - 1]'(by omega)).1.slot + t.interval ≤ sw.1.slot)

private theorem dca_row_cons {t : Terms} {open₀ : ByteArray} {ordGen ordLastSlot : Nat}
    {s : SpliffStatement} {w : Witness} {rest : List (SpliffStatement × Witness)}
    (ht_eq : w.terms = t) (hopen_eq : w.opening = open₀)
    (has0 : s.asset = 0) (hsold_eq : w.sold = t.slice)
    (ho0_pk : w.out0.pk = t.inbox) (ho0_as : w.out0.asset = 1) (hmin_out : t.minOut ≤ w.out0.value)
    (hexp : s.slot ≤ t.expiry)
    (hbef_cons : ordGen * t.slice + w.left.note.value = t.locked)
    (hafter_cons : (ordGen + 1) * t.slice + w.out1.value = t.locked)
    (htiming0 : 0 < ordGen → ordLastSlot + t.interval ≤ s.slot)
    (hsteps : ∀ (j : Nat) (hj : j < rest.length),
      DcaFillRow t open₀ (ordGen + 1) s.slot rest j hj) :
    ∀ (i : Nat) (hi : i < ((s, w) :: rest).length),
      DcaFillRow t open₀ ordGen ordLastSlot ((s, w) :: rest) i hi := by
  intro i hi
  cases i with
  | zero =>
    unfold DcaFillRow
    dsimp only [List.getElem_cons_zero]
    rw [Nat.add_zero]
    exact ⟨ht_eq, hopen_eq, has0, hsold_eq, ho0_pk, ho0_as, hmin_out, hexp,
      hbef_cons, hafter_cons, fun hg _ => htiming0 hg,
      fun hp => False.elim (Nat.not_lt_zero 0 hp)⟩
  | succ j =>
    have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
    have hsj := hsteps j hj
    unfold DcaFillRow at hsj ⊢
    dsimp only [List.getElem_cons_succ] at hsj ⊢
    rw [show ordGen + (j + 1) = (ordGen + 1) + j by omega]
    refine ⟨hsj.1, hsj.2.1, hsj.2.2.1, hsj.2.2.2.1, hsj.2.2.2.2.1,
      hsj.2.2.2.2.2.1, hsj.2.2.2.2.2.2.1, hsj.2.2.2.2.2.2.2.1,
      hsj.2.2.2.2.2.2.2.2.1, hsj.2.2.2.2.2.2.2.2.2.1,
      And.intro (fun _ h0 => False.elim (Nat.succ_ne_zero j h0)) ?_⟩
    intro _
    cases j with
    | zero => exact hsj.2.2.2.2.2.2.2.2.2.2.1 (Nat.zero_lt_succ _) rfl
    | succ k => exact hsj.2.2.2.2.2.2.2.2.2.2.2 (Nat.zero_lt_succ k)

private theorem dca_chain_induction
    {pool : ByteArray} {t : Terms} {open₀ : ByteArray}
    (ht_can : CanonicalTerms t) (hopen₀ : open₀.size = 32)
    (hkind : t.kind = 2) (hslice_pos : 0 < t.slice)
    {K : Nat} (hlocked : t.locked = K * t.slice)
    (fills : List (SpliffStatement × Witness))
    {ord final : OnChainDcaOrder} {escrowNote : Note}
    (hesc_can : CanonicalNote escrowNote)
    (hpol_root : ord.policyRoot = t.commit open₀)
    (hesc_cm : ord.status = ORDER_STATUS_ACTIVE → ord.escrowCm = escrowNote.cm (sha256 pool))
    (hesc_as : ord.status = ORDER_STATUS_ACTIVE → escrowNote.asset = 0)
    (hesc_val : ord.status = ORDER_STATUS_ACTIVE → ord.generation * t.slice + escrowNote.value = t.locked)
    (hgen_le : ord.generation ≤ K)
    (hstatus_dich : (ord.status = ORDER_STATUS_ACTIVE ∧ ord.generation < K) ∨
                    (ord.status = ORDER_STATUS_SMASHED ∧ ord.generation = K))
    {pre : List ByteArray}
    (hpre_terms : termsPreimage t open₀ ∈ pre)
    (hpre_esc : ord.status = ORDER_STATUS_ACTIVE → notePreimage (sha256 pool) escrowNote ∈ pre)
    (chain : ChainedDcaFills pool ord fills final) :
    Collision (pre ++ fills.flatMap (fun (_, w) => dcaStepPreimages pool w))
              (pre ++ fills.flatMap (fun (_, w) => dcaStepPreimages pool w)) ∨
    (final.generation = ord.generation + fills.length ∧
     final.generation ≤ K ∧
     ((final.status = ORDER_STATUS_ACTIVE ∧ final.generation < K) ∨
      (final.status = ORDER_STATUS_SMASHED ∧ final.generation = K)) ∧
     ∀ (i : Nat) (hi : i < fills.length),
       DcaFillRow t open₀ ord.generation ord.lastSlot fills i hi) := by
  induction fills generalizing ord escrowNote pre with
  | nil =>
    subst chain
    exact .inr ⟨by simp, hgen_le, hstatus_dich, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | cons sw rest ih =>
    obtain ⟨s, w⟩ := sw
    obtain ⟨mid, step, tail⟩ := chain
    rcases dca_single_fill_sound ht_can hopen₀ hkind hslice_pos hlocked
        hesc_can hpol_root hesc_cm hesc_as hesc_val hpre_terms hpre_esc step with hcol | hstep
    · left
      rw [List.flatMap_cons, ← List.append_assoc]
      exact collision_subset (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_left _ h) hcol
    · obtain ⟨ht_eq, hopen_eq, has0, hsold_eq, ho0_pk, ho0_as, hmin_out, hexp,
              hbef_cons, hafter_cons, htiming0, ho1_can, hmid_pol, hmid_gen,
              hmid_last, hmid_le, hmid_dich⟩ := hstep
      have hsmashed_ne_active : ORDER_STATUS_SMASHED ≠ ORDER_STATUS_ACTIVE := by decide
      rcases hmid_dich with ⟨hm_act, hm_lt, hm_esc, ho1_as, _⟩ | ⟨hm_sm, hm_eq_K⟩
      · rcases ih ho1_can hmid_pol
            (fun _ => hm_esc) (fun _ => ho1_as) (fun _ => hmid_gen ▸ hafter_cons)
            hmid_le (.inl ⟨hm_act, hm_lt⟩)
            (List.mem_append_left _ hpre_terms)
            (fun _ => List.mem_append_right _ (mem_dcaStep_out1 pool w))
            tail with hcol_tail | ⟨hfin_gen, hfin_le, hfin_dich, hsteps⟩
        · left
          rw [List.flatMap_cons, ← List.append_assoc]
          exact hcol_tail
        · right
          refine ⟨by simp [List.length_cons, hmid_gen] at *; omega, hfin_le, hfin_dich,
            dca_row_cons ht_eq hopen_eq has0 hsold_eq ho0_pk ho0_as hmin_out hexp
              hbef_cons hafter_cons htiming0 (fun j hj => ?_)⟩
          have hsj := hsteps j hj
          rwa [hmid_gen, hmid_last] at hsj
      · cases rest with
        | nil =>
          subst tail
          exact .inr ⟨by simp [hmid_gen], hmid_le, .inr ⟨hm_sm, hm_eq_K⟩,
            dca_row_cons ht_eq hopen_eq has0 hsold_eq ho0_pk ho0_as hmin_out hexp
              hbef_cons hafter_cons htiming0 (fun j hj => False.elim (Nat.not_lt_zero j hj))⟩
        | cons sw2 rest2 =>
          obtain ⟨_, step2, _⟩ := tail
          exact False.elim (hsmashed_ne_active (hm_sm ▸ step2.1))

private theorem sum_const_slices {α : Type} (xs : List α) (c : Nat) (f : α → Nat)
    (hf : ∀ (i : Nat) (hi : i < xs.length), f xs[i] = c) :
    (xs.map f).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h0 : f x = c := hf 0 (Nat.zero_lt_succ _)
    have htail : (xs.map f).sum = xs.length * c :=
      ih fun i hi => hf (i + 1) (Nat.succ_lt_succ hi)
    rw [h0, htail, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem sum_ge_slices {α : Type} (xs : List α) (c : Nat) (f : α → Nat)
    (hf : ∀ (i : Nat) (hi : i < xs.length), c ≤ f xs[i]) :
    xs.length * c ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h0 : c ≤ f x := hf 0 (Nat.zero_lt_succ _)
    have htail : xs.length * c ≤ (xs.map f).sum :=
      ih fun i hi => hf (i + 1) (Nat.succ_lt_succ hi)
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (xs.length * c) c]
    exact Nat.add_le_add h0 htail

/-- **Whole-History Commitment-Chained `SPLFORD1` DCA Order Schedule Soundness**:
    For any `ACT_CREATE_ORDER` DCA order (`w₀.terms.kind = 2`, `s₀.asset = 0`)
    followed by an arbitrary commitment-chained sequence `fills` of on-chain
    `(O_OFF_POLICY_ROOT, O_ESCROW, O_GENERATION, O_LAST_SLOT, O_OFF_STATUS)` fills:
    either `fills` exhibits an explicit `Located.Collision` on `SHA-256`, OR
    `K = t.locked / t.slice ≥ 2` with `t.locked = K * t.slice`, `fills.length ≤ K`,
    every generation `g` sells exact slice `t.slice`, delivers `≥ t.minOut` to
    `t.inbox`, conserves `g * t.slice + remainingEscrow = t.locked`, enforces
    `≥ t.interval` slot spacing between consecutive fills, and reaches
    `ORDER_STATUS_SMASHED` iff `fills.length = K` (selling exact `t.locked` and
    delivering `≥ K * t.minOut` to `t.inbox`). -/
theorem chained_dca_order_schedule_sound
    {pool : ByteArray} {s₀ : SpliffStatement} {w₀ : Witness}
    {fills : List (SpliffStatement × Witness)} {final : OnChainDcaOrder}
    (hcreate : s₀.action = ACT_CREATE_ORDER)
    (has₀ : s₀.asset = 0)
    (hkind : w₀.terms.kind = 2)
    (hok₀ : checkWitness s₀ w₀ = true)
    (hpool₀ : w₀.pool = pool)
    (chain : ChainedDcaFills pool (initOnChainDcaOrder s₀) fills final) :
    let t := w₀.terms
    let K := t.locked / t.slice
    Collision (dcaHistoryPreimages pool w₀ fills) (dcaHistoryPreimages pool w₀ fills) ∨
    (2 ≤ K ∧ t.locked = K * t.slice ∧ 0 < t.slice ∧ 0 < t.interval ∧ 0 < t.minOut ∧
     fills.length ≤ K ∧ final.generation = fills.length ∧
     ((final.status = ORDER_STATUS_ACTIVE ∧ fills.length < K) ∨
      (final.status = ORDER_STATUS_SMASHED ∧ fills.length = K)) ∧
     (∀ (g : Nat) (hg : g < fills.length),
       let sw := fills[g]
       sw.2.terms = t ∧ sw.2.opening = w₀.opening ∧
       sw.1.asset = 0 ∧ sw.2.sold = t.slice ∧
       sw.2.out0.pk = t.inbox ∧ sw.2.out0.asset = 1 ∧ t.minOut ≤ sw.2.out0.value ∧
       sw.1.slot ≤ t.expiry ∧
       g * t.slice + sw.2.left.note.value = t.locked ∧
       (g + 1) * t.slice + sw.2.out1.value = t.locked ∧
       (∀ (hp : 0 < g), (fills[g - 1]'(by omega)).1.slot + t.interval ≤ sw.1.slot)) ∧
     (final.status = ORDER_STATUS_SMASHED →
       fills.length = K ∧
       (fills.map fun p => p.2.sold).sum = t.locked ∧
       K * t.minOut ≤ (fills.map fun p => p.2.out0.value).sum)) := by
  intro t K
  obtain ⟨ht_val, hopen_sz, hpol, ho1_can, ho1_cm_raw, ho1_as, ho1_val,
          hslice_pos, hslice_lt, hmod0, hint_pos, hmin_pos⟩ :=
    extract_order_create hcreate has₀ hkind hok₀
  dsimp only [t] at *
  have ho1_cm : w₀.out1.cm (sha256 pool) = s₀.cm1 :=
    (congrArg sha256 hpool₀ : w₀.domain = sha256 pool) ▸ ho1_cm_raw
  have hlocked : w₀.terms.locked = K * w₀.terms.slice := by
    have hdiv := Nat.div_add_mod w₀.terms.locked w₀.terms.slice
    rw [hmod0, Nat.add_zero, Nat.mul_comm] at hdiv
    exact hdiv.symm
  have hK_ge2 : 2 ≤ K := by
    by_cases hk : K ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with h0 | h1
      · rw [h0, Nat.zero_mul] at hlocked; omega
      · rw [h1, Nat.one_mul] at hlocked; omega
    · omega
  rcases dca_chain_induction (Terms.valid_canonical ht_val) hopen_sz hkind
      hslice_pos hlocked fills ho1_can hpol
      (fun _ => ho1_cm.symm)
      (fun _ => ho1_as)
      (fun _ => by simp [initOnChainDcaOrder, ho1_val])
      (Nat.zero_le K)
      (.inl ⟨rfl, show (initOnChainDcaOrder s₀).generation < K by simp [initOnChainDcaOrder]; omega⟩)
      (mem_dcaStep_terms pool w₀)
      (fun _ => mem_dcaStep_out1 pool w₀)
      chain with hcol | ⟨hfin_gen, hfin_le, hfin_dich, hsteps⟩
  · exact .inl hcol
  · right
    simp only [initOnChainDcaOrder, Nat.zero_add] at hfin_gen
    have hlen_le : fills.length ≤ K := hfin_gen ▸ hfin_le
    have hdich : (final.status = ORDER_STATUS_ACTIVE ∧ fills.length < K) ∨
                 (final.status = ORDER_STATUS_SMASHED ∧ fills.length = K) := by
      rwa [hfin_gen] at hfin_dich
    refine ⟨hK_ge2, hlocked, hslice_pos, hint_pos, hmin_pos, hlen_le, hfin_gen, hdich, ?_, ?_⟩
    · intro g hg
      have hs := hsteps g hg
      unfold DcaFillRow at hs
      simp only [initOnChainDcaOrder, Nat.zero_add] at hs
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2⟩
    · intro hsm
      have hK_eq : fills.length = K := by
        rcases hdich with ⟨hact, _⟩ | ⟨_, heq⟩
        · rw [hsm] at hact; simp [ORDER_STATUS_ACTIVE, ORDER_STATUS_SMASHED] at hact
        · exact heq
      have hsold_sum : (fills.map fun p => p.2.sold).sum = w₀.terms.locked := by
        rw [sum_const_slices fills w₀.terms.slice (fun p => p.2.sold)
              (fun i hi => (hsteps i hi).2.2.2.1), hK_eq, ← hlocked]
      have hout_sum : K * w₀.terms.minOut ≤ (fills.map fun p => p.2.out0.value).sum := by
        rw [← hK_eq]
        exact sum_ge_slices fills w₀.terms.minOut (fun p => p.2.out0.value)
          (fun i hi => (hsteps i hi).2.2.2.2.2.2.1)
      exact ⟨hK_eq, hsold_sum, hout_sum⟩

theorem chained_dca_history_exact_slices
    {pool : ByteArray} {s₀ : SpliffStatement} {w₀ : Witness}
    {fills : List (SpliffStatement × Witness)} {final : OnChainDcaOrder}
    (hcreate : s₀.action = ACT_CREATE_ORDER)
    (has₀ : s₀.asset = 0)
    (hkind : w₀.terms.kind = 2)
    (hok₀ : checkWitness s₀ w₀ = true)
    (hpool₀ : w₀.pool = pool)
    (chain : ChainedDcaFills pool (initOnChainDcaOrder s₀) fills final)
    (hsmashed : final.status = ORDER_STATUS_SMASHED)
    (noCollision : ¬ Collision (dcaHistoryPreimages pool w₀ fills) (dcaHistoryPreimages pool w₀ fills)) :
    fills.length = w₀.terms.locked / w₀.terms.slice ∧
    (fills.map fun p => p.2.sold).sum = w₀.terms.locked ∧
    (w₀.terms.locked / w₀.terms.slice) * w₀.terms.minOut ≤
      (fills.map fun p => p.2.out0.value).sum := by
  rcases chained_dca_order_schedule_sound hcreate has₀ hkind hok₀ hpool₀ chain with hcol | hres
  · exact False.elim (noCollision hcol)
  · exact hres.2.2.2.2.2.2.2.2.2 hsmashed


/-! ## 5. `World.Life` Foreign-Step Commitment Persistence & Multi-Tx `ShieldedBook` Backing -/

/-- Interleaved `World.Foreign` steps in `World.Life` preserve every program-owned
    venue record byte-for-byte (`VENUE_STATE`, `L_POSITION`, `O_ESCROW`, `O_GENERATION`,
    `O_LAST_SLOT`, and vault liability counters) while never decreasing SPL reserves. -/
theorem chained_life_foreign_preserves_venue_commitments
    {id : Pubkey} {derive : Derive} {W U : World}
    (f : Foreign id (protectedToken id derive) W U) (k : Pubkey) (a : Asset) :
    record id (U k) = record id (W k) ∧
    (record id (U k)).extract VENUE_STATE (VENUE_STATE + 32) =
      (record id (W k)).extract VENUE_STATE (VENUE_STATE + 32) ∧
    (record id (U k)).extract L_POSITION L_BENEFICIARY =
      (record id (W k)).extract L_POSITION L_BENEFICIARY ∧
    (record id (U k)).extract O_ESCROW (O_ESCROW + 48) =
      (record id (W k)).extract O_ESCROW (O_ESCROW + 48) ∧
    vault_spl_reserve id derive a W ≤ vault_spl_reserve id derive a U := by
  have hrec := foreign_record f k
  exact ⟨hrec, congrArg (fun b => b.extract VENUE_STATE (VENUE_STATE + 32)) hrec,
    congrArg (fun b => b.extract L_POSITION L_BENEFICIARY) hrec,
    congrArg (fun b => b.extract O_ESCROW (O_ESCROW + 48)) hrec,
    foreign_reserve a f⟩

/-- Multi-transaction `ShieldedBook` trajectory chained across settled
    `(SpliffStatement × Witness)` steps on mint `m < 2`. -/
def ChainedBookSteps (m : Nat) :
    ShieldedBook → List (SpliffStatement × Witness) → ShieldedBook → Prop
  | x, [], z => x = z
  | x, (s, w) :: rest, z =>
      checkWitness s w = true ∧ Covers x (consumed s w m) ∧
      ChainedBookSteps m (postBook x (consumed s w m) (produced s w m)) rest z

def netExternalIn (m : Nat) (steps : List (SpliffStatement × Witness)) : Nat :=
  (steps.map fun (s, _) => if s.asset = m then s.amountIn else 0).sum

def netExternalOut (m : Nat) (steps : List (SpliffStatement × Witness)) : Nat :=
  (steps.map fun (s, _) => if s.asset = m then s.amountOut else 0).sum

/-- Multi-transaction `ShieldedBook` conservation and on-chain SPL reserve
    backing across any chain of `checkWitness`-verified actions. -/
theorem chained_shielded_book_history_backed
    {m : Nat} (hm : m < 2) {x₀ xFinal : ShieldedBook}
    {steps : List (SpliffStatement × Witness)}
    (chain : ChainedBookSteps m x₀ steps xFinal) :
    xFinal.total + netExternalOut m steps = x₀.total + netExternalIn m steps ∧
    ∀ {id : Pubkey} {derive : Derive} {a : Asset} {W₀ W : World} {keys : List Pubkey},
      x₀.total ≤ vault_spl_reserve id derive a W₀ →
      Posting (x₀.total + netExternalIn m steps)
              (vault_spl_reserve id derive a W₀ + netExternalIn m steps)
              (readBook id W a keys + netExternalOut m steps)
              (vault_spl_reserve id derive a W + netExternalOut m steps) →
      xFinal.total = readBook id W a keys →
      xFinal.notes + xFinal.escrow + xFinal.amm + xFinal.partition + xFinal.perps + xFinal.prop ≤
        vault_spl_reserve id derive a W := by
  have hbal : xFinal.total + netExternalOut m steps = x₀.total + netExternalIn m steps := by
    induction steps generalizing x₀ with
    | nil =>
      subst chain
      simp [netExternalIn, netExternalOut]
    | cons sw rest ih =>
      obtain ⟨s, w⟩ := sw
      obtain ⟨ok, cov, tail⟩ := chain
      have fv := witness_all_actions_balance_book ok
      obtain ⟨_, rfl, hstep⟩ := fv.2.2.2.2.2 m hm x₀ cov
      have iht := ih tail
      simp only [netExternalIn, netExternalOut, List.map_cons, List.sum_cons] at iht ⊢
      omega
  refine ⟨hbal, ?_⟩
  intro id derive a W₀ W keys hprior hpost hopen
  have hbacked := hpost.backed (Nat.add_le_add_right hprior _)
  rw [← hopen] at hbacked
  have htot : xFinal.notes + xFinal.escrow + xFinal.amm + xFinal.partition +
      xFinal.perps + xFinal.prop = xFinal.total := rfl
  omega

end Smashies.ChainedProtocolLife
