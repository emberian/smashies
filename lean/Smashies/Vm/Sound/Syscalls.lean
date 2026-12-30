-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Vm.Sound.Memory

namespace Smashies.StmSound

open Smashies.Sbpf
open Smashies.Stm
open Smashies.Layout
open Smashies.World
open Smashies.AccountWalk

/-! ### 5. Big-Step Operational Semantics `Stm.Exec` over `(HostEnv, Subroutines, GuestMem)` -/

/-- Structurally recursive `SYS_SOL_SHA256` slice reader matching `Sbpf.execSyscall`. -/
noncomputable def readSha256Slices? (m : GuestMem) (valsPtr : UInt64) :
    Nat → Nat → ByteArray → Option ByteArray
  | 0, _, acc => some acc
  | rem + 1, idx, acc =>
    let dAddr := valsPtr + (idx * 16).toUInt64
    match m.loadWord? .b8 dAddr, m.loadWord? .b8 (dAddr + 8) with
    | some sPtr, some sLenW =>
      let sLen := sLenW.toNat
      if sLen > 2097152 then none
      else match m.readSlice? sPtr sLen with
        | some bytes => readSha256Slices? m valsPtr rem (idx + 1) (acc ++ bytes)
        | none => none
    | _, _ => none

/-- Structurally recursive 40-byte Solana `Clock` sysvar writer matching `Sbpf.execSyscall`. -/
noncomputable def writeClockSysvar? (env : HostEnv) (m : GuestMem) (dstPtr : UInt64) : Option GuestMem :=
  let m0 := m.storeWord? .b8 dstPtr env.clockSlot
  let m1 := m0.bind (·.storeWord? .b8 (dstPtr + 8) 0)
  let m2 := m1.bind (·.storeWord? .b8 (dstPtr + 16) 0)
  let m3 := m2.bind (·.storeWord? .b8 (dstPtr + 24) 0)
  m3.bind (·.storeWord? .b8 (dstPtr + 32) env.clockTs)

/-- Structurally recursive 24-byte Solana `Rent` sysvar writer matching `Sbpf.execSyscall`. -/
noncomputable def writeRentSysvar? (env : HostEnv) (m : GuestMem) (dstPtr : UInt64) : Option GuestMem :=
  let m0 := m.storeWord? .b8 dstPtr env.rentRate
  let m1 := m0.bind (·.storeWord? .b8 (dstPtr + 8) env.rentYears)
  m1.bind (·.storeWord? .b8 (dstPtr + 16) 0)

/-- Structurally recursive `SYS_SOL_TRY_FIND_PROGRAM_ADDRESS` seed array reader matching `Sbpf.execSyscall`. -/
noncomputable def readPdaSeeds? (m : GuestMem) (seedsPtr : UInt64) :
    Nat → Nat → List ByteArray → Option (List ByteArray)
  | 0, _, acc => some acc.reverse
  | rem + 1, idx, acc =>
    let d := seedsPtr + (idx * 16).toUInt64
    match m.loadWord? .b8 d, m.loadWord? .b8 (d + 8) with
    | some sp, some sl =>
      if sl.toNat > 32 then none
      else match m.readSlice? sp sl.toNat with
        | some sb => readPdaSeeds? m seedsPtr rem (idx + 1) (sb :: acc)
        | none => none
    | _, _ => none

/-- Structurally recursive word-copy loop matching `compileLeaf (.memcpyWords ...)`. -/
noncomputable def copyWordsLoop? : Nat → UInt64 → UInt64 → GuestMem → Option GuestMem
  | 0, _, _, m => some m
  | k + 1, dst, src, m =>
    match m.loadWord? .b8 src with
    | some w =>
      match m.storeWord? .b8 dst w with
      | some m' => copyWordsLoop? k (dst + 8) (src + 8) m'
      | none => none
    | none => none

/-- Subroutine semantics oracle `(fnIdx, arg1, arg2, arg3, arg4, memIn) ↦ memOut?`. -/
abbrev Subroutines := Nat → UInt64 → UInt64 → UInt64 → UInt64 → GuestMem → Option GuestMem

end Smashies.StmSound

namespace Smashies.Stm

/-- Big-step operational semantics of all 16 `Stm` constructors over `(HostEnv, Subroutines, GuestMem)`. -/
inductive Stm.Exec (env : Smashies.Sbpf.HostEnv) (subs : Smashies.StmSound.Subroutines) :
    Stm → Smashies.Sbpf.GuestMem → Smashies.Sbpf.GuestMem → Prop where
  | nop {m} :
      Stm.Exec env subs .nop m m
  | seq {a b m0 m1 m2} :
      Stm.Exec env subs a m0 m1 →
      Stm.Exec env subs b m1 m2 →
      Stm.Exec env subs (.seq a b) m0 m2
  | storeHeap {w off val m m' v} :
      val.eval? m = some v →
      m.storeWord? w (Smashies.Sbpf.VADDR_HEAP + off.toUInt64) v = some m' →
      Stm.Exec env subs (.storeHeap w off val) m m'
  | store {w base off val m m' addr v} :
      base.eval? m = some addr →
      val.eval? m = some v →
      m.storeWord? w (addr + off.toUInt64) v = some m' →
      Stm.Exec env subs (.store w base off val) m m'
  | must {err t m} :
      t.eval? m = some true →
      Stm.Exec env subs (.must err t) m m
  | ite_true {t thenBr elseBr m0 m1} :
      t.eval? m0 = some true →
      Stm.Exec env subs thenBr m0 m1 →
      Stm.Exec env subs (.ite t thenBr elseBr) m0 m1
  | ite_false {t thenBr elseBr m0 m1} :
      t.eval? m0 = some false →
      Stm.Exec env subs elseBr m0 m1 →
      Stm.Exec env subs (.ite t thenBr elseBr) m0 m1
  | while_done {body continueIf m0 m1} :
      Stm.Exec env subs body m0 m1 →
      continueIf.eval? m1 = some false →
      Stm.Exec env subs (.whileLoop body continueIf) m0 m1
  | while_more {body continueIf m0 m1 m2} :
      Stm.Exec env subs body m0 m1 →
      continueIf.eval? m1 = some true →
      Stm.Exec env subs (.whileLoop body continueIf) m1 m2 →
      Stm.Exec env subs (.whileLoop body continueIf) m0 m2
  | sha256 {descOff numSlices outAddr m m' nW resPtr msg} :
      numSlices.eval? m = some nW →
      outAddr.eval? m = some resPtr →
      nW.toNat ≤ 64 →
      Smashies.StmSound.readSha256Slices? m (Smashies.Sbpf.VADDR_HEAP + descOff.toUInt64) nW.toNat 0 ByteArray.empty = some msg →
      (env.sha256 msg).size = 32 →
      m.storeSlice? resPtr (env.sha256 msg) = some m' →
      Stm.Exec env subs (.sha256 descOff numSlices outAddr) m m'
  | getClock {outOff m m'} :
      Smashies.StmSound.writeClockSysvar? env m (Smashies.Sbpf.VADDR_HEAP + outOff.toUInt64) = some m' →
      Stm.Exec env subs (.getClock outOff) m m'
  | returnDigest {off m dig} :
      m.readSlice? (Smashies.Sbpf.VADDR_HEAP + off.toUInt64) 32 = some dig →
      Stm.Exec env subs (.returnDigest off) m m
  | getRent {outOff m m'} :
      Smashies.StmSound.writeRentSysvar? env m (Smashies.Sbpf.VADDR_HEAP + outOff.toUInt64) = some m' →
      Stm.Exec env subs (.getRent outOff) m m'
  | invokeSigned {ix infos count signers groups m m' cost} :
      946 ≤ cost →
      env.invokeSigned m (Smashies.Sbpf.VADDR_HEAP + ix.toUInt64) (Smashies.Sbpf.VADDR_HEAP + infos.toUInt64)
        count.toUInt64 (Smashies.Sbpf.VADDR_HEAP + signers.toUInt64) groups.toUInt64 = some (m', cost) →
      Stm.Exec env subs (.invokeSigned ix infos count signers groups) m m'
  | findPda {seedsOff numSeeds progAddr outPda outBump m m' pPtr oPda oBump seeds progId} :
      progAddr.eval? m = some pPtr →
      outPda.eval? m = some oPda →
      outBump.eval? m = some oBump →
      numSeeds.toNat ≤ 16 →
      Smashies.StmSound.readPdaSeeds? m (Smashies.Sbpf.VADDR_HEAP + seedsOff.toUInt64) numSeeds.toNat 0 [] = some seeds →
      m.readSlice? pPtr 32 = some progId →
      (env.findPda seeds progId).1.size = 32 →
      (m.storeSlice? oPda (env.findPda seeds progId).1).bind
        (·.writeByte? oBump (env.findPda seeds progId).2) = some m' →
      Stm.Exec env subs (.findPda seedsOff numSeeds progAddr outPda outBump) m m'
  | memcpyWords {dst src cnt m m' dPtr sPtr nW} :
      dst.eval? m = some dPtr →
      src.eval? m = some sPtr →
      cnt.eval? m = some nW →
      Smashies.StmSound.copyWordsLoop? nW.toNat dPtr sPtr m = some m' →
      Stm.Exec env subs (.memcpyWords dst src cnt) m m'
  | memeq32 {err addrA addrB m a b w0 w1 w2 w3} :
      addrA.eval? m = some a →
      addrB.eval? m = some b →
      m.loadWord? .b8 a = some w0 → m.loadWord? .b8 b = some w0 →
      m.loadWord? .b8 (a + 8) = some w1 → m.loadWord? .b8 (b + 8) = some w1 →
      m.loadWord? .b8 (a + 16) = some w2 → m.loadWord? .b8 (b + 16) = some w2 →
      m.loadWord? .b8 (a + 24) = some w3 → m.loadWord? .b8 (b + 24) = some w3 →
      Stm.Exec env subs (.memeq32 err addrA addrB) m m
  | callFn {fnIdx a1 a2 a3 a4 m m' v1 v2 v3 v4} :
      a1.eval? m = some v1 →
      a2.eval? m = some v2 →
      a3.eval? m = some v3 →
      a4.eval? m = some v4 →
      subs fnIdx v1 v2 v3 v4 m = some m' →
      Stm.Exec env subs (.callFn fnIdx a1 a2 a3 a4) m m'

end Smashies.Stm

namespace Smashies.StmSound
open Smashies.Sbpf Smashies.Stm Smashies.Layout Smashies.World Smashies.AccountWalk

theorem memeq32_inversion {env : HostEnv} {subs : Subroutines} {err : Int32} {addrA addrB : Expr}
    {m m' : GuestMem} (h : Stm.Exec env subs (.memeq32 err addrA addrB) m m') :
    m' = m ∧ ∃ a b w0 w1 w2 w3,
      addrA.eval? m = some a ∧ addrB.eval? m = some b ∧
      m.loadWord? .b8 a = some w0 ∧ m.loadWord? .b8 b = some w0 ∧
      m.loadWord? .b8 (a + 8) = some w1 ∧ m.loadWord? .b8 (b + 8) = some w1 ∧
      m.loadWord? .b8 (a + 16) = some w2 ∧ m.loadWord? .b8 (b + 16) = some w2 ∧
      m.loadWord? .b8 (a + 24) = some w3 ∧ m.loadWord? .b8 (b + 24) = some w3 := by
  cases h with
  | memeq32 ha hb h0a h0b h1a h1b h2a h2b h3a h3b =>
    exact ⟨rfl, _, _, _, _, _, _, ha, hb, h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b⟩

/-! #### 32-Byte Word Equality → Byte Equality (`memeq32_readSlice32_eq`) -/

private theorem u32_byte_extract (b0 b1 b2 b3 c0 c1 c2 c3 : UInt8)
    (heq : (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24)) =
           (c0.toUInt64 ||| (c1.toUInt64 <<< 8) ||| (c2.toUInt64 <<< 16) ||| (c3.toUInt64 <<< 24))) :
    b0 = c0 ∧ b1 = c1 ∧ b2 = c2 ∧ b3 = c3 := by
  have hnat := congrArg UInt64.toNat heq
  rw [u32_pack_bytes, u32_pack_bytes] at hnat
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  have := c0.toNat_lt; have := c1.toNat_lt; have := c2.toNat_lt; have := c3.toNat_lt
  exact ⟨UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega),
         UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega)⟩

private theorem loadU32?_unpack (m : GuestMem) (p : UInt64) (u : UInt64)
    (h : m.loadU32? p = some u) :
    ∃ b0 b1 b2 b3 : UInt8,
      m.readByte? p = some b0 ∧
      m.readByte? (p + 1) = some b1 ∧
      m.readByte? (p + 2) = some b2 ∧
      m.readByte? (p + 3) = some b3 ∧
      u = (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24)) ∧
      u.toNat < 4294967296 := by
  unfold GuestMem.loadU32? at h
  simp only [bind, Option.bind, pure] at h
  cases h0 : m.readByte? p <;> simp [h0] at h
  cases h1 : m.readByte? (p + 1) <;> simp [h1] at h
  cases h2 : m.readByte? (p + 2) <;> simp [h2] at h
  cases h3 : m.readByte? (p + 3) <;> simp [h3] at h
  rename_i b0 b1 b2 b3
  subst h
  refine ⟨b0, b1, b2, b3, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [u32_pack_bytes]
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  omega

private theorem loadU32?_eq_bytes (m : GuestMem) (a b : UInt64) (u : UInt64)
    (ha : m.loadU32? a = some u) (hb : m.loadU32? b = some u) :
    ∀ k < 4, m.readByte? (a + k.toUInt64) = m.readByte? (b + k.toUInt64) ∧
      (m.readByte? (a + k.toUInt64)).isSome := by
  obtain ⟨x0, x1, x2, x3, ha0, ha1, ha2, ha3, hxu, _⟩ := loadU32?_unpack m a u ha
  obtain ⟨y0, y1, y2, y3, hb0, hb1, hb2, hb3, hyu, _⟩ := loadU32?_unpack m b u hb
  obtain ⟨rfl, rfl, rfl, rfl⟩ := u32_byte_extract _ _ _ _ _ _ _ _ (hxu.symm.trans hyu)
  intro k hk
  match k, hk with
  | 0, _ =>
    change m.readByte? (a + 0) = m.readByte? (b + 0) ∧ (m.readByte? (a + 0)).isSome = true
    rw [UInt64.add_zero, UInt64.add_zero, ha0, hb0]; simp
  | 1, _ =>
    change m.readByte? (a + 1) = m.readByte? (b + 1) ∧ (m.readByte? (a + 1)).isSome = true
    rw [ha1, hb1]; simp
  | 2, _ =>
    change m.readByte? (a + 2) = m.readByte? (b + 2) ∧ (m.readByte? (a + 2)).isSome = true
    rw [ha2, hb2]; simp
  | 3, _ =>
    change m.readByte? (a + 3) = m.readByte? (b + 3) ∧ (m.readByte? (a + 3)).isSome = true
    rw [ha3, hb3]; simp

theorem loadWord_b8_eq_bytes (m : GuestMem) (a b : UInt64) (w : UInt64)
    (ha : m.loadWord? .b8 a = some w) (hb : m.loadWord? .b8 b = some w) :
    ∀ k < 8, m.readByte? (a + k.toUInt64) = m.readByte? (b + k.toUInt64) ∧
      (m.readByte? (a + k.toUInt64)).isSome := by
  unfold GuestMem.loadWord? at ha hb
  simp only [bind, Option.bind, pure] at ha hb
  cases hloA : m.loadU32? a <;> simp [hloA] at ha
  cases hhiA : m.loadU32? (a + 4) <;> simp [hhiA] at ha
  cases hloB : m.loadU32? b <;> simp [hloB] at hb
  cases hhiB : m.loadU32? (b + 4) <;> simp [hhiB] at hb
  rename_i xlo xhi ylo yhi
  obtain ⟨_, _, _, _, _, _, _, _, _, hxlo⟩ := loadU32?_unpack m a xlo hloA
  obtain ⟨_, _, _, _, _, _, _, _, _, hxhi⟩ := loadU32?_unpack m (a + 4) xhi hhiA
  obtain ⟨_, _, _, _, _, _, _, _, _, hylo⟩ := loadU32?_unpack m b ylo hloB
  obtain ⟨_, _, _, _, _, _, _, _, _, hyhi⟩ := loadU32?_unpack m (b + 4) yhi hhiB
  have hnat : (xlo ||| (xhi <<< (32 : Nat).toUInt64)).toNat =
      (ylo ||| (yhi <<< (32 : Nat).toUInt64)).toNat := congrArg UInt64.toNat (ha.trans hb.symm)
  rw [u64_or_shl_eq_add (k := 32) (by omega) hxlo (by omega),
      u64_or_shl_eq_add (k := 32) (by omega) hylo (by omega)] at hnat
  have elo : xlo = ylo := UInt64.toNat_inj.mp (by omega)
  have ehi : xhi = yhi := UInt64.toNat_inj.mp (by omega)
  subst elo; subst ehi
  intro k hk
  by_cases hk4 : k < 4
  · exact loadU32?_eq_bytes m a b xlo hloA hloB k hk4
  · have hhi := loadU32?_eq_bytes m (a + 4) (b + 4) xhi hhiA hhiB (k - 4) (by omega)
    have ha4 : (a + 4) + (k - 4).toUInt64 = a + k.toUInt64 := by
      rw [UInt64.add_assoc]; congr 1
      apply UInt64.toNat_inj.mp
      have h4N : (4 : UInt64).toNat = 4 := rfl
      rw [UInt64.toNat_add, h4N, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
      omega
    have hb4 : (b + 4) + (k - 4).toUInt64 = b + k.toUInt64 := by
      rw [UInt64.add_assoc]; congr 1
      apply UInt64.toNat_inj.mp
      have h4N : (4 : UInt64).toNat = 4 := rfl
      rw [UInt64.toNat_add, h4N, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
      omega
    rwa [ha4, hb4] at hhi

/-- Equality of four consecutive 64-bit little-endian words `[0, 8, 16, 24]` guarantees
    byte-for-byte equality across all 32 bytes (`[0..32)`), connecting `Stm.memeq32` and
    `Roots.anchor` directly to 32-byte `Pubkey` and `SHA-256` digest equality! -/
theorem four_words_eq_bytes32 (m : GuestMem) (a b : UInt64) (w0 w1 w2 w3 : UInt64)
    (h0a : m.loadWord? .b8 a = some w0) (h0b : m.loadWord? .b8 b = some w0)
    (h1a : m.loadWord? .b8 (a + 8) = some w1) (h1b : m.loadWord? .b8 (b + 8) = some w1)
    (h2a : m.loadWord? .b8 (a + 16) = some w2) (h2b : m.loadWord? .b8 (b + 16) = some w2)
    (h3a : m.loadWord? .b8 (a + 24) = some w3) (h3b : m.loadWord? .b8 (b + 24) = some w3) :
    ∀ k < 32, m.readByte? (a + k.toUInt64) = m.readByte? (b + k.toUInt64) ∧
      (m.readByte? (a + k.toUInt64)).isSome := by
  intro k hk
  by_cases hk8 : k < 8
  · exact loadWord_b8_eq_bytes m a b w0 h0a h0b k hk8
  · by_cases hk16 : k < 16
    · have h := loadWord_b8_eq_bytes m (a + 8) (b + 8) w1 h1a h1b (k - 8) (by omega)
      have haEq : (a + 8) + (k - 8).toUInt64 = a + k.toUInt64 := by
        rw [UInt64.add_assoc]; congr 1
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
        change (8 + (k - 8)) % 2^64 = k
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hbEq : (b + 8) + (k - 8).toUInt64 = b + k.toUInt64 := by
        rw [UInt64.add_assoc]; congr 1
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
        change (8 + (k - 8)) % 2^64 = k
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rwa [haEq, hbEq] at h
    · by_cases hk24 : k < 24
      · have h := loadWord_b8_eq_bytes m (a + 16) (b + 16) w2 h2a h2b (k - 16) (by omega)
        have haEq : (a + 16) + (k - 16).toUInt64 = a + k.toUInt64 := by
          rw [UInt64.add_assoc]; congr 1
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
          change (16 + (k - 16)) % 2^64 = k
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hbEq : (b + 16) + (k - 16).toUInt64 = b + k.toUInt64 := by
          rw [UInt64.add_assoc]; congr 1
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
          change (16 + (k - 16)) % 2^64 = k
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rwa [haEq, hbEq] at h
      · have h := loadWord_b8_eq_bytes m (a + 24) (b + 24) w3 h3a h3b (k - 24) (by omega)
        have haEq : (a + 24) + (k - 24).toUInt64 = a + k.toUInt64 := by
          rw [UInt64.add_assoc]; congr 1
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
          change (24 + (k - 24)) % 2^64 = k
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hbEq : (b + 24) + (k - 24).toUInt64 = b + k.toUInt64 := by
          rw [UInt64.add_assoc]; congr 1
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
          change (24 + (k - 24)) % 2^64 = k
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rwa [haEq, hbEq] at h

end Smashies.StmSound
