-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Vm.Sound.Control

namespace Smashies.StmSound

open Smashies.Sbpf
open Smashies.Stm
open Smashies.Layout
open Smashies.World
open Smashies.AccountWalk

/-- Entry prologue (`r8 := r1`, `r9 := VADDR_HEAP`) + body + epilogue (`r0 := 0; exit`) soundness
    into `Sbpf.Accepts`! -/
theorem compileEntryFunction_accepts_of_body_steps
    (slots : Array (Option Insn)) (env : HostEnv) (rodata input : ByteArray)
    (bodySteps : Nat) (stBodyEnd : VmState)
    (hro : rodata.size ≤ VADDR_STACK.toNat)
    (hp0 : slots[0]? = some (some (.alu64Reg .mov r8 r1)))
    (hp1 : slots[1]? = some (some (.lddw r9 VADDR_HEAP)))
    (hbody : runSteps slots env bodySteps
      { (mkEntryVm rodata input) with
        regs := ((mkEntryVm rodata input).regs.set! 8 VADDR_INPUT).set! 9 VADDR_HEAP
        pc := 3
        cuLeft := 1400000 - 2 } = some stBodyEnd)
    (hframes : stBodyEnd.frames = [])
    (hrsz : stBodyEnd.regs.size = 11)
    (hcuEnd : 2 ≤ stBodyEnd.cuLeft)
    (hepi0 : slots[stBodyEnd.pc]? = some (some (.alu64Imm .mov r0 0)))
    (hepi1 : slots[stBodyEnd.pc + 1]? = some (some .exit)) :
    Accepts slots env (2 + bodySteps + 2) rodata input stBodyEnd.mem (stBodyEnd.cuLeft - 2) ∧
    ExprFrameInv (VADDR_STACK + STACK_FRAME_SIZE.toUInt64)
      { (mkEntryVm rodata input) with
        regs := ((mkEntryVm rodata input).regs.set! 8 VADDR_INPUT).set! 9 VADDR_HEAP
        pc := 3
        cuLeft := 1400000 - 2 } := by
  let st0 := mkEntryVm rodata input
  let st1 : VmState := { st0 with regs := st0.regs.set! 8 VADDR_INPUT, pc := 1, cuLeft := 1400000 - 1 }
  have hs1 : stepInsn slots env st0 = .next st1 :=
    stepInsn_alu64Reg slots env .mov r8 r1 VADDR_INPUT st0 (by dsimp [st0, mkEntryVm]; omega)
      (by rfl) (by decide) (by decide) hp0 (by rfl)
  let st2 : VmState := { st0 with regs := (st0.regs.set! 8 VADDR_INPUT).set! 9 VADDR_HEAP, pc := 3, cuLeft := 1400000 - 2 }
  have hs2 : stepInsn slots env st1 = .next st2 :=
    stepInsn_lddw slots env r9 VADDR_HEAP st1 (by dsimp [st1]; omega)
      (by dsimp [st1, st0, mkEntryVm]; simp) (by decide) hp1
  have hpro : runSteps slots env 2 st0 = some st2 :=
    runSteps_add slots env (runSteps_one _ _ _ _ hs1) (runSteps_one _ _ _ _ hs2)
  have hallSteps : runSteps slots env (2 + bodySteps) st0 = some stBodyEnd :=
    runSteps_add slots env hpro hbody
  let stRet : VmState :=
    { stBodyEnd with regs := stBodyEnd.regs.set! 0 0, pc := stBodyEnd.pc + 1, cuLeft := stBodyEnd.cuLeft - 1 }
  have hsEpi0 : stepInsn slots env stBodyEnd = .next stRet :=
    stepInsn_alu64Imm slots env .mov r0 0 0 stBodyEnd (by omega) hrsz (by decide) hepi0 (by rfl)
  have hcuR0 : stRet.cuLeft ≠ 0 := by dsimp [stRet]; omega
  have hr0Zero : stRet.regs[0]! = 0 := by
    dsimp [stRet]; simp only [setIfInBounds_getElem!_any, hrsz]; simp
  have hsEpi1 : stepInsn slots env stRet = .returned 0 stBodyEnd.mem (stBodyEnd.cuLeft - 2) := by
    have h := exit_no_frames slots env stRet hframes hepi1 hcuR0 (by dsimp [stRet]; simp [hrsz])
    rw [hr0Zero, show stRet.mem = stBodyEnd.mem from rfl,
        show stRet.cuLeft - 1 = stBodyEnd.cuLeft - 2 by dsimp [stRet]; omega] at h
    exact h
  have hvmEnd : runVm slots env 2 stBodyEnd = .returned 0 stBodyEnd.mem (stBodyEnd.cuLeft - 2) := by
    simp [runVm, hsEpi0, hsEpi1]
  refine ⟨runVm_of_runSteps slots env hallSteps hvmEnd, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, entry_regionsDisjoint rodata input 1400000 hro, ?_, ?_, ?_⟩
  · decide
  · have h := (entry_regions rodata input 1400000).2.2.2.1
    change (VADDR_STACK + STACK_FRAME_SIZE.toUInt64).toNat ≤ VADDR_STACK.toNat + st0.mem.stack.size
    rw [h]; decide
  · decide

/-! ### 6. Connecting `Stm.Exec` of `walkAccountsStm` to `WalkEval.Eval` & `ProgramProofs.Shapes` -/

theorem readByte?_input_of_bounds (m : GuestMem) (off : Nat)
    (hd : RegionsDisjoint m)
    (hin : off < m.input.size)
    (hnoWrap : VADDR_INPUT.toNat + m.input.size < 2^64) :
    m.readByte? (VADDR_INPUT + off.toUInt64) = some (m.input.get! off) := by
  have had : (VADDR_INPUT + off.toUInt64).toNat = VADDR_INPUT.toNat + off := by
    rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  unfold GuestMem.readByte?
  have hvs : VADDR_STACK.toNat ≤ VADDR_HEAP.toNat := by decide
  have hvh : VADDR_HEAP.toNat ≤ VADDR_INPUT.toNat := by decide
  have hn1 : ¬ ((VADDR_INPUT + off.toUInt64).toNat < m.rodata.size) := by
    rw [had]; have := hd.1; omega
  have hn2 : (VADDR_STACK.toNat ≤ (VADDR_INPUT + off.toUInt64).toNat &&
      (VADDR_INPUT + off.toUInt64).toNat < VADDR_STACK.toNat + m.stack.size) = false := by
    apply Bool.eq_false_iff.mpr; intro hbad
    have : (VADDR_INPUT + off.toUInt64).toNat < VADDR_STACK.toNat + m.stack.size :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hbad).2
    rw [had] at this; have := hd.2.1; omega
  have hn3 : (VADDR_HEAP.toNat ≤ (VADDR_INPUT + off.toUInt64).toNat &&
      (VADDR_INPUT + off.toUInt64).toNat < VADDR_HEAP.toNat + m.heap.size) = false := by
    apply Bool.eq_false_iff.mpr; intro hbad
    have : (VADDR_INPUT + off.toUInt64).toNat < VADDR_HEAP.toNat + m.heap.size :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hbad).2
    rw [had] at this; have := hd.2.2; omega
  have hc4 : (VADDR_INPUT.toNat ≤ (VADDR_INPUT + off.toUInt64).toNat &&
      (VADDR_INPUT + off.toUInt64).toNat < VADDR_INPUT.toNat + m.input.size) = true := by
    rw [had]; simp [hin]
  simp only [hn1, ↓reduceIte, hn2, hn3, Bool.false_eq_true, hc4]
  rw [had, Nat.add_sub_cancel_left]

theorem loadWord?_b1_input (m : GuestMem) (off : Nat)
    (hd : RegionsDisjoint m) (hin : off < m.input.size)
    (hnoWrap : VADDR_INPUT.toNat + m.input.size < 2^64) :
    m.loadWord? .b1 (VADDR_INPUT + off.toUInt64) = some (m.input.get! off).toUInt64 := by
  unfold GuestMem.loadWord?
  rw [readByte?_input_of_bounds m off hd hin hnoWrap]
  rfl

theorem loadWord?_b8_input (m : GuestMem) (off : Nat)
    (hd : RegionsDisjoint m) (hin : off + 8 ≤ m.input.size)
    (hnoWrap : VADDR_INPUT.toNat + m.input.size < 2^64) :
    m.loadWord? .b8 (VADDR_INPUT + off.toUInt64) = some (readU64LE m.input off) := by
  have hadd : ∀ k < 8, (VADDR_INPUT + off.toUInt64) + k.toUInt64 = VADDR_INPUT + (off + k).toUInt64 := by
    intro k hk
    rw [UInt64.add_assoc]; congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega),
        toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hadd4 : ∀ j < 4, ((VADDR_INPUT + off.toUInt64) + 4) + j.toUInt64 =
      VADDR_INPUT + (off + (4 + j)).toUInt64 := by
    intro j hj
    rw [UInt64.add_assoc ((VADDR_INPUT + off.toUInt64)) 4 j.toUInt64]
    have h4j : (4 : UInt64) + j.toUInt64 = (4 + j).toUInt64 := by
      apply UInt64.toNat_inj.mp
      have h4N : (4 : UInt64).toNat = 4 := rfl
      rw [UInt64.toNat_add, h4N, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h4j]; exact hadd (4 + j) (by omega)
  dsimp only [GuestMem.loadWord?, GuestMem.loadU32?]
  have hb0 := readByte?_input_of_bounds m off hd (by omega) hnoWrap
  have hb1 := readByte?_input_of_bounds m (off + 1) hd (by omega) hnoWrap
  have hb2 := readByte?_input_of_bounds m (off + 2) hd (by omega) hnoWrap
  have hb3 := readByte?_input_of_bounds m (off + 3) hd (by omega) hnoWrap
  have hb4 := readByte?_input_of_bounds m (off + 4) hd (by omega) hnoWrap
  have hb5 := readByte?_input_of_bounds m (off + 5) hd (by omega) hnoWrap
  have hb6 := readByte?_input_of_bounds m (off + 6) hd (by omega) hnoWrap
  have hb7 := readByte?_input_of_bounds m (off + 7) hd (by omega) hnoWrap
  have e1 : (VADDR_INPUT + off.toUInt64) + (1 : UInt64) = VADDR_INPUT + (off + 1).toUInt64 := hadd 1 (by omega)
  have e2 : (VADDR_INPUT + off.toUInt64) + (2 : UInt64) = VADDR_INPUT + (off + 2).toUInt64 := hadd 2 (by omega)
  have e3 : (VADDR_INPUT + off.toUInt64) + (3 : UInt64) = VADDR_INPUT + (off + 3).toUInt64 := hadd 3 (by omega)
  have e4 : (VADDR_INPUT + off.toUInt64) + (4 : UInt64) = VADDR_INPUT + (off + 4).toUInt64 := hadd 4 (by omega)
  have hb5' : m.readByte? (((VADDR_INPUT + off.toUInt64) + 4) + 1) = some (m.input.get! (off + 5)) := by
    rw [show (1 : UInt64) = (1 : Nat).toUInt64 from rfl, hadd4 1 (by omega)]; exact hb5
  have hb6' : m.readByte? (((VADDR_INPUT + off.toUInt64) + 4) + 2) = some (m.input.get! (off + 6)) := by
    rw [show (2 : UInt64) = (2 : Nat).toUInt64 from rfl, hadd4 2 (by omega)]; exact hb6
  have hb7' : m.readByte? (((VADDR_INPUT + off.toUInt64) + 4) + 3) = some (m.input.get! (off + 7)) := by
    rw [show (3 : UInt64) = (3 : Nat).toUInt64 from rfl, hadd4 3 (by omega)]; exact hb7
  have hb4' : m.readByte? ((VADDR_INPUT + off.toUInt64) + 4) = some (m.input.get! (off + 4)) := by
    rw [e4]; exact hb4
  simp only [bind, Option.bind, pure, hb0, e1, hb1, e2, hb2, e3, hb3, hb4', hb5', hb6', hb7']
  congr 1
  unfold readU64LE readU32LE
  have u32_or_shl_eq_add : ∀ {a c : UInt32} {k : Nat},
      k < 32 → a.toNat < 2^k → c.toNat * 2^k < 2^32 →
      (a ||| (c <<< k.toUInt32)).toNat = a.toNat + c.toNat * 2^k := by
    intro a c k hk ha hc
    simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft]
    have hk32 : k.toUInt32.toNat % 32 = k := by
      change (k % 2^32) % 32 = k; omega
    rw [hk32, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hc]
    exact or_mul_two_pow a.toNat c.toNat ha
  have u32_eq_u64 : ∀ u0 u1 u2 u3 : UInt8,
      (u0.toUInt32 ||| (u1.toUInt32 <<< 8) ||| (u2.toUInt32 <<< 16) ||| (u3.toUInt32 <<< 24)).toUInt64 =
      (u0.toUInt64 ||| (u1.toUInt64 <<< 8) ||| (u2.toUInt64 <<< 16) ||| (u3.toUInt64 <<< 24)) := by
    intro u0 u1 u2 u3
    apply UInt64.toNat_inj.mp
    rw [u32_pack_bytes, UInt32.toNat_toUInt64]
    have h0 := u0.toNat_lt; have h1 := u1.toNat_lt; have h2 := u2.toNat_lt; have h3 := u3.toNat_lt
    change (((u0.toUInt32 ||| (u1.toUInt32 <<< (8 : Nat).toUInt32)) |||
             (u2.toUInt32 <<< (16 : Nat).toUInt32)) |||
            (u3.toUInt32 <<< (24 : Nat).toUInt32)).toNat = _
    have p1 : (u0.toUInt32 ||| (u1.toUInt32 <<< (8 : Nat).toUInt32)).toNat =
        u0.toNat + u1.toNat * 256 := by
      simpa [UInt8.toNat_toUInt32] using
        u32_or_shl_eq_add (a := u0.toUInt32) (c := u1.toUInt32) (k := 8) (by omega)
          (by simpa [UInt8.toNat_toUInt32] using h0) (by simp [UInt8.toNat_toUInt32]; omega)
    have p2 : ((u0.toUInt32 ||| (u1.toUInt32 <<< (8 : Nat).toUInt32)) |||
        (u2.toUInt32 <<< (16 : Nat).toUInt32)).toNat =
        u0.toNat + u1.toNat * 256 + u2.toNat * 65536 := by
      have := u32_or_shl_eq_add (a := u0.toUInt32 ||| (u1.toUInt32 <<< (8 : Nat).toUInt32))
        (c := u2.toUInt32) (k := 16) (by omega) (by rw [p1]; omega)
        (by simp [UInt8.toNat_toUInt32]; omega)
      rw [p1, UInt8.toNat_toUInt32] at this; exact this
    have p3 := u32_or_shl_eq_add
      (a := (u0.toUInt32 ||| (u1.toUInt32 <<< (8 : Nat).toUInt32)) ||| (u2.toUInt32 <<< (16 : Nat).toUInt32))
      (c := u3.toUInt32) (k := 24) (by omega) (by rw [p2]; omega)
      (by simp [UInt8.toNat_toUInt32]; omega)
    rw [p2, UInt8.toNat_toUInt32] at p3
    exact p3
  rw [u32_eq_u64, u32_eq_u64]

private theorem mask_f8_bit : ∀ j : Fin 64, (18446744073709551608#64)[j.val] = !(7#64)[j.val] := by
  decide

private theorem vaddr_input_align8 (off dlen : Nat)
    (hnoWrap : VADDR_INPUT.toNat + off + 10343 + dlen < 2^64) :
    ((VADDR_INPUT + off.toUInt64 + 10343 + dlen.toUInt64) &&& 0xFFFFFFFFFFFFFFF8) =
      VADDR_INPUT + (nextAccountOffset off dlen).toUInt64 := by
  have hsum : (VADDR_INPUT + off.toUInt64 + 10343 + dlen.toUInt64).toNat =
      VADDR_INPUT.toNat + (off + 10343 + dlen) := by
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add,
        toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
    change (((VADDR_INPUT.toNat + off) % 2^64 + 10343) % 2^64 + dlen) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hand8 : ∀ x : UInt64, (x &&& 0xFFFFFFFFFFFFFFF8).toNat = (x.toNat / 8) * 8 := by
    intro x
    have hx := x.toNat_lt
    have hlow : (x &&& 7).toNat = x.toNat % 8 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod x.toNat 3
    have hnot7 := mask_f8_bit
    have hpart : (x &&& 0xFFFFFFFFFFFFFFF8).toNat + (x &&& 7).toNat = x.toNat := by
      have hor : (x &&& 0xFFFFFFFFFFFFFFF8) ||| (x &&& 7) = x := by
        apply UInt64.eq_of_toBitVec_eq
        ext i hi
        simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getElem_or, BitVec.getElem_and]
        have hb : ((0xFFFFFFFFFFFFFFF8 : UInt64).toBitVec)[i] = !((7 : UInt64).toBitVec)[i] :=
          hnot7 ⟨i, hi⟩
        rw [hb]
        cases (x.toBitVec[i]) <;> cases (((7 : UInt64).toBitVec)[i]) <;> rfl
      have hltLow : (x &&& 7).toNat < 8 := by rw [hlow]; omega
      have hdiv8 : (x &&& 0xFFFFFFFFFFFFFFF8).toNat % 8 = 0 := by
        have : ((x &&& 0xFFFFFFFFFFFFFFF8) &&& 7) = 0 := by
          apply UInt64.eq_of_toBitVec_eq
          ext i hi
          simp only [UInt64.toBitVec_and, BitVec.getElem_and]
          have hb : ((0xFFFFFFFFFFFFFFF8 : UInt64).toBitVec)[i] = !((7 : UInt64).toBitVec)[i] :=
            hnot7 ⟨i, hi⟩
          rw [hb]
          have hz : ((0 : UInt64).toBitVec)[i] = false := BitVec.getElem_zero hi
          rw [hz]
          cases (x.toBitVec[i]) <;> cases (((7 : UInt64).toBitVec)[i]) <;> rfl
        have hm := Nat.and_two_pow_sub_one_eq_mod (x &&& 0xFFFFFFFFFFFFFFF8).toNat 3
        change ((x &&& 0xFFFFFFFFFFFFFFF8) &&& 7).toNat = _ at hm
        rw [this] at hm; exact hm.symm
      have heqM : (x &&& 0xFFFFFFFFFFFFFFF8).toNat = ((x &&& 0xFFFFFFFFFFFFFFF8).toNat / 8) * 8 := by omega
      have := congrArg UInt64.toNat hor
      simp only [UInt64.toNat_or] at this
      rw [heqM, Nat.or_comm, or_mul_two_pow (k := 3) _ _ hltLow, ← heqM] at this
      omega
    omega
  apply UInt64.toNat_inj.mp
  rw [hand8, hsum]
  have hvin : VADDR_INPUT.toNat = 2147483648 * 8 := by decide
  have hnext : nextAccountOffset off dlen = ((off + 10343 + dlen) / 8) * 8 := by
    unfold nextAccountOffset ACCT_DATA_OFF ACCT_RESIZE_PAD; dsimp only; omega
  rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by rw [hnext]; omega),
      Nat.mod_eq_of_lt (by rw [hnext]; omega), hnext, hvin]
  omega

theorem agave_offset_le_ixOff {b : ByteArray} {W : World} {ms : List AccountMetaSpec}
    {os : List Nat} {d : Nat} {ix : ByteArray} {id : Pubkey}
    (buf : AgaveInputBuffer b W ms os d ix id) :
    d + 40 ≤ b.size ∧ ∀ k (hk : k < os.length), os[k] + 8 ≤ d := by
  have hdBound : d + 40 ≤ b.size := by have := buf.ix_layout.1; omega
  have hnextGe : ∀ off len : Nat, off + 8 ≤ nextAccountOffset off len := by
    intro off len; unfold nextAccountOffset ACCT_DATA_OFF ACCT_RESIZE_PAD; dsimp only; omega
  refine ⟨hdBound, ?_⟩
  have hlen := buf.offsets_len
  have hback : ∀ rem k (hk : k < os.length), k + rem + 1 = os.length → os[k] + 8 ≤ d := by
    intro rem
    induction rem with
    | zero =>
      intro k hk hlast
      have hk_m : k < ms.length := by omega
      by_cases hff : b.get! os[k] = 0xFF
      · have hend := buf.end_layout.2 k hk_m hk (by omega) hff
        have := hnextGe os[k] (W ms[k].pubkey).data.size
        omega
      · obtain ⟨_, _, h8⟩ := buf.dup_layout k hk_m hk hff
        rw [List.getElem?_eq_none (by omega)] at h8
        dsimp at h8; omega
    | succ r ih =>
      intro k hk hrem
      have hk_m : k < ms.length := by omega
      have hk1 : k + 1 < os.length := by omega
      have hnextLe : os[k + 1] + 8 ≤ d := ih (k + 1) hk1 (by omega)
      by_cases hff : b.get! os[k] = 0xFF
      · obtain ⟨_, hnxt⟩ := buf.slot_layout k hk_m hk ((buf.dup_marker_iff k hk_m hk).mp hff)
        have hsome := hnxt hk1
        rw [List.getElem?_eq_getElem hk1] at hsome
        have heq : os[k + 1] = nextAccountOffset os[k] (W ms[k].pubkey).data.size :=
          Option.some.inj hsome
        have := hnextGe os[k] (W ms[k].pubkey).data.size
        omega
      · obtain ⟨_, _, h8⟩ := buf.dup_layout k hk_m hk hff
        rw [List.getElem?_eq_getElem hk1] at h8
        dsimp at h8; omega
  intro k hk
  exact hback (os.length - 1 - k) k hk (by omega)

private theorem walk_heap_consts :
    H_NUM_ACCTS.toNat = 64 ∧ H_IX_PTR.toNat = 72 ∧ H_IX_LEN.toNat = 80 ∧
    H_PROG_ID_PTR.toNat = 88 ∧ H_WALK_IDX.toNat = 0 ∧ H_WALK_PTR.toNat = 8 ∧
    H_ACCT_PTRS.toNat = 12288 ∧ MAX_ACCOUNTS = 16 ∧
    ACCT_DATALEN_OFF = 80 ∧ ACCT_DATA_OFF = 88 ∧ ACCT_RESIZE_PAD = 10240 := by
  decide

@[simp] private theorem u16_toNat_toUInt64 (u : UInt16) : u.toNat.toUInt64 = u.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have hu := u.toNat_lt
  rw [toUInt64_toNat_of_lt (by omega)]
  exact UInt16.toNat_toUInt64 u |>.symm

private theorem storeWord?_b8_heap_u16 {m m' : GuestMem} {off : UInt16} {v : UInt64}
    (hd : RegionsDisjoint m)
    (hin : off.toNat + 8 ≤ m.heap.size)
    (hst : m.storeWord? .b8 (VADDR_HEAP + off.toUInt64) v = some m') :
    m'.input = m.input ∧ m'.rodata = m.rodata ∧ RegionsDisjoint m' ∧
    m'.heap.size = m.heap.size ∧
    m'.loadWord? .b8 (VADDR_HEAP + off.toUInt64) = some v ∧
    (∀ off2, off2 + 8 ≤ m'.heap.size → (off2 + 8 ≤ off.toNat ∨ off.toNat + 8 ≤ off2) →
      m'.loadWord? .b8 (VADDR_HEAP + off2.toUInt64) =
        m.loadWord? .b8 (VADDR_HEAP + off2.toUInt64)) := by
  have hst' : m.storeWord? .b8 (VADDR_HEAP + off.toNat.toUInt64) v = some m' := by
    rwa [u16_toNat_toUInt64]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := storeWord?_b8_heap_spec hd hin hst'
  rw [u16_toNat_toUInt64] at h5
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem walkBody_guards_sound
    {b : ByteArray} {W : World} {ms : List AccountMetaSpec} {os : List Nat}
    {d : Nat} {ix : ByteArray} {id : Pubkey}
    (buf : AgaveInputBuffer b W ms os d ix id)
    {m0 : GuestMem} {idx : Nat}
    (hinp : m0.input = b) (hd : RegionsDisjoint m0)
    (hnoWrap : VADDR_INPUT.toNat + b.size < 2^64)
    (hi_m : idx < ms.length) (hi_o : idx < os.length)
    (hptr : m0.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + os[idx].toUInt64))
    (hg1 : (Test.mk .eq (.load .b1 (.loadHeap .b8 H_WALK_PTR) 0) (.lit 0xFF)).eval? m0 = some true)
    (hg2 : (Test.mk .le (.load .b8 (.loadHeap .b8 H_WALK_PTR) ACCT_DATALEN_OFF.toUInt16)
      (.lit Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN.toUInt64)).eval? m0 = some true) :
    b.get! os[idx] = 0xFF ∧
    NonDupAccountSerializedAt b os[idx] W ms[idx] ∧
    (readU64LE b (os[idx] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
    (VADDR_INPUT + os[idx].toUInt64) + (ACCT_DATALEN_OFF.toUInt16).toUInt64 =
      VADDR_INPUT + (os[idx] + ACCT_DATALEN_OFF).toUInt64 := by
  have ⟨_, _, _, _, _, _, _, _, hcDlen, hcData, hcPad⟩ := walk_heap_consts
  obtain ⟨hd40, hosLe⟩ := agave_offset_le_ixOff buf
  have hosLt : os[idx] < b.size := by have := hosLe idx hi_o; omega
  have hff : b.get! os[idx] = 0xFF := by
    unfold Test.eval? at hg1
    have hl1 := loadWord?_b1_input m0 os[idx] hd (by rwa [hinp]) (by rwa [hinp])
    rw [hinp] at hl1
    simp only [bind, Option.bind, pure, expr_eval?_load, expr_eval?_loadHeap, expr_eval?_lit,
      hptr, show (0 : UInt16).toUInt64 = 0 from rfl, UInt64.add_zero, hl1,
      evalJmp64, beq_iff_eq, Option.some.injEq] at hg1
    exact UInt8.toNat_inj.mp (congrArg UInt64.toNat hg1)
  obtain ⟨rec, _⟩ := buf.slot_layout idx hi_m hi_o ((buf.dup_marker_iff idx hi_m hi_o).mp hff)
  have hinBounds := rec.in_bounds
  have hdlenAddr : (VADDR_INPUT + os[idx].toUInt64) + (ACCT_DATALEN_OFF.toUInt16).toUInt64 =
      VADDR_INPUT + (os[idx] + ACCT_DATALEN_OFF).toUInt64 := by
    rw [UInt64.add_assoc]; congr 1
    apply UInt64.toNat_inj.mp
    have h80 : (ACCT_DATALEN_OFF.toUInt16).toUInt64.toNat = ACCT_DATALEN_OFF := rfl
    rw [UInt64.toNat_add, h80, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hlDlen : m0.loadWord? .b8 ((VADDR_INPUT + os[idx].toUInt64) + (ACCT_DATALEN_OFF.toUInt16).toUInt64) =
      some (readU64LE b (os[idx] + ACCT_DATALEN_OFF)) := by
    rw [hdlenAddr]
    have h := loadWord?_b8_input m0 (os[idx] + ACCT_DATALEN_OFF) hd
      (by rw [hinp]; omega) (by rwa [hinp])
    rwa [hinp] at h
  have hdlenLe : (readU64LE b (os[idx] + ACCT_DATALEN_OFF)).toNat ≤
      Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN := by
    unfold Test.eval? at hg2
    simp only [bind, Option.bind, pure, expr_eval?_load, expr_eval?_loadHeap, expr_eval?_lit,
      hptr, hlDlen, evalJmp64, Option.some.injEq, decide_eq_true_eq] at hg2
    change (readU64LE b (os[idx] + ACCT_DATALEN_OFF)).toNat ≤
      (Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN.toUInt64).toNat at hg2
    have hmaxVal : (Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN.toUInt64).toNat =
        Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN := by decide
    rwa [hmaxVal] at hg2
  exact ⟨hff, rec, hdlenLe, hdlenAddr⟩

private theorem walkBody_table_write_sound
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {m0 m3 : GuestMem} {idx numAccts offIdx : Nat}
    (hinp : m0.input = b) (hd : RegionsDisjoint m0) (hhp : 12416 ≤ m0.heap.size)
    (hidxLt : idx < MAX_ACCOUNTS)
    (hnum : m0.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some numAccts.toUInt64)
    (hidx : m0.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some idx.toUInt64)
    (hptr : m0.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + offIdx.toUInt64))
    (hstTbl : Stm.Exec env subs (.store .b8 (.heapAddr H_ACCT_PTRS + .bin .lsh (.loadHeap .b8 H_WALK_IDX) (.lit 3)) 0 (.loadHeap .b8 H_WALK_PTR)) m0 m3) :
    m3.input = b ∧ m3.rodata = m0.rodata ∧ RegionsDisjoint m3 ∧ m3.heap.size = m0.heap.size ∧
    m3.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some numAccts.toUInt64 ∧
    m3.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some idx.toUInt64 ∧
    m3.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + offIdx.toUInt64) ∧
    m3.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * idx).toUInt64) =
      some (VADDR_INPUT + offIdx.toUInt64) ∧
    (∀ j < idx,
      m3.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
        m0.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64)) := by
  have ⟨hcNum, _, _, _, hcIdx, hcPtr, hcTbl, hcMax, _, _, _⟩ := walk_heap_consts
  have htblAddr : VADDR_HEAP + H_ACCT_PTRS.toUInt64 + (idx.toUInt64 <<< (3 &&& 63)) + 0 =
      VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * idx).toUInt64 := by
    rw [UInt64.add_zero, UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
    have hp : H_ACCT_PTRS.toUInt64.toNat = H_ACCT_PTRS.toNat := rfl
    have hs : (idx.toUInt64 <<< (3 &&& 63)).toNat = 8 * idx := by
      simp only [UInt64.toNat_shiftLeft]
      have hsh3 : ((3 : UInt64) &&& 63).toNat % 64 = 3 := by decide
      rw [hsh3, toUInt64_toNat_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    rw [UInt64.toNat_add, hp, hs, toUInt64_toNat_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  cases hstTbl with
  | store hbase hval hswTbl =>
    change (Expr.bin .add (.heapAddr H_ACCT_PTRS) (.bin .lsh (.loadHeap .b8 H_WALK_IDX) (.lit 3))).eval? m0 = _ at hbase
    simp only [expr_eval?_bin, expr_eval?_heapAddr, expr_eval?_loadHeap, expr_eval?_lit,
      hidx, evalAlu64, Option.bind, Option.some.injEq] at hbase; subst hbase
    simp only [expr_eval?_loadHeap, hptr, Option.some.injEq] at hval; subst hval
    change m0.storeWord? .b8 (_ + 0) _ = some m3 at hswTbl; rw [htblAddr] at hswTbl
    obtain ⟨hi3, hr3, hd3, hsz3, hloadTbl3, hother3⟩ := storeWord?_b8_heap_spec hd (by omega) hswTbl
    refine ⟨hi3.trans hinp, hr3, hd3, hsz3, ?_, ?_, ?_, hloadTbl3, ?_⟩
    · rw [← hnum, ← u16_toNat_toUInt64 H_NUM_ACCTS]; exact hother3 H_NUM_ACCTS.toNat (by omega) (Or.inl (by omega))
    · rw [← hidx, ← u16_toNat_toUInt64 H_WALK_IDX]; exact hother3 H_WALK_IDX.toNat (by omega) (Or.inl (by omega))
    · rw [← hptr, ← u16_toNat_toUInt64 H_WALK_PTR]; exact hother3 H_WALK_PTR.toNat (by omega) (Or.inl (by omega))
    · intro j hjlt; exact hother3 (H_ACCT_PTRS.toNat + 8 * j) (by omega) (Or.inl (by omega))

private theorem walkBody_writes_sound
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {m0 mMid : GuestMem} {idx numAccts offIdx dlen : Nat}
    (hinp : m0.input = b) (hd : RegionsDisjoint m0) (hhp : 12416 ≤ m0.heap.size)
    (hnoWrap : VADDR_INPUT.toNat + b.size < 2^64)
    (hinBounds : offIdx + ACCT_DATA_OFF + dlen + ACCT_RESIZE_PAD + 16 ≤ b.size)
    (hidxLt : idx < MAX_ACCOUNTS) (_hmsMax : numAccts ≤ MAX_ACCOUNTS)
    (hdlenAddr : (VADDR_INPUT + offIdx.toUInt64) + (ACCT_DATALEN_OFF.toUInt16).toUInt64 =
      VADDR_INPUT + (offIdx + ACCT_DATALEN_OFF).toUInt64)
    (hdlenEq : readU64LE b (offIdx + ACCT_DATALEN_OFF) = dlen.toUInt64)
    (hnum : m0.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some numAccts.toUInt64)
    (hidx : m0.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some idx.toUInt64)
    (hptr : m0.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + offIdx.toUInt64))
    (hwrites : ∃ m3 m4,
      Stm.Exec env subs (.store .b8 (.heapAddr H_ACCT_PTRS + .bin .lsh (.loadHeap .b8 H_WALK_IDX) (.lit 3)) 0 (.loadHeap .b8 H_WALK_PTR)) m0 m3 ∧
      Stm.Exec env subs (.storeHeap .b8 H_WALK_PTR (.bin .and (.loadHeap .b8 H_WALK_PTR + .lit 10343 + .load .b8 (.loadHeap .b8 H_WALK_PTR) ACCT_DATALEN_OFF.toUInt16) (.lit 0xFFFFFFFFFFFFFFF8))) m3 m4 ∧
      Stm.Exec env subs (.storeHeap .b8 H_WALK_IDX (.loadHeap .b8 H_WALK_IDX + 1)) m4 mMid) :
    mMid.input = b ∧ mMid.rodata = m0.rodata ∧ RegionsDisjoint mMid ∧ mMid.heap.size = m0.heap.size ∧
    mMid.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some numAccts.toUInt64 ∧
    mMid.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some (idx + 1).toUInt64 ∧
    mMid.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) =
      some (VADDR_INPUT + (nextAccountOffset offIdx dlen).toUInt64) ∧
    mMid.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * idx).toUInt64) =
      some (VADDR_INPUT + offIdx.toUInt64) ∧
    (∀ j < idx,
      mMid.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
        m0.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64)) := by
  have ⟨hcNum, _, _, _, hcIdx, hcPtr, hcTbl, hcMax, hcDlen, hcData, hcPad⟩ := walk_heap_consts
  obtain ⟨m3, m4, hstTbl, hstPtr, hstIdx⟩ := hwrites
  obtain ⟨hi3, hr3, hd3, hsz3, hnum3, hidx3, hptr3, hloadTbl3, hprev3⟩ :=
    walkBody_table_write_sound hinp hd hhp hidxLt hnum hidx hptr hstTbl
  have hlDlen3 : m3.loadWord? .b8 ((VADDR_INPUT + offIdx.toUInt64) + (ACCT_DATALEN_OFF.toUInt16).toUInt64) =
      some dlen.toUInt64 := by
    rw [hdlenAddr, ← hdlenEq]
    have h := loadWord?_b8_input m3 (offIdx + ACCT_DATALEN_OFF) hd3 (by rw [hi3]; omega) (by rwa [hi3])
    rwa [hi3] at h
  cases hstPtr with
  | storeHeap hvalP hswPtr =>
    change (Expr.bin .and (.bin .add (.bin .add (.loadHeap .b8 H_WALK_PTR) (.lit 10343))
      (.load .b8 (.loadHeap .b8 H_WALK_PTR) ACCT_DATALEN_OFF.toUInt16)) (.lit 0xFFFFFFFFFFFFFFF8)).eval? m3 = _ at hvalP
    simp only [expr_eval?_bin, expr_eval?_load, expr_eval?_loadHeap, expr_eval?_lit,
      hptr3, hlDlen3, evalAlu64, Option.bind, Option.some.injEq] at hvalP
    rw [vaddr_input_align8 offIdx dlen (by omega)] at hvalP; subst hvalP
    obtain ⟨hi4, hr4, hd4, hsz4, hloadPtr4, hother4⟩ := storeWord?_b8_heap_u16 (off := H_WALK_PTR) hd3 (by omega) hswPtr
    have hidx4 : m4.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some idx.toUInt64 := by
      rw [← hidx3, ← u16_toNat_toUInt64 H_WALK_IDX]; exact hother4 H_WALK_IDX.toNat (by omega) (Or.inl (by omega))
    cases hstIdx with
    | storeHeap hvalI hswIdx =>
      change (Expr.bin .add (.loadHeap .b8 H_WALK_IDX) (.lit 1)).eval? m4 = _ at hvalI
      simp only [expr_eval?_bin, expr_eval?_loadHeap, expr_eval?_lit,
        hidx4, evalAlu64, Option.bind, Option.some.injEq] at hvalI
      have hidx1 : idx.toUInt64 + 1 = (idx + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp; have h1N : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_add, h1N, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hidx1] at hvalI; subst hvalI
      obtain ⟨hi5, hr5, hd5, hsz5, hloadIdx5, hother5⟩ := storeWord?_b8_heap_u16 (off := H_WALK_IDX) hd4 (by omega) hswIdx
      have htbl53 : ∀ j < MAX_ACCOUNTS,
          mMid.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
            m3.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) := by
        intro j hj
        rw [hother5 (H_ACCT_PTRS.toNat + 8 * j) (by omega) (Or.inr (by omega)),
            hother4 (H_ACCT_PTRS.toNat + 8 * j) (by omega) (Or.inr (by omega))]
      refine ⟨(hi5.trans hi4).trans hi3, (hr5.trans hr4).trans hr3, hd5,
        (hsz5.trans hsz4).trans hsz3, ?_, hloadIdx5, ?_, (htbl53 idx hidxLt).trans hloadTbl3, ?_⟩
      · rw [← u16_toNat_toUInt64 H_NUM_ACCTS,
            hother5 H_NUM_ACCTS.toNat (by omega) (Or.inr (by omega)),
            hother4 H_NUM_ACCTS.toNat (by omega) (Or.inr (by omega)),
            u16_toNat_toUInt64 H_NUM_ACCTS, hnum3]
      · rw [← u16_toNat_toUInt64 H_WALK_PTR,
            hother5 H_WALK_PTR.toNat (by omega) (Or.inr (by omega)),
            u16_toNat_toUInt64 H_WALK_PTR]; exact hloadPtr4
      · intro j hjlt
        rw [htbl53 j (by omega), hprev3 j hjlt]

private theorem walkBody_exec_step
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {W : World} {ms : List AccountMetaSpec} {os : List Nat} {d : Nat} {ix : ByteArray} {id : Pubkey}
    (buf : AgaveInputBuffer b W ms os d ix id)
    {m0 mMid : GuestMem} {idx : Nat}
    (hwb : Stm.Exec env subs walkBody m0 mMid)
    (hinp : m0.input = b)
    (hd : RegionsDisjoint m0)
    (hhp : 12416 ≤ m0.heap.size)
    (hnoWrap : VADDR_INPUT.toNat + b.size < 2^64)
    (hi_m : idx < ms.length)
    (hmsMax : ms.length ≤ MAX_ACCOUNTS)
    (hnum : m0.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some ms.length.toUInt64)
    (hidx : m0.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some idx.toUInt64)
    (hi_o : idx < os.length)
    (hptr : m0.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + os[idx].toUInt64))
    (hprev : ∀ j < idx, ∀ hj : j < os.length,
      b.get! os[j] = 0xFF ∧
      (readU64LE b (os[j] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
      m0.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
        some (VADDR_INPUT + os[j].toUInt64)) :
    b.get! os[idx] = 0xFF ∧
    (readU64LE b (os[idx] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
    mMid.input = b ∧ mMid.rodata = m0.rodata ∧ RegionsDisjoint mMid ∧ mMid.heap.size = m0.heap.size ∧
    mMid.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some ms.length.toUInt64 ∧
    mMid.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some (idx + 1).toUInt64 ∧
    mMid.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) =
      some (VADDR_INPUT + (nextAccountOffset os[idx] (W ms[idx].pubkey).data.size).toUInt64) ∧
    (∀ j ≤ idx, ∀ hj : j < os.length,
      b.get! os[j] = 0xFF ∧
      (readU64LE b (os[j] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
      mMid.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
        some (VADDR_INPUT + os[j].toUInt64)) := by
  unfold walkBody at hwb
  dsimp only [Stm.all, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldl_cons, List.foldl_nil] at hwb
  obtain ⟨m1, g1, hwb⟩ := seq_inversion hwb
  obtain ⟨hg1, hm1⟩ := must_inversion g1; subst m1
  obtain ⟨m2, g2, hwb⟩ := seq_inversion hwb
  obtain ⟨hg2, hm2⟩ := must_inversion g2; subst m2
  obtain ⟨m3, hstTbl, hwb⟩ := seq_inversion hwb
  obtain ⟨m4, hstPtr, hstIdx⟩ := seq_inversion hwb
  obtain ⟨hff, rec, hdlenLe, hdlenAddr⟩ :=
    walkBody_guards_sound buf hinp hd hnoWrap hi_m hi_o hptr hg1 hg2
  have hdlenEq : readU64LE b (os[idx] + ACCT_DATALEN_OFF) = (W ms[idx].pubkey).data.size.toUInt64 := by
    apply UInt64.toNat_inj.mp
    have := rec.in_bounds; unfold ACCT_DATA_OFF ACCT_RESIZE_PAD at this
    rw [rec.datalen_eq, toUInt64_toNat_of_lt (by omega)]
  obtain ⟨hiM, hrM, hdM, hszM, hnumM, hidxM, hptrM, htblCur, htblPrev⟩ :=
    walkBody_writes_sound hinp hd hhp hnoWrap rec.in_bounds (Nat.lt_of_lt_of_le hi_m hmsMax) hmsMax
      hdlenAddr hdlenEq hnum hidx hptr ⟨m3, m4, hstTbl, hstPtr, hstIdx⟩
  refine ⟨hff, hdlenLe, hiM, hrM, hdM, hszM, hnumM, hidxM, hptrM, ?_⟩
  intro j hjle hj_o
  by_cases hje : j = idx
  · subst hje; exact ⟨hff, hdlenLe, htblCur⟩
  · have hjlt : j < idx := by omega
    obtain ⟨hffj, hdlenj, htbl0⟩ := hprev j hjlt hj_o
    exact ⟨hffj, hdlenj, (htblPrev j hjlt).trans htbl0⟩

private theorem walkMore_eval_iff {m : GuestMem} {nextIdx len : Nat}
    (hlen : len ≤ MAX_ACCOUNTS) (hnxt : nextIdx ≤ len)
    (hidx : m.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some nextIdx.toUInt64)
    (hnum : m.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some len.toUInt64) :
    walkMore.eval? m = some (decide (nextIdx < len)) := by
  have hmax16 : MAX_ACCOUNTS = 16 := rfl
  unfold walkMore Test.eval?
  simp only [bind, Option.bind, pure, expr_eval?_loadHeap, hidx, hnum, evalJmp64]
  congr 1
  change decide (nextIdx.toUInt64.toNat < len.toUInt64.toNat) = decide (nextIdx < len)
  rw [toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]

private def WalkLoopInv (b : ByteArray) (os : List Nat) (len idx : Nat) (m : GuestMem) : Prop :=
  m.input = b ∧ RegionsDisjoint m ∧ 12416 ≤ m.heap.size ∧
  m.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some len.toUInt64 ∧
  m.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some idx.toUInt64 ∧
  ∀ j < idx, ∀ hj : j < os.length,
    b.get! os[j] = 0xFF ∧
    (readU64LE b (os[j] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
    m.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
      some (VADDR_INPUT + os[j].toUInt64)

private theorem walkLoop_zero_step
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {W : World} {ms : List AccountMetaSpec} {os : List Nat} {d : Nat} {ix : ByteArray} {id : Pubkey}
    (buf : AgaveInputBuffer b W ms os d ix id)
    {m0 mOut : GuestMem} (idx : Nat)
    (hrem : idx + 1 = ms.length)
    (hmsMax : ms.length ≤ MAX_ACCOUNTS)
    (hnoW : VADDR_INPUT.toNat + b.size < 2^64)
    (hloop : Stm.Exec env subs (.whileLoop walkBody walkMore) m0 mOut)
    (hinv : WalkLoopInv b os ms.length idx m0)
    (hi_o : idx < os.length)
    (hptr : m0.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + os[idx].toUInt64)) :
    mOut.input = b ∧ mOut.rodata = m0.rodata ∧ RegionsDisjoint mOut ∧ mOut.heap.size = m0.heap.size ∧
    mOut.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some ms.length.toUInt64 ∧
    mOut.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + d.toUInt64) ∧
    (∀ j (hj : j < os.length),
      b.get! os[j] = 0xFF ∧
      (readU64LE b (os[j] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
      mOut.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
        some (VADDR_INPUT + os[j].toUInt64)) := by
  obtain ⟨hinp, hd, hhp, hnum, hidx, hprev⟩ := hinv
  have hi_m : idx < ms.length := by omega
  cases hloop with
  | while_done hbody _ =>
    obtain ⟨hff, _, hi', hr', hd', hsz', hnum', _, hptr', hall⟩ :=
      walkBody_exec_step buf hbody hinp hd hhp hnoW hi_m hmsMax hnum hidx hi_o hptr hprev
    rw [buf.end_layout.2 idx hi_m hi_o (by omega) hff] at hptr'
    have := buf.offsets_len
    exact ⟨hi', hr', hd', hsz', hnum', hptr', fun j hj => hall j (by omega) hj⟩
  | while_more hbody hcond _ =>
    obtain ⟨_, _, _, _, _, _, hnum', hidx', _, _⟩ :=
      walkBody_exec_step buf hbody hinp hd hhp hnoW hi_m hmsMax hnum hidx hi_o hptr hprev
    rw [walkMore_eval_iff hmsMax (by omega) hidx' hnum'] at hcond
    have hlt : idx + 1 < ms.length := of_decide_eq_true (Option.some.inj hcond)
    omega

private theorem walkLoop_exec_all
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {W : World} {ms : List AccountMetaSpec} {os : List Nat} {d : Nat} {ix : ByteArray} {id : Pubkey}
    (buf : AgaveInputBuffer b W ms os d ix id)
    (n : Nat) :
    ∀ {m0 mOut : GuestMem} (idx : Nat),
      idx + (n + 1) = ms.length →
      ms.length ≤ MAX_ACCOUNTS →
      VADDR_INPUT.toNat + b.size < 2^64 →
      Stm.Exec env subs (.whileLoop walkBody walkMore) m0 mOut →
      WalkLoopInv b os ms.length idx m0 →
      ∀ hi_o : idx < os.length,
      m0.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + os[idx].toUInt64) →
      mOut.input = b ∧ mOut.rodata = m0.rodata ∧ RegionsDisjoint mOut ∧ mOut.heap.size = m0.heap.size ∧
      mOut.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some ms.length.toUInt64 ∧
      mOut.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + d.toUInt64) ∧
      (∀ j (hj : j < os.length),
        b.get! os[j] = 0xFF ∧
        (readU64LE b (os[j] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
        mOut.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
          some (VADDR_INPUT + os[j].toUInt64)) := by
  induction n with
  | zero =>
    intro m0 mOut idx hrem hmsMax hnoW hloop hinv hi_o hptr
    exact walkLoop_zero_step buf idx hrem hmsMax hnoW hloop hinv hi_o hptr
  | succ k ih =>
    intro m0 mOut idx hrem hmsMax hnoW hloop ⟨hinp, hd, hhp, hnum, hidx, hprev⟩ hi_o hptr
    have hi_m : idx < ms.length := by omega
    have ho_len := buf.offsets_len
    cases hloop with
    | while_done hbody hcond =>
      obtain ⟨_, _, _, _, _, _, hnum', hidx', _, _⟩ :=
        walkBody_exec_step buf hbody hinp hd hhp hnoW hi_m hmsMax hnum hidx hi_o hptr hprev
      rw [walkMore_eval_iff hmsMax (by omega) hidx' hnum'] at hcond
      have hnlt : ¬ (idx + 1 < ms.length) := of_decide_eq_false (Option.some.inj hcond)
      omega
    | while_more hbody _ hrest =>
      obtain ⟨hff, _, hi1, hr1, hd1, hsz1, hnum1, hidx1, hptr1, hall1⟩ :=
        walkBody_exec_step buf hbody hinp hd hhp hnoW hi_m hmsMax hnum hidx hi_o hptr hprev
      have hi1_o : idx + 1 < os.length := by omega
      have hsome := (buf.slot_layout idx hi_m hi_o ((buf.dup_marker_iff idx hi_m hi_o).mp hff)).2 hi1_o
      rw [List.getElem?_eq_getElem hi1_o] at hsome
      rw [(Option.some.inj hsome).symm] at hptr1
      obtain ⟨hiO, hrO, hdO, hszO, hnumO, hptrO, hallO⟩ :=
        ih (idx + 1) (by omega) hmsMax hnoW hrest
          ⟨hi1, hd1, by rw [hsz1]; exact hhp, hnum1, hidx1, fun j hjlt hj_o => hall1 j (by omega) hj_o⟩
          hi1_o hptr1
      exact ⟨hiO, hrO.trans hr1, hdO, hszO.trans hsz1, hnumO, hptrO, hallO⟩

abbrev DistinctAccountKeys (ms : List AccountMetaSpec) : Prop :=
  ∀ i j (hi : i < ms.length) (hj : j < ms.length), i ≠ j → ms[i].pubkey ≠ ms[j].pubkey

/-- Exact postcondition of `AccountWalk.walkAccountsStm` under `Stm.Exec`. -/
def WalkedState (W : World) (ms : List AccountMetaSpec) (os : List Nat)
    (d : Nat) (ix : ByteArray) (id : Pubkey) (m : GuestMem) : Prop :=
  AgaveInputBuffer m.input W ms os d ix id ∧
  RegionsDisjoint m ∧
  12416 ≤ m.heap.size ∧
  VADDR_INPUT.toNat + m.input.size < 2^64 ∧
  DistinctAccountKeys ms ∧
  ms.length ≤ MAX_ACCOUNTS ∧
  1 ≤ ix.size ∧ ix.size ≤ 32768 ∧
  m.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some ms.length.toUInt64 ∧
  m.loadWord? .b8 (VADDR_HEAP + H_IX_LEN.toUInt64) = some ix.size.toUInt64 ∧
  m.loadWord? .b8 (VADDR_HEAP + H_IX_PTR.toUInt64) = some (VADDR_INPUT + (d + 8).toUInt64) ∧
  m.loadWord? .b8 (VADDR_HEAP + H_PROG_ID_PTR.toUInt64) = some (VADDR_INPUT + (d + 8 + ix.size).toUInt64) ∧
  ∀ i (hi : i < ms.length) (ho : i < os.length),
    m.input.get! os[i] = 0xFF ∧
    (readU64LE m.input (os[i] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
    NonDupAccountSerializedAt m.input os[i] W ms[i] ∧
    m.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * i).toUInt64) =
      some (VADDR_INPUT + os[i].toUInt64)

private theorem walkInit_exec_sound
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {W : World} {ms : List AccountMetaSpec} {os : List Nat} {d : Nat} {ix : ByteArray} {id : Pubkey}
    (buf : AgaveInputBuffer b W ms os d ix id)
    {m0 m4 : GuestMem}
    (hinp : m0.input = b) (hd : RegionsDisjoint m0) (hhp : 12416 ≤ m0.heap.size)
    (hnoWrap : VADDR_INPUT.toNat + b.size < 2^64)
    (hinit : ∃ m1,
      Stm.Exec env subs (.storeHeap .b8 H_NUM_ACCTS (.load .b8 .inputAddr 0)) m0 m1 ∧
      (Test.mk .le (.loadHeap .b8 H_NUM_ACCTS) (.lit MAX_ACCOUNTS.toUInt64)).eval? m1 = some true ∧
      ∃ m3,
        Stm.Exec env subs (.storeHeap .b8 H_WALK_IDX 0) m1 m3 ∧
        Stm.Exec env subs (.storeHeap .b8 H_WALK_PTR (.inputAddr + .lit 8)) m3 m4) :
    ms.length ≤ MAX_ACCOUNTS ∧
    m4.input = b ∧ m4.rodata = m0.rodata ∧ RegionsDisjoint m4 ∧ m4.heap.size = m0.heap.size ∧
    m4.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some ms.length.toUInt64 ∧
    m4.loadWord? .b8 (VADDR_HEAP + H_WALK_IDX.toUInt64) = some (0 : Nat).toUInt64 ∧
    m4.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + 8) := by
  have ⟨hcNum, _, _, _, hcIdx, hcPtr, _, hcMax, _, _, _⟩ := walk_heap_consts
  obtain ⟨m1, hsNum, hmaxTest, m3, hsIdx, hsPtr⟩ := hinit
  have hl0 : m0.loadWord? .b8 (VADDR_INPUT + 0) = some ms.length.toUInt64 := by
    have h := loadWord?_b8_input m0 0 hd (by rw [hinp]; exact buf.count_word.1) (by rwa [hinp])
    rw [hinp] at h
    have hcw : readU64LE b 0 = ms.length.toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [buf.count_word.2, toUInt64_toNat_of_lt (by have := (readU64LE b 0).toNat_lt; rw [buf.count_word.2] at this; exact this)]
    rwa [hcw] at h
  cases hsNum with
  | storeHeap hvalN hswN =>
    simp only [expr_eval?_load, expr_eval?_inputAddr, show (0 : UInt16).toUInt64 = 0 from rfl,
      hl0, Option.bind, Option.some.injEq] at hvalN; subst hvalN
    obtain ⟨hi1, hr1, hd1, hsz1, hnum1, _⟩ := storeWord?_b8_heap_u16 (off := H_NUM_ACCTS) hd (by omega) hswN
    have hmsMax : ms.length ≤ MAX_ACCOUNTS := by
      unfold Test.eval? at hmaxTest
      simp only [bind, Option.bind, pure, expr_eval?_loadHeap, expr_eval?_lit, hnum1,
        evalJmp64, Option.some.injEq, decide_eq_true_eq] at hmaxTest
      change (ms.length.toUInt64).toNat ≤ (MAX_ACCOUNTS.toUInt64).toNat at hmaxTest
      have h16 : (MAX_ACCOUNTS.toUInt64).toNat = MAX_ACCOUNTS := by decide
      have := (readU64LE b 0).toNat_lt; rw [buf.count_word.2] at this
      rw [toUInt64_toNat_of_lt this, h16] at hmaxTest; exact hmaxTest
    cases hsIdx with
    | storeHeap hvalI hswI =>
      change (Expr.lit 0).eval? m1 = _ at hvalI
      simp only [expr_eval?_lit, Option.some.injEq] at hvalI; subst hvalI
      obtain ⟨hi3, hr3, hd3, hsz3, hidx3, hother3⟩ := storeWord?_b8_heap_u16 (off := H_WALK_IDX) hd1 (by omega) hswI
      have hnum3 : m3.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some ms.length.toUInt64 := by
        rw [← hnum1, ← u16_toNat_toUInt64 H_NUM_ACCTS]
        exact hother3 H_NUM_ACCTS.toNat (by omega) (Or.inr (by omega))
      cases hsPtr with
      | storeHeap hvalP hswP =>
        change (Expr.bin .add .inputAddr (.lit 8)).eval? m3 = _ at hvalP
        simp only [expr_eval?_bin, expr_eval?_inputAddr, expr_eval?_lit, evalAlu64,
          Option.bind, Option.some.injEq] at hvalP; subst hvalP
        obtain ⟨hi4, hr4, hd4, hsz4, hptr4, hother4⟩ := storeWord?_b8_heap_u16 (off := H_WALK_PTR) hd3 (by omega) hswP
        refine ⟨hmsMax, (hi4.trans hi3).trans (hi1.trans hinp), (hr4.trans hr3).trans hr1,
          hd4, (hsz4.trans hsz3).trans hsz1, ?_, ?_, hptr4⟩
        · rw [← hnum3, ← u16_toNat_toUInt64 H_NUM_ACCTS]
          exact hother4 H_NUM_ACCTS.toNat (by omega) (Or.inr (by omega))
        · rw [show (0 : Nat).toUInt64 = 0 from rfl, ← hidx3, ← u16_toNat_toUInt64 H_WALK_IDX]
          exact hother4 H_WALK_IDX.toNat (by omega) (Or.inl (by omega))

private theorem readIxStm_ptrs_sound
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {d ixSz : Nat} {m6 mOut : GuestMem}
    (hi6 : m6.input = b) (hd6 : RegionsDisjoint m6) (hhp6 : 12416 ≤ m6.heap.size)
    (hnoWrap : VADDR_INPUT.toNat + b.size < 2^64)
    (hdBound : d + 8 + ixSz + 32 ≤ b.size)
    (hlen6 : m6.loadWord? .b8 (VADDR_HEAP + H_IX_LEN.toUInt64) = some ixSz.toUInt64)
    (hptr6 : m6.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + d.toUInt64))
    (hptrs : ∃ m9,
      Stm.Exec env subs (.storeHeap .b8 H_IX_PTR (.loadHeap .b8 H_WALK_PTR + .lit 8)) m6 m9 ∧
      Stm.Exec env subs (.storeHeap .b8 H_PROG_ID_PTR (.loadHeap .b8 H_WALK_PTR + .lit 8 + ixLen)) m9 mOut) :
    mOut.input = b ∧ mOut.rodata = m6.rodata ∧ RegionsDisjoint mOut ∧ mOut.heap.size = m6.heap.size ∧
    mOut.loadWord? .b8 (VADDR_HEAP + H_IX_LEN.toUInt64) = some ixSz.toUInt64 ∧
    mOut.loadWord? .b8 (VADDR_HEAP + H_IX_PTR.toUInt64) = some (VADDR_INPUT + (d + 8).toUInt64) ∧
    mOut.loadWord? .b8 (VADDR_HEAP + H_PROG_ID_PTR.toUInt64) = some (VADDR_INPUT + (d + 8 + ixSz).toUInt64) ∧
    mOut.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = m6.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) ∧
    ∀ i < MAX_ACCOUNTS,
      mOut.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * i).toUInt64) =
        m6.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * i).toUInt64) := by
  have ⟨hcNum, hcIxP, hcIxL, hcProgP, _, hcPtr, hcTbl, hcMax, _, _, _⟩ := walk_heap_consts
  obtain ⟨m9, hsIxPtr, hsProgPtr⟩ := hptrs
  cases hsIxPtr with
  | storeHeap hvalIP hswIP =>
    change (Expr.bin .add (.loadHeap .b8 H_WALK_PTR) (.lit 8)).eval? m6 = _ at hvalIP
    simp only [expr_eval?_bin, expr_eval?_loadHeap, expr_eval?_lit, hptr6,
      evalAlu64, Option.bind, Option.some.injEq] at hvalIP
    have hdPlus8 : (VADDR_INPUT + d.toUInt64) + 8 = VADDR_INPUT + (d + 8).toUInt64 := by
      rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
      have h8N : (8 : UInt64).toNat = 8 := rfl
      rw [UInt64.toNat_add, h8N, toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hdPlus8] at hvalIP; subst hvalIP
    obtain ⟨hi9, hr9, hd9, hsz9, hixPtr9, hother9⟩ := storeWord?_b8_heap_u16 (off := H_IX_PTR) hd6 (by omega) hswIP
    have hptr9 : m9.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + d.toUInt64) := by
      rw [← hptr6, ← u16_toNat_toUInt64 H_WALK_PTR]; exact hother9 H_WALK_PTR.toNat (by omega) (Or.inl (by omega))
    have hlen9 : m9.loadWord? .b8 (VADDR_HEAP + H_IX_LEN.toUInt64) = some ixSz.toUInt64 := by
      rw [← hlen6, ← u16_toNat_toUInt64 H_IX_LEN]; exact hother9 H_IX_LEN.toNat (by omega) (Or.inr (by omega))
    cases hsProgPtr with
    | storeHeap hvalPP hswPP =>
      change (Expr.bin .add (.bin .add (.loadHeap .b8 H_WALK_PTR) (.lit 8)) ixLen).eval? m9 = _ at hvalPP
      unfold ixLen at hvalPP
      simp only [expr_eval?_bin, expr_eval?_loadHeap, expr_eval?_lit, hptr9, hlen9,
        evalAlu64, Option.bind, Option.some.injEq] at hvalPP
      have hdProg : ((VADDR_INPUT + d.toUInt64) + 8) + ixSz.toUInt64 =
          VADDR_INPUT + (d + 8 + ixSz).toUInt64 := by
        rw [hdPlus8, UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, toUInt64_toNat_of_lt (by omega),
            toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hdProg] at hvalPP; subst hvalPP
      obtain ⟨hi10, hr10, hd10, hsz10, hprogPtr10, hother10⟩ :=
        storeWord?_b8_heap_u16 (off := H_PROG_ID_PTR) hd9 (by omega) hswPP
      refine ⟨(hi10.trans hi9).trans hi6, hr10.trans hr9, hd10, hsz10.trans hsz9,
        ?_, ?_, hprogPtr10, ?_, ?_⟩
      · rw [← u16_toNat_toUInt64 H_IX_LEN, hother10 H_IX_LEN.toNat (by omega) (Or.inl (by omega)),
            u16_toNat_toUInt64 H_IX_LEN]; exact hlen9
      · rw [← u16_toNat_toUInt64 H_IX_PTR, hother10 H_IX_PTR.toNat (by omega) (Or.inl (by omega)),
            u16_toNat_toUInt64 H_IX_PTR]; exact hixPtr9
      · rw [← u16_toNat_toUInt64 H_NUM_ACCTS, hother10 H_NUM_ACCTS.toNat (by omega) (Or.inl (by omega)),
            hother9 H_NUM_ACCTS.toNat (by omega) (Or.inl (by omega)), u16_toNat_toUInt64 H_NUM_ACCTS]
      · intro i hi
        rw [hother10 (H_ACCT_PTRS.toNat + 8 * i) (by omega) (Or.inr (by omega)),
            hother9 (H_ACCT_PTRS.toNat + 8 * i) (by omega) (Or.inr (by omega))]

private theorem readIxStm_exec_sound
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {W : World} {ms : List AccountMetaSpec} {os : List Nat} {d : Nat} {ix : ByteArray} {id : Pubkey}
    (buf : AgaveInputBuffer b W ms os d ix id)
    {m5 mOut : GuestMem}
    (hrix : Stm.Exec env subs readIxStm m5 mOut)
    (hi5 : m5.input = b) (hd5 : RegionsDisjoint m5) (hhp5 : 12416 ≤ m5.heap.size)
    (hnoWrap : VADDR_INPUT.toNat + b.size < 2^64)
    (hmsMax : ms.length ≤ MAX_ACCOUNTS)
    (hnum5 : m5.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some ms.length.toUInt64)
    (hptr5 : m5.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + d.toUInt64))
    (hall5 : ∀ j (hj : j < os.length),
      b.get! os[j] = 0xFF ∧
      (readU64LE b (os[j] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
      m5.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
        some (VADDR_INPUT + os[j].toUInt64)) :
    mOut.input = b ∧ mOut.rodata = m5.rodata ∧ WalkedState W ms os d ix id mOut := by
  have ⟨hcNum, _, hcIxL, _, _, hcPtr, hcTbl, hcMax, _, _, _⟩ := walk_heap_consts
  unfold readIxStm at hrix
  dsimp only [Stm.all, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldl_cons, List.foldl_nil] at hrix
  obtain ⟨m6, hsLen, hrix⟩ := seq_inversion hrix
  obtain ⟨m7, hgGe1, hrix⟩ := seq_inversion hrix
  obtain ⟨hge1, hm7⟩ := must_inversion hgGe1; subst m7
  obtain ⟨m8, hgLe32k, hrix⟩ := seq_inversion hrix
  obtain ⟨hle32k, hm8⟩ := must_inversion hgLe32k; subst m8
  obtain ⟨m9, hsIxPtr, hsProgPtr⟩ := seq_inversion hrix
  have hlIxLen : m5.loadWord? .b8 ((VADDR_INPUT + d.toUInt64) + 0) = some ix.size.toUInt64 := by
    rw [UInt64.add_zero]
    have h := loadWord?_b8_input m5 d hd5 (by rw [hi5]; have := buf.ix_layout.1; omega) (by rwa [hi5])
    rw [hi5] at h
    have heq : readU64LE b d = ix.size.toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [buf.ix_layout.2.1, toUInt64_toNat_of_lt
        (by have := (readU64LE b d).toNat_lt; rw [buf.ix_layout.2.1] at this; exact this)]
    rwa [heq] at h
  cases hsLen with
  | storeHeap hvalL hswL =>
    simp only [expr_eval?_load, expr_eval?_loadHeap, hptr5,
      show (0 : UInt16).toUInt64 = 0 from rfl, hlIxLen, Option.bind, Option.some.injEq] at hvalL; subst hvalL
    obtain ⟨hi6, hr6, hd6, hsz6, hlen6, hother6⟩ := storeWord?_b8_heap_u16 (off := H_IX_LEN) hd5 (by omega) hswL
    have hixBounds : 1 ≤ ix.size ∧ ix.size ≤ 32768 := by
      unfold Test.eval? ixLen at hge1 hle32k
      simp only [bind, Option.bind, pure, show (1 : Expr) = .lit 1 from rfl,
        expr_eval?_loadHeap, expr_eval?_lit, hlen6,
        evalJmp64, Option.some.injEq, decide_eq_true_eq] at hge1 hle32k
      change 1 ≤ (ix.size.toUInt64).toNat at hge1; change (ix.size.toUInt64).toNat ≤ 32768 at hle32k
      have hlt64 : ix.size < 2^64 := by have := (readU64LE b d).toNat_lt; rwa [buf.ix_layout.2.1] at this
      rw [toUInt64_toNat_of_lt hlt64] at hge1 hle32k; exact ⟨hge1, hle32k⟩
    have hptr6 : m6.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + d.toUInt64) := by
      rw [← hptr5, ← u16_toNat_toUInt64 H_WALK_PTR]; exact hother6 H_WALK_PTR.toNat (by omega) (Or.inl (by omega))
    obtain ⟨hiOut, hrOut6, hd10, hszOut6, hlenOut, hixPtrOut, hprogPtrOut, hnumOut6, htblOut6⟩ :=
      readIxStm_ptrs_sound (hi6.trans hi5) hd6 (by rw [hsz6]; exact hhp5) hnoWrap buf.ix_layout.1
        hlen6 hptr6 ⟨m9, hsIxPtr, hsProgPtr⟩
    have hshapes : DistinctAccountKeys ms :=
      distinct_pubkeys_of_non_dup_markers buf (Nat.le_refl ms.length)
        (fun i hi => (hall5 i (by rw [buf.offsets_len]; exact hi)).1)
    refine ⟨hiOut, hrOut6.trans hr6, by rwa [hiOut], hd10, by rw [hszOut6, hsz6]; exact hhp5, by rwa [hiOut],
      hshapes, hmsMax, hixBounds.1, hixBounds.2, ?_, hlenOut, hixPtrOut, hprogPtrOut, ?_⟩
    · rw [hnumOut6, ← u16_toNat_toUInt64 H_NUM_ACCTS, hother6 H_NUM_ACCTS.toNat (by omega) (Or.inl (by omega)),
          u16_toNat_toUInt64 H_NUM_ACCTS, hnum5]
    · intro i hi ho
      obtain ⟨hffi, hdleni, htbl5⟩ := hall5 i ho
      obtain ⟨rec, _⟩ := buf.slot_layout i hi ho ((buf.dup_marker_iff i hi ho).mp hffi)
      rw [hiOut]
      refine ⟨hffi, hdleni, rec, ?_⟩
      rw [htblOut6 i (Nat.lt_of_lt_of_le hi hmsMax),
          hother6 (H_ACCT_PTRS.toNat + 8 * i) (by omega) (Or.inr (by omega)), htbl5]

/-- **[Mechanized] Soundness of `AccountWalk.walkAccountsStm` under `Stm.Exec` (`walkEval_of_stmExec`)**:
    Any successful `Stm.Exec` of `walkAccountsStm` on an `AgaveInputBuffer` preserves `m.input`,
    enforces pairwise distinct non-duplicate account keys (`ProgramProofs.Shapes ms`), and initializes
    `H_NUM_ACCTS`, `H_ACCT_PTRS[0..ms.length)`, `H_IX_LEN`, `H_IX_PTR`, and `H_PROG_ID_PTR` to their
    exact canonical pointers in `VADDR_INPUT`. -/
theorem walkEval_of_stmExec
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {W : World} {ms : List AccountMetaSpec} {os : List Nat} {d : Nat} {ix : ByteArray} {id : Pubkey}
    {m0 mOut : GuestMem}
    (buf : AgaveInputBuffer b W ms os d ix id)
    (hinp : m0.input = b)
    (hd : RegionsDisjoint m0)
    (hhp : 12416 ≤ m0.heap.size)
    (hnoWrap : VADDR_INPUT.toNat + b.size < 2^64)
    (hexec : Stm.Exec env subs walkAccountsStm m0 mOut) :
    mOut.input = b ∧ mOut.rodata = m0.rodata ∧ WalkedState W ms os d ix id mOut := by
  have ⟨_, _, _, _, _, _, _, hcMax, _, _, _⟩ := walk_heap_consts
  unfold walkAccountsStm at hexec
  dsimp only [Stm.all, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldl_cons, List.foldl_nil] at hexec
  obtain ⟨m1, hsNum, hexec⟩ := seq_inversion hexec
  obtain ⟨m2, hgMax, hexec⟩ := seq_inversion hexec
  obtain ⟨hmaxTest, hm2⟩ := must_inversion hgMax; subst m2
  obtain ⟨m3, hsIdx, hexec⟩ := seq_inversion hexec
  obtain ⟨m4, hsPtr, hexec⟩ := seq_inversion hexec
  obtain ⟨m5, hbranch, hrix⟩ := seq_inversion hexec
  obtain ⟨hmsMax, hi4, hr4, hd4, hsz4, hnum4, hidx4, hptr4⟩ :=
    walkInit_exec_sound buf hinp hd hhp hnoWrap ⟨m1, hsNum, hmaxTest, m3, hsIdx, hsPtr⟩
  have hm5Post :
      m5.input = b ∧ m5.rodata = m0.rodata ∧ RegionsDisjoint m5 ∧ m5.heap.size = m0.heap.size ∧
      m5.loadWord? .b8 (VADDR_HEAP + H_NUM_ACCTS.toUInt64) = some ms.length.toUInt64 ∧
      m5.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) = some (VADDR_INPUT + d.toUInt64) ∧
      (∀ j (hj : j < os.length),
        b.get! os[j] = 0xFF ∧
        (readU64LE b (os[j] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
        m5.loadWord? .b8 (VADDR_HEAP + (H_ACCT_PTRS.toNat + 8 * j).toUInt64) =
          some (VADDR_INPUT + os[j].toUInt64)) := by
    cases hbranch with
    | ite_true hpos hloop =>
      unfold Test.eval? at hpos
      simp only [bind, Option.bind, pure, show (0 : Expr) = .lit 0 from rfl,
        expr_eval?_loadHeap, expr_eval?_lit, hnum4,
        evalJmp64, Option.some.injEq, decide_eq_true_eq] at hpos
      change 0 < (ms.length.toUInt64).toNat at hpos
      rw [toUInt64_toNat_of_lt (by omega)] at hpos
      have hneNil : ms ≠ [] := by intro h; rw [h] at hpos; simp at hpos
      have h0_o : 0 < os.length := by rw [buf.offsets_len]; exact hpos
      have hf := buf.first_off hneNil
      rw [List.getElem?_eq_getElem h0_o] at hf
      have hptr4' : m4.loadWord? .b8 (VADDR_HEAP + H_WALK_PTR.toUInt64) =
          some (VADDR_INPUT + os[0].toUInt64) := by rw [Option.some.inj hf]; exact hptr4
      obtain ⟨hi5, hr5, hd5, hsz5, hnum5, hptr5, hall5⟩ :=
        walkLoop_exec_all buf (ms.length - 1) 0 (by omega) hmsMax hnoWrap hloop
          ⟨hi4, hd4, by rw [hsz4]; exact hhp, hnum4, hidx4, fun _ hj => by omega⟩ h0_o hptr4'
      exact ⟨hi5, hr5.trans hr4, hd5, hsz5.trans hsz4, hnum5, hptr5, hall5⟩
    | ite_false hzero hskip =>
      cases hskip
      unfold Test.eval? at hzero
      simp only [bind, Option.bind, pure, show (0 : Expr) = .lit 0 from rfl,
        expr_eval?_loadHeap, expr_eval?_lit, hnum4,
        evalJmp64, Option.some.injEq, decide_eq_false_iff_not] at hzero
      change ¬ (0 < (ms.length.toUInt64).toNat) at hzero
      rw [toUInt64_toNat_of_lt (by omega)] at hzero
      have hos0 : os = [] := List.eq_nil_of_length_eq_zero (buf.offsets_len.trans (by omega))
      refine ⟨hi4, hr4, hd4, hsz4, hnum4, ?_, fun j hj => by rw [hos0] at hj; simp at hj⟩
      rw [buf.end_layout.1 hos0]; exact hptr4
  obtain ⟨hi5, hr5, hd5, hsz5, hnum5, hptr5, hall5⟩ := hm5Post
  obtain ⟨hiOut, hrOut, hwOut⟩ :=
    readIxStm_exec_sound buf hrix hi5 hd5 (by rw [hsz5]; exact hhp) hnoWrap hmsMax hnum5 hptr5 hall5
  exact ⟨hiOut, hrOut.trans hr5, hwOut⟩

/-! ### 7. Direct Bridge from 64-Bit `Stm.Exec` to `WalkEval.Eval` -/

private theorem walkEval_body_of_slot
    {b : ByteArray} {W : World} {ms : List AccountMetaSpec} {os : List Nat}
    {d : Nat} {ix : ByteArray} {id : Pubkey}
    (buf : AgaveInputBuffer b W ms os d ix id)
    (idx : Nat) (hi_m : idx < ms.length) (hi_o : idx < os.length)
    (hmsMax : ms.length ≤ MAX_ACCOUNTS)
    (hff : b.get! os[idx] = 0xFF)
    (hdlenLe : (readU64LE b (os[idx] + ACCT_DATALEN_OFF)).toNat ≤
      Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN)
    (h : WalkEval.Heap)
    (hnum : h H_NUM_ACCTS = ms.length)
    (hidx : h H_WALK_IDX = idx)
    (hptr : h H_WALK_PTR = os[idx]) :
    ∃ k : WalkEval.Heap,
      WalkEval.Eval b walkBody h k ∧
      k H_NUM_ACCTS = ms.length ∧
      k H_WALK_IDX = idx + 1 ∧
      k H_WALK_PTR = nextAccountOffset os[idx] (W ms[idx].pubkey).data.size := by
  have ⟨hcNum, _, _, _, hcIdx, hcPtr, hcTbl, hcMax, hcDlen, hcData, hcPad⟩ := walk_heap_consts
  obtain ⟨rec, _⟩ := buf.slot_layout idx hi_m hi_o ((buf.dup_marker_iff idx hi_m hi_o).mp hff)
  unfold walkBody
  dsimp only [Stm.all, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldl_cons, List.foldl_nil]
  have hg1 : WalkEval.holds b h
      { cond := .eq, lhs := .load .b1 (.loadHeap .b8 H_WALK_PTR) 0, rhs := .lit 0xFF } := by
    simp only [WalkEval.holds, WalkEval.val, hptr, show (0 : UInt16).toNat = 0 from rfl,
      Nat.add_zero, hff]
    rfl
  have hg2 : WalkEval.holds b h
      { cond := .le, lhs := .load .b8 (.loadHeap .b8 H_WALK_PTR) ACCT_DATALEN_OFF.toUInt16,
        rhs := .lit Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN.toUInt64 } := by
    simp only [WalkEval.holds, WalkEval.val, hptr]
    have h80 : ACCT_DATALEN_OFF.toUInt16.toNat = ACCT_DATALEN_OFF := rfl
    have hmaxVal : Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN.toUInt64.toNat =
        Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN := by decide
    rw [h80, hmaxVal]
    exact hdlenLe
  have htbl1 : H_ACCT_PTRS.toNat ≤
      WalkEval.val b h (.heapAddr H_ACCT_PTRS + .bin .lsh (.loadHeap .b8 H_WALK_IDX) (.lit 3)) := by
    change H_ACCT_PTRS.toNat ≤ H_ACCT_PTRS.toNat + (h H_WALK_IDX <<< 3)
    omega
  have htbl2 :
      WalkEval.val b h (.heapAddr H_ACCT_PTRS + .bin .lsh (.loadHeap .b8 H_WALK_IDX) (.lit 3)) + 8 ≤ 12416 := by
    change (H_ACCT_PTRS.toNat + (h H_WALK_IDX <<< 3)) + 8 ≤ 12416
    rw [hidx, Nat.shiftLeft_eq]
    change (H_ACCT_PTRS.toNat + idx * 8) + 8 ≤ 12416
    omega
  let h1 := WalkEval.set h H_WALK_PTR
    (WalkEval.val b h (.bin .and (.loadHeap .b8 H_WALK_PTR + .lit 10343 +
      .load .b8 (.loadHeap .b8 H_WALK_PTR) ACCT_DATALEN_OFF.toUInt16) (.lit 0xFFFFFFFFFFFFFFF8)))
  let h2 := WalkEval.set h1 H_WALK_IDX (WalkEval.val b h1 (.loadHeap .b8 H_WALK_IDX + 1))
  refine ⟨h2,
    .seq (.check hg1) (.seq (.check hg2) (.seq (.table htbl1 htbl2) (.seq .write .write))),
    ?_, ?_, ?_⟩
  · dsimp [h2, h1, WalkEval.set]
    rw [ite_eq_right (by decide : H_NUM_ACCTS ≠ H_WALK_IDX),
        ite_eq_right (by decide : H_NUM_ACCTS ≠ H_WALK_PTR), hnum]
  · dsimp [h2, WalkEval.set]
    change h1 H_WALK_IDX + 1 = idx + 1
    dsimp [h1, WalkEval.set]
    rw [ite_eq_right (by decide : H_WALK_IDX ≠ H_WALK_PTR), hidx]
  · dsimp [h2, h1, WalkEval.set]
    rw [ite_eq_right (by decide : H_WALK_PTR ≠ H_WALK_IDX)]
    change ((h H_WALK_PTR + 10343 + (readU64LE b (h H_WALK_PTR + ACCT_DATALEN_OFF)).toNat) / 8) * 8 = _
    rw [hptr, rec.datalen_eq]
    unfold nextAccountOffset ACCT_DATA_OFF ACCT_RESIZE_PAD; dsimp only; omega

private theorem walkEval_loop_of_slots
    {b : ByteArray} {W : World} {ms : List AccountMetaSpec} {os : List Nat}
    {d : Nat} {ix : ByteArray} {id : Pubkey}
    (buf : AgaveInputBuffer b W ms os d ix id)
    (hmsMax : ms.length ≤ MAX_ACCOUNTS)
    (hall : ∀ i (_hi : i < ms.length) (ho : i < os.length),
      b.get! os[i] = 0xFF ∧
      (readU64LE b (os[i] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN)
    (n : Nat) :
    ∀ (idx : Nat) (hi_o : idx < os.length) (h : WalkEval.Heap),
      idx + (n + 1) = ms.length →
      h H_NUM_ACCTS = ms.length →
      h H_WALK_IDX = idx →
      h H_WALK_PTR = os[idx] →
      ∃ k : WalkEval.Heap,
        WalkEval.Eval b (.whileLoop walkBody walkMore) h k ∧
        k H_WALK_PTR = d := by
  induction n with
  | zero =>
    intro idx hi_o h hrem hnum hidx hptr
    have hi_m : idx < ms.length := by omega
    obtain ⟨hff, hdlenLe⟩ := hall idx hi_m hi_o
    obtain ⟨k, hbody, knum, kidx, kptr⟩ :=
      walkEval_body_of_slot buf idx hi_m hi_o hmsMax hff hdlenLe h hnum hidx hptr
    have hend := buf.end_layout.2 idx hi_m hi_o (by omega) hff
    have hnot : ¬ WalkEval.holds b k walkMore := by
      unfold WalkEval.holds walkMore WalkEval.val
      dsimp only
      rw [kidx, knum]; omega
    exact ⟨k, .done hbody hnot, kptr.trans hend⟩
  | succ r ih =>
    intro idx hi_o h hrem hnum hidx hptr
    have hi_m : idx < ms.length := by omega
    have ho_len := buf.offsets_len
    obtain ⟨hff, hdlenLe⟩ := hall idx hi_m hi_o
    obtain ⟨m, hbody, mnum, midx, mptr⟩ :=
      walkEval_body_of_slot buf idx hi_m hi_o hmsMax hff hdlenLe h hnum hidx hptr
    have hi1_o : idx + 1 < os.length := by omega
    obtain ⟨_, hnxt⟩ := buf.slot_layout idx hi_m hi_o ((buf.dup_marker_iff idx hi_m hi_o).mp hff)
    have hsome := hnxt hi1_o
    rw [List.getElem?_eq_getElem hi1_o] at hsome
    have heqNext : nextAccountOffset os[idx] (W ms[idx].pubkey).data.size = os[idx + 1] :=
      (Option.some.inj hsome).symm
    have hyes : WalkEval.holds b m walkMore := by
      unfold WalkEval.holds walkMore WalkEval.val
      dsimp only
      rw [midx, mnum]; omega
    obtain ⟨k, hrest, kptr⟩ := ih (idx + 1) hi1_o m (by omega) mnum midx (mptr.trans heqNext)
    exact ⟨k, .more hbody hyes hrest, kptr⟩

/-- **[Mechanized] Bridge from `Stm.Exec` to `WalkEval.Eval` (`walkEval_eval_of_stmExec`)**:
    Any successful 64-bit `Stm.Exec` of `walkAccountsStm` on an `AgaveInputBuffer` yields a concrete
    `WalkEval.Eval` derivation, together with `DistinctAccountKeys ms` (`ProgramProofs.Shapes ms`)
    and exact heap pointer initialization `H_IX_PTR = d + 8`, `H_IX_LEN = ix.size`, `H_PROG_ID_PTR = d + 8 + ix.size`. -/
theorem walkEval_eval_of_stmExec
    {env : HostEnv} {subs : Subroutines} {b : ByteArray}
    {W : World} {ms : List AccountMetaSpec} {os : List Nat} {d : Nat} {ix : ByteArray} {id : Pubkey}
    {m0 mOut : GuestMem}
    (buf : AgaveInputBuffer b W ms os d ix id)
    (hinp : m0.input = b)
    (hd : RegionsDisjoint m0)
    (hhp : 12416 ≤ m0.heap.size)
    (hnoWrap : VADDR_INPUT.toNat + b.size < 2^64)
    (hexec : Stm.Exec env subs walkAccountsStm m0 mOut)
    (h0 : WalkEval.Heap) :
    ∃ k : WalkEval.Heap,
      WalkEval.Eval b walkAccountsStm h0 k ∧
      DistinctAccountKeys ms ∧
      k H_IX_PTR = d + 8 ∧
      k H_IX_LEN = ix.size ∧
      k H_PROG_ID_PTR = d + 8 + ix.size := by
  obtain ⟨hiOut, _, hwalk⟩ := walkEval_of_stmExec buf hinp hd hhp hnoWrap hexec
  obtain ⟨_, _, _, _, hshapes, hmsMax, hixGe1, hixLe32k, _, _, _, _, hslots⟩ := hwalk
  unfold walkAccountsStm
  dsimp only [Stm.all, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldl_cons, List.foldl_nil]
  let h1 := WalkEval.set h0 H_NUM_ACCTS (WalkEval.val b h0 (.load .b8 .inputAddr 0))
  have h1Num : h1 H_NUM_ACCTS = ms.length := by
    dsimp [h1, WalkEval.set]
    change (readU64LE b (0 + 0)).toNat = ms.length
    exact buf.count_word.2
  have hgMax : WalkEval.holds b h1
      { cond := .le, lhs := .loadHeap .b8 H_NUM_ACCTS, rhs := .lit MAX_ACCOUNTS.toUInt64 } := by
    simp only [WalkEval.holds, WalkEval.val, h1Num]
    have h16 : MAX_ACCOUNTS.toUInt64.toNat = MAX_ACCOUNTS := by decide
    rw [h16]; exact hmsMax
  let h2 := WalkEval.set h1 H_WALK_IDX (WalkEval.val b h1 0)
  let h3 := WalkEval.set h2 H_WALK_PTR (WalkEval.val b h2 (.inputAddr + .lit 8))
  have h3Num : h3 H_NUM_ACCTS = ms.length := by
    dsimp [h3, h2, WalkEval.set]
    rw [ite_eq_right (by decide : H_NUM_ACCTS ≠ H_WALK_PTR),
        ite_eq_right (by decide : H_NUM_ACCTS ≠ H_WALK_IDX), h1Num]
  have h3Idx : h3 H_WALK_IDX = 0 := by
    dsimp [h3, h2, WalkEval.set]
    rw [ite_eq_right (by decide : H_WALK_IDX ≠ H_WALK_PTR)]; rfl
  have h3Ptr : h3 H_WALK_PTR = 8 := by
    dsimp [h3, WalkEval.set]; rfl
  have hmid : ∃ hm : WalkEval.Heap,
      WalkEval.Eval b
        (.ite { cond := .gt, lhs := .loadHeap .b8 H_NUM_ACCTS, rhs := 0 }
          (.whileLoop walkBody walkMore) .nop) h3 hm ∧
      hm H_WALK_PTR = d := by
    by_cases hpos : 0 < ms.length
    · have hyes : WalkEval.holds b h3
          { cond := .gt, lhs := .loadHeap .b8 H_NUM_ACCTS, rhs := 0 } := by
        unfold WalkEval.holds; change 0 < h3 H_NUM_ACCTS; rw [h3Num]; exact hpos
      have hneNil : ms ≠ [] := by intro h; rw [h] at hpos; simp at hpos
      have h0_o : 0 < os.length := by rw [buf.offsets_len]; exact hpos
      have hf := buf.first_off hneNil
      rw [List.getElem?_eq_getElem h0_o] at hf
      have ho0 : os[0] = 8 := Option.some.inj hf
      have hall : ∀ i (hi : i < ms.length) (ho : i < os.length),
          b.get! os[i] = 0xFF ∧
          (readU64LE b (os[i] + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN := by
        intro i hi ho
        obtain ⟨hff, hdlen, _, _⟩ := hslots i hi ho
        rw [hiOut] at hff hdlen
        exact ⟨hff, hdlen⟩
      obtain ⟨hm, hloop, hmPtr⟩ :=
        walkEval_loop_of_slots buf hmsMax hall (ms.length - 1) 0 h0_o h3
          (by omega) h3Num h3Idx (h3Ptr.trans ho0.symm)
      exact ⟨hm, .yes hyes hloop, hmPtr⟩
    · have hno : ¬ WalkEval.holds b h3
          { cond := .gt, lhs := .loadHeap .b8 H_NUM_ACCTS, rhs := 0 } := by
        unfold WalkEval.holds; change ¬ (0 < h3 H_NUM_ACCTS); rw [h3Num]; exact hpos
      have hms0 : ms.length = 0 := by omega
      have hos0 : os = [] := List.eq_nil_of_length_eq_zero (buf.offsets_len.trans hms0)
      exact ⟨h3, .no hno .skip, h3Ptr.trans (buf.end_layout.1 hos0).symm⟩
  obtain ⟨hm, hbranchEval, hmPtr⟩ := hmid
  -- Finish with `readIxStm`
  unfold readIxStm
  dsimp only [Stm.all, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldl_cons, List.foldl_nil]
  let r1 := WalkEval.set hm H_IX_LEN (WalkEval.val b hm (.load .b8 (.loadHeap .b8 H_WALK_PTR) 0))
  have hr1Len : r1 H_IX_LEN = ix.size := by
    dsimp [r1, WalkEval.set]
    change (readU64LE b (hm H_WALK_PTR + 0)).toNat = ix.size
    rw [Nat.add_zero, hmPtr, buf.ix_layout.2.1]
  have hr1Ptr : r1 H_WALK_PTR = d := by
    dsimp [r1, WalkEval.set]
    rw [ite_eq_right (by decide : H_WALK_PTR ≠ H_IX_LEN), hmPtr]
  have hgGe1 : WalkEval.holds b r1 { cond := .ge, lhs := ixLen, rhs := 1 } := by
    unfold WalkEval.holds ixLen; change 1 ≤ r1 H_IX_LEN; rw [hr1Len]; exact hixGe1
  have hgLe32k : WalkEval.holds b r1 { cond := .le, lhs := ixLen, rhs := .lit 32768 } := by
    unfold WalkEval.holds ixLen; change r1 H_IX_LEN ≤ 32768; rw [hr1Len]; exact hixLe32k
  let r2 := WalkEval.set r1 H_IX_PTR (WalkEval.val b r1 (.loadHeap .b8 H_WALK_PTR + .lit 8))
  let r3 := WalkEval.set r2 H_PROG_ID_PTR (WalkEval.val b r2 (.loadHeap .b8 H_WALK_PTR + .lit 8 + ixLen))
  have hr2Ptr : r2 H_WALK_PTR = d := by
    dsimp [r2, WalkEval.set]; rw [ite_eq_right (by decide : H_WALK_PTR ≠ H_IX_PTR), hr1Ptr]
  have hr2Len : r2 H_IX_LEN = ix.size := by
    dsimp [r2, WalkEval.set]; rw [ite_eq_right (by decide : H_IX_LEN ≠ H_IX_PTR), hr1Len]
  refine ⟨r3,
    .seq .write (.seq (.check hgMax) (.seq .write (.seq .write
      (.seq hbranchEval
        (.seq .write (.seq (.check hgGe1) (.seq (.check hgLe32k) (.seq .write .write)))))))),
    hshapes, ?_, ?_, ?_⟩
  · dsimp [r3, r2, WalkEval.set]
    rw [ite_eq_right (by decide : H_IX_PTR ≠ H_PROG_ID_PTR)]
    change r1 H_WALK_PTR + 8 = d + 8
    rw [hr1Ptr]
  · dsimp [r3, WalkEval.set]
    rw [ite_eq_right (by decide : H_IX_LEN ≠ H_PROG_ID_PTR), hr2Len]
  · dsimp [r3, WalkEval.set]
    change r2 H_WALK_PTR + 8 + r2 H_IX_LEN = d + 8 + ix.size
    rw [hr2Ptr, hr2Len]

end Smashies.StmSound
