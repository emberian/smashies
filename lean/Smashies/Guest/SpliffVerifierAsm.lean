-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Guest.SpliffPages

/-! Research verifier. The guest checks both sumchecks and a full ring projection.
    [Open] Proof of the complete private predicate and stripe reduction. -/
namespace Smashies.SpliffVerifierAsm
open GuestDsl Sbpf Stm Layout Custody AccountWalk SpliffPages SpliffAbi

def i16 (n : Nat) : Int16 := Int16.ofNat n
def ld32 (d s : Reg) (o : Int16) : Insn := .ldx .b4 d s o
def st32 (d s : Reg) (o : Int16) : Insn := .stx .b4 d s o
def ld64 (d s : Reg) (o : Int16) : Insn := .ldx .b8 d s o
def st64 (d s : Reg) (o : Int16) : Insn := .stx .b8 d s o
def mov (d s : Reg) : Insn := .alu64Reg .mov d s
def movi (d : Reg) (v : Int32) : Insn := .alu64Imm .mov d v
def add (d s : Reg) : Insn := .alu64Reg .add d s
def addi (d : Reg) (v : Int32) : Insn := .alu64Imm .add d v
def sub (d s : Reg) : Insn := .alu64Reg .sub d s
def mul (d s : Reg) : Insn := .alu64Reg .mul d s
def muli (d : Reg) (v : Int32) : Insn := .alu64Imm .mul d v

def appendIndex := IX_TACHYON_BURN_AND_SETTLE + 1
def fpIndex := appendIndex + 1
def nttIndex := appendIndex + 2
def normsIndex := appendIndex + 3
def macIndex := appendIndex + 4
def canonIndex := appendIndex + 5

private def ci' (c : JmpCond) (r : Reg) (k : Int32) : Cond := ⟨c,r,.imm k⟩
private def cr (c : JmpCond) (r s : Reg) : Cond := ⟨c,r,.reg s⟩
private def reject (c : Cond) (e : Int32 := 202) := Code.guard c (some e)
private def ok : Code := .ops [movi r0 0]
private def shift (r : Reg) (k : Int32) := Insn.alu64Imm .rsh r k
private def mask (r : Reg) (k : Int32) := Insn.alu64Imm .and r k
private def copy (d s : Reg) (dst src n : Nat) : Code := .ops <|
  (List.range n).flatMap fun i => [ld64 r0 s (i16 (src+i*8)), st64 d r0 (i16 (dst+i*8))]

/-- r1 vault data, r2 contiguous cm0 and cm1. Each level persists prior
    left siblings, replaces the current child and resets all right siblings.
    Hash one contiguous 129-byte preimage per level. -/
def appendPairFn : Code :=
  let level (k : Nat) : Code := .all [
    .ops [mov r4 r8, mask r4 3, mov r5 r6, addi r5 (.ofNat (V_FRONTIER+k*128)),
      mov r3 r4, muli r3 32, add r3 r5],
    if k == 0 then copy r3 r7 0 0 8 else copy r3 r9 0 1536 4,
    .ops [movi r2 (.ofNat (k*32))],
    .all (((List.range 4).drop (if k == 0 then 2 else 1)).map fun j =>
      .unless (ci' .ge r4 (.ofNat (if k == 0 then 2 else j))) (copy r5 r2 (32*j) 0 4)),
    copy r9 r5 1281 0 16,
    .ops [mov r1 r9, addi r1 (.ofNat H_SHA_DESCS.toNat), movi r2 1, mov r3 r9, addi r3 1536,
      .callSyscall SYS_SOL_SHA256, shift r8 2],
    reject (ci' .ne r0 0) 100]
  .all [
    .ops [mov r6 r1, mov r7 r2, ld64 r8 r6 (i16 V_OFF_LEAF_COUNT), .alu64Imm .lsh r8 30, shift r8 30, mov r0 r8, mask r0 1],
    reject (ci' .ne r0 0) 100,
    .ops [.lddw r0 (SPLIFF_TREE_CAPACITY-2).toUInt64], reject (cr .gt r8 r0) 106,
    .ops [.stImm .b1 r9 1280 (.ofNat TAG_MERKLE_NODE.toNat),
      mov r0 r9, addi r0 1280, st64 r9 r0 H_SHA_DESCS.toInt16, .stImm .b8 r9 (H_SHA_DESCS+8).toInt16 129],
    .all ((List.range SPLIFF_TREE_DEPTH).map level),
    copy r6 r9 V_OFF_MERKLE_ROOT 1536 4,
    .ops [ld64 r3 r6 (i16 V_OFF_LEAF_COUNT), addi r3 2, st64 r6 r3 (i16 V_OFF_LEAF_COUNT),
      shift r3 1, mask r3 (.ofNat (SPLIFF_ROOT_HISTORY-1)), muli r3 32, add r3 r6],
    copy r3 r9 V_HISTORY 1536 4, ok]

/-- r1 output, r2 and r3 inputs, r4 optional addend. Operands are
    canonical. Split at 31 bits. 2^62 = 2 and 2^61 = 1 mod P61.
    cross < 2^62, low product < 2^62, doubled high product < 2^61. -/
def fp3MulAdd : Code :=
  let product (i j : Nat) : Code := .ops [
    ld64 r5 r2 (i16 (8*i)), ld64 r6 r3 (i16 (8*j)),
    mov r7 r5, mask r7 0x7fffffff, shift r5 31,
    mov r8 r6, mask r8 0x7fffffff, shift r6 31,
    mov r9 r5, mul r9 r6, muli r9 2,
    mul r5 r8, mul r6 r7, add r5 r6, mul r7 r8, add r9 r7,
    mov r6 r5, mask r6 0x3fffffff, .alu64Imm .lsh r6 31, shift r5 30,
    add r9 r6, add r9 r5, ld64 r8 fp (-8), .alu64Reg .mod r9 r8,
    muli r9 (if i+j ≥ 3 then 5 else 1), add r0 r9, .alu64Reg .mod r0 r8]
  .all [
    .ops [.lddw r8 P61.toUInt64, st64 fp r8 (-8)],
    .all ((List.range 3).map fun k => .all [
      .ops [movi r0 0],
      .all ((List.range 3).map fun i => product i ((k+3-i)%3)),
      .unless (ci' .eq r4 0) (.ops [ld64 r6 r4 (i16 (8*k)), add r0 r6, .alu64Reg .mod r0 r8]),
      .ops [st64 r1 r0 (i16 (8*k))]]), ok]

private def prime := Int32.ofNat P_LS
private def reduceLS (r : Reg) := Insn.alu64Imm .mod r prime

/-- r1 packed roots, r2 groups of 8, r3 unpacked u32 destination.
    Root fields are always followed by at least 32 more proof bytes. -/
def canonFn : Code := .all [
  .loop (.all [
    .all ((List.range 8).map fun i => .all [
      .ops [ld64 r0 r1 (i16 (31*i/8)), shift r0 (.ofNat (31*i%8)), mask r0 0x7fffffff],
      reject (ci' .ge r0 prime) 201,
      .ops [st32 r3 r0 (i16 (4*i))]]),
    .ops [addi r1 31, addi r3 32, addi r2 (-1)]]) (ci' .ne r2 0), ok]

private def fpCheck (p : Expr) : Stm := .all <|
  (List.range 3).map fun j => check .lt (rd p (8*j)) (num P61) ERR_NON_CANONICAL_FIELD

/-- Persist the running digest, round challenges and linear challenge.
    Rebuild the 6+6+3 bit equality tables on each continuation. -/
private def work := acctDataAddr 1 workOff
private def rounds := work + 32
private def gamma := work + 392
private def chunk := ptr 20480
private def low := ptr 2048
private def high := ptr 3584
private def top := ptr 5120
private def expanded := ptr H_VERIFIER_HIGH
private def virtualBase := 9216
def rowsPerPart := 4096
-- A custom row can carry fourteen terms. Keep each block within one
-- 4096-entry equality table and leave room for the densest legal input.
def customRows := 1024
private def strideSlot := 1488
def stage2Parts := (SPLIFF_KAPPA+1)/2

theorem crank_bounds :
    rowsPerPart * 8 = SPLIFF_M ∧ 1 + 2*(stage2Parts-1) = SPLIFF_KAPPA ∧
    32 + 15*24 = 392 ∧ 392 + 24 + SPLIFF_OUTER_ROUNDS*24 ≤ WORKSPACE_LEN ∧
    H_VERIFIER_HIGH + 128*48 ≤ 20480 ∧ 20480 + 257*24 ≤ HEAP_SIZE ∧
    2048 + (64+64+8)*24 ≤ virtualBase ∧ H_TMP_HASH1.toNat + 32 ≤ virtualBase ∧
    virtualBase + 128*24 ≤ H_ACCT_PTRS.toNat ∧
    H_VERIFIER_HIGH + 2*SPLIFF_NSIS*4 ≤ HEAP_SIZE ∧
    H_VERIFIER_HIGH + (SPLIFF_LEAF_RINGS+1)*1024 = H_TRANSFORM_WINDOW ∧ H_TRANSFORM_WINDOW + 2048 ≤ HEAP_SIZE ∧
    SPLIFF_NSIS*4 = 7168 ∧ V_FRONTIER + 128*SPLIFF_TREE_DEPTH < 32768 ∧
    SPLIFF_LEAF_SCALARS*SPLIFF_RESP_LINF_MAX^2 < 2^64 ∧
    2*(2^31-1)*(2^30-1) < 2^62 ∧
    (2^31-1)^2 + 2*(2^30-1)^2 + (2^30-1)*2^31 + 2^32 < 2^64 ∧
    7*(P61-1) < 2^64 := by decide

def eqIndex := appendIndex + 7
def expandIndex := appendIndex + 8
def adjointIndex := appendIndex + 6

private def weights (start bits : Nat) (base : Expr) : Stm :=
  let j := tmp 1152
  let half := tmp 1160
  let dst := tmp 1168
  let src := tmp 1176
  .all [save 1160 24, save 1184 (rounds + num (start*24)),
    .whileLoop (.all [save 1152 0,
      .whileLoop (.all [save 1176 (base+j), save 1168 (src+half),
        .callFn fpIndex dst src (tmp 1184) 0,
        .all ((List.range 3).map fun k =>
          .store .b8 src (8*k).toUInt16
            (.bin .mod (rd src (8*k) + num P61 - rd dst (8*k)) (num P61))),
        save 1152 (j+24)]) (test .lt j half),
      save 1160 (half*2), save 1184 (tmp 1184+24)]) (test .lt half (num (24*2^bits)))]

/-- Store (a,b,c,a+b,a+c,b+c) in split 31/30-bit words. The
    two tables occupy 128*48 bytes. -/
private def expandWeights : Stm :=
  let src := tmp 1152
  let dst := tmp 1160
  .all [save 1152 low, save 1160 expanded,
    .whileLoop (.all [
      .all ((List.range 6).map fun i =>
        let val := if i < 3 then rd src (8*i)
          else .bin .mod (rd src (if i == 5 then 8 else 0) +
            rd src (if i == 3 then 8 else 16)) (num P61)
        .all [save 1168 val, .store .b4 dst (8*i).toUInt16 (.bin .and (tmp 1168) 0x7fffffff),
          .store .b4 dst (8*i+4).toUInt16 (.bin .rsh (tmp 1168) 31)]),
      save 1152 (src+24), save 1160 (dst+48)]) (test .lt src (high+1536))]

/-- Return the three product limbs in r1, r2 and r3. Six base
    multiplications suffice. Cross products split at 30 bits since
    2^61 = 1. Each residue is canonical before scaling by five. -/
def eqFn : Code :=
  let product (i : Nat) : List Insn :=
    let lo := i16 (8*i)
    let hi := i16 (8*i+4)
    [ld32 r5 r2 lo, ld32 r6 r2 hi, ld32 r7 r3 (3072+lo), ld32 r8 r3 (3072+hi),
     mov r9 r5, mul r5 r7, mul r7 r6, mul r6 r8, muli r6 2, add r5 r6,
     mul r9 r8, add r7 r9, mov r8 r7, mask r8 0x3fffffff, .alu64Imm .lsh r8 31,
     shift r7 30, add r5 r8, add r5 r7, .alu64Reg .mod r5 r4,
     st64 fp r5 (-8-lo)]
  -- Hold the three diagonal products through all three combinations.
  -- Each unreduced final sum is less than 8*P61.
  .ops ([.lddw r4 P61.toUInt64] ++ (List.range 6).flatMap product ++ [
    ld64 r1 fp (-48), ld64 r2 fp (-32), ld64 r3 fp (-40),
    ld64 r5 fp (-8), ld64 r6 fp (-16), ld64 r7 fp (-24),
    .lddw r0 (2*P61).toUInt64,
    add r1 r0, sub r1 r6, sub r1 r7, .alu64Reg .mod r1 r4,
    muli r1 5, add r1 r5, .alu64Reg .mod r1 r4,
    add r2 r0, sub r2 r5, sub r2 r6, mov r8 r7, muli r8 5, add r2 r8, .alu64Reg .mod r2 r4,
    add r3 r0, sub r3 r5, sub r3 r7, add r3 r6, .alu64Reg .mod r3 r4])

/-- Transpose the local affine rows against eq(r,i). Fold W cyclically
    into 256 coefficients, and virtual inputs into a temporary 128-term
    polynomial. Its evaluation at gamma is accumulated with the bias.
    This diagnostic keeps virtual inputs distinct from committed inputs.
    The prover separately checks the fully substituted Cone.adjoint. -/
def adjointFn : Code :=
  let update (neg : Nat) : Code := .ops <|
    [r5,r7,r8].zipIdx.flatMap fun (limb,i) =>
      let k := i16 (8*i)
      [ld64 r0 r3 k] ++
      (if neg == 0 then [add r0 limb] else if neg == 1 then [add r0 r4, sub r0 limb]
       else [mov r9 r4, sub r9 limb, muli r9 (.ofNat neg), add r0 r9]) ++
      [.alu64Reg .mod r0 r4, st64 r3 r0 k]
  let committed := Code.ops [mask r3 255, muli r3 24, add r3 r6]
  let applyTerm : Code := .all [
    .ops [.ldx .b2 r3 r1 0, .ldx .b1 r9 r1 2],
    .ite (ci' .lt r3 32768) committed
      (.ite (ci' .eq r3 65535) (.ops [mov r3 r6, addi r3 (-24)])
        (.ops [mask r3 127, muli r3 24, .lddw r0 (VADDR_HEAP+virtualBase.toUInt64), add r3 r0])),
    .ite (ci' .eq r9 1) (update 0)
      (.ite (ci' .eq r9 254) (update 2) (.ite (ci' .eq r9 252) (update 4) (update 1))),
    .ops [addi r1 3, addi r2 (-1)]]
  .all [
    .ops [mov r6 r1, st64 fp r2 (-8), st64 fp r3 (-16), mov r9 r4,
      .lddw r0 VADDR_HEAP, ld64 r0 r0 (i16 strideSlot), sub r4 r0, st64 fp r4 (-24)],
    .loop (.all [
      .ops [addi r9 (-1), ld64 r7 fp (-8),
        mov r2 r9, mask r2 63, muli r2 48, add r2 r7,
        mov r3 r9, shift r3 6, mask r3 63, muli r3 48, add r3 r7],
      .call eqIndex,
      .ops [mov r5 r1, mov r7 r2, mov r8 r3,
        mov r1 r9, muli r1 4, ld64 r0 fp (-16), add r1 r0, ld32 r1 r1 8,
        add r1 r0, .ldx .b1 r2 r1 0, addi r1 1],
      .ite (ci' .eq r2 0)
        (.all [.ops [mov r3 r9], committed, update 0])
        (.all [.ops [st64 fp r9 (-40)], .loop applyTerm (ci' .ne r2 0), .ops [ld64 r9 fp (-40)]]),
      .ops [ld64 r0 fp (-24)]]) (cr .gt r9 r0), ok]

private def foldVirtual : Stm :=
  let q := tmp 1152
  let a := ptr 1200
  let b := ptr 1232
  .all [save 1152 (ptr (virtualBase+128*24)), save 1200 0, save 1208 0, save 1216 0,
    .whileLoop (.all [save 1152 (q-24), .callFn fpIndex b a gamma q,
      .memcpyWords a b 3]) (test .gt q (ptr virtualBase)),
    .callFn fpIndex chunk a gamma chunk]

private def claim := ptr 640
private def fs := ptr 704
private def roundPtr := tmp 744
private def roundStep : Stm :=
  let f := roundPtr
  let p := num P61
  .all [
    fpCheck f, fpCheck (f+24),
    .all ((List.range 3).map fun i =>
      let j := i*8
      save (864+j) (.bin .mod (rd claim j + num (3*P61) - rd f j * 2 - rd f (24+j)) p)),
    digest TAG_FS_SUMCHECK [(fs,32),(f,48)] (ptr 768),
    copy32 fs (ptr 768),
    .all ((List.range 3).map fun i =>
      save (800+8*i) (.bin .mod (.bin .and (rd fs (8*i)) p) p)),
    .memcpyWords (tmp 752) (ptr 800) 3, save 752 (tmp 752+24),
    .callFn fpIndex (ptr 832) (f+24) (ptr 800) (ptr 864),
    .callFn fpIndex claim (ptr 832) (ptr 800) f,
    save 744 (f + 48)]

/-- The outer batch uses an independent seed after the third root.
    Recompute eq(rs[0..12],t) from both sets of round challenges. -/
private def checkOuter (s p : Expr) : Stm :=
  let beta := ptr 1280
  let eq := ptr 1312
  let factor := ptr 1344
  let prod := ptr 1376
  let prev := tmp 1408
  let batch (out pos : Expr) := Stm.all [
    .callFn fpIndex (ptr 1440) beta (pos+48) (pos+24),
    .callFn fpIndex out beta (ptr 1440) pos]
  .all [
    .callFn canonIndex (p+num Spliff.Wire.u3) (num (SPLIFF_NSIS/8)) (ptr H_VERIFIER_HIGH) 0,
    digest TAG_FS_U3 [(s,288),(p,Spliff.Wire.outer)] fs,
    .all ((List.range 3).map fun k => save (1280+8*k)
      (.bin .mod (.bin .and (rd fs (8*k)) (num P61)) (num P61))),
    batch claim (p+num Spliff.Wire.terminal),
    save 1312 1, save 1320 0, save 1328 0, save 1408 rounds,
    save 744 (p+num Spliff.Wire.outer), save 752 (work+416),
    .whileLoop (.all [roundStep,
      .callFn fpIndex prod prev (ptr 800) 0,
      .all ((List.range 3).map fun i =>
        let j := i*8
        save (1344+j) (.bin .mod (rd prod j * 2 + num (2*P61 + if i == 0 then 1 else 0) -
          rd prev j - rd (ptr 800) j) (num P61))),
      .callFn fpIndex prod eq factor 0, .memcpyWords eq prod 3, save 1408 (prev+24)])
      (test .lt roundPtr (p+num Spliff.Wire.post)),
    .all ((List.range 3).map fun i => fpCheck (p+num (Spliff.Wire.post+i*24))),
    batch factor (p+num Spliff.Wire.post), .callFn fpIndex prod eq factor 0,
    .all ((List.range 3).map fun i => check .eq (rd claim (8*i)) (rd prod (8*i)) 202)]

private def clearDigest : Stm :=
  .all ((List.range 4).map fun i => .store .b8 work (8*i).toUInt16 0)

private def absorbRows (rows : Expr) (n : Nat) : Stm :=
  .all [descriptor H_SHA_DESCS.toNat 0 work 32, descriptor H_SHA_DESCS.toNat 1 rows (num n),
    .sha256 H_SHA_DESCS 2 (ptr 1536), copy32 work (ptr 1536)]

private def alpha : Stm :=
  let n := tmp 928
  let j := tmp 936
  .all [save 920 0, save 928 0,
    .whileLoop (.all [
      check .lt (tmp 920) 128 202,
      digest TAG_FS_ALPHA [(fs,32),(ptr 920,4)] (ptr 960), save 920 (tmp 920 + 1),
      save 936 0,
      .whileLoop (.all [save 1000 (rd (ptr 960+j) 0 .b1),
        .ite (test .lt (tmp 1000) 255)
          (.all [.store .b1 (ptr 2048+n) 0 (tmp 1000 - 127), save 928 (n+1)]) .nop,
        save 936 (j+1)]) (test .lt j 32)]) (test .lt n (num (SPLIFF_K*SPLIFF_TAU)))]

def distinctHash (a b : Expr) (err := ERR_INVALID_IX_DATA) : Stm :=
  let d := fun k => Expr.bin .xor (rd a k) (rd b k)
  check .ne (.bin .or (.bin .or (d 0) (d 8)) (.bin .or (d 16) (d 24))) 0 err

def stmtCheck (s : Expr) : Stm :=
  let act := rd s S_ACTION .b1
  let br := rd s S_BRANCH .b1
  .all [
    check .eq (rd s 0 .b4) (.lit SPLIFF_PROOF_MAGIC_U32.toUInt64),
    check .eq (rd s 4 .b1) 0,
    check .ge act 1, check .le act (num ACT_CROSS_MINI_PROP), check .lt (rd s S_ASSET .b1) (num NUM_SHIELDED_ASSETS),
    .ite (test .eq act (num ACT_FILL_ORDER))
      (.ite (test .ne br 128) (check .le br 1) .nop)
      (.ite (test .eq act (num ACT_PERP_SETTLE)) (check .le br 1)
        (.ite (test .eq act (num ACT_PROP_AMM)) (check .le br 1)
          (.ite (test .eq act (num ACT_CROSS_MINI_PROP))
            (.all [check .gt (rd s S_PRICE) 0, .ite (test .ne br 128) (check .eq br 0) .nop])
            (check .eq br 0)))),
    .ite (test .eq act 1) (check .gt (rd s S_IN) 0) (check .eq (rd s S_IN) 0),
    .ite (test .eq act 3) (check .gt (rd s S_OUT) 0) (check .eq (rd s S_OUT) 0),
    check .eq (rd s 272) 0, check .eq (rd s 280) 0,
    .all ([S_DOMAIN,S_ANCHOR,S_NF0,S_NF1,S_CM0,S_CM1].map fun k => check .ne (orWords (s+num k)) 0),
    distinctHash (s+num S_NF0) (s+num S_NF1), distinctHash (s+num S_CM0) (s+num S_CM1),
    .ite (test .ge act 4) (.ite (test .le act 7) (check .ne (orWords (s+num S_POLICY)) 0) .nop) .nop,
    .ite (test .eq act 5) (check .gt (rd s S_PRICE) 0) .nop,
    .ite (test .eq act 7) (check .gt (rd s S_PRICE) 0) .nop]

/-- With a preallocated signing receipt there are four accounts, or
five with a registered matcher at index 4. The PDA variant appends the
System Program after the same accounts, preserving the legacy start. -/
private def chooseCone (s : Expr) : Stm :=
  let hash := acctDataAddr 2 PAGE_HASH
  let policy := s + num S_POLICY
  let digest := acctDataAddr 4 PROP_SMSH
  let usesProp := test .ge (rd s S_ACTION .b1) (num ACT_PROP_AMM)
  let pinned := Stm.all [equal hash (num coneOffset) 203,
    .ite usesProp (check .eq (orWords policy) 0 203) .nop]
  let custom := Stm.all [
    check .ge (rd s S_ACTION .b1) (num ACT_PROP_AMM) 203,
    typed 4 PROP_LEN MAGIC_PROP, check .eq (rd (acctPtr 4) World.ACCT_WRITABLE_OFF .b1) 0 203,
    check .ne (orWords digest) 0 203, equal hash digest 203, equal policy digest 203]
  .ite (test .eq (.loadHeap .b8 H_NUM_ACCTS) 4) pinned
    (.ite (test .eq (orWords (acctKeyAddr 4)) 0) (.all [count 5,pinned]) custom)

private def initReceipt : FrameM Stm :=
  let freshReceipt := fresh 3 RECEIPT_LEN
  .ite (test .eq (.loadHeap .b8 H_NUM_ACCTS) 4) freshReceipt
    (.ite (test .eq (.loadHeap .b8 H_NUM_ACCTS) 6)
      (receiptPda 3 0 1 5)
      (.ite (test .eq (orWords (acctKeyAddr 4)) 0)
        (receiptPda 3 0 1 4) freshReceipt))

def beginStage1Frame : FrameM Stm := do
  let create ← initReceipt
  let rc := writable "receipt" 3
  let p := proof 1
  let s := ixPtr 1
  return .all [
    requireCountGe 4, check .le (.loadHeap .b8 H_NUM_ACCTS) 6, size (1+SPLIFF_STATEMENT_BYTES), ownedPage, sealedPage 1 3 proofLen,
    sealedSmsh 2, chooseCone s,
    stmtCheck s, check .eq (rd p) (.lit SPLIFF_PROOF_MAGIC_U32.toUInt64) 202,
    .callFn canonIndex (p+num Spliff.Wire.u1) (num (2*SPLIFF_NSIS/8)) (ptr H_VERIFIER_HIGH) 0,
    digest TAG_FS_U1 [(s,288),(p,Spliff.Wire.u2)] (ptr H_VERIFIER_LOW),
    digest TAG_FS_U2 [(ptr H_VERIFIER_LOW,32),(p+num Spliff.Wire.u2,Spliff.Wire.rootBytes)] fs,
    alpha, save 640 0, save 648 0, save 656 0, save 744 (p+num Spliff.Wire.rounds), save 752 rounds,
    .whileLoop roundStep (test .lt roundPtr (p+num Spliff.Wire.terminal)),
    fpCheck (p+num Spliff.Wire.terminal), fpCheck (p+num (Spliff.Wire.terminal+24)), fpCheck (p+num Spliff.Wire.mask),
    .callFn fpIndex (ptr 832) (p+num Spliff.Wire.terminal) (p+num (Spliff.Wire.terminal+24)) (p+num Spliff.Wire.mask),
    .all ((List.range 3).map fun i => check .eq (rd claim (8*i)) (rd (ptr 832) (8*i)) 202),
    digest TAG_FS_LINEAR [(fs,32),(acctDataAddr 2 PAGE_HASH,32)] (ptr 768),
    .all ((List.range 3).map fun k => .store .b8 gamma (8*k).toUInt16
      (.bin .mod (.bin .and (rd (ptr 768) (8*k)) (num P61)) (num P61))),
    checkOuter s p, clearDigest,
    create,
    -- RC_LINEAR is overwritten with the adjoint hash only at Stage 2.
    rc.copy RC_LINEAR (acctDataAddr 2 PAGE_HASH),
    rc.put 0 (.lit MAGIC_RECEIPT), rc.put RC_STATUS 0, rc.put RC_CURSOR (num SPLIFF_M),
    rc.copy RC_SCRATCH (acctKeyAddr 1),
    rc.copy RC_PROOF_HASH (acctDataAddr 1 PAGE_HASH),
    sha256Single s 288 (rc.data RC_DIGEST),
    rc.copyWords RC_STATEMENT s 36,
    rc.copy RC_TRANSCRIPT fs, rc.copyWords RC_CLAIM claim 3,
    pageRw.put PAGE_SEALED 2]

def beginStage1 := runFrame beginStage1Frame


/-- Partial DIT in Y = X^32, with natural odd-power slot order. -/
def nttFn : Code :=
  let tw (n : Nat) := Int32.ofNat (Field.modPow ZETA16 n P_LS)
  let load := (List.range 256).flatMap fun i =>
    [ld32 r0 r2 (i16 (4*i)), muli r0 (tw (i/32)), reduceLS r0,
     st32 r1 r0 (i16 (128*Spliff.reverse3 (i/32)+4*(i%32)))]
  let stages := (List.range 3).flatMap fun k =>
    let h := 2^k
    (List.range 128).flatMap fun l =>
      let j := l/32%h
      let i := l/32/h*(2*h)+j
      let a := i16 (128*i+4*(l%32))
      let b := i16 (128*(i+h)+4*(l%32))
      [ld32 r4 r1 a, ld32 r5 r1 b] ++
      (if j == 0 then [] else [muli r5 (tw (j*(8/h))), reduceLS r5]) ++
      [mov r0 r4, add r0 r5, reduceLS r0, st32 r1 r0 a,
       addi r4 prime, sub r4 r5, reduceLS r4, st32 r1 r4 b]
  .ops (load ++ stages ++ [movi r0 0])

/-- Four i22 values per 11 bytes. Two overlapping loads terminate
    exactly at byte eleven, including the very last group. -/
def normsFn : Code := .all [
  .ops [movi r4 64, ld64 r5 r3 0],
  .loop (.all [
    .ops [ld64 r7 r2 0, ld64 r8 r2 3],
    .all ((List.range 4).map fun i => .all [
      .ops [mov r0 (if i < 2 then r7 else r8),
        .alu64Imm .lsh r0 (.ofNat (42-(22*i-(if i < 2 then 0 else 24)))), .alu64Imm .arsh r0 42,
        mov r6 r0, addi r6 (.ofNat SPLIFF_RESP_LINF_MAX)],
      reject (ci' .gt r6 (.ofNat (2*SPLIFF_RESP_LINF_MAX))) 204,
      .ops [mov r6 r0, mul r6 r0, add r5 r6, addi r0 prime, reduceLS r0, st32 r1 r0 (i16 (4*i))]]),
    .ops [addi r1 16, addi r2 11, addi r4 (-1)]]) (ci' .ne r4 0),
  .ops [st64 r3 r5 0], ok]

/-- Expand one transformed ring. The last column negates the challenge.
    Select the sign once per slot before processing the 32 coefficients. -/
def expandFn : Code :=
  let slot (j : Nat) : Code :=
    let body (negate : Bool) := Code.ops <| (List.range 32).flatMap fun i =>
      let off := i16 (4*i)
      [ld32 r0 r2 off] ++
      (if negate then [movi r5 prime, sub r5 r0, mov r0 r5, reduceLS r0] else []) ++
      [st32 r1 r0 (128+off), muli r0 (.ofNat (Spliff.slotRoot j)), reduceLS r0, st32 r1 r0 off]
    .all [.ite (ci' .eq r3 1) (body true) (body false), .ops [addi r1 256, addi r2 128]]
  .all ((List.range 8).map slot ++ [ok])

/-- Four adjacent outputs share each load of a key coefficient. The
    reductions after four products include the previous canonical residue. -/
def macFn : Code :=
  let acc := [r0,r5,r6,r7]
  let terms := (List.range 32).flatMap fun j =>
    [ld32 r3 r2 (i16 (4*j))] ++
    acc.zipIdx.flatMap fun (a,k) =>
      [ld32 r8 r1 (i16 (128+4*k-4*j)), mul r8 r3, add a r8] ++
      if j%4 == 3 then [reduceLS a] else []
  let group := (acc.zipIdx.map fun (a,k) => ld32 a r4 (i16 (4*k))) ++ terms ++
    (acc.zipIdx.map fun (a,k) => st32 r4 a (i16 (4*k))) ++ [addi r1 16, addi r4 16]
  .all [
    .ops [st64 fp r3 (-8), st64 fp r1 (-16), movi r5 (.ofNat (SPLIFF_LEAF_RINGS+1)),
      st64 fp r5 (-24), mov r9 r4, addi r9 1024],
    .loop (.all [
      .ops [st64 fp r2 (-32), st64 fp r4 (-40), ld64 r2 fp (-16), ld64 r3 fp (-24),
        .lddw r1 (VADDR_HEAP+H_TRANSFORM_WINDOW.toUInt64)],
      .call expandIndex,
      .ops [ld64 r4 fp (-40), ld64 r2 fp (-32), ld64 r3 fp (-24),
        ld64 r1 fp (-16), addi r1 1024, st64 fp r1 (-16), .lddw r1 (VADDR_HEAP+H_TRANSFORM_WINDOW.toUInt64)],
      .unless (ci' .ne r3 1) (.ops [ld64 r2 fp (-8)]),
      .loop (.ops ((List.replicate 8 group).flatten ++ [addi r1 128, addi r2 128])) (cr .lt r4 r9),
      .ops [addi r4 (-1024), ld64 r5 fp (-24), addi r5 (-1), st64 fp r5 (-24)]]) (ci' .ne r5 0), ok]

private def transformed := ptr H_VERIFIER_HIGH
private def leaf := ptr 8192
private def roots := ptr 8192
private def recovered := ptr 2048
private def ringMask := ptr 5120

private def challenge (col : Nat) : Stm :=
  let n := tmp 1064
  let j := tmp 1072
  let a := tmp 1080
  let buf := ptr (4096+1024*col)
  .all [save 1056 0, save 1064 0, save 1048 (num col),
    .whileLoop (.all [
      check .lt (tmp 1056) 16 202,
      descriptor H_SHA_DESCS.toNat 0 (ptr H_VERIFIER_LOW) 32, descriptor H_SHA_DESCS.toNat 1 (ptr 1048) 1, descriptor H_SHA_DESCS.toNat 2 (ptr 1056) 4,
      .sha256 H_SHA_DESCS 3 (ptr 1120), save 1056 (tmp 1056+1), save 1072 0,
      .whileLoop (.all [save 1080 (buf + rd (ptr 1120+j) 0 .b1 * 4),
        .ite (test .lt n (num SPLIFF_CHAL_WEIGHT))
          (.ite (test .eq (rd a 0 .b4) 0)
            (.all [.ite (test .eq (.bin .and (rd (ptr 1120+j) 1 .b1) 1) 0)
              (.store .b4 a 0 1) (.store .b4 a 0 (num (P_LS-1))), save 1064 (n+1)]) .nop) .nop,
        save 1072 (j+2)]) (test .lt j 32)]) (test .lt n (num SPLIFF_CHAL_WEIGHT)),
    .callFn nttIndex (transformed+num (16384+1024*col)) buf 0 0]

private def bridge : Stm :=
  let p := proof 1
  let s := acctDataAddr 3 RC_STATEMENT
  let h := ptr 1160
  let red (e : Expr) : Expr := .bin .mod e (num P_LS)
  let k := tmp 1224
  let col (j : Nat) : Stm := .all [
    save 1200 (rd (roots+rd h j .b1*4) 0 .b4 + rd (roots+1024+rd h (8+j) .b1*4) 0 .b4 +
      rd (roots+2048+rd h (16+j) .b1*4) 0 .b4 + rd h (4*j) .b4),
    .all ((List.range 3).map fun i =>
      save 1200 (tmp 1200 + red (rd p (Spliff.Wire.terminal+j%2*24+i*8)) * num (15^i))),
    save 1200 (red (tmp 1200)), save 1224 (num (128*j)),
    .whileLoop (.all [save 1208 0,
      .all ((List.range SPLIFF_LEAF_RINGS).reverse.map fun i =>
        save 1208 (red (tmp 1208 * 15 + rd (transformed+k) (i*1024) .b4))),
      save 1216 (red (tmp 1200 * rd (transformed+k) 16384 .b4)),
      .store .b4 (ringMask+k) 0 (red (tmp 1208 + num P_LS - tmp 1216)), save 1224 (k+4)])
      (test .lt k (num (128*(j+1))))]
  .all [.callFn canonIndex (p+num Spliff.Wire.u1) 32 roots 0,
    .callFn canonIndex (p+num Spliff.Wire.u2) 32 (roots+1024) 0,
    .callFn canonIndex (p+num Spliff.Wire.u3) 32 (roots+2048) 0,
    digest TAG_FS_CASCADE [(s,288),(p,Spliff.Wire.leaf0)] h,
    .all ((List.range SPLIFF_SLOT_COUNT).map col)]

private def receipt := typedAcctRw "receipt" 3 RECEIPT_LEN MAGIC_RECEIPT

def continuation : Stm := .all [
  ownedPage, check .eq (acctDataLen 1) (num scratchLen), check .eq (get 1 PAGE_SEALED) 2 200,
  check .eq (get 1 PAGE_KIND) 3, receipt.guard,
  equal (receipt.data RC_SCRATCH) (acctKeyAddr 1),
  equal (receipt.data RC_PROOF_HASH) (acctDataAddr 1 PAGE_HASH)]

def resumeStage1 : Stm :=
  let cursor := receipt.get RC_CURSOR
  .all [count 4, size 1, continuation, check .eq (receipt.get RC_STATUS) 0 207,
    sealedSmsh 2, equal (acctDataAddr 2 PAGE_HASH) (receipt.data RC_LINEAR) 203,
    save strideSlot (num rowsPerPart),
    .ite (test .ge (receipt.get (RC_STATEMENT+S_ACTION) .b1) (num ACT_PROP_AMM))
      (.ite (test .ne (orWords (receipt.data (RC_STATEMENT+S_POLICY))) 0)
        (save strideSlot (num customRows)) .nop) .nop,
    check .le cursor (num SPLIFF_M), check .ge cursor (tmp strideSlot),
    .store .b8 low 0 1, .store .b8 top 0 1, weights 0 6 low, weights 12 3 top,
    .memcpyWords high (top + .bin .rsh (cursor-1) 12 * 24) 3,
    weights 6 6 high, expandWeights,
    .callFn adjointIndex (chunk+24) expanded (proof 2) cursor, foldVirtual, absorbRows chunk 6168,
    receipt.put RC_CURSOR (cursor - tmp strideSlot),
    .ite (test .eq cursor 0) (receipt.put RC_STATUS 1) .nop]

def verifyStage1Frame : FrameM Stm := .ite (test .eq ixLen 1) resumeStage1 beginStage1Frame
def verifyStage1Fn := runFrame verifyStage1Frame

/-- Seal the operator digest before reusing the accumulator. Reconstruct all
    transient transforms on every transaction from the sealed proof. -/
def verifyStage2Fn : Stm :=
  let p := proof 1
  let s := receipt.data RC_STATEMENT
  let i := tmp 1008
  let cursor := receipt.get RC_CURSOR
  let seed := p+num Spliff.Wire.challenge
  let prep := Stm.all [
    copy32 (ptr H_VERIFIER_LOW) seed, challenge 0,
    save 1008 0, save 1016 0,
    .whileLoop (.all [
      .callFn normsIndex (ptr 6144) (p+num Spliff.Wire.response+i*704) (ptr 1016) 0,
      .callFn nttIndex (transformed+i*1024) (ptr 6144) 0 0,
      save 1008 (i+1)]) (test .lt i (num SPLIFF_LEAF_RINGS)),
    check .le (tmp 1016) (num SPLIFF_RESP_L2_SQ_MAX) 204]
  let row (dst : Expr) := Stm.all [
    .callFn canonIndex (p+num Spliff.Wire.leaf0+cursor*992) 32 leaf 0,
    .callFn macIndex transformed (proof 2 + num (SPLIFF_BLK_RINGS*SPLIFF_NSIS*4) + cursor*16384)
      leaf dst,
    receipt.put RC_CURSOR (cursor+1)]
  .all [
    count 4, size 1, continuation, check .eq (receipt.get RC_STATUS) 1 207,
    sealedPage 2 1 vkLen, equal (acctDataAddr 2 PAGE_HASH) (num vkOffset) 203,
    sha256Single s 288 (ptr 640), equal (ptr 640) (receipt.data RC_DIGEST) 202,
    check .lt cursor (num (SPLIFF_KAPPA-1)) 207,
    prep, .ite (test .eq cursor 0)
      (.all [receipt.copy RC_LINEAR work, clearDigest,
        row recovered, absorbRows recovered 1024])
      (.all [row recovered, row (recovered+1024), absorbRows recovered 2048]),
    .ite (test .eq cursor (num SPLIFF_KAPPA)) (.all [
      bridge, digest TAG_FS_GAUSS [(s,288),(p,Spliff.Wire.challenge),(work,32),(ringMask,1024)] (ptr H_VERIFIER_LOW),
      equal (ptr H_VERIFIER_LOW) seed 202, receipt.put RC_STATUS 2]) .nop]

end Smashies.SpliffVerifierAsm
