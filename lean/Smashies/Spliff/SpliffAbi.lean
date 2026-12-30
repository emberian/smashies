-- SPDX-License-Identifier: AGPL-3.0-only
import PositiveConeGram.Reduction

/-! SPLIFF. These arithmetic checks do not establish a composed security
bound. In particular the pinned strict 128-bit Gram predicate is stronger
than the per-query guarantee for this 14-column fold. -/

namespace Smashies.SpliffAbi

open PositiveConeGram.Extraction
open PositiveConeGram.SchwartzZippel
open PositiveConeGram.SecurityReduction

def P_LS : Nat := 2147483249
def ZETA16 : Nat := 2056890868
def SPLIFF_SLOT_COUNT : Nat := 8
def SPLIFF_SLOT_DEG : Nat := 32
def SPLIFF_ROOT_BITS : Nat := 31
def SPLIFF_RESPONSE_BITS : Nat := 22

/-- Mersenne-61 prime `2^61 - 1` for exact integer-embedded Positive-Cone `Fp3` sumchecks. -/
def P61 : Nat := 2305843009213693951
def FP3_NONRESIDUE : Nat := 5

/-- Circuit & Stage-1 Positive-Cone dimensions. -/
def SPLIFF_K : Nat := 128
def SPLIFF_M : Nat := 32768
def SPLIFF_SHA_ROWS : Nat := 27648
def SPLIFF_ARITH_ROWS : Nat := 5120
def SPLIFF_TAU : Nat := 14
def SPLIFF_ALPHA_MAX : Nat := 127
def SPLIFF_Z_MAX : Nat := SPLIFF_K * SPLIFF_ALPHA_MAX -- 16,256
def SPLIFF_BIN1_ROWS : Nat := 256
def SPLIFF_MAX_CONE_L1 : Nat := 14

/-- `P_LS` Module-SIS / Module-LWE & CDT Level-9 terminal opening constants. -/
def SPLIFF_RING_DEG : Nat := 256
def SPLIFF_KAPPA : Nat := 7
def SPLIFF_NSIS : Nat := SPLIFF_KAPPA * SPLIFF_RING_DEG -- 1,792
def SPLIFF_RADIX : Nat := 15
def SPLIFF_DIGIT_BOUND : Nat := 7
def SPLIFF_PB_DIGITS : Nat := 8
def SPLIFF_BLK_RINGS : Nat := 256
def SPLIFF_BLK_DATA_RINGS : Nat := 250
def SPLIFF_LEAF_RINGS : Nat := 16
def SPLIFF_LEAF_SCALARS : Nat := SPLIFF_LEAF_RINGS * SPLIFF_RING_DEG -- 4,096
def SPLIFF_OUTER_ROUNDS : Nat := 12
def SPLIFF_LEAF_COLS : Nat := 1
def SPLIFF_CHAL_WEIGHT : Nat := 23

/-- Exact integer CDT radix-3 variance recurrence `v_0 = 64, v_{j+1} = 9 * v_j + 64` at Level 9. -/
def cdtVariance (n : Nat) := go n 64 where
  go : Nat → Nat → Nat
    | 0, v => v
    | i+1, v => go i (9*v + 64)

def SPLIFF_CDT_LEVEL : Nat := 9
def SPLIFF_CDT_VAR : Nat := cdtVariance SPLIFF_CDT_LEVEL -- 27,894,275,200
def SPLIFF_RESP_LINF_MAX : Nat := 1670160                -- ~10 * sigma_9 (< P_LS / 1200)
def SPLIFF_RESP_L2_SQ_MAX : Nat := (SPLIFF_CDT_VAR * SPLIFF_LEAF_SCALARS * 135) / 100

/-- 4-ary `SHA-256` Shielded Note Tree & Rolling Anchor Ring. -/
def SPLIFF_TREE_ARITY : Nat := 4
def SPLIFF_TREE_DEPTH : Nat := 16
def SPLIFF_TREE_CAPACITY : Nat := SPLIFF_TREE_ARITY ^ SPLIFF_TREE_DEPTH -- 4,294,967,296
def SPLIFF_ROOT_HISTORY : Nat := 64

/-- Shielded asset codes inside `cm = SHA256(0x20 || D || asset_u8 || value_u64 || owner_pk || salt)`. -/
def ASSET_MINT_A : Nat := 0
def ASSET_MINT_B : Nat := 1
def ASSET_OUTCOME_YES : Nat := 2
def ASSET_OUTCOME_NO : Nat := 3
def ASSET_AMM_LP : Nat := 4
def ASSET_PERP_POS : Nat := 5
def ASSET_PERP_LP : Nat := 6
def ASSET_PROP_LP : Nat := 7
def NUM_SHIELDED_ASSETS : Nat := 8

/-- Domain-separation tags for `SHA-256` commitments and Fiat-Shamir transcripts. -/
def TAG_MERKLE_NODE : UInt8 := 0x11
def TAG_NOTE_COMMIT : UInt8 := 0x20
def TAG_OWNER_PK    : UInt8 := 0x21
def TAG_NULLIFIER   : UInt8 := 0x22
def TAG_DUMMY_NF    : UInt8 := 0x23
def TAG_COVENANT    : UInt8 := 0x24
def TAG_COV_SPEC    : UInt8 := 0x25
def TAG_ORDER_POL   : UInt8 := 0x30
def TAG_FILL_SALT   : UInt8 := 0x31
def TAG_CANCEL_PK   : UInt8 := 0x32
def TAG_CROSS_LOT   : UInt8 := 0x34
def TAG_AMM_STATE   : UInt8 := 0x35
def TAG_PROP_STATE  : UInt8 := 0x38
def TAG_STEALTH     : UInt8 := 0x39
def TAG_TACHYON     : UInt8 := 0x3A
def TAG_EPOCH_PIR   : UInt8 := 0x3B
def TAG_TEE_ATTEST  : UInt8 := 0x3C
def MIN_KEEPER_BOND_DREGG : Nat := 1000000000
def TAG_PERP_POS    : UInt8 := 0x36
def TAG_PERP_STATE  : UInt8 := 0x37
def TAG_FS_U1       : UInt8 := 0x41
def TAG_FS_U2       : UInt8 := 0x42
def TAG_FS_U3       : UInt8 := 0x48
def TAG_FS_ALPHA    : UInt8 := 0x43
def TAG_FS_SUMCHECK : UInt8 := 0x44
def TAG_FS_CASCADE  : UInt8 := 0x45
def TAG_FS_LINEAR   : UInt8 := 0x47
def TAG_FS_GAUSS    : UInt8 := 0x46

/-- Action kinds bound into `SpliffStatement` (preventing prover-chosen relation switching). -/
def ACT_SHIELD_DEPOSIT    : Nat := 1
def ACT_SHIELD_TRANSFER   : Nat := 2
def ACT_SHIELD_WITHDRAW   : Nat := 3
def ACT_CREATE_ORDER      : Nat := 4
def ACT_FILL_ORDER        : Nat := 5
def ACT_CANCEL_ORDER      : Nat := 6
def ACT_CROSS_PAIR        : Nat := 7
def ACT_AMM_SWAP          : Nat := 8
def ACT_PARTITION_MINT    : Nat := 9
def ACT_PARTITION_REDEEM  : Nat := 10
def ACT_PERP_LP           : Nat := 11
def ACT_PERP_OPEN         : Nat := 12
def ACT_PERP_SETTLE       : Nat := 13
def ACT_PERP_EXPIRE       : Nat := 14
def ACT_PROP_AMM          : Nat := 15
def ACT_CROSS_MINI_PROP   : Nat := 16

def PERP_LEASE_SLOTS : Nat := 60
def PERP_MM_BPS : Nat := 500
def PERP_MAX_FUND_STEP : Nat := 100

/-- Solana `sBPFv3` loader & proof-staging account limits (`<= 2 MiB` mapped accounts, `< 96 KiB` proof). -/
def SPLIFF_MAX_ACCT_DATA_LEN : Nat := 2097152
def SPLIFF_PROOF_MAGIC_U32   : UInt32 := 0x464c5053 -- "SPLF" LE
def SPLIFF_MAX_PROOF_BYTES   : Nat := 65536
def SPLIFF_STATEMENT_BYTES   : Nat := 288

/-- Canonical `GramParams` instance for Smashies' 1-block `(M = 32,768, K = 128)` Stage-1 check. -/
def smashiesGramParams : GramParams :=
  { profileB4_strict_M20_K64 with
    q := P_LS
    kappa := SPLIFF_KAPPA
    d := SPLIFF_RING_DEG
    M := SPLIFF_M
    K := SPLIFF_K
    tau := SPLIFF_TAU
    bAlpha := SPLIFF_ALPHA_MAX
    nProj := SPLIFF_BIN1_ROWS
    beta0 := 182
    bProj := 6552 }

/-- Integer hypothesis of the small-polynomial invertibility criterion.
    The external ring theorem is not formalized here. The stronger MAC
    inequality also allows a reduced accumulator. -/
theorem ls_parameters :
    P_LS = 2^31 - 399 ∧ P_LS % 32 = 17 ∧
    P_LS^32 % 512 = 1 ∧ P_LS^16 % 512 ≠ 1 ∧
    (2 : Nat)^8 * 8^4 < P_LS ∧
    4 * (P_LS - 1)^2 < 2^64 ∧ P_LS - 1 + 4 * (P_LS - 1)^2 < 2^64 ∧
    (P_LS - 1)/2 ≤ (15^8 - 1)/2 ∧ SPLIFF_SLOT_COUNT*SPLIFF_SLOT_DEG = SPLIFF_RING_DEG ∧
    SPLIFF_NSIS = 1792 ∧ SPLIFF_LEAF_COLS = 1 ∧ SPLIFF_CHAL_WEIGHT = 23 := by decide

/-- The 14-fold error exponent is strictly between 104.89 and 104.90.
    Clearing denominators avoids rounding the upper endpoint down. -/
theorem fold_interval :
    let e := romPerQueryGramError SPLIFF_K (2*SPLIFF_ALPHA_MAX+1) SPLIFF_TAU
    e.num^100 * (1 <<< 10489) < e.den^100 ∧ e.den^100 < e.num^100 * (1 <<< 10490) := by decide

/-- Arithmetic only, conditional on the supplied block size and rate.
    No hardness hypothesis or attack cost follows from this scaling. -/
theorem post_forking_accounting :
    257 * 850 = 218450 ∧ 100 * (2 * 1000) ≤ 257 * 850 ∧
    257 * 850 < 128 * (2 * 1000) := by decide

set_option maxRecDepth 8192 in
theorem fold_error :
    romPerQueryGramError SPLIFF_K (2*SPLIFF_ALPHA_MAX+1) SPLIFF_TAU < Frac.twoNeg 104 ∧
    ¬ CertifiedStrictProfile smashiesGramParams := by decide

private def falling (n k : Nat) := go k 1 where
  go : Nat → Nat → Nat
    | 0, acc => acc
    | i+1, acc => go i ((n-i)*acc)

theorem challenge_space :
    2^131 * falling SPLIFF_CHAL_WEIGHT SPLIFF_CHAL_WEIGHT <
      falling SPLIFF_RING_DEG SPLIFF_CHAL_WEIGHT * 2^SPLIFF_CHAL_WEIGHT := by decide

/-- Arithmetic at the application parameters, including the row partition,
    centered digit coverage and a local cost model for Merkle append. -/
theorem spliff_abi_arithmetic_sound :
    smashiesGramParams.q = P_LS ∧ smashiesGramParams.tau = 14 ∧
    SPLIFF_SHA_ROWS + SPLIFF_ARITH_ROWS = SPLIFF_M ∧
    2 * SPLIFF_M * ((SPLIFF_MAX_CONE_L1 * SPLIFF_Z_MAX) ^ 2 + SPLIFF_Z_MAX ^ 2) < P61 ∧
    SPLIFF_Z_MAX = 16256 ∧ SPLIFF_Z_MAX ≤ (SPLIFF_RADIX ^ 4 - 1) / 2 ∧
    SPLIFF_LEAF_SCALARS = 2^SPLIFF_OUTER_ROUNDS ∧
    SPLIFF_M = 8*SPLIFF_LEAF_SCALARS ∧
    -- The projection and Gram dot products fit three quotient digits,
    -- even when signed Euclidean division rounds down.
    SPLIFF_K*1687*(SPLIFF_TAU*SPLIFF_ALPHA_MAX^2) ≤ 1687*P_LS ∧
    SPLIFF_M*SPLIFF_K*(SPLIFF_TAU*SPLIFF_ALPHA_MAX^2)*
      (SPLIFF_K*SPLIFF_TAU*SPLIFF_ALPHA_MAX^2 + SPLIFF_ALPHA_MAX) ≤ 1687*P61 ∧
    2*1687+1 = SPLIFF_RADIX^3 ∧
    (P_LS - 1) / 2 ≤ (SPLIFF_RADIX ^ SPLIFF_PB_DIGITS - 1) / 2 ∧
    3 * (2 ^ 64 - 1) < 2 ^ 66 ∧
    (2 ^ 64 - 1) ^ 2 < 2 ^ 128 ∧
    2 * SPLIFF_RESP_LINF_MAX < P_LS ∧
    531 + SPLIFF_TREE_DEPTH * (85 + 129 / 2) < 3500 := by
  decide

end Smashies.SpliffAbi
