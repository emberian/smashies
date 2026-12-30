-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffAbi
import Smashies.Vm.Sbpf

namespace Smashies.Layout

open Smashies.Sbpf

/-! ### On-Chain Account Discriminators (Little-Endian `u64`), Sizes & Offsets -/

def strToU64LE (s : String) : UInt64 :=
  let bs := s.toUTF8
  (List.range 8).foldl (fun acc k =>
    acc ||| ((bs.get! k).toUInt64 <<< (8 * k).toUInt64)) 0

def IX_INIT_VAULT := 1
def IX_WRITE_PAGE := 2
def IX_SEAL := 3
def IX_ABORT := 4
def IX_STAGE1 := 5
def IX_STAGE2 := 6
def IX_SETTLE_BASE := 6
def IX_KEEPER_REGISTER := 22
def IX_KEEPER_LEASE_OPEN := 23
def IX_KEEPER_LEASE_CLAIM := 24
def IX_KEEPER_LEASE_CLOSE := 25
def IX_ROLLOVER_TREE := 26
def IX_FILL_EXTERNAL_DEX := 27
def IX_DELEGATED_CANCEL := 28
def IX_REQUEST_EXIT := 29
def IX_FORCE_EXIT := 30
def IX_INIT_TACHYON_SHARD := 31
def IX_ROLLOVER_TACHYON_SHARD := 32
def IX_CROSS_MINI_PROP := 33
def IX_INIT_SERVERLESS_PERP := 34
def IX_TACHYON_BURN_AND_SETTLE := 35
def V1_PACKET_BYTES := 4096
def MAX_CU := 1400000

def MAGIC_VAULT_U64 := strToU64LE "SPLFVLT1"
def MAGIC_ORDER_U64 := strToU64LE "SPLFORD1"
def MAGIC_NULLIFIER_U64 := strToU64LE "SPLFSPNT"
def MAGIC_SCRATCH_U64 := strToU64LE "SPLFPAG1"
def MAGIC_RECEIPT := strToU64LE "SPLFRCP1"
def MAGIC_POOL := strToU64LE "SPLFAMM1"
def MAGIC_MARKET := strToU64LE "SPLFOUT1"

open Smashies.SpliffAbi

def V_OFF_AUTHORITY := 8
def V_OFF_PYTH_FEED := 40
def V_OFF_RESERVE_ATA := 72
def V_OFF_MERKLE_ROOT := 104
def V_OFF_LEAF_COUNT := 136
def V_OFF_POOL_BAL := 144 -- aggregate external liabilities for A/B
def V_MINT_A := 160
def V_MINT_B := 192
def V_RESERVE_B := 224
def V_POOL := 256
def V_MARKET := 288
def V_PERP := 320
def V_PROP := 352
def V_DECIMALS_A := V_PROP + 32
def V_DECIMALS_B := V_DECIMALS_A + 1
def V_TACHYON := V_DECIMALS_A + 2
def V_FRONTIER := V_DECIMALS_A + 8
def MAX_STAGING_SLOTS := 20
def V_HISTORY := V_FRONTIER + SPLIFF_TREE_DEPTH * SPLIFF_TREE_ARITY * 32
def VAULT_DATA_LEN := V_HISTORY + SPLIFF_ROOT_HISTORY * 32

def ORDER_DATA_LEN := 256
def O_OFF_STATUS := 8
def O_OFF_VAULT := 16
def O_ID := 48
def O_OFF_POLICY_ROOT := 80
def O_ESCROW := 112
def O_GENERATION := 144
def O_LAST_SLOT := 152
def O_CANCEL_AUTH := 160
def O_REFUND0 := 192
def O_REFUND1 := 224
def ORDER_STATUS_ACTIVE := 1
def ORDER_STATUS_SMASHED := 2
def ORDER_STATUS_CANCELLED := 3
def N_OFF_SPENT := 8
def N_OFF_NULLIFIER := 16
def NULLIFIER_DATA_LEN := 48
def MAGIC_TACHYON := strToU64LE "SPLFTCH1"
def TACHYON_LEN := 120
def T_SHARD := 40
def T_DEPTH := 41
def T_WINDOW := 48
def T_ACTIVE := 56
def T_UNION := 88
def VENUE_STATE := 40
def POOL_LEN := 72
def M_STRIKE := 72
def M_END := 80
def M_WIN := 88
def MARKET_LEN := 96

def MAGIC_PROP := strToU64LE "SPLFPRM1"
def PROP_LEN := 128
def PROP_FAIRNESS := 72
def PROP_DRAWDOWN := 80
def PROP_STALE := 88
def PROP_CONE := 96

def MAGIC_PERP := strToU64LE "SPLFPRP1"
def MAGIC_LEASE := strToU64LE "SPLFLSE1"
def PERP_LEN := 72
def P_PUBLIC := PERP_LEN
def P_AGGREGATES := P_PUBLIC + 8
def PUBLIC_PERP_LEN := P_AGGREGATES + 48

def settlementParameters : List (String × Nat) := [
  ("IX_INIT_TACHYON_SHARD", IX_INIT_TACHYON_SHARD),
  ("IX_ROLLOVER_TACHYON_SHARD", IX_ROLLOVER_TACHYON_SHARD),
  ("IX_CROSS_MINI_PROP", IX_CROSS_MINI_PROP),
  ("IX_INIT_SERVERLESS_PERP", IX_INIT_SERVERLESS_PERP),
  ("IX_TACHYON_BURN_AND_SETTLE", IX_TACHYON_BURN_AND_SETTLE),
  ("ACT_CROSS_MINI_PROP", ACT_CROSS_MINI_PROP),
  ("V_TACHYON", V_TACHYON),
  ("TACHYON_LEN", TACHYON_LEN), ("T_SHARD", T_SHARD), ("T_DEPTH", T_DEPTH),
  ("T_WINDOW", T_WINDOW), ("T_ACTIVE", T_ACTIVE), ("T_UNION", T_UNION),
  ("P_PUBLIC", P_PUBLIC), ("P_AGGREGATES", P_AGGREGATES), ("PUBLIC_PERP_LEN", PUBLIC_PERP_LEN)]

def L_VAULT := 8
def L_MARKET := 40
def L_ID := 72
def L_POSITION := 104
def L_BENEFICIARY := 136
def L_MATURITY := 168
def L_STATUS := 176
def LEASE_LEN := 184

def MAGIC_KEEPER_NODE := strToU64LE "SPLFKPR1"
def K_OPERATOR := 8
def K_BOND_ATA := 40
def K_BONDED := 72
def K_MIN_PARK := 80
def K_MIN_BOUNTY := 88
def K_PLATFORM := 96
def K_MEASUREMENT := 104
def K_BINDING := 152
def K_ENDPOINT := 184
def K_STATUS := 216
def KEEPER_NODE_LEN := 224

def MAGIC_DREGG_LEASE := strToU64LE "SPLFDRG1"
def D_OWNER := 8
def D_NODE := 40
def D_ESCROW := 72
def D_TARGET := 104
def D_JOB := 136
def D_PRINCIPAL := 168
def D_REMAINING := 176
def D_RATE := 184
def D_PROGRESS := 192
def D_STATUS := 200
def DREGG_LEASE_LEN := 208

def MAGIC_EPOCH_ROOT := strToU64LE "SPLFEPC1"
def E_VAULT := 8
def E_EPOCH := 40
def E_ROOT := 48
def EPOCH_ROOT_LEN := 80

def MAGIC_EXIT := strToU64LE "SPLFEXT1"
def EXIT_LEN := 176
def X_VAULT := 8
def X_VENUE := 40
def X_STATE := 72
def X_REQUESTER := 104
def X_ID := 136
def X_REQUESTED := 144
def X_DEADLINE := 152
def EXIT_GRACE := 150

def PAGE_KIND := 48
def PAGE_SEALED := 56
def PAGE_HASH := 64
def SCRATCH_HEADER_LEN := 96
def WORKSPACE_LEN := 2048
def RC_STATUS := 8
def RC_SCRATCH := 16
def RC_DIGEST := 48
def RC_STATEMENT := 80
def RC_TRANSCRIPT := RC_STATEMENT + SPLIFF_STATEMENT_BYTES
def RC_CLAIM := RC_TRANSCRIPT + 32
def RC_PROOF_HASH := RC_CLAIM + 24
def RC_CURSOR := RC_PROOF_HASH + 32
def RC_LINEAR := RC_CURSOR + 8
def RECEIPT_LEN := RC_LINEAR + 32
def MAX_ACCOUNTS := 16

def S_ACTION := 5
def S_ASSET := 6
def S_BRANCH := 7
def S_DOMAIN := 8
def S_ANCHOR := 40
def S_NF0 := 72
def S_NF1 := 104
def S_CM0 := 136
def S_CM1 := 168
def S_POLICY := 200
def S_IN := 232
def S_OUT := 240
def S_PRICE := 248
def S_CONF := 256
def S_SLOT := 264

-- PriceUpdateV2 with VerificationLevel.Full
def PYTH_DATA_LEN : Nat := 134
def PYTH_DISCRIMINATOR : UInt64 := 14840625886530892066
def PYTH_FEED : Nat := 41
def PYTH_PRICE : Nat := 73
def PYTH_CONF : Nat := 81
def PYTH_EXP : Nat := 89
def PYTH_TIME : Nat := 93

/-- Standard SPL Token Account layout (`165` bytes):
    `0..32`: `mint`, `32..64`: `owner`, `64..72`: `amount (u64)`, `108`: `state == 1 (Initialized)`. -/
def SPL_TOKEN_DATA_LEN  : Nat := 165
def SPL_OFF_MINT        : Nat := 0
def SPL_OFF_OWNER       : Nat := 32
def SPL_OFF_AMOUNT      : Nat := 64
def SPL_OFF_STATE       : Nat := 108

/-! ### 3. Program Error Codes (`r0 != 0` triggers atomic Solana transaction rollback) -/

def ERR_INVALID_IX_DATA      : Int32 := 100
def ERR_STALE_ORACLE         : Int32 := 101
def ERR_ORDER_NOT_ACTIVE     : Int32 := 102
def ERR_ORDER_EXPIRED        : Int32 := 103
def ERR_ZERO_RUG_INBOX       : Int32 := 104
def ERR_SLIPPAGE_FLOOR       : Int32 := 105
def ERR_FEE_OVERFLOW         : Int32 := 106
def ERR_INVALID_INBOX_CM     : Int32 := 107
def ERR_NULLIFIER_SMASHED    : Int32 := 108
def ERR_DUPLICATE_ACCOUNT    : Int32 := 109
def ERR_NOT_ENOUGH_ACCOUNTS  : Int32 := 110
def ERR_MISSING_SIGNATURE    : Int32 := 111
def ERR_WRONG_OWNER          : Int32 := 112
def ERR_ALREADY_INITIALIZED  : Int32 := 113
def ERR_UNINITIALIZED        : Int32 := 114
def ERR_INVALID_PDA_SEEDS    : Int32 := 115
def ERR_CROSS_VAULT_MISMATCH : Int32 := 116
def ERR_CLOCK_WINDOW_SKEW    : Int32 := 117
def ERR_RESERVE_UNDERFLOW    : Int32 := 118
def ERR_INCOMPLETE_SCRATCH   : Int32 := 200
def ERR_NON_CANONICAL_FIELD  : Int32 := 201
def ERR_SPLIFF_PROOF_REJECTED  : Int32 := 202

/-! ### 4. Static scratch offsets from the sBPFv3 heap base

[Mechanized] static_heap_fits_in_32k checks 12288 + 16 * 8 ≤ 32768.
Custody.cpi_space checks the pointer table ends by 12416, the CPI pre-state
buffer ends by 13056 and 13056 + 1024 < 32768. [Open] Whole-program memory disjointness, including computed addresses
and the lifetimes of reused scratch regions.
-/

def H_ACCT_PTRS     : UInt16 := 12288 -- 16 canonical account pointers
def H_NUM_ACCTS     : UInt16 := 64     -- `8`B: `num_accounts`
def H_IX_PTR        : UInt16 := 72     -- `8`B: pointer to `ix_data[0]`
def H_IX_LEN        : UInt16 := 80     -- `8`B: `ix_data.len()`
def H_PROG_ID_PTR   : UInt16 := 88     -- `8`B: pointer to `program_id` (`32`B)
def H_CLOCK_BUF     : UInt16 := 96     -- `40`B: `Clock` sysvar (`slot` @ `96`, `unix_ts` @ `128`)
def H_SHA_DESCS     : UInt16 := 144    -- `8 * 16 = 128`B: `sol_sha256` slice descriptors `(ptr, len)`
def H_PDA_SEEDS     : UInt16 := 272    -- `4 * 16 = 64`B: `sol_try_find_program_address` seed descriptors
def H_PDA_OUT       : UInt16 := 336    -- `32`B: derived PDA output + `1`B bump @ `368`
def H_PDA_BUMP      : UInt16 := 368    -- `8`B
def H_HASH_TMP      : UInt16 := 416    -- `128`B: scratch tag/preimage bytes for `sol_sha256`
-- The proof verifier borrows [376,12288) during its call.
def H_VERIFIER_END  : Nat := 12288

theorem static_heap_fits_in_32k : H_VERIFIER_END + 16 * 8 ≤ HEAP_SIZE := by decide

end Smashies.Layout
