-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Lang.Schema

namespace Smashies.Layout

open Smashies.Sbpf Smashies.Lang Smashies.SpliffAbi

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

def MAX_STAGING_SLOTS := 20
def MAX_ACCOUNTS := 16
def WORKSPACE_LEN := 2048
def EXIT_GRACE := 150
def ORDER_STATUS_ACTIVE := 1
def ORDER_STATUS_SMASHED := 2
def ORDER_STATUS_CANCELLED := 3

/-! ### Account and wire records -/

def vaultSchema : RecordSchema where
  name := "vault"
  magic := some "SPLFVLT1"
  fields := [
    ⟨"authority", .bytes 32⟩, ⟨"pyth_feed", .bytes 32⟩, ⟨"reserve_ata", .bytes 32⟩,
    ⟨"merkle_root", .bytes 32⟩, ⟨"leaf_count", .u64⟩, ⟨"pool_bal", .arr 2 .u64⟩,
    ⟨"mint_a", .bytes 32⟩, ⟨"mint_b", .bytes 32⟩, ⟨"reserve_b", .bytes 32⟩, ⟨"pool", .bytes 32⟩,
    ⟨"market", .bytes 32⟩, ⟨"perp", .bytes 32⟩, ⟨"prop", .bytes 32⟩, ⟨"decimals_a", .u8⟩,
    ⟨"decimals_b", .u8⟩, ⟨"tachyon", .u8⟩, ⟨"reserved", .pad 5⟩,
    ⟨"frontier", .arr SPLIFF_TREE_DEPTH (.arr SPLIFF_TREE_ARITY (.bytes 32))⟩,
    ⟨"history", .arr SPLIFF_ROOT_HISTORY (.bytes 32)⟩]

def MAGIC_VAULT_U64 := strToU64LE (vaultSchema.magic.get (by decide))
def V_OFF_AUTHORITY := vaultSchema.offsetOf "authority"
def V_OFF_PYTH_FEED := vaultSchema.offsetOf "pyth_feed"
def V_OFF_RESERVE_ATA := vaultSchema.offsetOf "reserve_ata"
def V_OFF_MERKLE_ROOT := vaultSchema.offsetOf "merkle_root"
def V_OFF_LEAF_COUNT := vaultSchema.offsetOf "leaf_count"
def V_OFF_POOL_BAL := vaultSchema.offsetOf "pool_bal"
def V_MINT_A := vaultSchema.offsetOf "mint_a"
def V_MINT_B := vaultSchema.offsetOf "mint_b"
def V_RESERVE_B := vaultSchema.offsetOf "reserve_b"
def V_POOL := vaultSchema.offsetOf "pool"
def V_MARKET := vaultSchema.offsetOf "market"
def V_PERP := vaultSchema.offsetOf "perp"
def V_PROP := vaultSchema.offsetOf "prop"
def V_DECIMALS_A := vaultSchema.offsetOf "decimals_a"
def V_DECIMALS_B := vaultSchema.offsetOf "decimals_b"
def V_TACHYON := vaultSchema.offsetOf "tachyon"
def V_FRONTIER := vaultSchema.offsetOf "frontier"
def V_HISTORY := vaultSchema.offsetOf "history"
def VAULT_DATA_LEN := vaultSchema.byteSize

def orderSchema : RecordSchema where
  name := "order"
  magic := some "SPLFORD1"
  fields := [
    ⟨"status", .u64⟩, ⟨"vault", .bytes 32⟩, ⟨"id", .bytes 32⟩, ⟨"policy_root", .bytes 32⟩,
    ⟨"escrow", .bytes 32⟩, ⟨"generation", .u64⟩, ⟨"last_slot", .u64⟩, ⟨"cancel_auth", .bytes 32⟩,
    ⟨"refund0", .bytes 32⟩, ⟨"refund1", .bytes 32⟩]

def MAGIC_ORDER_U64 := strToU64LE (orderSchema.magic.get (by decide))
def O_OFF_STATUS := orderSchema.offsetOf "status"
def O_OFF_VAULT := orderSchema.offsetOf "vault"
def O_ID := orderSchema.offsetOf "id"
def O_OFF_POLICY_ROOT := orderSchema.offsetOf "policy_root"
def O_ESCROW := orderSchema.offsetOf "escrow"
def O_GENERATION := orderSchema.offsetOf "generation"
def O_LAST_SLOT := orderSchema.offsetOf "last_slot"
def O_CANCEL_AUTH := orderSchema.offsetOf "cancel_auth"
def O_REFUND0 := orderSchema.offsetOf "refund0"
def O_REFUND1 := orderSchema.offsetOf "refund1"
def ORDER_DATA_LEN := orderSchema.byteSize

def nullifierSchema : RecordSchema where
  name := "nullifier"
  magic := some "SPLFSPNT"
  fields := [
    ⟨"spent", .u64⟩, ⟨"nullifier", .bytes 32⟩]

def MAGIC_NULLIFIER_U64 := strToU64LE (nullifierSchema.magic.get (by decide))
def N_OFF_SPENT := nullifierSchema.offsetOf "spent"
def N_OFF_NULLIFIER := nullifierSchema.offsetOf "nullifier"
def NULLIFIER_DATA_LEN := nullifierSchema.byteSize

def tachyonShardSchema : RecordSchema where
  name := "tachyonShard"
  magic := some "SPLFTCH1"
  fields := [
    ⟨"vault", .bytes 32⟩, ⟨"shard", .u8⟩, ⟨"depth", .u8⟩, ⟨"reserved", .pad 6⟩, ⟨"window", .u64⟩,
    ⟨"active", .bytes 32⟩, ⟨"union", .bytes 32⟩]

def MAGIC_TACHYON := strToU64LE (tachyonShardSchema.magic.get (by decide))
def T_SHARD := tachyonShardSchema.offsetOf "shard"
def T_DEPTH := tachyonShardSchema.offsetOf "depth"
def T_WINDOW := tachyonShardSchema.offsetOf "window"
def T_ACTIVE := tachyonShardSchema.offsetOf "active"
def T_UNION := tachyonShardSchema.offsetOf "union"
def TACHYON_LEN := tachyonShardSchema.byteSize

private def venueFields : List FieldDecl := [⟨"vault", .bytes 32⟩, ⟨"state", .bytes 32⟩]

def poolSchema : RecordSchema where
  name := "pool"
  magic := some "SPLFAMM1"
  fields := venueFields

def MAGIC_POOL := strToU64LE (poolSchema.magic.get (by decide))
def VENUE_STATE := poolSchema.offsetOf "state"
def POOL_LEN := poolSchema.byteSize

def marketSchema : RecordSchema where
  name := "market"
  magic := some "SPLFOUT1"
  fields := venueFields ++ [
    ⟨"strike", .u64⟩, ⟨"end", .u64⟩, ⟨"win", .u64⟩]

def MAGIC_MARKET := strToU64LE (marketSchema.magic.get (by decide))
def M_STRIKE := marketSchema.offsetOf "strike"
def M_END := marketSchema.offsetOf "end"
def M_WIN := marketSchema.offsetOf "win"
def MARKET_LEN := marketSchema.byteSize

def propSchema : RecordSchema where
  name := "prop"
  magic := some "SPLFPRM1"
  fields := venueFields ++ [
    ⟨"fairness", .u64⟩, ⟨"drawdown", .u64⟩, ⟨"stale", .u64⟩, ⟨"cone", .bytes 32⟩]

def MAGIC_PROP := strToU64LE (propSchema.magic.get (by decide))
def PROP_FAIRNESS := propSchema.offsetOf "fairness"
def PROP_DRAWDOWN := propSchema.offsetOf "drawdown"
def PROP_STALE := propSchema.offsetOf "stale"
def PROP_CONE := propSchema.offsetOf "cone"
def PROP_LEN := propSchema.byteSize

def perpSchema : RecordSchema where
  name := "perp"
  magic := some "SPLFPRP1"
  fields := venueFields

def MAGIC_PERP := strToU64LE (perpSchema.magic.get (by decide))
def PERP_LEN := perpSchema.byteSize

def publicPerpSchema : RecordSchema where
  name := "publicPerp"
  magic := perpSchema.magic
  fields := perpSchema.fields ++ [
    ⟨"public", .u64⟩, ⟨"aggregates", .arr 6 .u64⟩]

def P_PUBLIC := publicPerpSchema.offsetOf "public"
def P_AGGREGATES := publicPerpSchema.offsetOf "aggregates"
def PUBLIC_PERP_LEN := publicPerpSchema.byteSize

def leaseSchema : RecordSchema where
  name := "lease"
  magic := some "SPLFLSE1"
  fields := [
    ⟨"vault", .bytes 32⟩, ⟨"market", .bytes 32⟩, ⟨"id", .bytes 32⟩, ⟨"position", .bytes 32⟩,
    ⟨"beneficiary", .bytes 32⟩, ⟨"maturity", .u64⟩, ⟨"status", .u64⟩]

def MAGIC_LEASE := strToU64LE (leaseSchema.magic.get (by decide))
def L_VAULT := leaseSchema.offsetOf "vault"
def L_MARKET := leaseSchema.offsetOf "market"
def L_ID := leaseSchema.offsetOf "id"
def L_POSITION := leaseSchema.offsetOf "position"
def L_BENEFICIARY := leaseSchema.offsetOf "beneficiary"
def L_MATURITY := leaseSchema.offsetOf "maturity"
def L_STATUS := leaseSchema.offsetOf "status"
def LEASE_LEN := leaseSchema.byteSize

def keeperNodeSchema : RecordSchema where
  name := "keeperNode"
  magic := some "SPLFKPR1"
  fields := [
    ⟨"operator", .bytes 32⟩, ⟨"bond_ata", .bytes 32⟩, ⟨"bonded", .u64⟩, ⟨"min_park", .u64⟩,
    ⟨"min_bounty", .u64⟩, ⟨"platform", .u64⟩, ⟨"measurement", .bytes 48⟩, ⟨"binding", .bytes 32⟩,
    ⟨"endpoint", .bytes 32⟩, ⟨"status", .u64⟩]

def MAGIC_KEEPER_NODE := strToU64LE (keeperNodeSchema.magic.get (by decide))
def K_OPERATOR := keeperNodeSchema.offsetOf "operator"
def K_BOND_ATA := keeperNodeSchema.offsetOf "bond_ata"
def K_BONDED := keeperNodeSchema.offsetOf "bonded"
def K_MIN_PARK := keeperNodeSchema.offsetOf "min_park"
def K_MIN_BOUNTY := keeperNodeSchema.offsetOf "min_bounty"
def K_PLATFORM := keeperNodeSchema.offsetOf "platform"
def K_MEASUREMENT := keeperNodeSchema.offsetOf "measurement"
def K_BINDING := keeperNodeSchema.offsetOf "binding"
def K_ENDPOINT := keeperNodeSchema.offsetOf "endpoint"
def K_STATUS := keeperNodeSchema.offsetOf "status"
def KEEPER_NODE_LEN := keeperNodeSchema.byteSize

def dreggLeaseSchema : RecordSchema where
  name := "dreggLease"
  magic := some "SPLFDRG1"
  fields := [
    ⟨"owner", .bytes 32⟩, ⟨"node", .bytes 32⟩, ⟨"escrow", .bytes 32⟩, ⟨"target", .bytes 32⟩,
    ⟨"job", .bytes 32⟩, ⟨"principal", .u64⟩, ⟨"remaining", .u64⟩, ⟨"rate", .u64⟩,
    ⟨"progress", .u64⟩, ⟨"status", .u64⟩]

def MAGIC_DREGG_LEASE := strToU64LE (dreggLeaseSchema.magic.get (by decide))
def D_OWNER := dreggLeaseSchema.offsetOf "owner"
def D_NODE := dreggLeaseSchema.offsetOf "node"
def D_ESCROW := dreggLeaseSchema.offsetOf "escrow"
def D_TARGET := dreggLeaseSchema.offsetOf "target"
def D_JOB := dreggLeaseSchema.offsetOf "job"
def D_PRINCIPAL := dreggLeaseSchema.offsetOf "principal"
def D_REMAINING := dreggLeaseSchema.offsetOf "remaining"
def D_RATE := dreggLeaseSchema.offsetOf "rate"
def D_PROGRESS := dreggLeaseSchema.offsetOf "progress"
def D_STATUS := dreggLeaseSchema.offsetOf "status"
def DREGG_LEASE_LEN := dreggLeaseSchema.byteSize

def epochRootSchema : RecordSchema where
  name := "epochRoot"
  magic := some "SPLFEPC1"
  fields := [
    ⟨"vault", .bytes 32⟩, ⟨"epoch", .u64⟩, ⟨"root", .bytes 32⟩]

def MAGIC_EPOCH_ROOT := strToU64LE (epochRootSchema.magic.get (by decide))
def E_VAULT := epochRootSchema.offsetOf "vault"
def E_EPOCH := epochRootSchema.offsetOf "epoch"
def E_ROOT := epochRootSchema.offsetOf "root"
def EPOCH_ROOT_LEN := epochRootSchema.byteSize

def exitTicketSchema : RecordSchema where
  name := "exitTicket"
  magic := some "SPLFEXT1"
  fields := [
    ⟨"vault", .bytes 32⟩, ⟨"venue", .bytes 32⟩, ⟨"state", .bytes 32⟩, ⟨"requester", .bytes 32⟩,
    ⟨"id", .u64⟩, ⟨"requested", .u64⟩, ⟨"deadline", .u64⟩, ⟨"reserved", .pad 16⟩]

def MAGIC_EXIT := strToU64LE (exitTicketSchema.magic.get (by decide))
def X_VAULT := exitTicketSchema.offsetOf "vault"
def X_VENUE := exitTicketSchema.offsetOf "venue"
def X_STATE := exitTicketSchema.offsetOf "state"
def X_REQUESTER := exitTicketSchema.offsetOf "requester"
def X_ID := exitTicketSchema.offsetOf "id"
def X_REQUESTED := exitTicketSchema.offsetOf "requested"
def X_DEADLINE := exitTicketSchema.offsetOf "deadline"
def EXIT_LEN := exitTicketSchema.byteSize

def scratchHeaderSchema : RecordSchema where
  name := "scratchHeader"
  magic := some "SPLFPAG1"
  fields := [
    ⟨"owner", .bytes 32⟩, ⟨"total", .u32⟩, ⟨"written", .u32⟩, ⟨"kind", .u64⟩, ⟨"sealed", .u64⟩,
    ⟨"hash", .bytes 32⟩]

def MAGIC_SCRATCH_U64 := strToU64LE (scratchHeaderSchema.magic.get (by decide))
def PAGE_OWNER := scratchHeaderSchema.offsetOf "owner"
def PAGE_TOTAL := scratchHeaderSchema.offsetOf "total"
def PAGE_WRITTEN := scratchHeaderSchema.offsetOf "written"
def PAGE_KIND := scratchHeaderSchema.offsetOf "kind"
def PAGE_SEALED := scratchHeaderSchema.offsetOf "sealed"
def PAGE_HASH := scratchHeaderSchema.offsetOf "hash"
def SCRATCH_HEADER_LEN := scratchHeaderSchema.byteSize

-- The five-byte statement prefix is part of the payload.
def statementSchema : RecordSchema where
  name := "statement"
  fields := [
    ⟨"magic", .bytes 5⟩, ⟨"action", .u8⟩, ⟨"asset", .u8⟩, ⟨"branch", .u8⟩, ⟨"domain", .bytes 32⟩,
    ⟨"anchor", .bytes 32⟩, ⟨"nf0", .bytes 32⟩, ⟨"nf1", .bytes 32⟩, ⟨"cm0", .bytes 32⟩,
    ⟨"cm1", .bytes 32⟩, ⟨"policy", .bytes 32⟩, ⟨"in", .u64⟩, ⟨"out", .u64⟩, ⟨"price", .u64⟩,
    ⟨"conf", .u64⟩, ⟨"slot", .u64⟩, ⟨"remaining", .u64⟩, ⟨"next_slot", .u64⟩]

def S_ACTION := statementSchema.offsetOf "action"
def S_ASSET := statementSchema.offsetOf "asset"
def S_BRANCH := statementSchema.offsetOf "branch"
def S_DOMAIN := statementSchema.offsetOf "domain"
def S_ANCHOR := statementSchema.offsetOf "anchor"
def S_NF0 := statementSchema.offsetOf "nf0"
def S_NF1 := statementSchema.offsetOf "nf1"
def S_CM0 := statementSchema.offsetOf "cm0"
def S_CM1 := statementSchema.offsetOf "cm1"
def S_POLICY := statementSchema.offsetOf "policy"
def S_IN := statementSchema.offsetOf "in"
def S_OUT := statementSchema.offsetOf "out"
def S_PRICE := statementSchema.offsetOf "price"
def S_CONF := statementSchema.offsetOf "conf"
def S_SLOT := statementSchema.offsetOf "slot"
def S_REMAINING := statementSchema.offsetOf "remaining"
def S_NEXT_SLOT := statementSchema.offsetOf "next_slot"

def receiptSchema : RecordSchema where
  name := "receipt"
  magic := some "SPLFRCP1"
  fields := [
    ⟨"status", .u64⟩, ⟨"scratch", .bytes 32⟩, ⟨"digest", .bytes 32⟩,
    ⟨"statement", .bytes statementSchema.byteSize⟩, ⟨"transcript", .bytes 32⟩,
    ⟨"claim", .arr 3 .u64⟩, ⟨"proof_hash", .bytes 32⟩, ⟨"cursor", .u64⟩, ⟨"linear", .bytes 32⟩]

def MAGIC_RECEIPT := strToU64LE (receiptSchema.magic.get (by decide))
def RC_STATUS := receiptSchema.offsetOf "status"
def RC_SCRATCH := receiptSchema.offsetOf "scratch"
def RC_DIGEST := receiptSchema.offsetOf "digest"
def RC_STATEMENT := receiptSchema.offsetOf "statement"
def RC_TRANSCRIPT := receiptSchema.offsetOf "transcript"
def RC_CLAIM := receiptSchema.offsetOf "claim"
def RC_PROOF_HASH := receiptSchema.offsetOf "proof_hash"
def RC_CURSOR := receiptSchema.offsetOf "cursor"
def RC_LINEAR := receiptSchema.offsetOf "linear"
def RECEIPT_LEN := receiptSchema.byteSize

-- PriceUpdateV2 with VerificationLevel.Full uses a binary discriminator.
def PYTH_DISCRIMINATOR : UInt64 := 14840625886530892066

def pythSchema : RecordSchema where
  name := "pyth"
  fields := [
    ⟨"discriminator", .u64⟩, ⟨"write_authority", .bytes 32⟩, ⟨"verification", .u8⟩,
    ⟨"feed", .bytes 32⟩, ⟨"price", .u64⟩, ⟨"conf", .u64⟩, ⟨"exp", .u32⟩, ⟨"time", .u64⟩,
    ⟨"previous_time", .u64⟩, ⟨"ema_price", .u64⟩, ⟨"ema_conf", .u64⟩, ⟨"posted_slot", .u64⟩,
    ⟨"reserved", .pad 1⟩]

def PYTH_FEED := pythSchema.offsetOf "feed"
def PYTH_PRICE := pythSchema.offsetOf "price"
def PYTH_CONF := pythSchema.offsetOf "conf"
def PYTH_EXP := pythSchema.offsetOf "exp"
def PYTH_TIME := pythSchema.offsetOf "time"
def PYTH_DATA_LEN := pythSchema.byteSize

def splTokenSchema : RecordSchema where
  name := "splToken"
  fields := [
    ⟨"mint", .bytes 32⟩, ⟨"owner", .bytes 32⟩, ⟨"amount", .u64⟩, ⟨"delegate", .bytes 36⟩,
    ⟨"state", .u8⟩, ⟨"native", .bytes 12⟩, ⟨"delegated_amount", .u64⟩,
    ⟨"close_authority", .bytes 36⟩]

def SPL_OFF_MINT := splTokenSchema.offsetOf "mint"
def SPL_OFF_OWNER := splTokenSchema.offsetOf "owner"
def SPL_OFF_AMOUNT := splTokenSchema.offsetOf "amount"
def SPL_OFF_STATE := splTokenSchema.offsetOf "state"
def SPL_TOKEN_DATA_LEN := splTokenSchema.byteSize

/-- Record and field names are unambiguous and account tags fit the header. -/
theorem record_schemas_well_formed :
    let schemas := [vaultSchema, orderSchema, nullifierSchema, tachyonShardSchema, poolSchema,
     marketSchema, propSchema, perpSchema, publicPerpSchema, leaseSchema, keeperNodeSchema,
     dreggLeaseSchema, epochRootSchema, exitTicketSchema, scratchHeaderSchema, statementSchema,
     receiptSchema, pythSchema, splTokenSchema]
    (schemas.map (·.name)).Nodup ∧ schemas.all RecordSchema.wellFormed = true := by decide

theorem deployed_discriminators_exact :
    [MAGIC_VAULT_U64, MAGIC_ORDER_U64, MAGIC_NULLIFIER_U64, MAGIC_TACHYON,
     MAGIC_POOL, MAGIC_MARKET, MAGIC_PROP, MAGIC_PERP,
     MAGIC_LEASE, MAGIC_KEEPER_NODE, MAGIC_DREGG_LEASE, MAGIC_EPOCH_ROOT,
     MAGIC_EXIT, MAGIC_SCRATCH_U64, MAGIC_RECEIPT, PYTH_DISCRIMINATOR] =
    [0x31544c56464c5053, 0x3144524f464c5053, 0x544e5053464c5053, 0x31484354464c5053,
     0x314d4d41464c5053, 0x3154554f464c5053, 0x314d5250464c5053, 0x31505250464c5053,
     0x3145534c464c5053, 0x3152504b464c5053, 0x31475244464c5053, 0x31435045464c5053,
     0x31545845464c5053, 0x31474150464c5053, 0x31504352464c5053, 0xcdf47e9d6323f122] := by decide

/-- Pin the public offsets and lengths independently of the field declarations. -/
theorem deployed_layout_exact :
    [V_OFF_AUTHORITY, V_OFF_PYTH_FEED, V_OFF_RESERVE_ATA, V_OFF_MERKLE_ROOT, V_OFF_LEAF_COUNT,
    V_OFF_POOL_BAL, V_MINT_A, V_MINT_B, V_RESERVE_B, V_POOL, V_MARKET, V_PERP, V_PROP,
    V_DECIMALS_A, V_DECIMALS_B, V_TACHYON, V_FRONTIER, V_HISTORY, VAULT_DATA_LEN] =
      [8, 40, 72, 104, 136, 144, 160, 192, 224, 256, 288, 320, 352, 384, 385, 386, 392, 2440, 4488] ∧
    [O_OFF_STATUS, O_OFF_VAULT, O_ID, O_OFF_POLICY_ROOT, O_ESCROW, O_GENERATION, O_LAST_SLOT,
    O_CANCEL_AUTH, O_REFUND0, O_REFUND1, ORDER_DATA_LEN] =
      [8, 16, 48, 80, 112, 144, 152, 160, 192, 224, 256] ∧
    [N_OFF_SPENT, N_OFF_NULLIFIER, NULLIFIER_DATA_LEN] =
      [8, 16, 48] ∧
    [T_SHARD, T_DEPTH, T_WINDOW, T_ACTIVE, T_UNION, TACHYON_LEN] =
      [40, 41, 48, 56, 88, 120] ∧
    [VENUE_STATE, POOL_LEN] = [40, 72] ∧
    [M_STRIKE, M_END, M_WIN, MARKET_LEN] =
      [72, 80, 88, 96] ∧
    [PROP_FAIRNESS, PROP_DRAWDOWN, PROP_STALE, PROP_CONE, PROP_LEN] =
      [72, 80, 88, 96, 128] ∧
    PERP_LEN = 72 ∧
    [P_PUBLIC, P_AGGREGATES, PUBLIC_PERP_LEN] =
      [72, 80, 128] ∧
    [L_VAULT, L_MARKET, L_ID, L_POSITION, L_BENEFICIARY, L_MATURITY, L_STATUS, LEASE_LEN] =
      [8, 40, 72, 104, 136, 168, 176, 184] ∧
    [K_OPERATOR, K_BOND_ATA, K_BONDED, K_MIN_PARK, K_MIN_BOUNTY, K_PLATFORM, K_MEASUREMENT,
    K_BINDING, K_ENDPOINT, K_STATUS, KEEPER_NODE_LEN] =
      [8, 40, 72, 80, 88, 96, 104, 152, 184, 216, 224] ∧
    [D_OWNER, D_NODE, D_ESCROW, D_TARGET, D_JOB, D_PRINCIPAL, D_REMAINING, D_RATE, D_PROGRESS,
    D_STATUS, DREGG_LEASE_LEN] =
      [8, 40, 72, 104, 136, 168, 176, 184, 192, 200, 208] ∧
    [E_VAULT, E_EPOCH, E_ROOT, EPOCH_ROOT_LEN] =
      [8, 40, 48, 80] ∧
    [X_VAULT, X_VENUE, X_STATE, X_REQUESTER, X_ID, X_REQUESTED, X_DEADLINE, EXIT_LEN] =
      [8, 40, 72, 104, 136, 144, 152, 176] ∧
    [PAGE_OWNER, PAGE_TOTAL, PAGE_WRITTEN, PAGE_KIND, PAGE_SEALED, PAGE_HASH,
    SCRATCH_HEADER_LEN] =
      [8, 40, 44, 48, 56, 64, 96] ∧
    [S_ACTION, S_ASSET, S_BRANCH, S_DOMAIN, S_ANCHOR, S_NF0, S_NF1, S_CM0, S_CM1, S_POLICY,
    S_IN, S_OUT, S_PRICE, S_CONF, S_SLOT, S_REMAINING, S_NEXT_SLOT, statementSchema.byteSize,
    SPLIFF_STATEMENT_BYTES] =
      [5, 6, 7, 8, 40, 72, 104, 136, 168, 200, 232, 240, 248, 256, 264, 272, 280, 288, 288] ∧
    [RC_STATUS, RC_SCRATCH, RC_DIGEST, RC_STATEMENT, RC_TRANSCRIPT, RC_CLAIM, RC_PROOF_HASH,
    RC_CURSOR, RC_LINEAR, RECEIPT_LEN] =
      [8, 16, 48, 80, 368, 400, 424, 456, 464, 496] ∧
    [PYTH_FEED, PYTH_PRICE, PYTH_CONF, PYTH_EXP, PYTH_TIME, PYTH_DATA_LEN] =
      [41, 73, 81, 89, 93, 134] ∧
    [SPL_OFF_MINT, SPL_OFF_OWNER, SPL_OFF_AMOUNT, SPL_OFF_STATE, SPL_TOKEN_DATA_LEN] =
      [0, 32, 64, 108, 165] := by decide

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

private def heapPrefix : RecordSchema where
  name := "heapPrefix"
  fields := [
    ⟨"walk", .bytes 64⟩, ⟨"num_accts", .u64⟩, ⟨"ix_ptr", .u64⟩, ⟨"ix_len", .u64⟩,
    ⟨"prog_id_ptr", .u64⟩, ⟨"clock_buf", .bytes 40⟩, ⟨"align", .pad 8⟩,
    ⟨"sha_descs", .arr 8 (.arr 2 .u64)⟩, ⟨"pda_seeds", .arr 4 (.arr 2 .u64)⟩,
    ⟨"pda_out", .bytes 32⟩, ⟨"pda_bump", .u64⟩, ⟨"authority_seed", .u64⟩,
    ⟨"oracle", .arr 3 .u64⟩, ⟨"hash_align", .pad 8⟩, ⟨"hash_tmp", .bytes 128⟩,
    ⟨"verifier_align", .pad 32⟩]

-- The low verifier workspace ends at the fixed 12 KiB boundary for the pointer table.
def heapSchema : RecordSchema where
  name := "heap"
  fields := heapPrefix.fields ++ [
    ⟨"verifier", .bytes (12 * 1024 - heapPrefix.byteSize)⟩, ⟨"acct_ptrs", .arr MAX_ACCOUNTS .u64⟩]

def H_ACCT_PTRS := (heapSchema.offsetOf "acct_ptrs").toUInt16
def H_NUM_ACCTS := (heapSchema.offsetOf "num_accts").toUInt16
def H_IX_PTR := (heapSchema.offsetOf "ix_ptr").toUInt16
def H_IX_LEN := (heapSchema.offsetOf "ix_len").toUInt16
def H_PROG_ID_PTR := (heapSchema.offsetOf "prog_id_ptr").toUInt16
def H_CLOCK_BUF := (heapSchema.offsetOf "clock_buf").toUInt16
def H_SHA_DESCS := (heapSchema.offsetOf "sha_descs").toUInt16
def H_PDA_SEEDS := (heapSchema.offsetOf "pda_seeds").toUInt16
def H_PDA_OUT := (heapSchema.offsetOf "pda_out").toUInt16
def H_PDA_BUMP := (heapSchema.offsetOf "pda_bump").toUInt16
def H_HASH_TMP := (heapSchema.offsetOf "hash_tmp").toUInt16
def H_VERIFIER_END := heapSchema.offsetOf "acct_ptrs"

theorem static_heap_layout_exact :
    heapSchema.wellFormed = true ∧ heapSchema.offsetOf "verifier" = 576 ∧
    H_VERIFIER_END = 12288 ∧ heapSchema.byteSize = 12416 ∧
    [H_ACCT_PTRS, H_NUM_ACCTS, H_IX_PTR, H_IX_LEN, H_PROG_ID_PTR, H_CLOCK_BUF, H_SHA_DESCS,
    H_PDA_SEEDS, H_PDA_OUT, H_PDA_BUMP, H_HASH_TMP] =
      [12288, 64, 72, 80, 88, 96, 144, 272, 336, 368, 416] := by decide

theorem static_heap_fits_in_32k : H_VERIFIER_END + 16 * 8 ≤ HEAP_SIZE := by decide

end Smashies.Layout
