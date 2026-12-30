-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Guest.DreggLease
import Smashies.Guest.SpliffVerifierAsm
import Smashies.Protocol.EpochPir

/-! Scalar exports in browser module order. An explicit target set preserves
the public names, integer widths and number representations of each client. -/
namespace Smashies.Lang.Registry
open Smashies.SpliffAbi Smashies.Layout

inductive SwiftType where
  | int | int32 | uint8 | uint16 | uint32 | uint64
  deriving DecidableEq, Repr

def SwiftType.spelling : SwiftType → String
  | .int => "Int"
  | .int32 => "Int32"
  | .uint8 => "UInt8"
  | .uint16 => "UInt16"
  | .uint32 => "UInt32"
  | .uint64 => "UInt64"

structure Targets where
  rust : Bool := false
  js : Bool := false
  swift : Bool := false

structure ConstEntry where
  name : String
  value : Nat
  targets : Targets
  swiftName : String
  swiftType : SwiftType
  jsName : String
  bigInt : Bool

private def shared : Targets := { rust := true, js := true, swift := true }
private def rustJS : Targets := { rust := true, js := true }
private def jsSwift : Targets := { js := true, swift := true }
private def rust : Targets := { rust := true }
private def js : Targets := { js := true }
private def swift : Targets := { swift := true }

private def entry (targets : Targets) (name : String) (value : Nat)
    (swiftName : String := "") (swiftType : SwiftType := .int)
    (jsName : String := name) (bigInt := false) : ConstEntry :=
  ⟨name, value, targets, swiftName, swiftType, jsName, bigInt⟩

private def epochRecords := 256
private def diversifierBytes := 16
private def polyBytes := 256 * 4
private def memoBytes := 20

def entries : List ConstEntry := [
  entry jsSwift "P61" P61 "p61" .uint64 (bigInt := true),

  -- Keeper registration and leases
  entry shared "IX_KEEPER_REGISTER" IX_KEEPER_REGISTER "ixKeeperRegister" .uint8,
  entry shared "IX_KEEPER_LEASE_OPEN" IX_KEEPER_LEASE_OPEN "ixKeeperLeaseOpen" .uint8,
  entry shared "IX_KEEPER_LEASE_CLAIM" IX_KEEPER_LEASE_CLAIM "ixKeeperLeaseClaim" .uint8,
  entry shared "IX_KEEPER_LEASE_CLOSE" IX_KEEPER_LEASE_CLOSE "ixKeeperLeaseClose" .uint8,
  entry shared "KEEPER_NODE_LEN" KEEPER_NODE_LEN "keeperNodeLen",
  entry rustJS "K_OPERATOR" K_OPERATOR,
  entry rustJS "K_BOND_ATA" K_BOND_ATA,
  entry rustJS "K_BONDED" K_BONDED,
  entry rustJS "K_MIN_PARK" K_MIN_PARK,
  entry rustJS "K_MIN_BOUNTY" K_MIN_BOUNTY,
  entry rustJS "K_PLATFORM" K_PLATFORM,
  entry rustJS "K_MEASUREMENT" K_MEASUREMENT,
  entry rustJS "K_BINDING" K_BINDING,
  entry rustJS "K_ENDPOINT" K_ENDPOINT,
  entry rustJS "K_STATUS" K_STATUS,
  entry shared "DREGG_LEASE_LEN" DREGG_LEASE_LEN "dreggLeaseLen",
  entry rustJS "D_OWNER" D_OWNER,
  entry rustJS "D_NODE" D_NODE,
  entry rustJS "D_ESCROW" D_ESCROW,
  entry rustJS "D_TARGET" D_TARGET,
  entry rustJS "D_JOB" D_JOB,
  entry rustJS "D_PRINCIPAL" D_PRINCIPAL,
  entry rustJS "D_REMAINING" D_REMAINING,
  entry rustJS "D_RATE" D_RATE,
  entry rustJS "D_PROGRESS" D_PROGRESS,
  entry rustJS "D_STATUS" D_STATUS,
  entry shared "MIN_KEEPER_BOND_DREGG" MIN_KEEPER_BOND_DREGG "minKeeperBondDregg" .uint64,
  entry shared "TAG_TEE_ATTEST" TAG_TEE_ATTEST.toNat "tagTeeAttest" .uint8,

  -- Settlement and public venues
  entry shared "IX_INIT_TACHYON_SHARD" IX_INIT_TACHYON_SHARD "ixInitTachyonShard" .uint8,
  entry shared "IX_ROLLOVER_TACHYON_SHARD" IX_ROLLOVER_TACHYON_SHARD "ixRolloverTachyonShard" .uint8,
  entry shared "IX_CROSS_MINI_PROP" IX_CROSS_MINI_PROP "ixCrossMiniProp" .uint8,
  entry shared "IX_INIT_SERVERLESS_PERP" IX_INIT_SERVERLESS_PERP "ixInitServerlessPerp" .uint8,
  entry shared "IX_TACHYON_BURN_AND_SETTLE" IX_TACHYON_BURN_AND_SETTLE "ixTachyonBurnAndSettle" .uint8,
  entry shared "ACT_CROSS_MINI_PROP" ACT_CROSS_MINI_PROP "actCrossMiniProp" .uint8,
  entry rustJS "V_TACHYON" V_TACHYON,
  entry rustJS "TACHYON_LEN" TACHYON_LEN,
  entry rustJS "T_SHARD" T_SHARD,
  entry rustJS "T_DEPTH" T_DEPTH,
  entry rustJS "T_WINDOW" T_WINDOW,
  entry rustJS "T_ACTIVE" T_ACTIVE,
  entry rustJS "T_UNION" T_UNION,
  entry rustJS "P_PUBLIC" P_PUBLIC,
  entry rustJS "P_AGGREGATES" P_AGGREGATES,
  entry rustJS "PUBLIC_PERP_LEN" PUBLIC_PERP_LEN,

  -- Field, circuit and opening parameters
  entry jsSwift "P_LS" P_LS "pLS" .uint32,
  entry jsSwift "ZETA16" ZETA16 "zeta16" .uint32,
  entry jsSwift "SPLIFF_SLOT_COUNT" SPLIFF_SLOT_COUNT "slotCount",
  entry jsSwift "SPLIFF_SLOT_DEG" SPLIFF_SLOT_DEG "slotDeg",
  entry jsSwift "SPLIFF_ROOT_BITS" SPLIFF_ROOT_BITS "rootBits",
  entry jsSwift "SPLIFF_RESPONSE_BITS" SPLIFF_RESPONSE_BITS "responseBits",
  entry jsSwift "FP3_NONRESIDUE" FP3_NONRESIDUE "fp3Nonresidue" .uint64,
  entry jsSwift "SPLIFF_K" SPLIFF_K "spliffK",
  entry jsSwift "SPLIFF_M" SPLIFF_M "spliffM",
  entry jsSwift "SPLIFF_SHA_ROWS" SPLIFF_SHA_ROWS "shaRows",
  entry jsSwift "SPLIFF_ARITH_ROWS" SPLIFF_ARITH_ROWS "arithRows",
  entry jsSwift "SPLIFF_TAU" SPLIFF_TAU "spliffTau",
  entry jsSwift "SPLIFF_ALPHA_MAX" SPLIFF_ALPHA_MAX "alphaMax",
  entry jsSwift "SPLIFF_Z_MAX" SPLIFF_Z_MAX "zMax",
  entry jsSwift "SPLIFF_BIN1_ROWS" SPLIFF_BIN1_ROWS "bin1Rows",
  entry jsSwift "SPLIFF_MAX_CONE_L1" SPLIFF_MAX_CONE_L1 "maxConeL1",
  entry jsSwift "SPLIFF_RING_DEG" SPLIFF_RING_DEG "ringDeg",
  entry jsSwift "SPLIFF_KAPPA" SPLIFF_KAPPA "kappa",
  entry jsSwift "SPLIFF_NSIS" SPLIFF_NSIS "nsis",
  entry jsSwift "SPLIFF_RADIX" SPLIFF_RADIX "radix",
  entry jsSwift "SPLIFF_DIGIT_BOUND" SPLIFF_DIGIT_BOUND "digitBound",
  entry jsSwift "SPLIFF_PB_DIGITS" SPLIFF_PB_DIGITS "pbDigits",
  entry jsSwift "SPLIFF_BLK_RINGS" SPLIFF_BLK_RINGS "blkRings",
  entry jsSwift "SPLIFF_BLK_DATA_RINGS" SPLIFF_BLK_DATA_RINGS "blkDataRings",
  entry jsSwift "SPLIFF_LEAF_RINGS" SPLIFF_LEAF_RINGS "leafRings",
  entry jsSwift "SPLIFF_LEAF_SCALARS" SPLIFF_LEAF_SCALARS "leafScalars",
  entry jsSwift "SPLIFF_LEAF_COLS" SPLIFF_LEAF_COLS "leafCols",
  entry jsSwift "SPLIFF_CHAL_WEIGHT" SPLIFF_CHAL_WEIGHT "chalWeight",
  entry jsSwift "SPLIFF_CDT_LEVEL" SPLIFF_CDT_LEVEL "cdtLevel",
  entry jsSwift "SPLIFF_CDT_VAR" SPLIFF_CDT_VAR "cdtVar" .uint64,
  entry jsSwift "SPLIFF_RESP_LINF_MAX" SPLIFF_RESP_LINF_MAX "respLInfMax" .int32,
  entry jsSwift "SPLIFF_RESP_L2_SQ_MAX" SPLIFF_RESP_L2_SQ_MAX "respL2SqMax" .uint64,

  -- Tree, assets and domain tags
  entry jsSwift "SPLIFF_TREE_ARITY" SPLIFF_TREE_ARITY "treeArity",
  entry shared "SPLIFF_TREE_DEPTH" SPLIFF_TREE_DEPTH "treeDepth",
  entry shared "SPLIFF_TREE_CAPACITY" SPLIFF_TREE_CAPACITY "treeCapacity",
  entry jsSwift "SPLIFF_ROOT_HISTORY" SPLIFF_ROOT_HISTORY "rootHistory",
  entry jsSwift "ASSET_MINT_A" ASSET_MINT_A "assetMintA" .uint8,
  entry jsSwift "ASSET_MINT_B" ASSET_MINT_B "assetMintB" .uint8,
  entry jsSwift "ASSET_OUTCOME_YES" ASSET_OUTCOME_YES "assetOutcomeYes" .uint8,
  entry jsSwift "ASSET_OUTCOME_NO" ASSET_OUTCOME_NO "assetOutcomeNo" .uint8,
  entry jsSwift "ASSET_AMM_LP" ASSET_AMM_LP "assetAmmLP" .uint8,
  entry jsSwift "NUM_SHIELDED_ASSETS" NUM_SHIELDED_ASSETS "numShieldedAssets" .uint8,
  entry jsSwift "TAG_MERKLE_NODE" TAG_MERKLE_NODE.toNat "tagMerkleNode" .uint8,
  entry jsSwift "TAG_NOTE_COMMIT" TAG_NOTE_COMMIT.toNat "tagNoteCommit" .uint8,
  entry jsSwift "TAG_OWNER_PK" TAG_OWNER_PK.toNat "tagOwnerPk" .uint8,
  entry jsSwift "TAG_NULLIFIER" TAG_NULLIFIER.toNat "tagNullifier" .uint8,
  entry jsSwift "TAG_DUMMY_NF" TAG_DUMMY_NF.toNat "tagDummyNf" .uint8,
  entry jsSwift "TAG_ORDER_POL" TAG_ORDER_POL.toNat "tagOrderPol" .uint8,
  entry jsSwift "TAG_FILL_SALT" TAG_FILL_SALT.toNat "tagFillSalt" .uint8,
  entry shared "TAG_CANCEL_PK" TAG_CANCEL_PK.toNat "tagCancelPk" .uint8,
  entry jsSwift "TAG_CROSS_LOT" TAG_CROSS_LOT.toNat "tagCrossLot" .uint8,
  entry jsSwift "TAG_AMM_STATE" TAG_AMM_STATE.toNat "tagAmmState" .uint8,
  entry jsSwift "TAG_FS_U1" TAG_FS_U1.toNat "tagFsU1" .uint8,
  entry jsSwift "TAG_FS_U3" TAG_FS_U3.toNat "tagFsU3" .uint8,
  entry jsSwift "SPLIFF_OUTER_ROUNDS" SPLIFF_OUTER_ROUNDS "outerRounds",
  entry jsSwift "TAG_FS_U2" TAG_FS_U2.toNat "tagFsU2" .uint8,
  entry jsSwift "TAG_FS_ALPHA" TAG_FS_ALPHA.toNat "tagFsAlpha" .uint8,
  entry jsSwift "TAG_FS_SUMCHECK" TAG_FS_SUMCHECK.toNat "tagFsSumcheck" .uint8,
  entry jsSwift "TAG_FS_CASCADE" TAG_FS_CASCADE.toNat "tagFsCascade" .uint8,
  entry jsSwift "TAG_FS_LINEAR" TAG_FS_LINEAR.toNat "tagFsLinear" .uint8,
  entry jsSwift "TAG_FS_GAUSS" TAG_FS_GAUSS.toNat "tagFsGauss" .uint8,

  -- Actions and framing
  entry jsSwift "ACT_SHIELD_DEPOSIT" ACT_SHIELD_DEPOSIT "actShieldDeposit" .uint8,
  entry jsSwift "ACT_SHIELD_TRANSFER" ACT_SHIELD_TRANSFER "actShieldTransfer" .uint8,
  entry jsSwift "ACT_SHIELD_WITHDRAW" ACT_SHIELD_WITHDRAW "actShieldWithdraw" .uint8,
  entry shared "ACT_CREATE_ORDER" ACT_CREATE_ORDER "actCreateOrder" .uint8,
  entry shared "ACT_FILL_ORDER" ACT_FILL_ORDER "actFillOrder" .uint8,
  entry shared "ACT_CANCEL_ORDER" ACT_CANCEL_ORDER "actCancelOrder" .uint8,
  entry jsSwift "ACT_CROSS_PAIR" ACT_CROSS_PAIR "actCrossPair" .uint8,
  entry jsSwift "ACT_AMM_SWAP" ACT_AMM_SWAP "actAmmSwap" .uint8,
  entry jsSwift "ACT_PARTITION_MINT" ACT_PARTITION_MINT "actPartitionMint" .uint8,
  entry jsSwift "ACT_PARTITION_REDEEM" ACT_PARTITION_REDEEM "actPartitionRedeem" .uint8,
  entry js "SPLIFF_MAX_ACCT_DATA_LEN" SPLIFF_MAX_ACCT_DATA_LEN,
  entry js "SPLIFF_PROOF_MAGIC_U32" SPLIFF_PROOF_MAGIC_U32.toNat,
  entry jsSwift "SPLIFF_MAX_PROOF_BYTES" SPLIFF_MAX_PROOF_BYTES "maxProofBytes",
  entry jsSwift "SPLIFF_STATEMENT_BYTES" SPLIFF_STATEMENT_BYTES "statementBytes",

  -- Wire offsets
  entry jsSwift "WIRE_U1" Spliff.Wire.u1 "wireU1",
  entry jsSwift "WIRE_U2" Spliff.Wire.u2 "wireU2",
  entry shared "WIRE_ROUNDS" Spliff.Wire.rounds "wireRounds",
  entry jsSwift "WIRE_TERMINAL" Spliff.Wire.terminal "wireTerminal",
  entry jsSwift "WIRE_MASK" Spliff.Wire.mask "wireMask",
  entry jsSwift "WIRE_LEAF0" Spliff.Wire.leaf0 "wireLeaf0",
  entry shared "WIRE_U3" Spliff.Wire.u3 "wireU3",
  entry shared "WIRE_OUTER" Spliff.Wire.outer "wireOuter",
  entry shared "WIRE_POST" Spliff.Wire.post "wirePost",
  entry shared "WIRE_CHALLENGE" Spliff.Wire.challenge "wireChallenge",
  entry shared "WIRE_RESPONSE" Spliff.Wire.response "wireResponse",
  entry jsSwift "WIRE_SIZE" Spliff.Wire.size "wireSize",

  -- Instructions and account fields
  entry shared "IX_INIT_VAULT" IX_INIT_VAULT "ixInitVault" .uint8,
  entry shared "IX_WRITE_PAGE" IX_WRITE_PAGE "ixWritePage" .uint8,
  entry shared "IX_SEAL" IX_SEAL "ixSeal" .uint8,
  entry shared "IX_ABORT" IX_ABORT "ixAbort" .uint8,
  entry shared "IX_STAGE1" IX_STAGE1 "ixStage1" .uint8,
  entry shared "IX_STAGE2" IX_STAGE2 "ixStage2" .uint8,
  entry shared "IX_SETTLE_BASE" IX_SETTLE_BASE "ixSettleBase" .uint8,
  entry shared "IX_ROLLOVER_TREE" IX_ROLLOVER_TREE "ixRolloverTree" .uint8,
  entry shared "IX_FILL_EXTERNAL_DEX" IX_FILL_EXTERNAL_DEX "ixFillExternalDex" .uint8,
  entry shared "IX_DELEGATED_CANCEL" IX_DELEGATED_CANCEL "ixDelegatedCancel" .uint8,
  entry shared "IX_REQUEST_EXIT" IX_REQUEST_EXIT "ixRequestExit" .uint8,
  entry shared "IX_FORCE_EXIT" IX_FORCE_EXIT "ixForceExit" .uint8,
  entry rustJS "O_CANCEL_AUTH" O_CANCEL_AUTH,
  entry rustJS "O_REFUND0" O_REFUND0,
  entry rustJS "O_REFUND1" O_REFUND1,
  entry rustJS "EXIT_LEN" EXIT_LEN,
  entry rustJS "X_VAULT" X_VAULT,
  entry rustJS "X_VENUE" X_VENUE,
  entry rustJS "X_STATE" X_STATE,
  entry rustJS "X_REQUESTER" X_REQUESTER,
  entry rustJS "X_ID" X_ID,
  entry rustJS "X_REQUESTED" X_REQUESTED,
  entry rustJS "X_DEADLINE" X_DEADLINE,
  entry rustJS "EXIT_GRACE" EXIT_GRACE,
  entry rustJS "E_VAULT" E_VAULT,
  entry rustJS "E_EPOCH" E_EPOCH,
  entry rustJS "E_ROOT" E_ROOT,
  entry rustJS "EPOCH_ROOT_LEN" EPOCH_ROOT_LEN,
  entry rustJS "MAX_STAGING_SLOTS" MAX_STAGING_SLOTS,
  entry rustJS "V_DECIMALS_A" V_DECIMALS_A,
  entry rustJS "V_DECIMALS_B" V_DECIMALS_B,
  entry rustJS "V_OFF_MERKLE_ROOT" V_OFF_MERKLE_ROOT,
  entry rustJS "V_OFF_LEAF_COUNT" V_OFF_LEAF_COUNT,
  entry rustJS "V_PROP" V_PROP,
  entry rustJS "PROP_LEN" PROP_LEN,
  entry rustJS "PROP_FAIRNESS" PROP_FAIRNESS,
  entry rustJS "PROP_DRAWDOWN" PROP_DRAWDOWN,
  entry rustJS "PROP_STALE" PROP_STALE,
  entry rustJS "PROP_SMSH" PROP_SMSH,
  entry shared "ASSET_PROP_LP" ASSET_PROP_LP "assetPropLP" .uint8,
  entry shared "ACT_PROP_AMM" ACT_PROP_AMM "actPropAmm" .uint8,
  entry jsSwift "TAG_COVENANT" TAG_COVENANT.toNat "tagCovenant" .uint8,
  entry jsSwift "TAG_COV_SPEC" TAG_COV_SPEC.toNat "tagCovSpec" .uint8,
  entry jsSwift "TAG_PROP_STATE" TAG_PROP_STATE.toNat "tagPropState" .uint8,
  entry jsSwift "TAG_STEALTH" TAG_STEALTH.toNat "tagStealth" .uint8,
  entry jsSwift "TAG_TACHYON" TAG_TACHYON.toNat "tagTachyon" .uint8,
  entry jsSwift "TAG_EPOCH_PIR" TAG_EPOCH_PIR.toNat "tagEpochPir" .uint8,
  entry rustJS "V_PERP" V_PERP,
  entry rustJS "PERP_LEN" PERP_LEN,
  entry rustJS "L_VAULT" L_VAULT,
  entry rustJS "L_MARKET" L_MARKET,
  entry rustJS "L_ID" L_ID,
  entry rustJS "L_POSITION" L_POSITION,
  entry rustJS "L_BENEFICIARY" L_BENEFICIARY,
  entry rustJS "L_MATURITY" L_MATURITY,
  entry rustJS "L_STATUS" L_STATUS,
  entry rustJS "LEASE_LEN" LEASE_LEN,
  entry shared "ASSET_PERP_POS" ASSET_PERP_POS "assetPerpPos" .uint8,
  entry shared "ASSET_PERP_LP" ASSET_PERP_LP "assetPerpLP" .uint8,
  entry shared "TAG_PERP_POS" TAG_PERP_POS.toNat "tagPerpPos" .uint8,
  entry shared "TAG_PERP_STATE" TAG_PERP_STATE.toNat "tagPerpState" .uint8,
  entry shared "ACT_PERP_LP" ACT_PERP_LP "actPerpLP" .uint8,
  entry shared "ACT_PERP_OPEN" ACT_PERP_OPEN "actPerpOpen" .uint8,
  entry shared "ACT_PERP_SETTLE" ACT_PERP_SETTLE "actPerpSettle" .uint8,
  entry shared "ACT_PERP_EXPIRE" ACT_PERP_EXPIRE "actPerpExpire" .uint8,
  entry shared "PERP_LEASE_SLOTS" PERP_LEASE_SLOTS "perpLeaseSlots" .uint64,
  entry shared "PERP_MM_BPS" PERP_MM_BPS "perpMmBps" .uint64,
  entry shared "PERP_MAX_FUND_STEP" PERP_MAX_FUND_STEP "perpMaxFundStep" .uint64,
  entry rustJS "V_FRONTIER" V_FRONTIER,
  entry rustJS "V_HISTORY" V_HISTORY,
  entry rustJS "STAGE2_PARTS" SpliffVerifierAsm.stage2Parts,
  entry shared "STAGE1_ROWS" SpliffVerifierAsm.rowsPerPart "stage1Rows",
  entry shared "CUSTOM_STAGE1_ROWS" SpliffVerifierAsm.customRows "customStage1Rows",
  entry shared "SCRATCH_LEN" SpliffPages.scratchLen "scratchLen",
  entry js "B_PROJ" smashiesGramParams.bProj.toNat,
  entry rustJS "WORKSPACE_LEN" WORKSPACE_LEN,
  entry rustJS "SCRATCH_HEADER_LEN" SCRATCH_HEADER_LEN,
  entry rustJS "RECEIPT_LEN" RECEIPT_LEN,
  entry rustJS "MAX_ACCOUNTS" MAX_ACCOUNTS,

  -- Statement and transport
  entry rustJS "S_ACTION" S_ACTION,
  entry rustJS "S_ASSET" S_ASSET,
  entry rustJS "S_BRANCH" S_BRANCH,
  entry rustJS "S_DOMAIN" S_DOMAIN,
  entry rustJS "S_ANCHOR" S_ANCHOR,
  entry rustJS "S_NF0" S_NF0,
  entry rustJS "S_NF1" S_NF1,
  entry rustJS "S_CM0" S_CM0,
  entry rustJS "S_CM1" S_CM1,
  entry rustJS "S_POLICY" S_POLICY,
  entry rustJS "S_IN" S_IN,
  entry rustJS "S_OUT" S_OUT,
  entry rustJS "S_PRICE" S_PRICE,
  entry rustJS "S_CONF" S_CONF,
  entry rustJS "S_SLOT" S_SLOT,
  entry rustJS "PYTH_DATA_LEN" PYTH_DATA_LEN (jsName := "PYTH_LEN"),
  entry rustJS "PYTH_FEED" PYTH_FEED (jsName := "FEED"),
  entry rustJS "PYTH_PRICE" PYTH_PRICE (jsName := "PRICE"),
  entry rustJS "PYTH_CONF" PYTH_CONF (jsName := "CONF"),
  entry rustJS "PYTH_EXP" PYTH_EXP (jsName := "EXP"),
  entry rustJS "PYTH_TIME" PYTH_TIME (jsName := "PUBLISHED"),
  entry js "PROGRAMDATA" 45,
  entry js "CLOCK_TIME" 32,
  entry rustJS "V1_PACKET_BYTES" V1_PACKET_BYTES (jsName := "PACKET"),
  entry js "VERSION" 129,
  entry js "UPLOAD_CHUNK" 3700,
  entry js "RESOURCE_MASK" 0x0c,
  entry rustJS "MAX_CU" MAX_CU (jsName := "CU_LIMIT"),
  entry js "LOADED_DATA_LIMIT" (64 * 1024 * 1024),

  -- Account discriminators
  entry rustJS "MAGIC_TACHYON" MAGIC_TACHYON.toNat (bigInt := true),
  entry rustJS "MAGIC_PROP" MAGIC_PROP.toNat (bigInt := true),
  entry rustJS "MAGIC_PERP" MAGIC_PERP.toNat (bigInt := true),
  entry rustJS "MAGIC_LEASE" MAGIC_LEASE.toNat (bigInt := true),
  entry rustJS "MAGIC_KEEPER_NODE" MAGIC_KEEPER_NODE.toNat (bigInt := true),
  entry rustJS "MAGIC_DREGG_LEASE" MAGIC_DREGG_LEASE.toNat (bigInt := true),
  entry rustJS "MAGIC_EXIT" MAGIC_EXIT.toNat (bigInt := true),
  entry rustJS "MAGIC_EPOCH_ROOT" MAGIC_EPOCH_ROOT.toNat (bigInt := true),
  entry rustJS "PYTH_DISCRIMINATOR" PYTH_DISCRIMINATOR.toNat (jsName := "PYTH_DISC") (bigInt := true),

  -- Additional harness exports
  entry rust "MAGIC_VAULT_U64" MAGIC_VAULT_U64.toNat,
  entry rust "MAGIC_ORDER_U64" MAGIC_ORDER_U64.toNat,
  entry rust "MAGIC_NULLIFIER_U64" MAGIC_NULLIFIER_U64.toNat,
  entry rust "MAGIC_SCRATCH_U64" MAGIC_SCRATCH_U64.toNat,
  entry rust "MAGIC_RECEIPT" MAGIC_RECEIPT.toNat,
  entry rust "MAGIC_POOL" MAGIC_POOL.toNat,
  entry rust "MAGIC_MARKET" MAGIC_MARKET.toNat,
  entry rust "V_OFF_AUTHORITY" V_OFF_AUTHORITY,
  entry rust "V_OFF_PYTH_FEED" V_OFF_PYTH_FEED,
  entry rust "V_OFF_RESERVE_ATA" V_OFF_RESERVE_ATA,
  entry rust "V_OFF_POOL_BAL" V_OFF_POOL_BAL,
  entry rust "V_MINT_A" V_MINT_A,
  entry rust "V_MINT_B" V_MINT_B,
  entry rust "V_RESERVE_B" V_RESERVE_B,
  entry rust "V_POOL" V_POOL,
  entry rust "V_MARKET" V_MARKET,
  entry rust "VAULT_DATA_LEN" VAULT_DATA_LEN,
  entry rust "ORDER_DATA_LEN" ORDER_DATA_LEN,
  entry rust "O_OFF_STATUS" O_OFF_STATUS,
  entry rust "O_OFF_VAULT" O_OFF_VAULT,
  entry rust "O_ID" O_ID,
  entry rust "O_OFF_POLICY_ROOT" O_OFF_POLICY_ROOT,
  entry rust "O_ESCROW" O_ESCROW,
  entry rust "O_GENERATION" O_GENERATION,
  entry rust "O_LAST_SLOT" O_LAST_SLOT,
  entry rust "ORDER_STATUS_ACTIVE" ORDER_STATUS_ACTIVE,
  entry rust "ORDER_STATUS_SMASHED" ORDER_STATUS_SMASHED,
  entry rust "ORDER_STATUS_CANCELLED" ORDER_STATUS_CANCELLED,
  entry rust "N_OFF_SPENT" N_OFF_SPENT,
  entry rust "N_OFF_NULLIFIER" N_OFF_NULLIFIER,
  entry rust "NULLIFIER_DATA_LEN" NULLIFIER_DATA_LEN,
  entry rust "VENUE_STATE" VENUE_STATE,
  entry rust "POOL_LEN" POOL_LEN,
  entry rust "M_STRIKE" M_STRIKE,
  entry rust "M_END" M_END,
  entry rust "M_WIN" M_WIN,
  entry rust "MARKET_LEN" MARKET_LEN,
  entry rust "PAGE_KIND" PAGE_KIND,
  entry rust "PAGE_SEALED" PAGE_SEALED,
  entry rust "PAGE_HASH" PAGE_HASH,
  entry rust "RC_STATUS" RC_STATUS,
  entry rust "RC_SCRATCH" RC_SCRATCH,
  entry rust "RC_DIGEST" RC_DIGEST,
  entry rust "RC_STATEMENT" RC_STATEMENT,
  entry rust "RC_TRANSCRIPT" RC_TRANSCRIPT,
  entry rust "RC_CLAIM" RC_CLAIM,
  entry rust "RC_PROOF_HASH" RC_PROOF_HASH,
  entry rust "RC_CURSOR" RC_CURSOR,
  entry rust "RC_LINEAR" RC_LINEAR,
  entry rust "SPL_TOKEN_DATA_LEN" SPL_TOKEN_DATA_LEN,
  entry rust "SPL_OFF_MINT" SPL_OFF_MINT,
  entry rust "SPL_OFF_OWNER" SPL_OFF_OWNER,
  entry rust "SPL_OFF_AMOUNT" SPL_OFF_AMOUNT,
  entry rust "SPL_OFF_STATE" SPL_OFF_STATE,
  entry rust "PROOF_LEN" SpliffPages.proofLen,

  -- Client sizes and limits
  entry swift "SPEND_BYTES" Spliff.spendBytes "spendBytes",
  entry swift "WITNESS_PREFIX_BYTES" Spliff.witnessPrefixBytes "witnessPrefixBytes",
  entry swift "ROOT_BYTES" Spliff.Wire.rootBytes "rootBytes",
  entry swift "SCRATCH_RENT_ESTIMATE" (CompactScratch.solanaRentExemptLamports SpliffPages.scratchLen)
    "scratchRentEstimate" .uint64,
  entry swift "EPOCH_PIR_SHARD_BYTES" EpochPir.shardSize "epochPirShardBytes",
  entry swift "EPOCH_PIR_RECORD_COUNT" epochRecords "epochPirRecordCount",
  entry swift "EPOCH_PIR_EPOCH_BYTES" (epochRecords * EpochPir.shardSize) "epochPirEpochBytes",
  entry swift "STEALTH_DIVERSIFIER_BYTES" diversifierBytes "stealthDiversifierBytes",
  entry swift "STEALTH_ADDRESS_BYTES" (diversifierBytes + 32 + 2 * polyBytes) "stealthAddressBytes",
  entry swift "STEALTH_CIPHERTEXT_BYTES" (3 * polyBytes + diversifierBytes) "stealthCiphertextBytes",
  entry swift "INBOX_MEMO_BYTES" memoBytes "inboxMemoBytes",
  entry swift "INBOX_ENVELOPE_BYTES" (12 + memoBytes + 16) "inboxEnvelopeBytes",
  entry swift "INBOX_CONTEXT_BYTES" (4 * 32) "inboxContextBytes",
  entry swift "IOS_EXTENSION_JETSAM_BYTES" (48 * 1024 * 1024) "iosExtensionJetsamBytes" .uint64]

def rustEntries := entries.filter (·.targets.rust)
def jsEntries := entries.filter (·.targets.js)
def swiftEntries := entries.filter (·.targets.swift)

private def SwiftType.limit : SwiftType → Nat
  | .int => 2^63
  | .int32 => 2^31
  | .uint8 => 2^8
  | .uint16 => 2^16
  | .uint32 => 2^32
  | .uint64 => 2^64

/-- Swift Int and the Rust harness both use 64-bit hosts. Numbers in the
browser module must be exact JavaScript integers unless emitted as BigInt. -/
def ConstEntry.representable (e : ConstEntry) : Bool :=
  !e.name.isEmpty && (e.targets.rust || e.targets.js || e.targets.swift) &&
  (!e.targets.rust || e.value < 2^64) &&
  (!e.targets.js || (!e.jsName.isEmpty && (e.bigInt || e.value < 2^53))) &&
  (e.targets.swift == !e.swiftName.isEmpty) &&
  (!e.targets.swift || e.value < e.swiftType.limit)

theorem exports_representable : ∀ e ∈ entries, e.representable = true :=
  List.all_eq_true.mp (by decide +kernel)

/-- Check for duplicate identifiers before writing any output. -/
def validate : Except String Unit := do
  unless (entries.map (·.name)).Nodup do throw "duplicate constant"
  unless (["DREGG_MINT", "TOKEN_PROGRAM"] ++ rustEntries.map (·.name)).Nodup do
    throw "duplicate Rust export"
  unless ("DREGG_MINT" :: (jsEntries.map (·.jsName))).Nodup do throw "duplicate JavaScript export"
  unless (["pLS64", "proofMagic", "dreggMintBytes", "dreggMintBase58"] ++
    swiftEntries.map (·.swiftName)).Nodup do throw "duplicate Swift export"

def dreggMintBytes := DreggLease.dreggMint
def proofMagic := Spliff.header

private def base58 (bytes : ByteArray) : String := Id.run do
  let alphabet := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList.toArray
  let mut n := bytes.foldl (fun acc b => 256 * acc + b.toNat) 0
  let mut digits := []
  -- A byte needs at most two digits in base 58.
  for _ in [:2 * bytes.size] do
    if n == 0 then break
    digits := alphabet[n % 58]! :: digits
    n := n / 58
  for b in bytes do
    if b != 0 then break
    digits := '1' :: digits
  return String.ofList digits

def dreggMintBase58 := base58 dreggMintBytes

def rustSource : String :=
  "// Generated by smashies-emit. AGPL-3.0-only.\n" ++
  s!"pub const DREGG_MINT: [u8; 32] = {dreggMintBytes.data.toList};\n" ++
  s!"pub const TOKEN_PROGRAM: [u8; 32] = {World.tokenKey.data.toList};\n" ++
  String.join (rustEntries.map fun e => s!"pub const {e.name}: usize = {e.value};\n")

def jsSource : String :=
  let render := fun (e : ConstEntry) =>
    let suffix := if e.bigInt then "n" else ""
    s!"export const {e.jsName} = {e.value}{suffix};\n"
  -- Preserve the order of the existing static module.
  let (pyth, params) := jsEntries.partition (·.name == "PYTH_DISCRIMINATOR")
  String.join (params.map render) ++
    s!"export const DREGG_MINT = Object.freeze({dreggMintBytes.data.toList});\n" ++
    String.join (pyth.map render)

def swiftSource : String :=
  "// SPDX-License-Identifier: AGPL-3.0-only\n" ++
  "// Generated by smashies-web-params --swift. Do not edit.\n\n" ++
  "public enum SpliffConstants {\n" ++
  String.join (swiftEntries.map fun e =>
    s!"    public static let {e.swiftName}: {e.swiftType.spelling} = {e.value}\n") ++
  "\n    public static let pLS64: UInt64 = UInt64(pLS)\n" ++
  s!"    public static let proofMagic: [UInt8] = {proofMagic.data.toList}\n" ++
  s!"    public static let dreggMintBytes: [UInt8] = {dreggMintBytes.data.toList}\n" ++
  s!"    public static let dreggMintBase58: String = \"{dreggMintBase58}\"\n" ++
  "}\n"

end Smashies.Lang.Registry
