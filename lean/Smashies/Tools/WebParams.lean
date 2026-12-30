-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Spliff.SpliffOpening
import Smashies.Tools.SpliffTests
import Smashies.Guest.Layout
import Smashies.Guest.DreggLease
import Smashies.Guest.SpliffVerifierAsm

open Smashies.SpliffAbi Smashies.Layout

namespace Smashies.WebParams

def parameters : List (String × Nat) := Smashies.DreggLease.parameters ++ settlementParameters ++ [
  ("P_LS", P_LS),
  ("ZETA16", ZETA16),
  ("SPLIFF_SLOT_COUNT", SPLIFF_SLOT_COUNT),
  ("SPLIFF_SLOT_DEG", SPLIFF_SLOT_DEG),
  ("SPLIFF_ROOT_BITS", SPLIFF_ROOT_BITS),
  ("SPLIFF_RESPONSE_BITS", SPLIFF_RESPONSE_BITS),
  ("FP3_NONRESIDUE", FP3_NONRESIDUE),
  ("SPLIFF_K", SPLIFF_K),
  ("SPLIFF_M", SPLIFF_M),
  ("SPLIFF_SHA_ROWS", SPLIFF_SHA_ROWS),
  ("SPLIFF_ARITH_ROWS", SPLIFF_ARITH_ROWS),
  ("SPLIFF_TAU", SPLIFF_TAU),
  ("SPLIFF_ALPHA_MAX", SPLIFF_ALPHA_MAX),
  ("SPLIFF_Z_MAX", SPLIFF_Z_MAX),
  ("SPLIFF_BIN1_ROWS", SPLIFF_BIN1_ROWS),
  ("SPLIFF_MAX_CONE_L1", SPLIFF_MAX_CONE_L1),
  ("SPLIFF_RING_DEG", SPLIFF_RING_DEG),
  ("SPLIFF_KAPPA", SPLIFF_KAPPA),
  ("SPLIFF_NSIS", SPLIFF_NSIS),
  ("SPLIFF_RADIX", SPLIFF_RADIX),
  ("SPLIFF_DIGIT_BOUND", SPLIFF_DIGIT_BOUND),
  ("SPLIFF_PB_DIGITS", SPLIFF_PB_DIGITS),
  ("SPLIFF_BLK_RINGS", SPLIFF_BLK_RINGS),
  ("SPLIFF_BLK_DATA_RINGS", SPLIFF_BLK_DATA_RINGS),
  ("SPLIFF_LEAF_RINGS", SPLIFF_LEAF_RINGS),
  ("SPLIFF_LEAF_SCALARS", SPLIFF_LEAF_SCALARS),
  ("SPLIFF_LEAF_COLS", SPLIFF_LEAF_COLS),
  ("SPLIFF_CHAL_WEIGHT", SPLIFF_CHAL_WEIGHT),
  ("SPLIFF_CDT_LEVEL", SPLIFF_CDT_LEVEL),
  ("SPLIFF_CDT_VAR", SPLIFF_CDT_VAR),
  ("SPLIFF_RESP_LINF_MAX", SPLIFF_RESP_LINF_MAX),
  ("SPLIFF_RESP_L2_SQ_MAX", SPLIFF_RESP_L2_SQ_MAX),
  ("SPLIFF_TREE_ARITY", SPLIFF_TREE_ARITY),
  ("SPLIFF_TREE_DEPTH", SPLIFF_TREE_DEPTH),
  ("SPLIFF_TREE_CAPACITY", SPLIFF_TREE_CAPACITY),
  ("SPLIFF_ROOT_HISTORY", SPLIFF_ROOT_HISTORY),
  ("ASSET_MINT_A", ASSET_MINT_A),
  ("ASSET_MINT_B", ASSET_MINT_B),
  ("ASSET_OUTCOME_YES", ASSET_OUTCOME_YES),
  ("ASSET_OUTCOME_NO", ASSET_OUTCOME_NO),
  ("ASSET_AMM_LP", ASSET_AMM_LP),
  ("NUM_SHIELDED_ASSETS", NUM_SHIELDED_ASSETS),
  ("TAG_MERKLE_NODE", TAG_MERKLE_NODE.toNat),
  ("TAG_NOTE_COMMIT", TAG_NOTE_COMMIT.toNat),
  ("TAG_OWNER_PK", TAG_OWNER_PK.toNat),
  ("TAG_NULLIFIER", TAG_NULLIFIER.toNat),
  ("TAG_DUMMY_NF", TAG_DUMMY_NF.toNat),
  ("TAG_ORDER_POL", TAG_ORDER_POL.toNat),
  ("TAG_FILL_SALT", TAG_FILL_SALT.toNat),
  ("TAG_CANCEL_PK", TAG_CANCEL_PK.toNat),
  ("TAG_CROSS_LOT", TAG_CROSS_LOT.toNat),
  ("TAG_AMM_STATE", TAG_AMM_STATE.toNat),
  ("TAG_FS_U1", TAG_FS_U1.toNat),
  ("TAG_FS_U3", TAG_FS_U3.toNat),
  ("SPLIFF_OUTER_ROUNDS", SPLIFF_OUTER_ROUNDS),
  ("TAG_FS_U2", TAG_FS_U2.toNat),
  ("TAG_FS_ALPHA", TAG_FS_ALPHA.toNat),
  ("TAG_FS_SUMCHECK", TAG_FS_SUMCHECK.toNat),
  ("TAG_FS_CASCADE", TAG_FS_CASCADE.toNat),
  ("TAG_FS_LINEAR", TAG_FS_LINEAR.toNat),
  ("TAG_FS_GAUSS", TAG_FS_GAUSS.toNat),
  ("ACT_SHIELD_DEPOSIT", ACT_SHIELD_DEPOSIT),
  ("ACT_SHIELD_TRANSFER", ACT_SHIELD_TRANSFER),
  ("ACT_SHIELD_WITHDRAW", ACT_SHIELD_WITHDRAW),
  ("ACT_CREATE_ORDER", ACT_CREATE_ORDER),
  ("ACT_FILL_ORDER", ACT_FILL_ORDER),
  ("ACT_CANCEL_ORDER", ACT_CANCEL_ORDER),
  ("ACT_CROSS_PAIR", ACT_CROSS_PAIR),
  ("ACT_AMM_SWAP", ACT_AMM_SWAP),
  ("ACT_PARTITION_MINT", ACT_PARTITION_MINT),
  ("ACT_PARTITION_REDEEM", ACT_PARTITION_REDEEM),
  ("SPLIFF_MAX_ACCT_DATA_LEN", SPLIFF_MAX_ACCT_DATA_LEN),
  ("SPLIFF_PROOF_MAGIC_U32", SPLIFF_PROOF_MAGIC_U32.toNat),
  ("SPLIFF_MAX_PROOF_BYTES", SPLIFF_MAX_PROOF_BYTES),
  ("SPLIFF_STATEMENT_BYTES", SPLIFF_STATEMENT_BYTES),

  ("WIRE_U1", Smashies.Spliff.Wire.u1),
  ("WIRE_U2", Smashies.Spliff.Wire.u2),
  ("WIRE_ROUNDS", Smashies.Spliff.Wire.rounds),
  ("WIRE_TERMINAL", Smashies.Spliff.Wire.terminal),
  ("WIRE_MASK", Smashies.Spliff.Wire.mask),
  ("WIRE_LEAF0", Smashies.Spliff.Wire.leaf0),
  ("WIRE_U3", Smashies.Spliff.Wire.u3),
  ("WIRE_OUTER", Smashies.Spliff.Wire.outer),
  ("WIRE_POST", Smashies.Spliff.Wire.post),
  ("WIRE_CHALLENGE", Smashies.Spliff.Wire.challenge),
  ("WIRE_RESPONSE", Smashies.Spliff.Wire.response),
  ("WIRE_SIZE", Smashies.Spliff.Wire.size),
  ("IX_INIT_VAULT", IX_INIT_VAULT),
  ("IX_WRITE_PAGE", IX_WRITE_PAGE),
  ("IX_SEAL", IX_SEAL),
  ("IX_ABORT", IX_ABORT),
  ("IX_STAGE1", IX_STAGE1),
  ("IX_STAGE2", IX_STAGE2),
  ("IX_SETTLE_BASE", IX_SETTLE_BASE),
  ("IX_ROLLOVER_TREE", IX_ROLLOVER_TREE),
  ("IX_FILL_EXTERNAL_DEX", IX_FILL_EXTERNAL_DEX),
  ("IX_DELEGATED_CANCEL", IX_DELEGATED_CANCEL),
  ("IX_REQUEST_EXIT", IX_REQUEST_EXIT),
  ("IX_FORCE_EXIT", IX_FORCE_EXIT),
  ("O_CANCEL_AUTH", O_CANCEL_AUTH),
  ("O_REFUND0", O_REFUND0),
  ("O_REFUND1", O_REFUND1),
  ("EXIT_LEN", EXIT_LEN),
  ("X_VAULT", X_VAULT),
  ("X_VENUE", X_VENUE),
  ("X_STATE", X_STATE),
  ("X_REQUESTER", X_REQUESTER),
  ("X_ID", X_ID),
  ("X_REQUESTED", X_REQUESTED),
  ("X_DEADLINE", X_DEADLINE),
  ("EXIT_GRACE", EXIT_GRACE),
  ("E_VAULT", E_VAULT),
  ("E_EPOCH", E_EPOCH),
  ("E_ROOT", E_ROOT),
  ("EPOCH_ROOT_LEN", EPOCH_ROOT_LEN),
  ("MAX_STAGING_SLOTS", MAX_STAGING_SLOTS),
  ("V_DECIMALS_A", V_DECIMALS_A),
  ("V_DECIMALS_B", V_DECIMALS_B),
  ("V_OFF_MERKLE_ROOT", V_OFF_MERKLE_ROOT),
  ("V_OFF_LEAF_COUNT", V_OFF_LEAF_COUNT),
  ("V_PROP", V_PROP),
  ("PROP_LEN", PROP_LEN),
  ("PROP_FAIRNESS", PROP_FAIRNESS),
  ("PROP_DRAWDOWN", PROP_DRAWDOWN),
  ("PROP_STALE", PROP_STALE),
  ("PROP_CONE", PROP_CONE),
  ("ASSET_PROP_LP", ASSET_PROP_LP),
  ("ACT_PROP_AMM", ACT_PROP_AMM),
  ("TAG_COVENANT", TAG_COVENANT.toNat),
  ("TAG_COV_SPEC", TAG_COV_SPEC.toNat),
  ("TAG_PROP_STATE", TAG_PROP_STATE.toNat),
  ("TAG_STEALTH", TAG_STEALTH.toNat),
  ("TAG_TACHYON", TAG_TACHYON.toNat),
  ("TAG_EPOCH_PIR", TAG_EPOCH_PIR.toNat),
  ("V_PERP", V_PERP),
  ("PERP_LEN", PERP_LEN),
  ("L_VAULT", L_VAULT),
  ("L_MARKET", L_MARKET),
  ("L_ID", L_ID),
  ("L_POSITION", L_POSITION),
  ("L_BENEFICIARY", L_BENEFICIARY),
  ("L_MATURITY", L_MATURITY),
  ("L_STATUS", L_STATUS),
  ("LEASE_LEN", LEASE_LEN),
  ("ASSET_PERP_POS", ASSET_PERP_POS),
  ("ASSET_PERP_LP", ASSET_PERP_LP),
  ("TAG_PERP_POS", TAG_PERP_POS.toNat),
  ("TAG_PERP_STATE", TAG_PERP_STATE.toNat),
  ("ACT_PERP_LP", ACT_PERP_LP),
  ("ACT_PERP_OPEN", ACT_PERP_OPEN),
  ("ACT_PERP_SETTLE", ACT_PERP_SETTLE),
  ("ACT_PERP_EXPIRE", ACT_PERP_EXPIRE),
  ("PERP_LEASE_SLOTS", PERP_LEASE_SLOTS),
  ("PERP_MM_BPS", PERP_MM_BPS),
  ("PERP_MAX_FUND_STEP", PERP_MAX_FUND_STEP),
  ("V_FRONTIER", V_FRONTIER),
  ("V_HISTORY", V_HISTORY),
  ("STAGE2_PARTS", Smashies.SpliffVerifierAsm.stage2Parts),
  ("STAGE1_ROWS", Smashies.SpliffVerifierAsm.rowsPerPart),
  ("SCRATCH_LEN", Smashies.SpliffPages.scratchLen),
  ("B_PROJ", smashiesGramParams.bProj.toNat),
  ("WORKSPACE_LEN", WORKSPACE_LEN),
  ("SCRATCH_HEADER_LEN", SCRATCH_HEADER_LEN),
  ("RECEIPT_LEN", RECEIPT_LEN),
  ("MAX_ACCOUNTS", MAX_ACCOUNTS),
  ("S_ACTION", S_ACTION),
  ("S_ASSET", S_ASSET),
  ("S_BRANCH", S_BRANCH),
  ("S_DOMAIN", S_DOMAIN),
  ("S_ANCHOR", S_ANCHOR),
  ("S_NF0", S_NF0),
  ("S_NF1", S_NF1),
  ("S_CM0", S_CM0),
  ("S_CM1", S_CM1),
  ("S_POLICY", S_POLICY),
  ("S_IN", S_IN),
  ("S_OUT", S_OUT),
  ("S_PRICE", S_PRICE),
  ("S_CONF", S_CONF),
  ("S_SLOT", S_SLOT),
  ("PYTH_LEN", PYTH_DATA_LEN), ("FEED", PYTH_FEED),
  ("PRICE", PYTH_PRICE), ("CONF", PYTH_CONF), ("EXP", PYTH_EXP), ("PUBLISHED", PYTH_TIME),
  ("PROGRAMDATA", 45), ("CLOCK_TIME", 32),
  ("PACKET", V1_PACKET_BYTES), ("VERSION", 129), ("UPLOAD_CHUNK", 3700),
  ("RESOURCE_MASK", 0x0c), ("CU_LIMIT", MAX_CU), ("LOADED_DATA_LIMIT", 64 * 1024 * 1024)
]

-- Ship exactly Cone.encode in the static module. No fetch, filesystem
-- adapter or independent JavaScript reconstruction of the circuit.
def base64 (bs : ByteArray) : String := Id.run do
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8
  let mut out := ByteArray.emptyWithCapacity ((bs.size+2)/3*4)
  for i in [:bs.size:3] do
    let a := bs[i]!.toNat
    let b := if i+1 < bs.size then bs[i+1]!.toNat else 0
    let c := if i+2 < bs.size then bs[i+2]!.toNat else 0
    out := out.push alphabet[a/4]!
    out := out.push alphabet[a%4*16+b/16]!
    out := out.push (if i+1 < bs.size then alphabet[b%16*4+c/64]! else 61)
    out := out.push (if i+2 < bs.size then alphabet[c%64]! else 61)
  return String.fromUTF8! out

end Smashies.WebParams

def main : IO Unit := do
  IO.println "// SPDX-License-Identifier: AGPL-3.0-only"
  IO.println "// Generated from Smashies/Tools/WebParams.lean. Do not edit."
  IO.println s!"export const P61 = {P61}n;"
  for (key, value) in Smashies.WebParams.parameters do
    IO.println s!"export const {key} = {value};"
  IO.println s!"export const MAGIC_TACHYON = {MAGIC_TACHYON}n;"
  IO.println s!"export const MAGIC_PROP = {MAGIC_PROP}n;"
  IO.println s!"export const MAGIC_PERP = {MAGIC_PERP}n;"
  IO.println s!"export const MAGIC_LEASE = {MAGIC_LEASE}n;"
  IO.println s!"export const MAGIC_KEEPER_NODE = {MAGIC_KEEPER_NODE}n;"
  IO.println s!"export const MAGIC_DREGG_LEASE = {MAGIC_DREGG_LEASE}n;"
  IO.println s!"export const MAGIC_EXIT = {MAGIC_EXIT}n;"
  IO.println s!"export const MAGIC_EPOCH_ROOT = {MAGIC_EPOCH_ROOT}n;"
  IO.println s!"export const DREGG_MINT = Object.freeze({Smashies.DreggLease.dreggMint.data.toList});"
  IO.println s!"export const PYTH_DISC = {PYTH_DISCRIMINATOR}n;"
  IO.println "export const CDT128 = Object.freeze(["
  for threshold in Smashies.Spliff.cdt128 do
    IO.println s!"  {threshold}n,"
  IO.println "]);"

  let cone := Smashies.Spliff.Cone.encode Smashies.Spliff.Cone.dag
  IO.println s!"export const CONE_BASE64 = '{Smashies.WebParams.base64 cone}';"
  let ports := Smashies.Spliff.Cone.template.1
  for (key, wires) in [("DIGEST", ports.digest), ("PRODUCT", ports.product),
                       ("SELECTED", #[ports.selected]), ("SUMS", ports.sums.flatten)] do
    let offsets := wires.toList.map (fun w => toString w)
    IO.println s!"export const PORT_{key} = [{String.intercalate "," offsets}];"

  -- Public test keys only. The worker runs this known-answer test once
  -- during initialization and never accepts a seed from the application.
  let (s,w) ← IO.ofExcept (Smashies.SpliffTests.fixture "limit")
  let seed := Smashies.SpliffTests.seedFor s
  let proof ← Smashies.Spliff.proveWithSeed s w seed
  for (key, bytes) in [("STATEMENT",s.encode), ("WITNESS",w.encode),
                       ("SEED",seed), ("DIGEST",Smashies.sha256 proof)] do
    IO.println s!"export const TEST_{key} = '{Smashies.WebParams.base64 bytes}';"
