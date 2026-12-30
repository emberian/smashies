-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.System.CheckTurn
import Smashies.Tools.TurnFixture

open Smashies.Layout Smashies.SpliffAbi

/-- Read-only account offsets for the integration harness. -/
def testAbi : List (String × Nat) := Smashies.DreggLease.parameters ++ settlementParameters ++ [
  ("MAGIC_TACHYON", MAGIC_TACHYON.toNat),
  ("IX_ROLLOVER_TREE", IX_ROLLOVER_TREE),
  ("ACT_CREATE_ORDER", ACT_CREATE_ORDER),
  ("ACT_FILL_ORDER", ACT_FILL_ORDER),
  ("ACT_CANCEL_ORDER", ACT_CANCEL_ORDER),
  ("IX_FILL_EXTERNAL_DEX", IX_FILL_EXTERNAL_DEX),
  ("IX_DELEGATED_CANCEL", IX_DELEGATED_CANCEL),
  ("IX_REQUEST_EXIT", IX_REQUEST_EXIT),
  ("IX_FORCE_EXIT", IX_FORCE_EXIT),
  ("O_CANCEL_AUTH", O_CANCEL_AUTH),
  ("O_REFUND0", O_REFUND0),
  ("O_REFUND1", O_REFUND1),
  ("MAGIC_EXIT", MAGIC_EXIT.toNat),
  ("TAG_CANCEL_PK", TAG_CANCEL_PK.toNat),
  ("EXIT_LEN", EXIT_LEN),
  ("X_VAULT", X_VAULT),
  ("X_VENUE", X_VENUE),
  ("X_STATE", X_STATE),
  ("X_REQUESTER", X_REQUESTER),
  ("X_ID", X_ID),
  ("X_REQUESTED", X_REQUESTED),
  ("X_DEADLINE", X_DEADLINE),
  ("EXIT_GRACE", EXIT_GRACE),
  ("MAGIC_EPOCH_ROOT", MAGIC_EPOCH_ROOT.toNat),
  ("E_VAULT", E_VAULT),
  ("E_EPOCH", E_EPOCH),
  ("E_ROOT", E_ROOT),
  ("EPOCH_ROOT_LEN", EPOCH_ROOT_LEN),
  ("MAGIC_KEEPER_NODE", MAGIC_KEEPER_NODE.toNat),
  ("MAGIC_DREGG_LEASE", MAGIC_DREGG_LEASE.toNat),
  ("IX_INIT_VAULT", IX_INIT_VAULT),
  ("IX_WRITE_PAGE", IX_WRITE_PAGE),
  ("IX_SEAL", IX_SEAL),
  ("IX_ABORT", IX_ABORT),
  ("IX_STAGE1", IX_STAGE1),
  ("IX_STAGE2", IX_STAGE2),
  ("IX_SETTLE_BASE", IX_SETTLE_BASE),
  ("V1_PACKET_BYTES", V1_PACKET_BYTES),
  ("MAX_CU", MAX_CU),
  ("MAGIC_VAULT_U64", MAGIC_VAULT_U64.toNat),
  ("MAGIC_ORDER_U64", MAGIC_ORDER_U64.toNat),
  ("MAGIC_NULLIFIER_U64", MAGIC_NULLIFIER_U64.toNat),
  ("MAGIC_SCRATCH_U64", MAGIC_SCRATCH_U64.toNat),
  ("MAGIC_RECEIPT", MAGIC_RECEIPT.toNat),
  ("MAGIC_POOL", MAGIC_POOL.toNat),
  ("MAGIC_MARKET", MAGIC_MARKET.toNat),
  ("V_OFF_AUTHORITY", V_OFF_AUTHORITY),
  ("V_OFF_PYTH_FEED", V_OFF_PYTH_FEED),
  ("V_OFF_RESERVE_ATA", V_OFF_RESERVE_ATA),
  ("V_OFF_MERKLE_ROOT", V_OFF_MERKLE_ROOT),
  ("V_OFF_LEAF_COUNT", V_OFF_LEAF_COUNT),
  ("V_OFF_POOL_BAL", V_OFF_POOL_BAL),
  ("V_MINT_A", V_MINT_A),
  ("V_MINT_B", V_MINT_B),
  ("V_RESERVE_B", V_RESERVE_B),
  ("V_POOL", V_POOL),
  ("V_MARKET", V_MARKET),
  ("V_PROP", V_PROP),
  ("PROP_LEN", PROP_LEN),
  ("PROP_FAIRNESS", PROP_FAIRNESS),
  ("PROP_DRAWDOWN", PROP_DRAWDOWN),
  ("PROP_STALE", PROP_STALE),
  ("PROP_CONE", PROP_CONE),
  ("MAGIC_PROP", MAGIC_PROP.toNat),
  ("ACT_PROP_AMM", ACT_PROP_AMM),
  ("ASSET_PROP_LP", ASSET_PROP_LP),
  ("V_PERP", V_PERP),
  ("MAGIC_PERP", MAGIC_PERP.toNat),
  ("PERP_LEN", PERP_LEN),
  ("MAGIC_LEASE", MAGIC_LEASE.toNat),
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
  ("V_DECIMALS_A", V_DECIMALS_A),
  ("V_DECIMALS_B", V_DECIMALS_B),
  ("MAX_STAGING_SLOTS", MAX_STAGING_SLOTS),
  ("SPLIFF_TREE_DEPTH", SPLIFF_TREE_DEPTH),
  ("SPLIFF_TREE_CAPACITY", SPLIFF_TREE_CAPACITY),
  ("V_FRONTIER", V_FRONTIER),
  ("V_HISTORY", V_HISTORY),
  ("VAULT_DATA_LEN", VAULT_DATA_LEN),
  ("ORDER_DATA_LEN", ORDER_DATA_LEN),
  ("O_OFF_STATUS", O_OFF_STATUS),
  ("O_OFF_VAULT", O_OFF_VAULT),
  ("O_ID", O_ID),
  ("O_OFF_POLICY_ROOT", O_OFF_POLICY_ROOT),
  ("O_ESCROW", O_ESCROW),
  ("O_GENERATION", O_GENERATION),
  ("O_LAST_SLOT", O_LAST_SLOT),
  ("ORDER_STATUS_ACTIVE", ORDER_STATUS_ACTIVE),
  ("ORDER_STATUS_SMASHED", ORDER_STATUS_SMASHED),
  ("ORDER_STATUS_CANCELLED", ORDER_STATUS_CANCELLED),
  ("N_OFF_SPENT", N_OFF_SPENT),
  ("N_OFF_NULLIFIER", N_OFF_NULLIFIER),
  ("NULLIFIER_DATA_LEN", NULLIFIER_DATA_LEN),
  ("VENUE_STATE", VENUE_STATE),
  ("POOL_LEN", POOL_LEN),
  ("M_STRIKE", M_STRIKE),
  ("M_END", M_END),
  ("M_WIN", M_WIN),
  ("MARKET_LEN", MARKET_LEN),
  ("PAGE_KIND", PAGE_KIND),
  ("PAGE_SEALED", PAGE_SEALED),
  ("PAGE_HASH", PAGE_HASH),
  ("SCRATCH_HEADER_LEN", SCRATCH_HEADER_LEN),
  ("WORKSPACE_LEN", WORKSPACE_LEN),
  ("RC_STATUS", RC_STATUS),
  ("RC_SCRATCH", RC_SCRATCH),
  ("RC_DIGEST", RC_DIGEST),
  ("RC_STATEMENT", RC_STATEMENT),
  ("RC_TRANSCRIPT", RC_TRANSCRIPT),
  ("RC_CLAIM", RC_CLAIM),
  ("RC_PROOF_HASH", RC_PROOF_HASH),
  ("RC_CURSOR", RC_CURSOR),
  ("RC_LINEAR", RC_LINEAR),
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
  ("PYTH_DATA_LEN", PYTH_DATA_LEN),
  ("PYTH_DISCRIMINATOR", PYTH_DISCRIMINATOR.toNat),
  ("PYTH_FEED", PYTH_FEED),
  ("PYTH_PRICE", PYTH_PRICE),
  ("PYTH_CONF", PYTH_CONF),
  ("PYTH_EXP", PYTH_EXP),
  ("PYTH_TIME", PYTH_TIME),
  ("SPL_TOKEN_DATA_LEN", SPL_TOKEN_DATA_LEN),
  ("SPL_OFF_MINT", SPL_OFF_MINT),
  ("SPL_OFF_OWNER", SPL_OFF_OWNER),
  ("SPL_OFF_AMOUNT", SPL_OFF_AMOUNT),
  ("SPL_OFF_STATE", SPL_OFF_STATE),
  ("STAGE1_ROWS", Smashies.SpliffVerifierAsm.rowsPerPart),
  ("STAGE2_PARTS", Smashies.SpliffVerifierAsm.stage2Parts),
  ("WIRE_ROUNDS", Smashies.Spliff.Wire.rounds),
  ("WIRE_U3", Smashies.Spliff.Wire.u3),
  ("WIRE_OUTER", Smashies.Spliff.Wire.outer),
  ("WIRE_POST", Smashies.Spliff.Wire.post),
  ("WIRE_CHALLENGE", Smashies.Spliff.Wire.challenge),
  ("WIRE_RESPONSE", Smashies.Spliff.Wire.response),
  ("SCRATCH_LEN", Smashies.SpliffPages.scratchLen),
  ("PROOF_LEN", Smashies.SpliffPages.proofLen)]

/-- Independent sBPF test counterparty. Only emitted on explicit request
    by the integration harness. Its PDA owns the test buy inventory. -/
private def fixtureRouter : Except String ByteArray :=
  open Smashies.Sbpf Smashies.Stm Smashies.Custody Smashies.AccountWalk in
  let swap := Stm.all [
    walkAccountsStm, count 4, size 8, fixedKey (acctKeyAddr 3) tokenId,
    save 13056 (.lit (strToU64LE "test-dex")), seed 0 (ptr 13056) 8, derive 0 1,
    cAccount 0 1 true false, cAccount 1 2 true false, cAccount 2 0 false true,
    .storeHeap .b1 payload.toUInt16 3, save (payload+1) (ix 0), invoke 3 3 9 2]
  assembleChecked [compileEntryFunction swap] (Smashies.Spliff.le 0 8)

def main (args : List String) : IO UInt32 := do
  if let ["router-fixture", path] := args then
    IO.FS.writeBinFile path (← IO.ofExcept fixtureRouter)
    return 0
  if let ["prepare-turn", dir] := args then
    Smashies.TurnFixture.prepare dir
    return 0
  if let ["check-adjoint", dir] := args then
    Smashies.TurnFixture.checkAdjoint dir
    return 0
  if let ["check-fill", input, side, sold, received] := args then
    let some x := sold.toNat? | throw (IO.userError "invalid debit")
    let some y := received.toNat? | throw (IO.userError "invalid credit")
    unless side == "0" || side == "1" do throw (IO.userError "invalid side")
    IO.ofExcept (Smashies.CheckTurn.check (← IO.FS.readBinFile input) (some (side == "1",x,y)))
    return 0
  if let ["check-turn", input] := args then
    let bytes ← IO.FS.readBinFile input
    match Smashies.CheckTurn.check bytes with
    | .ok () => return 0
    | .error e => throw (IO.userError e)
  let path : System.FilePath := args.headD "../target/deploy/smashies.so"
  let dir := path.parent.getD "."
  let bytes ← match Smashies.Program.build with
    | .ok bytes => pure bytes
    | .error e => throw (IO.userError e)
  IO.FS.createDirAll dir
  IO.FS.writeBinFile path bytes
  let abi := ("// Generated by smashies-emit. AGPL-3.0-only.\n" ++
    s!"pub const DREGG_MINT: [u8; 32] = {Smashies.DreggLease.dreggMint.data.toList};\n" ++
    s!"pub const TOKEN_PROGRAM: [u8; 32] = {Smashies.World.tokenKey.data.toList};\n" ++
    String.join (testAbi.map fun (key,n) => s!"pub const {key}: usize = {n};\n"))
  let offsets := dir / "abi.rs"
  let old ← if ← offsets.pathExists then IO.FS.readFile offsets else pure ""
  if old != abi then
    IO.FS.writeFile offsets abi
  IO.println s!"[smashies-emit] {path} ({bytes.size} bytes)"
  return 0
