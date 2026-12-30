// SPDX-License-Identifier: AGPL-3.0-only
// Single-source protocol constants mirrored verbatim from `lean/Smashies/Spliff/SpliffAbi.lean`
// and the opening, layout and keeper lease definitions.

import Foundation

public enum SpliffConstants {
    // MARK: - Field & Ring Parameters
    public static let pLS: UInt32 = 2_147_483_249          // 2^31 - 399
    public static let pLS64: UInt64 = 2_147_483_249
    public static let zeta16: UInt32 = 2_056_890_868
    public static let slotCount: Int = 8
    public static let slotDeg: Int = 32
    public static let rootBits: Int = 31
    public static let responseBits: Int = 22

    public static let p61: UInt64 = 2_305_843_009_213_693_951 // 2^61 - 1
    public static let fp3Nonresidue: UInt64 = 5

    // MARK: - Circuit & Positive-Cone Dimensions
    public static let spliffK: Int = 128
    public static let spliffM: Int = 32_768
    public static let shaRows: Int = 27_648
    public static let arithRows: Int = 5_120
    public static let spliffTau: Int = 14
    public static let alphaMax: Int = 127
    public static let zMax: Int = 16_256
    public static let bin1Rows: Int = 256
    public static let maxConeL1: Int = 14

    // MARK: - Module-SIS / Module-LWE & Terminal Opening
    public static let ringDeg: Int = 256
    public static let kappa: Int = 7
    public static let nsis: Int = 1_792
    public static let radix: Int = 15
    public static let digitBound: Int = 7
    public static let pbDigits: Int = 8
    public static let blkRings: Int = 256
    public static let blkDataRings: Int = 250
    public static let leafRings: Int = 16
    public static let leafScalars: Int = 4_096
    public static let leafCols: Int = 1
    public static let chalWeight: Int = 23

    public static let cdtLevel: Int = 9
    public static let cdtVar: UInt64 = 27_894_275_200
    public static let respLInfMax: Int32 = 1_670_160
    public static let respL2SqMax: UInt64 = 154_244_184_145_920

    // MARK: - 4-ary SHA-256 Shielded Note Tree
    public static let treeArity: Int = 4
    public static let treeDepth: Int = 16
    public static let treeCapacity: Int = 4_294_967_296
    public static let rootHistory: Int = 64
    public static let epochPirShardBytes: Int = 32 + treeDepth * 96 // 1568 bytes
    public static let epochPirRecordCount: Int = 256
    public static let epochPirEpochBytes: Int = epochPirRecordCount * epochPirShardBytes // 401,408 bytes

    // MARK: - Shielded Asset Codes
    public static let assetMintA: UInt8 = 0
    public static let assetMintB: UInt8 = 1
    public static let assetOutcomeYes: UInt8 = 2
    public static let assetOutcomeNo: UInt8 = 3
    public static let assetAmmLP: UInt8 = 4
    public static let assetPerpPos: UInt8 = 5
    public static let assetPerpLP: UInt8 = 6
    public static let assetPropLP: UInt8 = 7
    public static let numShieldedAssets: UInt8 = 8

    // MARK: - SHA-256 Domain Separation Tags
    public static let tagMerkleNode: UInt8 = 0x11
    public static let tagNoteCommit: UInt8 = 0x20
    public static let tagOwnerPk: UInt8 = 0x21
    public static let tagNullifier: UInt8 = 0x22
    public static let tagDummyNf: UInt8 = 0x23
    public static let tagCovenant: UInt8 = 0x24
    public static let tagCovSpec: UInt8 = 0x25
    public static let tagOrderPol: UInt8 = 0x30
    public static let tagFillSalt: UInt8 = 0x31
    public static let tagCancelPk: UInt8 = 0x32
    public static let tagCrossLot: UInt8 = 0x34
    public static let tagAmmState: UInt8 = 0x35
    public static let tagPerpPos: UInt8 = 0x36
    public static let tagPerpState: UInt8 = 0x37
    public static let tagPropState: UInt8 = 0x38
    public static let tagStealth: UInt8 = 0x39
    public static let tagTachyon: UInt8 = 0x3A
    public static let tagEpochPir: UInt8 = 0x3B
    public static let tagTeeAttest: UInt8 = 0x3C
    public static let tagFsU1: UInt8 = 0x41
    public static let tagFsU2: UInt8 = 0x42
    public static let tagFsU3: UInt8 = 0x48
    public static let tagFsAlpha: UInt8 = 0x43
    public static let tagFsSumcheck: UInt8 = 0x44
    public static let tagFsCascade: UInt8 = 0x45
    public static let tagFsGauss: UInt8 = 0x46

    // MARK: - Action Codes
    public static let actShieldDeposit: UInt8 = 1
    public static let actShieldTransfer: UInt8 = 2
    public static let actShieldWithdraw: UInt8 = 3
    public static let actCreateOrder: UInt8 = 4
    public static let actFillOrder: UInt8 = 5
    public static let actCancelOrder: UInt8 = 6
    public static let actCrossPair: UInt8 = 7
    public static let actAmmSwap: UInt8 = 8
    public static let actPartitionMint: UInt8 = 9
    public static let actPartitionRedeem: UInt8 = 10
    public static let actPerpLP: UInt8 = 11
    public static let actPerpOpen: UInt8 = 12
    public static let actPerpSettle: UInt8 = 13
    public static let actPerpExpire: UInt8 = 14
    public static let actPropAmm: UInt8 = 15

    // MARK: - Keeper registry and $DREGG leases
    public static let ixKeeperRegister: UInt8 = 22
    public static let ixKeeperLeaseOpen: UInt8 = 23
    public static let ixKeeperLeaseClaim: UInt8 = 24
    public static let ixKeeperLeaseClose: UInt8 = 25
    public static let ixFillExternalDex: UInt8 = 27
    public static let ixDelegatedCancel: UInt8 = 28
    public static let ixRequestExit: UInt8 = 29
    public static let ixForceExit: UInt8 = 30
    public static let keeperNodeLen = 224
    public static let dreggLeaseLen = 208
    public static let minKeeperBondDregg: UInt64 = 1_000_000_000

    // MARK: - Perpetuals Parameters
    public static let perpLeaseSlots: UInt64 = 60
    public static let perpMmBps: UInt64 = 500
    public static let perpMaxFundStep: UInt64 = 100

    // MARK: - SPLF Wire Frame & Statement Offsets
    public static let proofMagic: [UInt8] = [0x53, 0x50, 0x4c, 0x46, 0x00]
    public static let statementBytes: Int = 288
    public static let maxProofBytes: Int = 65_536

    public static let spendBytes = 73 + 32 + 4 + treeDepth * 128
    public static let witnessPrefixBytes = 64 + 2 * spendBytes + 2 * 73 + 185 + 32 + 24
    public static let scratchLen = 96 + wireSize + 2_048
    public static let scratchRentEstimate: UInt64 = UInt64(scratchLen + 128) * 6_960

    public static let wireU1: Int = 8
    public static let wireU2: Int = 6_952
    public static let wireRounds: Int = 13_896
    public static let wireTerminal: Int = 14_616
    public static let wireMask: Int = 14_664
    public static let outerRounds = 12
    public static let rootBytes = nsis * rootBits / 8
    public static let wireU3 = wireMask + 24
    public static let wireOuter = wireU3 + rootBytes
    public static let wirePost = wireOuter + 48 * outerRounds
    public static let wireLeaf0 = wirePost + 72
    public static let wireChallenge = wireLeaf0 + rootBytes
    public static let wireResponse = wireChallenge + 32
    public static let wireSize = wireResponse + leafScalars * responseBits / 8

    // MARK: - DiversifiedStealth Wire Sizes
    public static let stealthDiversifierBytes: Int = 16
    public static let stealthAddressBytes: Int = 2_096
    public static let stealthCiphertextBytes: Int = 3_088
    public static let inboxMemoBytes: Int = 20
    public static let inboxEnvelopeBytes: Int = 48
    public static let inboxContextBytes: Int = 128

    // MARK: - iOS App Extension Memory Ceiling
    public static let iosExtensionJetsamBytes: UInt64 = 48 * 1024 * 1024 // 48 MiB
}
