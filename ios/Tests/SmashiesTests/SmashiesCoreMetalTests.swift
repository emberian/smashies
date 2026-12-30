// SPDX-License-Identifier: AGPL-3.0-only
// Executable Swift + Metal verification suite: cross-checks Lean CLI vectors byte-for-byte,
// verifies GPU/CPU bit-identity, and measures live Apple Silicon latencies and Mach RSS.

import Foundation
import Metal
import SmashiesCore
import SmashiesMetal
import XCTest

#if canImport(SwiftUI)
import SmashiesUI
#endif

final class SmashiesCoreMetalTests: XCTestCase {
    // Hosted macOS runners may expose no device. If one exists, a shader
    // compilation failure must still fail parity checks.
    private static var expectsMetal: Bool {
        MTLCreateSystemDefaultDevice() != nil || ProcessInfo.processInfo.environment["SMASHIES_REQUIRE_METAL"] == "1"
    }

    private static func repoRootURL() -> URL {
        // File path: <repo>/ios/Tests/SmashiesTests/SmashiesCoreMetalTests.swift
        URL(fileURLWithPath: #filePath)
            .deletingLastPathComponent() // SmashiesTests
            .deletingLastPathComponent() // Tests
            .deletingLastPathComponent() // ios
            .deletingLastPathComponent() // <repo>
    }

    @discardableResult
    private static func runCLI(_ args: [String], tool: String = "smashies-cli") throws -> String {
        let cli = repoRootURL().appendingPathComponent("lean/.lake/build/bin/\(tool)")
        guard FileManager.default.isExecutableFile(atPath: cli.path) else {
            throw XCTSkip("\(tool) binary not built at \(cli.path)")
        }
        let proc = Process()
        proc.executableURL = cli
        proc.arguments = args
        let pipe = Pipe()
        proc.standardOutput = pipe
        proc.standardError = pipe
        try proc.run()
        proc.waitUntilExit()
        let data = pipe.fileHandleForReading.readDataToEndOfFile()
        let output = String(decoding: data, as: UTF8.self)
        guard proc.terminationStatus == 0 else {
            XCTFail("\(tool) \(args.joined(separator: " ")) failed (\(proc.terminationStatus)): \(output)")
            return output
        }
        return output
    }

    @available(macOS 15, iOS 18, *)
    func testIndexedPrograms() throws {
        let file = FileManager.default.temporaryDirectory.appendingPathComponent(UUID().uuidString + ".smsh")
        defer { try? FileManager.default.removeItem(at: file) }
        for name in ["kernel", "prop-curve", "dark-batch-auction", "risk-cone-margin"] {
            let result = try Self.runCLI(["compile", name, "-o", file.path], tool: "smashc")
            let bytes = try Data(contentsOf: file)
            let digest = SmashiesCrypto.hexEncode(try SmshProgram.digest(bytes))
            XCTAssertTrue(result.contains("sha256=" + digest), name)
            for i in [0, 4, 6, 8, 12, 8 + SpliffConstants.spliffM * 4] {
                var bad = bytes
                bad[i] ^= 1
                XCTAssertThrowsError(try SmshProgram.digest(bad))
            }
        }
    }

    // MARK: - 1. Metal Lazy-4 uint64 Arithmetic Edge Cases

    func testMetalLazy4ArithmeticEdgeCases() throws {
        let gpuEngine = SmashiesMetalEngine(preferGPU: true)
        let cpuEngine = SmashiesMetalEngine(preferGPU: false)

        let p = PLSArithmetic.pLS
        let triples: [(UInt32, UInt32, UInt32)] = [
            (p - 1, p - 1, 4),
            (p - 1, p - 1, 8_192),
            (p - 1, p - 2, 255),
            (PLSArithmetic.zeta16, p - 1, 257),
            (1 << 30, (1 << 30) + 12_345, 4_096),
            (0, p - 1, 100),
            (1, 1, 1),
            (1_234_567_890, 987_654_321, 1_023),
        ]

        let (gpuOut, usedGPU) = try gpuEngine.runArithmeticCheck(triples: triples)
        let (cpuOut, cpuUsedGPU) = try cpuEngine.runArithmeticCheck(triples: triples)
        XCTAssertFalse(cpuUsedGPU)
        XCTAssertEqual(gpuOut.count, cpuOut.count)
        for i in 0..<triples.count {
            XCTAssertEqual(gpuOut[i].0, cpuOut[i].0, "Single product mismatch at index \(i)")
            XCTAssertEqual(gpuOut[i].1, cpuOut[i].1, "Lazy-4 accumulated sum mismatch at index \(i)")
        }
        print("[METRIC] arithmetic_check usedGPU=\(usedGPU) device=\(gpuEngine.summary.deviceName) vectors=\(triples.count)")
    }

    // MARK: - 2. DiversifiedStealth Byte-for-Byte Cross-Check Against Lean CLI

    func testDiversifiedStealthMatchesLeanCLI() throws {
        let tmpDir = FileManager.default.temporaryDirectory
            .appendingPathComponent("smashies-ios-stealth-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: tmpDir, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: tmpDir) }

        let keySeed = SmashiesCrypto.sha256(Data("ios-stealth-interop-key".utf8))
        let foreignSeed = SmashiesCrypto.sha256(Data("ios-stealth-foreign-key".utf8))
        let secretMsg = SmashiesCrypto.sha256(Data("ios-stealth-interop-note".utf8))

        let keyFile = tmpDir.appendingPathComponent("key.bin")
        let secretFile = tmpDir.appendingPathComponent("secret.bin")
        try keySeed.write(to: keyFile)
        try secretMsg.write(to: secretFile)

        let sk = DiversifiedStealth.masterKey(seed32: keySeed)
        let foreignSk = DiversifiedStealth.masterKey(seed32: foreignSeed)

        for variant: UInt8 in [0, 1, 255] {
            var d = Data(repeating: 0, count: 16)
            d[0] = variant
            d[15] = 0x01
            let dFile = tmpDir.appendingPathComponent("d_\(variant).bin")
            let leanAddrFile = tmpDir.appendingPathComponent("addr_\(variant).bin")
            let leanCtFile = tmpDir.appendingPathComponent("ct_\(variant).bin")
            let leanOutSecret = tmpDir.appendingPathComponent("out_secret_\(variant).bin")
            let leanOutDiv = tmpDir.appendingPathComponent("out_div_\(variant).bin")
            try d.write(to: dFile)

            try Self.runCLI(["stealth-address", keyFile.path, dFile.path, leanAddrFile.path])
            try Self.runCLI(["stealth-seal", leanAddrFile.path, secretFile.path, leanCtFile.path])
            try Self.runCLI(["stealth-open", keyFile.path, leanCtFile.path, leanOutSecret.path, leanOutDiv.path])

            let leanAddrBytes = try Data(contentsOf: leanAddrFile)
            let leanCtBytes = try Data(contentsOf: leanCtFile)
            let leanOpenedSecret = try Data(contentsOf: leanOutSecret)
            let leanOpenedDiv = try Data(contentsOf: leanOutDiv)

            // Swift address == Lean address (2,096 bytes)
            let swiftAddr = DiversifiedStealth.address(sk: sk, diversifier16: d)
            XCTAssertEqual(swiftAddr.bytes.count, SpliffConstants.stealthAddressBytes)
            XCTAssertEqual(swiftAddr.bytes, leanAddrBytes, "Address byte mismatch for diversifier \(variant)")

            // Swift seal == Lean seal (3,088 bytes)
            let parsedAddr = try XCTUnwrap(DiversifiedStealth.Address.parse(leanAddrBytes))
            let swiftCt = DiversifiedStealth.seal(address: parsedAddr, secret32: secretMsg)
            XCTAssertEqual(swiftCt.bytes.count, SpliffConstants.stealthCiphertextBytes)
            XCTAssertEqual(swiftCt.bytes, leanCtBytes, "Ciphertext byte mismatch for diversifier \(variant)")

            // Swift open == Lean open
            let opened = try XCTUnwrap(DiversifiedStealth.open(sk: sk, ciphertextBytes: leanCtBytes))
            XCTAssertEqual(opened.secret32, leanOpenedSecret)
            XCTAssertEqual(opened.diversifier, leanOpenedDiv)
            XCTAssertEqual(opened.secret32, secretMsg)
            XCTAssertEqual(opened.diversifier, d)

            // Foreign key rejection
            XCTAssertNil(DiversifiedStealth.open(sk: foreignSk, ciphertextBytes: leanCtBytes))

            // Tamper rejection across u0, u1, v, and masked diversifier
            for offset in [0, 1_024, 2_048, 3_087] {
                var tampered = leanCtBytes
                tampered[offset] ^= 0x01
                XCTAssertNil(DiversifiedStealth.open(sk: sk, ciphertextBytes: tampered),
                             "Tampered ciphertext at offset \(offset) must be rejected")
            }

            // Extra byte rejection
            var extended = leanCtBytes
            extended.append(0x00)
            XCTAssertNil(DiversifiedStealth.Ciphertext.parse(extended))
        }
    }

    // MARK: - 3. SPLF Verifier & Metal blockCommit Cross-Check Against Lean CLI

    @available(macOS 15, iOS 18, *)
    func testCrossedOrderProofs() throws {
        let dir = FileManager.default.temporaryDirectory.appendingPathComponent(UUID().uuidString)
        defer { try? FileManager.default.removeItem(at: dir) }
        func read(_ name: String) throws -> Data { try Data(contentsOf: dir.appendingPathComponent(name + ".bin")) }
        let prover = SmashiesProver()
        for (name, branch) in [("cross-mini-prop", UInt8(0)), ("cross-mini-prop-dca", UInt8(128))] {
            try Self.runCLI(["fixture-spliff", dir.path, name])
            let statement = try read("statement")
            let witness = try read("witness")
            let seed = try read("seed")
            let decoded = try SpliffStatement.decode(statement)
            XCTAssertEqual(decoded.action, SpliffConstants.actCrossMiniProp)
            XCTAssertEqual(decoded.branch, branch)
            let proof = try prover.proveWithSeed(statement: statement, witness: witness, seed: seed)
            XCTAssertEqual(proof, try read("proof"))
            XCTAssertTrue(SpliffVerifier.verify(statement: statement, proof: proof))
            var invalid = statement
            invalid[7] = 1
            XCTAssertThrowsError(try SpliffStatement.decode(invalid))
            invalid[7] = 128 - branch
            XCTAssertThrowsError(try prover.proveWithSeed(statement: invalid, witness: witness, seed: seed))
        }
    }

    func testSpliffVerifierAndMetalBlockCommitMatchLean() throws {
        let tmpDir = FileManager.default.temporaryDirectory
            .appendingPathComponent("smashies-ios-spliff-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: tmpDir, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: tmpDir) }

        try Self.runCLI(["fixture-spliff", tmpDir.path, "limit"])
        let stmtBytes = try Data(contentsOf: tmpDir.appendingPathComponent("statement.bin"))
        let proofBytes = try Data(contentsOf: tmpDir.appendingPathComponent("proof.bin"))

        XCTAssertEqual(stmtBytes.count, SpliffConstants.statementBytes)
        XCTAssertEqual(proofBytes.count, SpliffConstants.wireSize)

        let proofHash = SmashiesCrypto.hexEncode(SmashiesCrypto.sha256(proofBytes))
        let stmtHash = SmashiesCrypto.hexEncode(SmashiesCrypto.sha256(stmtBytes))
        XCTAssertEqual(
            proofHash,
            "32ea7081a978e3e5765c19503ba46913c48cc1c35ffb7452a54d95c0dbc10246",
            "Limit fixture proof SHA-256 mismatch"
        )
        XCTAssertEqual(
            stmtHash,
            "7b8f96e071f36c4bfea510c455ccd7ba56df2d2550e86ab040fcb9ace7e20bb1",
            "Limit fixture statement SHA-256 mismatch"
        )

        // Verify valid SPLF proof and time verification
        let vStart = CFAbsoluteTimeGetCurrent()
        try SpliffVerifier.verifyOrThrow(statement: stmtBytes, proof: proofBytes)
        let vMs = (CFAbsoluteTimeGetCurrent() - vStart) * 1_000.0
        XCTAssertTrue(SpliffVerifier.verify(statement: stmtBytes, proof: proofBytes))
        print(String(format: "[METRIC] spliff_verify_limit_ms=%.3f proof_sha256=%@", vMs, proofHash))

        // Verify tamper rejection across proof sections and statement
        for offset in [0, 4, 8, 6_952, 13_896, 14_688, 21_632, 22_208, 22_280, 29_224, 29_256, 40_519] {
            var badProof = proofBytes
            badProof[offset] ^= 0x01
            XCTAssertFalse(SpliffVerifier.verify(statement: stmtBytes, proof: badProof),
                           "Tampered SPLF proof at offset \(offset) must fail")
        }
        var badStmt = stmtBytes
        badStmt[12] ^= 0x01
        XCTAssertFalse(SpliffVerifier.verify(statement: badStmt, proof: proofBytes))

        // Cross-check Metal blockCommit against BOTH CPU reference AND Lean `smashies-cli bench-block`
        let gpuEngine = SmashiesMetalEngine(preferGPU: true)
        let benchOutput = try Self.runCLI(["bench-block"])
        var leanChecksums: [Int: UInt64] = [:]
        for line in benchOutput.split(separator: "\n") {
            let parts = line.split(separator: " ")
            var usedVal: Int?
            var sumVal: UInt64?
            for p in parts {
                if p.hasPrefix("used="), let v = Int(p.dropFirst(5)) { usedVal = v }
                if p.hasPrefix("checksum="), let v = UInt64(p.dropFirst(9)) { sumVal = v }
            }
            if let u = usedVal, let s = sumVal {
                leanChecksums[u] = s
            }
        }
        XCTAssertEqual(leanChecksums.count, 3, "Expected 3 bench-block sizes (64000, 32768, 0)")

        let fullData = (0..<64_000).map { Int32($0 % 8) }
        for n in [64_000, 32_768, 0] {
            let xs = Array(fullData.prefix(n))
            var blocks = [PLSArithmetic.PreparedBlock]()
            for j in 0..<12 {
                var seed32 = Data(repeating: 0, count: 32)
                seed32[0] = UInt8(j)
                blocks.append(PLSArithmetic.prepareBlock(values: xs, seed: seed32))
            }
            let gpuBatch = try gpuEngine.blockCommitBatch(blocks)
            var gpuChecksum: UInt64 = 0
            for j in 0..<12 {
                let cpuRoot = PLSArithmetic.blockCommitCPU(blocks[j])
                XCTAssertEqual(gpuBatch.roots[j], cpuRoot,
                               "Metal blockCommit != CPU for used=\(n) block=\(j)")
                gpuChecksum &+= UInt64(gpuBatch.roots[j][0])
            }
            XCTAssertEqual(
                gpuChecksum,
                leanChecksums[n],
                "Metal/CPU blockCommit checksum diverged from Lean CLI for used=\(n)"
            )
        }

        // Also test partial ring boundary (128 rings + 17 elements => beginRing=129, endRing=250)
        let partialPayload = (0..<(128 * 256 + 17)).map { Int32(($0 % 15) - 7) }
        let partialBlock = PLSArithmetic.prepareBlock(
            values: partialPayload,
            seed: SmashiesCrypto.sha256(Data("partial-ring-seed".utf8))
        )
        XCTAssertEqual(partialBlock.beginRing, 129)
        XCTAssertEqual(partialBlock.endRing, 250)
        let partialGPU = try gpuEngine.blockCommitBatch([partialBlock])
        let partialCPU = PLSArithmetic.blockCommitCPU(partialBlock)
        XCTAssertEqual(partialGPU.roots[0], partialCPU)
        // Verify skipping [129, 250) produces the exact same commitment as processing all 256 rings
        let unskippedBlock = PLSArithmetic.PreparedBlock(data: partialBlock.data, beginRing: 250, endRing: 250)
        let unskippedCPU = PLSArithmetic.blockCommitCPU(unskippedBlock)
        XCTAssertEqual(partialGPU.roots[0], unskippedCPU)
    }

    // MARK: - 4. EpochPIR + vPIR Golden Commitment & Metal vs CPU Bit-Identity

    func testEpochPirGoldenVectorAndMetalParity() throws {
        let gpuEngine = SmashiesMetalEngine(preferGPU: true)
        let cpuEngine = SmashiesMetalEngine(preferGPU: false)
        XCTAssertEqual(gpuEngine.summary.isMetalActive, Self.expectsMetal)

        let (root, shards) = EpochPir.fixture()
        let canonical173 = "179bc71bb74e13e9b5338d48a6a86b8abb0ef453a46e319e4748fe9efd283497"
        XCTAssertEqual(SmashiesCrypto.hexEncode(shards[173].prefix(32)), canonical173)

        // Cross-check directly against live Lean CLI (`pir-sync 173` and packed 401,408-byte epoch import)
        let cliDirect = try Self.runCLI(["pir-sync", "173"])
        XCTAssertTrue(cliDirect.contains(canonical173), "Lean CLI pir-sync 173 output mismatch: \(cliDirect)")

        let tmpDir = FileManager.default.temporaryDirectory
            .appendingPathComponent("smashies-ios-pir-\(UUID().uuidString)")
        try FileManager.default.createDirectory(at: tmpDir, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: tmpDir) }
        let rootFile = tmpDir.appendingPathComponent("root.bin")
        let epochFile = tmpDir.appendingPathComponent("epoch.bin")
        try root.write(to: rootFile)
        var packedEpoch = Data(capacity: EpochPir.epochBytes)
        for shard in shards { packedEpoch.append(shard) }
        XCTAssertEqual(packedEpoch.count, EpochPir.epochBytes)
        try packedEpoch.write(to: epochFile)
        let cliImported = try Self.runCLI(["pir-sync", "173", rootFile.path, epochFile.path])
        XCTAssertTrue(cliImported.contains(canonical173), "Lean CLI imported epoch mismatch: \(cliImported)")

        let seed = Data("ios-epoch-pir-seed".utf8)
        let gpuOutcome = try XCTUnwrap(
            EpochPir.syncDatabase(seed: seed, expectedRoot: root, shards: shards, index: 173, engine: gpuEngine)
        )
        let cpuOutcome = try XCTUnwrap(
            EpochPir.syncDatabase(seed: seed, expectedRoot: root, shards: shards, index: 173, engine: cpuEngine)
        )

        XCTAssertEqual(gpuOutcome.usedGPU, Self.expectsMetal)
        XCTAssertFalse(cpuOutcome.usedGPU)
        XCTAssertEqual(SmashiesCrypto.hexEncode(gpuOutcome.leafCommitment), canonical173)
        XCTAssertEqual(gpuOutcome.leafCommitment, cpuOutcome.leafCommitment)
        XCTAssertEqual(gpuOutcome.shardBytes, cpuOutcome.shardBytes)
        XCTAssertEqual(gpuOutcome.shardBytes, shards[173])

        // Reject a modified reply against the full depth-16 path
        let tampered = try EpochPir.syncDatabase(
            seed: seed,
            expectedRoot: root,
            shards: shards,
            index: 173,
            engine: gpuEngine,
            tamperFirstByte: true
        )
        XCTAssertNil(tampered, "Tampered EpochPIR reply must be rejected by vPIR Merkle verification")

        // Wrong pinned L1 root MUST fail
        var wrongRoot = root
        wrongRoot[0] ^= 0xff
        let wrongRootOutcome = try EpochPir.syncDatabase(
            seed: seed,
            expectedRoot: wrongRoot,
            shards: shards,
            index: 173,
            engine: gpuEngine
        )
        XCTAssertNil(wrongRootOutcome, "Incorrect pinned L1 root must be rejected")

        // Tachyon gap digest sanity check
        let gaps = EpochPir.tachyonGapDigests(spentNullifiers32: [
            SmashiesCrypto.sha256(Data("nf-a".utf8)),
            SmashiesCrypto.sha256(Data("nf-b".utf8)),
        ])
        XCTAssertEqual(gaps.count, 256)
        XCTAssertTrue(gaps.allSatisfy { $0.count == 32 })
    }

    // MARK: - 5. Covenant.Spec, OfflineAgentMinter, SecureEnclaveVault, InboxMemo, .smashdrop, Perps

    func testRecursiveChangeAndPreservedAssets() throws {
        let flags = Covenant.recursiveChangeFlag | Covenant.assetPreservingFlag
        func mint(_ mask: UInt32) throws -> DelegatedAgentGrant {
            try OfflineAgentMinter.mintWithdrawalDisabledGrant(
                delegatedSecretKey32: Data(repeating: 5, count: 32), maxSpendValue: 250,
                minSlot: 1, maxSlot: 100, requestedActionMask: mask, maxConfBps: 100,
                regimeLut: Data(repeating: 255, count: 32), covSalt: Data(repeating: 4, count: 32))
        }
        XCTAssertThrowsError(try mint(flags))
        let mask = flags | 4 | (1 << 16)
        let grant = try mint(mask)
        let rule = try Covenant.Spec.decode(grant.spec.encode())
        XCTAssertEqual(rule.allowedActionMask, mask)
        XCTAssertEqual(rule.encode().count, 96)
        func spend(_ change: UInt64, _ owner: Data? = nil, _ asset: UInt8 = 0,
                   out: UInt64 = 0, balance: UInt64 = 10_000, action: UInt8 = 2) -> Bool {
            rule.permitsSpend(action: action, inputAsset: 0, inputValue: balance, inputPk: grant.boundOwnerPk,
                              out0Asset: 1, out1Asset: asset, out1Value: change, out1Pk: owner ?? grant.boundOwnerPk,
                              amountOut: out, slot: 50, priceE6: 2_000_000, confE6: 100)
        }
        XCTAssertTrue(spend(9800))
        XCTAssertTrue(spend(9750, action: 16))
        XCTAssertFalse(spend(9749))
        XCTAssertFalse(spend(9800, Data(count: 32)))
        XCTAssertFalse(spend(9800, nil, 1))
        XCTAssertFalse(spend(9800, out: 1))
        XCTAssertFalse(spend(9800, action: 30))
        XCTAssertTrue(spend(.max, balance: .max))
        XCTAssertTrue(spend(0, balance: 250))
    }

    @available(iOS 18, macOS 15, *)
    func testRecursiveTransferBuilder() throws {
        typealias B = WitnessBuilder
        let pool = Data(1...64), domain = SmashiesCrypto.sha256(pool)
        let rule = try Covenant.Spec(maxSpendValue: 250, minSlot: 1, maxSlot: 100,
            allowedActionMask: Covenant.recursiveChangeFlag | 4 | 8, maxConfBps: 100,
            regimeLut: Data(repeating: 255, count: 32), covSalt: B.random())
        let a = B.Coin(0, 10_000, rule: rule)
        let b = B.Coin(0, 10_000, key: a.key, rule: rule)
        let other = B.Coin(0, 10_000, rule: rule)
        var tree = MerkleTree4.Sparse()
        for coin in [a, b, other] { try tree.append(coin.commitment(domain)) }
        let builder = try B(pool: pool, tree: tree, slot: 42, price: 2_000_000, conf: 100)
        let left = B.Input(a, index: 0), right = B.Input(b, index: 1)
        let change = try builder.transfer(left, to: B.Coin(0, 200)).outputs[1]
        XCTAssertEqual(change.owner, a.owner)
        XCTAssertNotEqual(change.salt, a.salt)
        XCTAssertEqual(change.value, 9_800)
        let next = try builder.transfer(B.Input(B.Coin(0, 0), index: 0), other: right, to: B.Coin(0, 250))
        XCTAssertEqual(next.outputs[1].owner, b.owner)
        let both = try builder.transfer(left, other: right, to: B.Coin(0, 500))
        XCTAssertEqual(both.outputs[1].value, 19_500)
        XCTAssertEqual(both.outputs[1].rule, rule)
        XCTAssertThrowsError(try builder.transfer(left, other: right, to: B.Coin(0, 501)))
        XCTAssertThrowsError(try builder.transfer(left, other: B.Input(other, index: 2), to: B.Coin(0, 500)))
        let withdrawal = try builder.withdraw(left, amount: 250, context: B.random())
        XCTAssertEqual(withdrawal.outputs[1].owner, a.owner)
        XCTAssertEqual(withdrawal.outputs[1].value, 9_750)
        XCTAssertThrowsError(try builder.withdraw(left, amount: 251, context: B.random()))
    }

    func testCovenantSecureEnclaveSmashdropAndPerps() throws {
        // 5a. Secure Enclave Vault seal/unseal + tamper rejection + isolated agent key minting
        let backend = SoftwareEnclaveBackend()
        let vault = SecureEnclaveVault(backend: backend)
        let vaultId = SmashiesCrypto.sha256(Data("vault-id-test".utf8))
        let masterSeed = SmashiesCrypto.sha256(Data("master-seed-test".utf8))

        let sealedBox = try vault.sealMasterSeed(masterSeed, vaultId32: vaultId)
        let roundTrippedBox = try SealedSeedBox.decode(sealedBox.encode())
        XCTAssertEqual(roundTrippedBox, sealedBox)

        let unsealedMatches = try vault.withUnsealedMasterSeed(roundTrippedBox, vaultId32: vaultId) { seed in
            seed == masterSeed
        }
        XCTAssertTrue(unsealedMatches)

        // Wrong vaultId AAD must fail authentication
        let wrongVaultId = SmashiesCrypto.sha256(Data("wrong-vault-id".utf8))
        XCTAssertThrowsError(try vault.withUnsealedMasterSeed(sealedBox, vaultId32: wrongVaultId) { $0 })

        // Tampered ciphertext must fail authentication
        var tamperedEnc = sealedBox.encode()
        tamperedEnc[85] ^= 0x80
        let tamperedBox = try SealedSeedBox.decode(tamperedEnc)
        XCTAssertThrowsError(try vault.withUnsealedMasterSeed(tamperedBox, vaultId32: vaultId) { $0 })

        // 5b. OfflineAgentMinter permanently forbids ACT_SHIELD_WITHDRAW (action 3)
        let lutAll = Data(repeating: 0xff, count: 32)
        let covSalt = SmashiesCrypto.sha256(Data("cov-salt-1".utf8))

        XCTAssertThrowsError(
            try vault.mintAgentCovenant(
                from: sealedBox,
                vaultId32: vaultId,
                agentIndex: 0,
                maxSpendValue: 10_000_000,
                minSlot: 400_000_000,
                maxSlot: 400_010_000,
                requestedActionMask: Covenant.defaultAgentActionMask | Covenant.withdrawActionBit,
                maxConfBps: 50,
                regimeLut: lutAll,
                covSalt: covSalt
            )
        ) { err in
            XCTAssertEqual(err as? CovenantError, .withdrawalActionForbidden)
        }

        let grant = try vault.mintAgentCovenant(
            from: sealedBox,
            vaultId32: vaultId,
            agentIndex: 7,
            maxSpendValue: 10_000_000,
            minSlot: 400_000_000,
            maxSlot: 400_010_000,
            requestedActionMask: Covenant.defaultAgentActionMask,
            maxConfBps: 50,
            regimeLut: lutAll,
            covSalt: covSalt
        )
        XCTAssertTrue(grant.isWithdrawalBlocked)
        XCTAssertFalse(grant.spec.permits(action: SpliffConstants.actShieldWithdraw, value: 1, slot: 400_000_100, priceE6: 164_200_000, confE6: 10_000))
        XCTAssertTrue(grant.spec.permits(action: SpliffConstants.actFillOrder, value: 5_000_000, slot: 400_000_100, priceE6: 164_200_000, confE6: 10_000))
        XCTAssertFalse(grant.spec.permits(action: SpliffConstants.actFillOrder, value: 10_000_001, slot: 400_000_100, priceE6: 164_200_000, confE6: 10_000))
        XCTAssertFalse(grant.spec.permits(action: SpliffConstants.actFillOrder, value: 1_000, slot: 400_010_001, priceE6: 164_200_000, confE6: 10_000))

        // Delegated agent boundOwnerPk MUST NOT equal root ownerPk
        let rootPk = try vault.deriveRootOwnerPk(from: sealedBox, vaultId32: vaultId)
        XCTAssertNotEqual(grant.boundOwnerPk, rootPk)

        XCTAssertEqual(grant.ruleSuffix.count, 196)
        XCTAssertEqual(grant.ruleSuffix.prefix(4), Data("RULE".utf8))
        let (leftDec, rightDec) = try Covenant.decodeSuffix(grant.ruleSuffix)
        XCTAssertEqual(leftDec, grant.spec)
        XCTAssertNil(rightDec)

        // 5c. InboxMemo exact match against Lean `Inbox.checkVector`
        func seqBytes(_ n: Int) -> Data { Data((0..<n).map { UInt8($0 & 0xff) }) }
        let expectedEnvelope = seqBytes(12) + Data([
            137, 250, 10, 3, 45, 18, 163, 71, 191, 138, 53, 248, 148, 16,
            0, 108, 217, 97, 160, 244, 118, 29, 237, 13, 199, 177, 6, 190,
            118, 243, 145, 64, 71, 113, 172, 252,
        ])
        let sealedMemo = try XCTUnwrap(
            InboxMemo.seal(
                deliveryKey32: seqBytes(32),
                nonce12: seqBytes(12),
                context128: seqBytes(128),
                message20: seqBytes(20)
            )
        )
        XCTAssertEqual(sealedMemo, expectedEnvelope)
        XCTAssertEqual(
            InboxMemo.open(deliveryKey32: seqBytes(32), context128: seqBytes(128), envelope48: sealedMemo),
            seqBytes(20)
        )
        var badMemo = sealedMemo
        badMemo[13] = 0
        XCTAssertNil(InboxMemo.open(deliveryKey32: seqBytes(32), context128: seqBytes(128), envelope48: badMemo))

        // 5d. `.smashdrop` URL / Binary / NFC NDEF codec round-trips & tamper rejection
        let vk = try vault.deriveViewingKey(from: sealedBox, vaultId32: vaultId)
        let div = Data(repeating: 0x42, count: 16)
        let addr = DiversifiedStealth.address(sk: vk, diversifier16: div)
        let ct = DiversifiedStealth.seal(address: addr, secret32: SmashiesCrypto.sha256(Data("drop-secret".utf8)))
        let policy = try MiniSmashiePolicy(
            kind: .limit,
            lower: 150_000_000,
            upper: 170_000_000,
            maxConfBps: 50,
            slipBps: 100,
            locked: 2_000_000,
            minOut: 1_900_000,
            expiry: 400_100_000,
            inbox: rootPk,
            allow: lutAll
        )
        let opening = policy.deriveOpening(walletKey32: masterSeed, salt32: covSalt)

        let payloads: [SmashdropPayload] = [
            .stealthAddress(addr),
            .stealthDelivery(ciphertext: ct, inboxMemo48: sealedMemo),
            .agentCovenant(spec: grant.spec, boundOwnerPk: grant.boundOwnerPk),
            .miniSmashiePolicy(policyBytes185: policy.encode(), policyCommit32: policy.commit(opening32: opening)),
        ]
        for (payload, expectedSize) in zip(payloads, [2_151, 3_191, 180, 269]) {
            let bin = SmashdropCodec.encodeBinary(payload)
            XCTAssertEqual(try SmashdropCodec.decodeBinary(bin), payload)

            let url = SmashdropCodec.encodeURL(payload)
            XCTAssertEqual(try SmashdropCodec.decodeURL(url), payload)

            let ndef = SmashdropCodec.encodeNDEFMessage(payload)
            XCTAssertEqual(ndef.count, expectedSize)
            XCTAssertEqual(try SmashdropCodec.decodeNDEFMessage(ndef), payload)

            var tamperedBin = bin
            tamperedBin[bin.count - 1] ^= 0x01
            XCTAssertThrowsError(try SmashdropCodec.decodeBinary(tamperedBin))
        }

        // 5e. PerpHealthCalculator adverse-mark boundary check (1x retains 1 atom equity, 5x fails maintenance)
        let pos1x = PerpPositionSnapshot(
            longSize: 1_000_000,
            shortSize: 0,
            cash: 100_000_000,
            gainCap: 100_000_000,
            entryLongE6: 100_000_000,
            entryShortE6: 100_000_000,
            maturitySlot: 400_000_060
        )
        let eval1x = PerpHealthCalculator.evaluate(position: pos1x, markPriceE6: 1)
        XCTAssertEqual(eval1x.equity, 1)
        XCTAssertTrue(eval1x.maintenanceSatisfied)

        let pos5x = PerpPositionSnapshot(
            longSize: 5_000_000,
            shortSize: 0,
            cash: 100_000_000,
            gainCap: 100_000_000,
            entryLongE6: 100_000_000,
            entryShortE6: 100_000_000,
            maturitySlot: 400_000_060
        )
        let eval5x = PerpHealthCalculator.evaluate(position: pos5x, markPriceE6: 81_000_000)
        XCTAssertEqual(eval5x.equity, 5_000_000)
        XCTAssertFalse(eval5x.maintenanceSatisfied)

        // 5f. Widening 128/192-bit PerpHealthCalculator regression tests (`|size * deltaPrice| > 2^63` & `Int64.min`)
        XCTAssertEqual(PerpHealthCalculator.floorE6(Int64.min), -9_223_372_036_855)
        XCTAssertEqual(PerpHealthCalculator.floorE6(-1), -1)
        XCTAssertEqual(PerpHealthCalculator.floorE6(-1_000_000), -1)
        XCTAssertEqual(PerpHealthCalculator.floorE6(-1_000_001), -2)

        // Intermediate longSize * (markPriceE6 - entryLongE6) = 200_000_000_000 * 100_000_000 = 2 * 10^19 > 2^63
        let largeLongPos = PerpPositionSnapshot(
            longSize: 200_000_000_000,
            shortSize: 0,
            cash: 50_000_000_000_000,
            gainCap: 15_000_000_000_000,
            entryLongE6: 100_000_000,
            entryShortE6: 100_000_000,
            snapFundLong: -50_000_000,
            snapFundShort: 0,
            maturitySlot: 400_000_060
        )
        // Profitable move: longPnL = +20e12, funding = +200e9 * 100e6 / 1e6 = +20e12 -> net PnL = 0 -> equity == cash
        let largeEvalBalanced = PerpHealthCalculator.evaluate(
            position: largeLongPos,
            markPriceE6: 200_000_000,
            marketFundLong: 50_000_000,
            marketFundShort: 0
        )
        XCTAssertEqual(largeEvalBalanced.funding, 20_000_000_000_000)
        XCTAssertEqual(largeEvalBalanced.pnl, 0)
        XCTAssertEqual(largeEvalBalanced.equity, 50_000_000_000_000)
        XCTAssertEqual(largeEvalBalanced.remainingGainBack, 15_000_000_000_000)
        XCTAssertTrue(largeEvalBalanced.maintenanceSatisfied)

        // Gain-capped upside: longPnL = +20e12, funding = 0 -> raw equity 70e12 clamped to cash+gainCap = 65e12
        let largeEvalCapped = PerpHealthCalculator.evaluate(
            position: largeLongPos,
            markPriceE6: 200_000_000,
            marketFundLong: -50_000_000,
            marketFundShort: 0
        )
        XCTAssertEqual(largeEvalCapped.pnl, 20_000_000_000_000)
        XCTAssertEqual(largeEvalCapped.equity, 65_000_000_000_000)
        XCTAssertEqual(largeEvalCapped.remainingGainBack, 0)

        // Adverse collapse with >2^63 negative intermediate: longPnL = -19_999_999_800_000, funding = +40e12 -> clamped to 0
        let largeEvalZero = PerpHealthCalculator.evaluate(
            position: largeLongPos,
            markPriceE6: 1,
            marketFundLong: 150_000_000,
            marketFundShort: 0
        )
        XCTAssertEqual(largeEvalZero.equity, 0)
        XCTAssertEqual(largeEvalZero.remainingGainBack, 65_000_000_000_000)
        XCTAssertFalse(largeEvalZero.maintenanceSatisfied)

        // 5g. Metal host signed-range guard rejects values <= -P_LS or >= P_LS before pls_from_i32
        let guardEngine = SmashiesMetalEngine(preferGPU: true)
        let pSigned = Int32(PLSArithmetic.pLS)
        var badSecret = [Int32](repeating: 0, count: 512)
        badSecret[0] = -pSigned
        XCTAssertThrowsError(try guardEngine.scanStealthBatch(secret512: badSecret, packedCiphertexts: Data(count: 3_088), count: 1))
        badSecret[0] = pSigned
        XCTAssertThrowsError(try guardEngine.scanStealthBatch(secret512: badSecret, packedCiphertexts: Data(count: 3_088), count: 1))

        var badBlockData = [Int32](repeating: 0, count: 65_536)
        badBlockData[10] = Int32.min
        let badBlock = PLSArithmetic.PreparedBlock(data: badBlockData, beginRing: 1, endRing: 250)
        XCTAssertThrowsError(try guardEngine.blockCommitBatch([badBlock]))

        var badRow = [Int32](repeating: 0, count: 256)
        badRow[3] = pSigned
        XCTAssertThrowsError(try guardEngine.epochPirInnerProducts(rows: badRow, vector: [Int32](repeating: 0, count: 256)))
        XCTAssertThrowsError(try guardEngine.epochPirBatch(
            dbRows: [Int32](repeating: 0, count: 256),
            uMatrix: [Int32](repeating: 0, count: 256),
            vAtRot: [PLSArithmetic.pLS],
            query: [Int32](repeating: 0, count: 256),
            zWeights: [Int32](repeating: 0, count: 256)
        ))
    }

    func testWideGrossMarginRatio() {
        let cash: UInt64 = 1_000_000_000_000_000_000
        for equity in [cash - 1, cash, cash + 1, UInt64.max] {
            let position = PerpPositionSnapshot(
                longSize: 10_000_000_000_000_000_000, shortSize: 0, cash: equity,
                gainCap: 0, entryLongE6: 2_000_000, entryShortE6: 0, maturitySlot: 60
            )
            let result = PerpHealthCalculator.evaluate(position: position, markPriceE6: 2_000_000)
            XCTAssertEqual(result.grossNotional, UInt64.max)
            XCTAssertEqual(result.equity, equity)
            XCTAssertEqual(result.marginRatioBps, equity / 2_000_000_000_000_000)
            XCTAssertEqual(result.maintenanceSatisfied, equity >= cash)
            if equity == cash { XCTAssertEqual(result.marginRatioBps, 500) }
        }
    }

    // MARK: - 6. iMessage / App-Clip Extension Jetsam Budget (< 48 MiB)

    func testExtensionJetsamFootprintUnder48MiB() throws {
        if try measureInFreshProcess() { return }
        let before = try XCTUnwrap(MemoryMetrics.currentFootprint())

        // Simulate full iMessage / App Clip Extension session without allocating desktop-scale batch buffers
        let engine = SmashiesMetalEngine(preferGPU: true)
        let vault = SecureEnclaveVault(backend: SoftwareEnclaveBackend())
        let vaultId = SmashiesCrypto.sha256(Data("ext-vault".utf8))
        let seed = SmashiesCrypto.sha256(Data("ext-seed".utf8))
        let box = try vault.sealMasterSeed(seed, vaultId32: vaultId)
        let vk = try vault.deriveViewingKey(from: box, vaultId32: vaultId)

        // 1. Create + encode + decode + open a .smashdrop delivery over URL & NDEF
        let div = Data(repeating: 0x19, count: 16)
        let addr = DiversifiedStealth.address(sk: vk, diversifier16: div)
        let dropSecret = SmashiesCrypto.sha256(Data("ext-drop".utf8))
        let ct = DiversifiedStealth.seal(address: addr, secret32: dropSecret)
        let url = SmashdropCodec.encodeURL(.stealthDelivery(ciphertext: ct, inboxMemo48: nil))
        let decoded = try SmashdropCodec.decodeURL(url)
        XCTAssertEqual(try SmashdropCodec.decodeNDEFMessage(SmashdropCodec.encodeNDEFMessage(decoded)), decoded)
        if case .stealthDelivery(let decodedCt, _) = decoded {
            let opened = try XCTUnwrap(DiversifiedStealth.open(sk: vk, ciphertext: decodedCt))
            XCTAssertEqual(opened.secret32, dropSecret)
        } else {
            XCTFail("Unexpected payload variant")
        }

        // 2. Mint withdrawal-disabled RULE offline agent grant
        let grant = try vault.mintAgentCovenant(
            from: box,
            vaultId32: vaultId,
            agentIndex: 1,
            maxSpendValue: 2_500_000,
            minSlot: 400_000_000,
            maxSlot: 400_005_000,
            requestedActionMask: Covenant.defaultAgentActionMask,
            maxConfBps: 50,
            regimeLut: Data(repeating: 0xff, count: 32),
            covSalt: SmashiesCrypto.sha256(Data("ext-cov-salt".utf8))
        )
        XCTAssertTrue(grant.isWithdrawalBlocked)

        // 3. Blind EpochPIR + 16-level vPIR query on Metal
        let (root, shards) = EpochPir.fixture()
        var live: UInt64?
        let pir = try XCTUnwrap(
            EpochPir.syncDatabase(seed: seed, expectedRoot: root, shards: shards, index: 173, engine: engine) {
                if let reading = MemoryMetrics.currentFootprint() { live = max(live ?? 0, reading) }
            }
        )
        XCTAssertEqual(
            SmashiesCrypto.hexEncode(pir.leafCommitment),
            "179bc71bb74e13e9b5338d48a6a86b8abb0ef453a46e319e4748fe9efd283497"
        )

        engine.purgeCachedBuffers()
        let after = try XCTUnwrap(MemoryMetrics.currentFootprint())
        XCTAssertEqual(pir.usedGPU, Self.expectsMetal)
        let measured = try XCTUnwrap(live)
        XCTAssertGreaterThan(measured, 0)
        XCTAssertLessThan(measured, SpliffConstants.iosExtensionJetsamBytes)
        let backend = pir.usedGPU ? "metal" : "cpu"
        print("[METRIC] extension_phys_footprint_bytes backend=\(backend) before=\(before) live=\(measured) post_purge=\(after)")
        XCTAssertGreaterThan(after, 0)
        XCTAssertLessThan(after, SpliffConstants.iosExtensionJetsamBytes)
    }

    // MARK: - 7. Live Apple Silicon Metal Benchmarks (16,384 Stealth + 64-Block Commit + 1568x256 EpochPIR)

    func testMetalBenchmarks16384StealthAnd64BlockCommit() throws {
        try XCTSkipUnless(Self.expectsMetal, "No Metal device available for GPU benchmarks")
        let gpuEngine = SmashiesMetalEngine(preferGPU: true)
        let cpuEngine = SmashiesMetalEngine(preferGPU: false)
        XCTAssertTrue(gpuEngine.summary.isMetalActive, "Expected active Metal GPU on Apple Silicon host")

        // --- Benchmark A: 16,384 post-quantum DiversifiedStealth trial decryptions ---
        let stealthCount = 16_384
        let masterSeed = SmashiesCrypto.sha256(Data("bench-16384-seed".utf8))
        let sk = DiversifiedStealth.masterKey(seed32: masterSeed)

        // Generate 16,384 canonical ciphertexts (50,593,792 bytes) using fast deterministic PRNG
        var packed = Data(count: stealthCount * 3_088)
        let p = PLSArithmetic.pLS
        packed.withUnsafeMutableBytes { raw in
            let words = raw.bindMemory(to: UInt32.self)
            var state: UInt64 = 0x9e3779b97f4a7c15
            for i in 0..<words.count {
                state ^= state >> 12
                state ^= state << 25
                state ^= state >> 27
                let rnd = UInt32(truncatingIfNeeded: (state &* 0x2545F4914F6CDD1D) >> 32)
                words[i] = (rnd & 0x7fff_ffff) % p
            }
        }

        // Plant 3 real full deliveries at indices 0, 173, and 16383
        let plantedIndices = [0, 173, stealthCount - 1]
        var plantedExpected: [(Int, Data, Data)] = []
        for idx in plantedIndices {
            let d = SmashiesCrypto.sha256(Data("div-\(idx)".utf8)).prefix(16)
            let m = SmashiesCrypto.sha256(Data("msg-\(idx)".utf8))
            let ct = DiversifiedStealth.seal(address: DiversifiedStealth.address(sk: sk, diversifier16: d), secret32: m)
            let ctBytes = ct.bytes
            packed.replaceSubrange((idx * 3_088)..<((idx + 1) * 3_088), with: ctBytes)
            plantedExpected.append((idx, m, d))
        }

        // Warmup GPU pipeline
        _ = try gpuEngine.scanStealthBatch(
            secret512: sk.flatSecret512,
            packedCiphertexts: packed.subdata(in: 0..<(256 * 3_088)),
            count: 256
        )

        // Measure Metal GPU 16,384 scan (3 runs, report median & min)
        var gpuStealthSamples = [Double]()
        var lastGPU: StealthScanBatchResult?
        for _ in 0..<3 {
            let t0 = CFAbsoluteTimeGetCurrent()
            let res = try gpuEngine.scanStealthBatch(
                secret512: sk.flatSecret512,
                packedCiphertexts: packed,
                count: stealthCount
            )
            gpuStealthSamples.append((CFAbsoluteTimeGetCurrent() - t0) * 1_000.0)
            lastGPU = res
        }
        gpuStealthSamples.sort()
        let gpuStealthMedianMs = gpuStealthSamples[1]
        let gpuStealthResult = try XCTUnwrap(lastGPU)
        XCTAssertTrue(gpuStealthResult.usedGPU)

        // Measure CPU 16,384 scan & verify ALL 16,384 candidate messages bit-for-bit!
        let cpuT0 = CFAbsoluteTimeGetCurrent()
        let cpuStealthResult = try cpuEngine.scanStealthBatch(
            secret512: sk.flatSecret512,
            packedCiphertexts: packed,
            count: stealthCount
        )
        let cpuStealthMs = (CFAbsoluteTimeGetCurrent() - cpuT0) * 1_000.0
        XCTAssertEqual(gpuStealthResult.candidateMessages.count, stealthCount)
        for i in 0..<stealthCount {
            XCTAssertEqual(
                gpuStealthResult.candidateMessages[i],
                cpuStealthResult.candidateMessages[i],
                "16,384 stealth scan mismatch at ciphertext \(i)"
            )
        }

        // Confirm all 3 planted hits via full FO decapsulation
        for (idx, expectedM, expectedD) in plantedExpected {
            let gpuM = gpuStealthResult.candidateMessages[idx]
            XCTAssertEqual(gpuM, expectedM)
            let ctSlice = packed.subdata(in: (idx * 3_088)..<((idx + 1) * 3_088))
            let opened = try XCTUnwrap(DiversifiedStealth.open(sk: sk, ciphertextBytes: ctSlice))
            XCTAssertEqual(opened.secret32, expectedM)
            XCTAssertEqual(opened.diversifier, expectedD)
        }

        // --- Benchmark B: 64-block batched P_LS blockCommit (128 data rings + 6 blinders) ---
        let blockCount = 64
        let halfPayload = (0..<(128 * 256)).map { Int32(($0 % 15) - 7) }
        let blocks64 = (0..<blockCount).map { i in
            PLSArithmetic.prepareBlock(values: halfPayload, seed: SmashiesCrypto.sha256(SmashiesCrypto.le32(UInt32(i))))
        }
        // Warmup GPU static buffers & pipelines
        _ = try gpuEngine.blockCommitBatch([blocks64[0]])

        var gpuCommitSamples = [Double]()
        var lastCommitGPU: BlockCommitBatchResult?
        for _ in 0..<3 {
            let t0 = CFAbsoluteTimeGetCurrent()
            let res = try gpuEngine.blockCommitBatch(blocks64)
            gpuCommitSamples.append((CFAbsoluteTimeGetCurrent() - t0) * 1_000.0)
            lastCommitGPU = res
        }
        gpuCommitSamples.sort()
        let gpuCommitMedianMs = gpuCommitSamples[1]
        let gpuCommitResult = try XCTUnwrap(lastCommitGPU)
        XCTAssertTrue(gpuCommitResult.usedGPU)

        let cpuCommitT0 = CFAbsoluteTimeGetCurrent()
        let cpuCommitResult = try cpuEngine.blockCommitBatch(blocks64)
        let cpuCommitMs = (CFAbsoluteTimeGetCurrent() - cpuCommitT0) * 1_000.0
        for i in 0..<blockCount {
            XCTAssertEqual(gpuCommitResult.roots[i], cpuCommitResult.roots[i], "64-block commit mismatch at block \(i)")
        }

        // --- Benchmark C: 1568 x 256 EpochPIR batch ---
        let (_, shards) = EpochPir.fixture()
        let pirSeed = Data("bench-epoch-pir".utf8)
        let z = EpochPir.smallPoly(seed: pirSeed, label: 1)
        let a = EpochPir.publicPoly(seed: pirSeed, label: 2)
        let publicA = EpochPir.publicPoly(seed: Data("smashies-epoch-public".utf8), label: 3)
        let s = EpochPir.smallPoly(seed: pirSeed, label: 4)
        let mask = PLSArithmetic.ntt(PLSArithmetic.ringProduct(PLSArithmetic.ntt(s), PLSArithmetic.ntt(publicA)), inverse: true)
        let setup = EpochPir.encryptMask(a: a, z: z, mask: mask, err: EpochPir.smallPoly(seed: pirSeed, label: 5))
        let prepared = EpochPir.prepareDatabase(shards: shards, mask: setup)
        let k = 17
        let shifted = EpochPir.negacyclicShift(mask, by: k)
        let qErr = EpochPir.smallPoly(seed: pirSeed, label: 6)
        var query = [Int32](repeating: 0, count: 256)
        for i in 0..<256 {
            var v = PLSArithmetic.add(shifted[i], PLSArithmetic.fromSigned(qErr[i]))
            if i == 173 { v = PLSArithmetic.add(v, PLSArithmetic.pirDelta) }
            query[i] = Int32(v)
        }
        let zWeights = EpochPir.rotationWeights(z: z, rotation: k)
        let vAtRot = (0..<EpochPir.shardSize).map { prepared.vMatrixFlat[$0 * 256 + k] }

        // Warmup
        _ = try gpuEngine.epochPirBatch(
            dbRows: prepared.dbRowsFlat,
            uMatrix: prepared.uMatrixFlat,
            vAtRot: vAtRot,
            query: query,
            zWeights: zWeights
        )

        var gpuPirSamples = [Double]()
        var lastPirGPU: EpochPirBatchResult?
        for _ in 0..<5 {
            let t0 = CFAbsoluteTimeGetCurrent()
            let res = try gpuEngine.epochPirBatch(
                dbRows: prepared.dbRowsFlat,
                uMatrix: prepared.uMatrixFlat,
                vAtRot: vAtRot,
                query: query,
                zWeights: zWeights
            )
            gpuPirSamples.append((CFAbsoluteTimeGetCurrent() - t0) * 1_000.0)
            lastPirGPU = res
        }
        gpuPirSamples.sort()
        let gpuPirMedianMs = gpuPirSamples[2]

        let cpuPirT0 = CFAbsoluteTimeGetCurrent()
        let cpuPirRes = try cpuEngine.epochPirBatch(
            dbRows: prepared.dbRowsFlat,
            uMatrix: prepared.uMatrixFlat,
            vAtRot: vAtRot,
            query: query,
            zWeights: zWeights
        )
        let cpuPirMs = (CFAbsoluteTimeGetCurrent() - cpuPirT0) * 1_000.0
        let gpuPirRes = try XCTUnwrap(lastPirGPU)
        XCTAssertTrue(gpuPirRes.usedGPU)
        XCTAssertEqual(gpuPirRes.decodedWords, cpuPirRes.decodedWords)
        XCTAssertEqual(gpuPirRes.onlineProducts, cpuPirRes.onlineProducts)
        XCTAssertEqual(gpuPirRes.hintProducts, cpuPirRes.hintProducts)

        // Verify GPU atomic canonicality guard rejects any ring word >= P_LS
        var badBatch = packed.subdata(in: 0..<(4 * 3_088))
        badBatch[0] = 0xff; badBatch[1] = 0xff; badBatch[2] = 0xff; badBatch[3] = 0xff
        XCTAssertThrowsError(try gpuEngine.scanStealthBatch(
            secret512: sk.flatSecret512,
            packedCiphertexts: badBatch,
            count: 4
        ))

        let mem = MemoryMetrics.sample()
        print(String(
            format: "[BENCH] device=%@ stealth16384_wall_ms=%.2f stealth16384_gpu_kernel_ms=%.2f stealth16384_cpu_ms=%.2f speedup=%.1fx",
            gpuEngine.summary.deviceName, gpuStealthMedianMs, gpuStealthResult.gpuKernelMs, cpuStealthMs, cpuStealthMs / max(0.001, gpuStealthMedianMs)
        ))
        print(String(
            format: "[BENCH] blockCommit64_wall_ms=%.2f blockCommit64_gpu_kernel_ms=%.2f blockCommit64_cpu_ms=%.2f speedup=%.1fx",
            gpuCommitMedianMs, gpuCommitResult.gpuKernelMs, cpuCommitMs, cpuCommitMs / max(0.001, gpuCommitMedianMs)
        ))
        print(String(
            format: "[BENCH] epochPir1568x256_wall_ms=%.2f epochPir1568x256_gpu_kernel_ms=%.2f epochPir1568x256_cpu_ms=%.2f peak_rss_mib=%.2f",
            gpuPirMedianMs, gpuPirRes.gpuKernelMs, cpuPirMs, mem.residentMiB
        ))
    }
}
