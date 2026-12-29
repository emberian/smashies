// SPDX-License-Identifier: AGPL-3.0-only
import Foundation
import Metal
import SmashiesCore
import SmashiesMetal
import XCTest

@available(macOS 15, iOS 18, *)
final class FullProverTests: XCTestCase {
    struct Vector: Decodable {
        let name: String
        let statement, witness: Data
        let digest, planDigest: String
    }

    func testFullMetalProverBitIdenticalToLeanLimitVector() throws {
        let input = try SmashiesProver.Fixture.limit.inputs()
        let expected = try Data(
            contentsOf: XCTUnwrap(Bundle.module.url(forResource: "limit", withExtension: "proof")))
        let engine = SmashiesMetalEngine()
        let proof = try SmashiesProver(engine: engine).proveWithSeed(
            statement: input.statement, witness: input.witness, seed: input.seed)
        XCTAssertEqual(proof.count, 32928)
        XCTAssertEqual(proof, expected)
        let digest = SmashiesCrypto.hexEncode(SmashiesCrypto.sha256(proof))
        XCTAssertEqual(digest, "5ea318a8a42ccb259b8b3a5c63129afe06ed55f63aab5f1683e4eb9c38cee1ae")
        XCTAssertTrue(SpliffVerifier.verify(statement: input.statement, proof: proof))
        print("[METRIC] limit proof=\(digest) backend=\(engine.summary.deviceName)")
    }

    func testAllActionVectors() throws {
        let url = try XCTUnwrap(Bundle.module.url(forResource: "fixtures", withExtension: "json"))
        let vectors = try JSONDecoder().decode([Vector].self, from: Data(contentsOf: url))
        XCTAssertEqual(vectors.count, 25)
        XCTAssertEqual(Set(vectors.map { $0.statement[5] }), Set(UInt8(1)...15))
        let prover = SmashiesProver()
        for v in vectors {
            try autoreleasepool {
                let seed = SmashiesCrypto.sha256(Data("public test vector".utf8), v.statement)
                let proof = try prover.proveWithSeed(statement: v.statement, witness: v.witness, seed: seed)
                XCTAssertEqual(SmashiesCrypto.hexEncode(SmashiesCrypto.sha256(proof)), v.digest, v.name)
                typealias Builder = SolanaV1TransactionBuilder
                var route = Builder.Route.example()
                if v.statement[5] >= 11 {
                    let size = v.statement[5] == 11 ? 96 : v.statement[5] == 15 ? 160 : 208
                    try route.applyMarketContext(
                        statement: v.statement, context: v.witness.subdata(in: 2461..<(2461 + size)))
                }
                let plan = try Builder.packetPlan(statement: v.statement, proof: proof, route: route)
                XCTAssertEqual(plan.count, 25)
                let digest = SmashiesCrypto.sha256Array(plan.map(\.bytes))
                XCTAssertEqual(SmashiesCrypto.hexEncode(digest), v.planDigest, v.name)
                var bad = v.witness
                bad[137] ^= 1
                XCTAssertThrowsError(try prover.proveWithSeed(statement: v.statement, witness: bad, seed: seed))
            }
        }
    }

    func testFullProverWithin48MiBExtensionJetsamBudget() throws {
        let input = try SmashiesProver.Fixture.transfer.inputs()
        let engine = SmashiesMetalEngine()
        let result = try autoreleasepool {
            try SmashiesProver(engine: engine).measured(statement: input.statement, witness: input.witness)
        }
        let footprint = try XCTUnwrap(MemoryMetrics.currentFootprint())
        XCTAssertTrue(SpliffVerifier.verify(statement: result.statement, proof: result.proof))
        XCTAssertEqual(result.usedGPU, MTLCreateSystemDefaultDevice() != nil)
        XCTAssertEqual(result.active, 58)
        XCTAssertEqual(result.scheduled, 64)
        print(
            "[METRIC] transfer gpu=\(result.usedGPU) prove_ms=\(result.proveMs) verify_ms=\(result.verifyMs) attempts=\(result.attempts) footprint=\(footprint)"
        )
        XCTAssertGreaterThan(footprint, 0)
        XCTAssertLessThan(footprint, SpliffConstants.iosExtensionJetsamBytes)
    }
}

@available(iOS 18, macOS 15, *)
extension FullProverTests {
    func testPricedCovenantSchedule() throws {
        let input = try SmashiesProver.Fixture.transfer.inputs()
        let cone = try ConeEvaluator.load()
        let rule = try Covenant.Spec(
            maxSpendValue: 1_000_000, minSlot: 1, maxSlot: 400_000_000,
            allowedActionMask: 4, maxConfBps: 100, regimeLut: Data(repeating: 255, count: 32),
            covSalt: Data(0..<32))
        let d = SmashiesCrypto.sha256(input.witness.prefix(64))
        for mask in 0...3 {
            let rules: [Covenant.Spec?] = [mask & 1 != 0 ? rule : nil, mask & 2 != 0 ? rule : nil]
            var s = input.statement
            var w = input.witness
            for side in 0..<2 {
                let offset = 64 + side * 1005
                let sk = w.subdata(in: (offset + 73)..<(offset + 105))
                let pk = Covenant.ownerPk(sk32: sk, spec: rules[side])
                w.replaceSubrange((offset + 9)..<(offset + 41), with: pk)
                var node = SmashiesCrypto.sha256Tagged(0x20, d, w.subdata(in: offset..<(offset + 73)))
                let nf = SmashiesCrypto.nullifier(
                    domain: d, sk: sk, cm: node, index: UInt32(side), dummy: side == 1)
                s.replaceSubrange((72 + side * 32)..<(104 + side * 32), with: nf)
                if side == 0 {
                    for level in 0..<7 {
                        let p = offset + 109 + level * 128
                        node = SmashiesCrypto.sha256Tagged(0x11, node, w.subdata(in: (p + 32)..<(p + 128)))
                    }
                    s.replaceSubrange(40..<72, with: node)
                }
            }
            w += Covenant.encodeSuffix(left: rules[0], right: rules[1])
            let trace = try cone.buildTrace(statement: SpliffStatement.decode(s), witness: Witness(w))
            XCTAssertEqual(trace.active, 58 + 3 * mask.nonzeroBitCount)
            XCTAssertEqual(trace.scheduled, 64)
            XCTAssertTrue(trace.w.allSatisfy { $0 >> trace.active == 0 })
            XCTAssertTrue(trace.v.allSatisfy { $0 >> trace.active == 0 })
            if mask == 3 {
                let proof = try SmashiesProver().prove(statement: s, witness: w)
                XCTAssertTrue(SpliffVerifier.verify(statement: s, proof: proof))
            }
            s.replaceSubrange(248..<264, with: Data(count: 16))
            if mask != 0 {
                XCTAssertThrowsError(
                    try cone.buildTrace(statement: SpliffStatement.decode(s), witness: Witness(w)))
            } else {
                let unpriced = try cone.buildTrace(statement: SpliffStatement.decode(s), witness: Witness(w))
                XCTAssertEqual(unpriced.scheduled, 58)
            }
        }
    }
}
