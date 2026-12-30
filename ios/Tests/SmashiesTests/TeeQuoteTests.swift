// SPDX-License-Identifier: AGPL-3.0-only
import CryptoKit
import Foundation
import XCTest

@testable import SmashiesCore

final class TeeQuoteTests: XCTestCase {
    private typealias V = TeeQuoteVerifier
    private struct Fixture: Decodable {
        let now: UInt64
        let address: Data
        let cases: [Profile]
        struct Profile: Decodable {
            let platform: UInt64
            let root: String
            let node, quote, encrypted: Data
            let certificates, reject: [Data]
        }
    }
    func testSignedQuotesAndOpening() throws {
        let file = try XCTUnwrap(Bundle.module.url(forResource: "tee", withExtension: "json"))
        let fixture = try JSONDecoder().decode(Fixture.self, from: Data(contentsOf: file))
        let sk = DiversifiedStealth.masterKey(seed32: Data(repeating: 1, count: 32))
        let nonce = Data(repeating: 4, count: 32)
        XCTAssertNotEqual(V().nonce, V().nonce)
        for v in fixture.cases {
            let floor = v.platform == 1 ? Data([1, 2, 3, 8]) : Data(repeating: 5, count: 16)
            let roots = [v.platform: [v.root]]
            let endpoint = Data("test endpoint".utf8)
            let policy = V.Policy(
                platform: v.platform, image: Data(repeating: 3, count: 48), floor: floor, maxAgeMs: 5000,
                skewMs: 200)
            @discardableResult func verify(
                _ b: Data, challenge: Data? = nil, node: Data? = nil, now: UInt64? = nil,
                trust: [UInt64: [String]]? = nil, stricter: Bool = false
            ) throws -> (DiversifiedStealth.Address, Data) {
                let p =
                    stricter
                    ? V.Policy(platform: v.platform, image: policy.image, floor: Data(floor.map { $0 + 1 }))
                    : policy
                return try V.validate(
                    node: node ?? v.node, endpoint: endpoint,
                    bundle: .init(address: fixture.address, quote: b, certificates: v.certificates), policy: p,
                    challenge: challenge ?? nonce, now: now ?? fixture.now, roots: trust ?? roots)
            }
            let recipient = try verify(v.quote)
            XCTAssertThrowsError(try verify(v.quote, trust: V.production))
            XCTAssertThrowsError(try verify(v.quote, challenge: Data(repeating: 7, count: 32)))
            XCTAssertThrowsError(try verify(v.quote, now: 2_000_000_000_000))
            XCTAssertThrowsError(try verify(v.quote.dropLast()))
            for bad in v.reject { XCTAssertThrowsError(try verify(bad)) }
            for offset in [96, 104, 152, 184, 216] {
                var n = v.node
                n[offset] ^= 1
                XCTAssertThrowsError(try verify(v.quote, node: n))
            }
            let offsets: [Int]
            switch v.platform {
            case 1: offsets = [10, 48, 52, 80, 112, 144, 416, 672, 720, 744]
            case 2:
                offsets = [4, v.quote.count - 1]
                try verify(Data([210]) + v.quote)
                XCTAssertThrowsError(try verify(v.quote, now: fixture.now + 5001))
                XCTAssertThrowsError(try verify(v.quote, now: fixture.now - 201))
            default: offsets = [168, 184, 376, 568, 600, 632, 636, 700, 764, 770, 1090, 1154, 1218, 1220, 1224]
            }
            if v.platform != 2 { XCTAssertThrowsError(try verify(v.quote, stricter: true)) }
            for i in offsets {
                var bad = v.quote
                bad[i] ^= 1
                XCTAssertThrowsError(try verify(bad))
            }
            let job = Data("private job".utf8)
            for envelope in [v.encrypted, try V.seal(job, recipient: recipient)] {
                XCTAssertEqual(envelope.prefix(8), Data("SPLFMIN1".utf8))
                let opened = try XCTUnwrap(
                    DiversifiedStealth.open(sk: sk, ciphertextBytes: envelope.subdata(in: 8..<3096)))
                let box = try AES.GCM.SealedBox(combined: envelope.dropFirst(3096))
                let key = SymmetricKey(data: opened.secret32)
                XCTAssertEqual(try AES.GCM.open(box, using: key, authenticating: recipient.1), job)
                XCTAssertThrowsError(try AES.GCM.open(box, using: key, authenticating: nonce))
            }
        }
    }
}

extension TeeQuoteTests {
    func testPublishedEndorsements() throws {
        struct Sample: Decodable {
            let platform, now: UInt64
            let path: [Data]
            let message, signature: Data
            let body, key, auth, bodySignature: Data?
        }
        let url = try XCTUnwrap(Bundle.module.url(forResource: "tee-paths", withExtension: "json"))
        let samples = try JSONDecoder().decode([Sample].self, from: Data(contentsOf: url))
        for v in samples {
            let pins = try XCTUnwrap(V.production[v.platform])
            let leaf = try TeeCertificate.chain(v.path, pins: pins, now: v.now)
            if v.platform == 3 {
                let pck = try P256.Signing.PublicKey(derRepresentation: leaf.spki)
                let sig = try P256.Signing.ECDSASignature(rawRepresentation: v.signature)
                XCTAssertTrue(pck.isValidSignature(sig, for: v.message))
                let key = try XCTUnwrap(v.key)
                XCTAssertEqual(v.message[320..<352], SmashiesCrypto.sha256(key, try XCTUnwrap(v.auth)))
                let att = try P256.Signing.PublicKey(rawRepresentation: key)
                let bodySig = try P256.Signing.ECDSASignature(rawRepresentation: XCTUnwrap(v.bodySignature))
                XCTAssertTrue(try att.isValidSignature(bodySig, for: XCTUnwrap(v.body)))
            } else {
                try leaf.verify384(v.message, v.signature)
            }
            var bad = v.path
            bad.swapAt(0, 1)
            XCTAssertThrowsError(try TeeCertificate.chain(bad, pins: pins, now: v.now))
        }
    }
}
