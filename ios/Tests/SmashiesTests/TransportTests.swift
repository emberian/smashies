// SPDX-License-Identifier: AGPL-3.0-only
import Foundation
import SmashiesMetal
import XCTest

@testable import SmashiesCore

private typealias Builder = SolanaV1TransactionBuilder
private typealias Crypto = SmashiesCrypto

@available(iOS 18, macOS 15, *)
final class TransportTests: XCTestCase {
    private func route() -> Builder.Route { .example() }

    func testSolanaV1PacketPlanAndPaymaster() throws {
        let input = try SmashiesProver.Fixture.limit.inputs()
        let proof = try Data(
            contentsOf: XCTUnwrap(Bundle.module.url(forResource: "limit", withExtension: "proof")))
        var r = route()
        let plan = try Builder.packetPlan(statement: input.statement, proof: proof, route: r)
        XCTAssertEqual(plan.count, 25)
        XCTAssertEqual(plan.map { $0.bytes.count }.max(), 4023)
        let wire = plan.map(\.bytes).reduce(Data(), +)
        XCTAssertEqual(wire.count, 40385)
        // SHA-256 of the concatenated web/src/solana-tx.js packets with the same ordered keys.
        XCTAssertEqual(
            Crypto.hexEncode(Crypto.sha256(wire)),
            "589cd64553662b72586f127f202b8a2abca9bb2e4aa3d6d553dbae5dd6450bca")
        for packet in plan {
            let signatures = packet.signers.map { _ in Data(repeating: 17, count: 64) }
            XCTAssertLessThanOrEqual(try packet.signed(signatures).count, 4096)
            XCTAssertThrowsError(try packet.signed([]))
        }
        let rollover = try Builder.rolloverTree(r, epochPDA: Data(repeating: 90, count: 32))
        XCTAssertEqual(rollover.message.last, 26)
        XCTAssertEqual(rollover.signers.count, 1)
        let recipient = try r.key(.wallet)
        let relayer = try r.key(.payer2)
        XCTAssertThrowsError(try PaymasterQuote(recipient: recipient, relayerToken: relayer, gross: 1, fee: 2))
        let quote = try PaymasterQuote(recipient: recipient, relayerToken: relayer, gross: 1_000_000, fee: 15)
        XCTAssertEqual(quote.net, 999985)
        XCTAssertEqual(quote.context.count, 72)
        let url = try XCTUnwrap(Bundle.module.url(forResource: "fixtures", withExtension: "json"))
        let vectors = try JSONDecoder().decode([FullProverTests.Vector].self, from: Data(contentsOf: url))
        let withdraw = try XCTUnwrap(vectors.first { $0.name == "withdraw" })
        let pool = withdraw.witness.prefix(64)
        r.keys[.program] = pool.prefix(32)
        r.keys[.vault] = Data(pool.suffix(32))
        r.sponsor = quote
        var statement = withdraw.statement
        statement.replaceSubrange(8..<40, with: Crypto.sha256(pool, quote.context))
        let witness = withdraw.witness.prefix(SpliffConstants.witnessPrefixBytes) + quote.context
        let fresh = try SmashiesProver().prove(statement: statement, witness: witness)
        let sponsored = try Builder.packetPlan(statement: statement, proof: fresh, route: r)
        let last = try XCTUnwrap(sponsored.last)
        XCTAssertEqual(last.message.suffix(9), Data([9]) + Crypto.le64(15))
        XCTAssertEqual(last.signers, [r.keys[.payer]!])
        let offset = 54 + Int(last.message[41]) * 32
        let index = 42 + 32 * Int(last.message[offset + 12])
        XCTAssertEqual(last.message.subdata(in: index..<(index + 32)), relayer)
        r.sponsor = try PaymasterQuote(recipient: recipient, relayerToken: relayer, gross: 1_000_000, fee: 16)
        XCTAssertThrowsError(try Builder.settlement(statement: statement, route: r))
        r.keys[.payer] = r.keys[.vault]
        XCTAssertThrowsError(try Builder.rolloverTree(r, epochPDA: relayer))
    }

    func testSmashdropDeepLinkRoundtrip() throws {
        let secret = Crypto.sha256(Data("delivery".utf8))
        let own = DiversifiedStealth.masterKey(seed32: Crypto.sha256(Data([1])))
        let other = DiversifiedStealth.masterKey(seed32: Crypto.sha256(Data([2])))
        let address = DiversifiedStealth.address(sk: own, diversifier16: Data(secret.prefix(16)))
        let ct = DiversifiedStealth.seal(address: address, secret32: secret)
        let context = Data(0..<128)
        let message = Data(0..<20)
        let memo = try XCTUnwrap(
            InboxMemo.seal(
                deliveryKey32: secret, nonce12: Data(0..<12),
                context128: context, message20: message))
        let payload = SmashdropPayload.stealthDelivery(ciphertext: ct, inboxMemo48: memo)
        let messageURL = SmashdropCodec.messageURL(payload)
        XCTAssertEqual(messageURL.scheme, "data")
        XCTAssertLessThan(messageURL.absoluteString.count, 5000)
        XCTAssertEqual(try SmashdropCodec.decodeMessageURL(messageURL), payload)
        let query = SmashdropCodec.queryURL(payload)
        for url in [query, SmashdropCodec.encodeURL(payload)] {
            let decoded = try SmashdropCodec.importDrop(url)
            let claim = try SmashdropCodec.claim(decoded, key: own, context: context)
            XCTAssertEqual(claim.delivery.secret32, secret)
            XCTAssertEqual(claim.memo, message)
            XCTAssertThrowsError(try SmashdropCodec.claim(decoded, key: other, context: context))
            XCTAssertThrowsError(try SmashdropCodec.claim(decoded, key: own, context: Data(count: 128)))
        }
        XCTAssertThrowsError(try SmashdropCodec.claim(.stealthAddress(address), key: own))
        for suffix in ["&data=a", "=", "#fragment", "?v=1"] {
            XCTAssertThrowsError(
                try SmashdropCodec.decodeURL(XCTUnwrap(URL(string: query.absoluteString + suffix))))
        }
        var bytes = SmashdropCodec.encodeBinary(payload)
        bytes[10] ^= 1
        XCTAssertThrowsError(try SmashdropCodec.decodeBinary(bytes))
    }

    func testWalletLinksAndRelayEnvelope() throws {
        let url = try XCTUnwrap(URL(string: "https://example.org/wallet?return=a+b"))
        let key = Data(0..<32)
        for wallet in DepositWallet.allCases {
            let link = try wallet.connect(app: url, redirect: url, encryptionKey: key)
            XCTAssertEqual(link.path, "/ul/v1/connect")
            let components = try XCTUnwrap(URLComponents(url: link, resolvingAgainstBaseURL: false))
            XCTAssertEqual(components.queryItems?.first?.value, url.absoluteString)
            XCTAssertEqual(
                try wallet.depositURL(
                    redirect: url, encryptionKey: key, nonce: Data(0..<24),
                    encryptedPayload: key
                ).path, "/ul/v1/signAndSendTransaction")
        }
        XCTAssertEqual(try Base58.decode(Base58.encode(key)), key)
        XCTAssertEqual(Base58.encode(Crypto.zero32), String(repeating: "1", count: 32))
        XCTAssertThrowsError(try SolanaRpcClient(endpoint: XCTUnwrap(URL(string: "http://example.org"))))
        let input = try SmashiesProver.Fixture.limit.inputs()
        let proof = try Data(
            contentsOf: XCTUnwrap(Bundle.module.url(forResource: "limit", withExtension: "proof")))
        let body = try SolanaRpcClient.relayEnvelope(statement: input.statement, proof: proof)
        let json = try XCTUnwrap(JSONSerialization.jsonObject(with: body) as? [String: Any])
        XCTAssertEqual(Set(json.keys), ["version", "statement", "proof"])
        XCTAssertEqual(json["proof"] as? String, Crypto.hexEncode(proof))
        XCTAssertThrowsError(
            try SolanaRpcClient.relayEnvelope(statement: input.statement, proof: Data(count: 32928)))
    }

    func testKeeperPIRResponse() throws {
        let (root, shards) = EpochPir.fixture()
        let (mask, q) = EpochPir.makeQuery(seed: Data(0..<32), index: 173)
        let db = EpochPir.prepareDatabase(shards: shards, mask: mask)
        let products = PLSArithmetic.epochInnerCPU(rows: db.dbRowsFlat, vector: q.query)
        var wire = Data()
        for j in products.indices {
            for i in 0..<256 { wire.append(Crypto.le32(UInt32(db.uMatrixFlat[256 * j + i]))) }
            wire.append(Crypto.le32(PLSArithmetic.sub(products[j], db.vMatrixFlat[256 * j + q.rotation])))
        }
        let engine = SmashiesMetalEngine()
        let result = try SolanaRpcClient.recover(wire, q, 173, root, engine)
        XCTAssertEqual(result.shardBytes, shards[173])
        XCTAssertThrowsError(try SolanaRpcClient.recover(wire, q, 173, Crypto.zero32, engine))
    }
}

private final class MockEndpoint: URLProtocol, @unchecked Sendable {
    override class func canInit(with request: URLRequest) -> Bool { true }
    override class func canonicalRequest(for request: URLRequest) -> URLRequest { request }
    override func stopLoading() {}

    override func startLoading() {
        do {
            var body = request.httpBody ?? Data()
            if let stream = request.httpBodyStream {
                stream.open()
                defer { stream.close() }
                var chunk = [UInt8](repeating: 0, count: 4096)
                while true {
                    let n = stream.read(&chunk, maxLength: 4096)
                    guard n >= 0 else { throw URLError(.cannotDecodeRawData) }
                    if n == 0 { break }
                    body.append(contentsOf: chunk.prefix(n))
                }
            }
            guard let url = request.url, request.httpMethod == "POST",
                request.value(forHTTPHeaderField: "Cookie") == nil,
                let json = try JSONSerialization.jsonObject(with: body) as? [String: Any]
            else {
                throw URLError(.badURL)
            }
            let status: Int
            let response: [String: Any]
            if url.path == "/relay" {
                guard Set(json.keys) == ["version", "statement", "proof"],
                    let statement = Crypto.hexDecode(json["statement"] as? String ?? ""),
                    let proof = Crypto.hexDecode(json["proof"] as? String ?? ""),
                    SpliffVerifier.verify(statement: statement, proof: proof)
                else { throw URLError(.badServerResponse) }
                status = 202
                response = ["id": Crypto.hexEncode(Crypto.sha256(statement, proof))]
            } else {
                let result: Any
                let key = Base58.encode(Data(0..<32))
                switch json["method"] as? String {
                case "getLatestBlockhash":
                    result = ["value": ["blockhash": key]]
                case "getAccountInfo":
                    result = [
                        "value": ["owner": key, "data": ["AQID", "base64"], "executable": false, "lamports": 321]
                    ]
                case "sendTransaction":
                    guard let params = json["params"] as? [Any], let raw = params.first as? String,
                        let packet = Data(base64Encoded: raw), packet[1] == 1,
                        packet.subdata(in: 8..<40) == Data(0..<32)
                    else { throw URLError(.badServerResponse) }
                    result = Base58.encode(packet.suffix(64))
                case "getSignatureStatuses":
                    result = ["value": [["err": NSNull(), "confirmationStatus": "confirmed"]]]
                default: throw URLError(.badURL)
                }
                status = 200
                response = ["id": 1, "jsonrpc": "2.0", "result": result]
            }
            let http = HTTPURLResponse(url: url, statusCode: status, httpVersion: nil, headerFields: nil)!
            client?.urlProtocol(self, didReceive: http, cacheStoragePolicy: .notAllowed)
            client?.urlProtocol(self, didLoad: try JSONSerialization.data(withJSONObject: response))
            client?.urlProtocolDidFinishLoading(self)
        } catch { client?.urlProtocol(self, didFailWithError: error) }
    }
}

@available(iOS 18, macOS 15, *)
extension TransportTests {
    @MainActor
    func testRPCAndRelayRequests() async throws {
        let endpoint = try XCTUnwrap(URL(string: "https://example.invalid"))
        let config = URLSessionConfiguration.ephemeral
        config.protocolClasses = [MockEndpoint.self]
        let client = try SolanaRpcClient(endpoint: endpoint, relay: endpoint, configuration: config)
        let hash = try await client.getLatestBlockhash()
        XCTAssertEqual(hash, Data(0..<32))
        let info = try await client.getAccountInfo(hash)
        XCTAssertEqual(info?.lamports, 321)
        XCTAssertEqual(info?.data, Data([1, 2, 3]))
        let packet = try Builder.rolloverTree(route(), epochPDA: Data(repeating: 80, count: 32))
        let signature = Data(0..<64)
        let ids = try await client.submit([packet]) { fresh in
            guard fresh.message.subdata(in: 8..<40) == hash else { throw URLError(.badServerResponse) }
            return [signature]
        }
        XCTAssertEqual(ids, [Base58.encode(signature)])
        do {
            _ = try await client.sendTransaction(packet.bytes)
            XCTFail("Unsigned packet accepted")
        } catch is TransportError {}
        let input = try SmashiesProver.Fixture.limit.inputs()
        let proof = try Data(
            contentsOf: XCTUnwrap(Bundle.module.url(forResource: "limit", withExtension: "proof")))
        let id = try await client.submitRelay(statement: input.statement, proof: proof)
        XCTAssertEqual(id, Crypto.hexEncode(Crypto.sha256(input.statement, proof)))
    }
}

extension SolanaV1TransactionBuilder.Route {
    static func example() -> Self {
        let pairs = Builder.Key.allCases.enumerated().map { ($1, Data(repeating: UInt8($0 + 1), count: 32)) }
        return Builder.Route(
            keys: Dictionary(uniqueKeysWithValues: pairs),
            blockhash: Data(repeating: 60, count: 32), scratchLamports: SpliffConstants.scratchRentEstimate)
    }

}
