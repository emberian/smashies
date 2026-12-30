// SPDX-License-Identifier: AGPL-3.0-only
import SmashiesCore
import SmashiesMetal
import XCTest

@testable import SmashiesUI

final class WalletUITests: XCTestCase {
    func testDecimalEntryIsExact() {
        for decimals in [6, 9] {
            for amount: UInt64 in [0, 1, 101, 999_999, 1_000_000, 1_000_000_000, .max] {
                XCTAssertEqual(
                    TokenAmount.parse(
                        TokenAmount.format(amount, decimals: decimals),
                        decimals: decimals), amount)
            }
        }
        XCTAssertEqual(TokenAmount.parse(" 0.000000001 ", decimals: 9), 1)
        XCTAssertEqual(TokenAmount.parse(".1"), 100_000)
        for invalid in ["", ".", "1.2.3", "1e6", "-1", "+2", "0.0000001", "18446744073709.551616"] {
            XCTAssertNil(TokenAmount.parse(invalid))
        }
    }

    @MainActor
    func testDropImportAndViewEntrypoints() throws {
        let engine = SmashiesMetalEngine(preferGPU: false)
        let vault = SecureEnclaveVault(backend: SoftwareEnclaveBackend())
        let key = DiversifiedStealth.masterKey(seed32: Data(repeating: 9, count: 32))
        let address = DiversifiedStealth.address(sk: key, diversifier16: Data(repeating: 8, count: 16))
        let payload = SmashdropPayload.stealthAddress(address)
        for url in [
            SmashdropCodec.encodeURL(payload), SmashdropCodec.queryURL(payload),
            SmashdropCodec.messageURL(payload),
        ] {
            XCTAssertEqual(try decodeDrop(" \(url.absoluteString)\n"), payload)
        }
        XCTAssertThrowsError(try decodeDrop("smashies://drop?data=broken"))
        XCTAssertThrowsError(try decodeDrop("file:///untrusted.smashdrop"))
        let card = SmashdropMessageCardView(payload: payload)
        XCTAssertEqual(card.binarySize, SmashdropCodec.encodeBinary(payload).count)
        _ = DropClaimView(payload: payload, vault: vault)
        _ = SmashiesRootView(engine: engine, vault: vault)
        _ = ShieldedVaultView(vault: vault, engine: engine)
        _ = AgentCovenantCarverView(vault: vault)
        _ = PerpLiveActivityView(engine: engine)
        _ = MetalBenchmarkView(engine: engine)
        if #available(iOS 18, macOS 15, *) { _ = TransferProofPanel(engine: engine) }
    }
}

@available(iOS 18, macOS 15, *)
extension WalletUITests {
    func testOriginPolicyAndSessionBudget() throws {
        func origin(_ s: String) -> BrowserOrigin? { URL(string: s).flatMap(BrowserOrigin.init) }
        let a = try XCTUnwrap(origin("https://Example.org:443/desk"))
        let b = try XCTUnwrap(origin("https://example.org:8443/desk"))
        XCTAssertEqual(a, origin("https://example.org/orders?q=x"))
        XCTAssertNotEqual(a, b)
        XCTAssertNotEqual(origin("http://127.0.0.1:8000"), origin("http://127.0.0.1:8001"))
        for invalid in ["http://example.org", "https://good.example@evil.example", "file:///tmp/index",
                        "smashies://studio/elsewhere", "smashies://studio?x=1", "smashies://studio.evil",
                        "http://127.0.0.1.example.org", "https://example.org:0"] {
            XCTAssertNil(origin(invalid))
        }
        XCTAssertEqual(FundingDraft.fraction(.max, quarters: 4), .max)
        XCTAssertEqual(FundingDraft.fraction(11, quarters: 3), 8)
        let end = Date().addingTimeInterval(60)
        var grant = SessionGrant(origin: a, expires: end, allowsTransfers: false, remaining: 250_000_000)
        XCTAssertNil(grant.reserve(for: b, asset: .mintB, amount: 1, transfer: false, price: 1))
        XCTAssertNil(grant.reserve(for: a, asset: .mintB, amount: 1, transfer: true, price: 1))
        XCTAssertNil(grant.reserve(for: a, asset: .mintB, amount: 1, transfer: false, price: 1, now: end))
        XCTAssertNil(grant.reserve(for: a, asset: .mintA, amount: .max, transfer: false, price: .max))
        XCTAssertEqual(grant.reserve(for: a, asset: .mintA, amount: 1, transfer: false, price: 164_200_000), 1)
        XCTAssertEqual(grant.reserve(for: a, asset: .mintA, amount: 1_000_000_000, transfer: false, price: 164_200_000), 164_200_000)
        XCTAssertEqual(grant.remaining, 85_799_999)
        XCTAssertNil(grant.reserve(for: a, asset: .mintB, amount: 85_800_000, transfer: false, price: 1))
        XCTAssertEqual(grant.reserve(for: a, asset: .mintB, amount: 85_799_999, transfer: false, price: 1), 85_799_999)
        XCTAssertFalse(grant.active(for: a))
    }
}

#if canImport(WebKit)
import Network
import WebKit

@available(iOS 18, macOS 15, *)
extension WalletUITests {
    @MainActor
    func testLiveStudioBridge() async throws {
        #if os(macOS)
        _ = NSApplication.shared
        #endif
        let store = SmashiesWalletStore(engine: SmashiesMetalEngine(),
            enclave: SecureEnclaveVault(backend: SoftwareEnclaveBackend()))
        let flow = WalletFlow()
        let session = BrowserSession()
        session.visible = true
        let web = session.makeWebView(store: store, flow: flow)
        func waitFor(file: StaticString = #filePath, line: UInt = #line, _ condition: () -> Bool) async throws {
            for _ in 0..<300 {
                if condition() { return }
                try await Task.sleep(for: .milliseconds(40))
            }
            XCTFail("Studio timed out. " + (session.problem ?? session.address), file: file, line: line)
            throw URLError(.timedOut)
        }
        func js(_ script: String) async throws -> String {
            try await withCheckedThrowingContinuation { continuation in
                web.evaluateJavaScript(script) { result, error in
                    if let error { continuation.resume(throwing: error) }
                    else { continuation.resume(returning: result as? String ?? "") }
                }
            }
        }
        func launch(_ code: String) async throws {
            _ = try await js("window.answer=''; (\(code)).then(x=>answer=JSON.stringify(x), e=>answer=String(e)); true")
        }
        func answer() async throws -> String {
            for _ in 0..<500 {
                let result = try await js("window.answer")
                if !result.isEmpty { return result }
                try await Task.sleep(for: .milliseconds(40))
            }
            throw BrowserError("Unresolved wallet request.")
        }
        try await waitFor { session.origin == .studio && !web.isLoading }
        let ready = try await js("String(window.smashies.isSmashies && !!document.getElementById('long').onclick)")
        XCTAssertEqual(ready, "true")
        try await launch("smashies.getBalances()")
        let denied = try await answer()
        XCTAssertTrue(denied.contains("Connect"), denied)
        try await launch("smashies.connect()")
        try await waitFor { session.pending != nil }
        session.connect(try XCTUnwrap(session.pending))
        let connection = try await answer()
        XCTAssertTrue(connection.contains(store.merkleAnchorHex))
        try await launch("smashies.getBalances()")
        let balances = try await answer()
        let values = try JSONDecoder().decode([String: String].self, from: Data(balances.utf8))
        XCTAssertEqual(values, ["wSOL": "25", "USDC": "2500"])
        try await launch("smashies.createStealthAddress()")
        let address = try await answer()
        XCTAssertTrue(address.contains("smashies://drop?data="))
        let swap = "smashies.requestTransaction({kind:'swap',asset:'USDC',amount:'5'})"
        try await launch(swap)
        try await waitFor { session.pending?.intent != nil }
        session.cancel()
        let cancelled = try await answer()
        XCTAssertTrue(cancelled.contains("cancelled"))
        XCTAssertTrue(store.smashedShards.isEmpty)
        session.bind(.studio, cap: 6_000_000, duration: 3600, transfers: false)
        try await launch("smashies.requestTransaction({kind:'withdraw',asset:'USDC',amount:1})")
        let blocked = try await answer()
        XCTAssertTrue(blocked.contains("disabled"))
        XCTAssertNil(session.pending)
        try await launch(swap)
        let proof = try await answer()
        let fields = try XCTUnwrap(JSONSerialization.jsonObject(with: Data(proof.utf8)) as? [String: Any])
        XCTAssertEqual(fields["autoApprovedByGrant"] as? Bool, true)
        XCTAssertEqual(fields["digest"] as? String, store.smashedShards[0].proofDigestHex)
        XCTAssertEqual(fields["proofBytes"] as? Int, 40520)
        XCTAssertEqual(fields["packets"] as? Int, 27)
        XCTAssertEqual(session.grant?.remaining, 1_000_000)
        XCTAssertNil(session.pending)
        XCTAssertNotNil(session.toast)
        try await launch(swap)
        try await waitFor { session.pending?.intent != nil }
        _ = try await session.approve(XCTUnwrap(session.pending))
        flow.finish()
        let manual = try await answer()
        XCTAssertTrue(manual.contains("\"autoApprovedByGrant\":false"))
        XCTAssertEqual(store.smashedShards.count, 2)
        XCTAssertEqual(session.grant?.remaining, 1_000_000)
        session.bind(.studio, cap: 50_000_000, duration: 3600, transfers: true)
        try await launch("smashies.requestTransaction({kind:'perpOpen',asset:'USDC',amount:1,maxGain:100000})")
        let refused = try await answer()
        XCTAssertTrue(refused.contains("could not be completed"), refused)
        XCTAssertEqual(session.grant?.remaining, 50_000_000)
        try await launch("smashies.requestTransaction({kind:'perpOpen',asset:'USDC',amount:10,side:'short'})")
        let perp = try await answer()
        XCTAssertTrue(perp.contains("digest"), perp)
        XCTAssertEqual(store.perpPositions.first?.isLong, false)
        try await launch("smashies.requestTransaction({kind:'miniOrder',asset:'wSOL',amount:'0.1',minOut:16})")
        let order = try await answer()
        XCTAssertTrue(order.contains("digest"), order)
        XCTAssertEqual(store.orders.first?.lockedAmount, 100_000_000)
        try await launch("""
        smashies.createStealthAddress().then(({dropUrl})=>smashies.requestTransaction({
          kind:'transfer',asset:'USDC',amount:1,recipientAddress:dropUrl}))
        """)
        let transfer = try await answer()
        XCTAssertTrue(transfer.contains("smashies://drop?data="), transfer)
        XCTAssertEqual(session.grant?.remaining, 22_580_000)
        try await launch("smashies.testVenue('AAAA')")
        let invalid = try await answer()
        XCTAssertTrue(invalid.contains("Invalid .smsh"))
        // An external origin must reconnect even though Studio has an active grant.
        let parameters = NWParameters.tcp
        parameters.requiredLocalEndpoint = .hostPort(host: "127.0.0.1", port: .any)
        let server = try NWListener(using: parameters)
        defer { server.cancel() }
        server.newConnectionHandler = { connection in
            connection.start(queue: .main)
            connection.receive(minimumIncompleteLength: 1, maximumLength: 16384) { _, _, _, _ in
                let response = "HTTP/1.1 200 OK\r\nContent-Type: text/html\r\nConnection: close\r\n\r\n<title>Test</title>"
                connection.send(content: Data(response.utf8), completion: .contentProcessed { _ in connection.cancel() })
            }
        }
        server.start(queue: .main)
        // Network.framework can report .any (port zero) before it binds.
        try await waitFor { (server.port?.rawValue ?? 0) > 0 }
        let port = try XCTUnwrap(server.port)
        let url = try XCTUnwrap(URL(string: "http://127.0.0.1:\(port.rawValue)/app"))
        web.load(URLRequest(url: url))
        try await waitFor { session.origin == BrowserOrigin(url) && !web.isLoading }
        try await launch("smashies.getBalances()")
        let separate = try await answer()
        XCTAssertTrue(separate.contains("Connect"), separate)
        try await launch("smashies.connect()")
        try await waitFor { session.pending != nil }
        session.connect(try XCTUnwrap(session.pending))
        let reconnected = try await answer()
        XCTAssertTrue(reconnected.contains("connected"))
        try await launch(swap)
        try await waitFor { session.pending?.intent != nil }
        XCTAssertEqual(session.pending?.origin, BrowserOrigin(url))
        web.goBack()
        try await waitFor { session.origin == .studio && !web.isLoading }
        XCTAssertNil(session.pending)
        XCTAssertTrue(session.connections.contains(.studio))
        session.disconnect(.studio)
        XCTAssertNil(session.grant)
    }
}
#endif
