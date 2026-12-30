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
