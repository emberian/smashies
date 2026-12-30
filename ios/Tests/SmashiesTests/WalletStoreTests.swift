// SPDX-License-Identifier: AGPL-3.0-only
import Foundation
import Metal
@testable import SmashiesCore
import SmashiesMetal
import XCTest

@available(iOS 18, macOS 15, *)
@MainActor
final class WalletStoreTests: XCTestCase {
    private static let engine = SmashiesMetalEngine()
    private let suite = "WalletStoreTests." + UUID().uuidString

    private func wallet(_ enclave: SecureEnclaveVault = SecureEnclaveVault(backend: SoftwareEnclaveBackend())) throws
        -> SmashiesWalletStore {
        let defaults = try XCTUnwrap(UserDefaults(suiteName: suite))
        let store = SmashiesWalletStore(engine: Self.engine, enclave: enclave, defaults: defaults)
        XCTAssertNil(store.lastError)
        return store
    }

    private func check(_ store: SmashiesWalletStore, _ result: SmashOutcome, _ action: UInt8,
                       branch: UInt8 = 0, file: StaticString = #filePath, line: UInt = #line) throws {
        let run = try XCTUnwrap(store.lastTranscript, file: file, line: line)
        let s = try SpliffStatement.decode(run.statement)
        XCTAssertEqual(s.action, action, file: file, line: line)
        XCTAssertEqual(s.branch, branch, file: file, line: line)
        XCTAssertEqual(run.proof.count, 40520, file: file, line: line)
        XCTAssertTrue(SpliffVerifier.verify(statement: run.statement, proof: run.proof), file: file, line: line)
        XCTAssertEqual(result.shard.proofDigestHex, run.digest, file: file, line: line)
        XCTAssertEqual(result.shard.mintedCommitmentsHex, [s.cm0, s.cm1].map(SmashiesCrypto.hexEncode))
        XCTAssertEqual(result.shard.actionCode, action)
        XCTAssertEqual(store.smashedShards.first, result.shard)
        XCTAssertEqual(result.shard.packetCount, 27)
        XCTAssertTrue((3700...4096).contains(result.shard.maxPacketBytes))
        XCTAssertEqual(result.shard.usedGPU, MTLCreateSystemDefaultDevice() != nil)
        XCTAssertTrue(result.shard.proveMs > 0 && result.shard.verifyMs > 0)
        XCTAssertNil(store.busyMessage)
    }

    func testVaultAndEncryptedDrop() async throws {
        defer { UserDefaults.standard.removePersistentDomain(forName: suite) }
        let w = try wallet()
        XCTAssertEqual(w.notes.count, 4)
        XCTAssertEqual(w.balance(for: .mintA), 25_000_000_000)
        XCTAssertEqual(w.balance(for: .mintB), 2_500_000_000)
        XCTAssertEqual(w.leafCount, 4)
        XCTAssertEqual(w.merkleAnchorHex, SmashiesCrypto.hexEncode(MerkleTree4.buildShards(leaves: w.notes.map(\.commitment)).root))
        // Optional integration with the Rust keeper on page zero. Independent
        // finalized account pins use the same program and vault as the web tests.
        let env = ProcessInfo.processInfo.environment
        if let keeper = env["WALLET_LOOPBACK_KEEPER"] {
            let rpc = try XCTUnwrap(env["WALLET_LOOPBACK_RPC"])
            guard URL(string: rpc)?.host == "127.0.0.1", URL(string: keeper)?.host == "127.0.0.1" else {
                throw URLError(.badURL)
            }
            try w.pinPirSource(program: SmashiesCrypto.sha256(Data([91])),
                               vault: SmashiesCrypto.sha256(Data([92])), epoch: 0)
            w.relayEndpoint = keeper
            w.rpcEndpoint = rpc
        }
        let deposit = try await w.forgeDeposit(asset: .mintB, rawAmount: 5_000_000, label: "Private test label")
        try check(w, deposit, 1)
        if !w.relayEndpoint.isEmpty {
            let run = try XCTUnwrap(w.lastTranscript)
            XCTAssertEqual(deposit.relayReceiptId, SmashiesCrypto.hexEncode(SmashiesCrypto.sha256(run.statement, run.proof)))
            try await w.runBlindEpochPirSync()
            XCTAssertEqual(w.pirRotations, 1)
            w.relayEndpoint = ""
            w.rpcEndpoint = ""
        }
        let n = try XCTUnwrap(deposit.forgedNotes.first)
        let send = try await w.smashAndSend(noteId: n.id, sendAmount: 2_000_000,
            recipientAddress: w.createStealthAddress(), memoText: "Something shiny")
        try check(w, send, 2)
        XCTAssertEqual(send.shard.burnedNullifierHex, n.nullifierHex)
        XCTAssertEqual(w.balance(for: .mintB), 2_503_000_000)
        XCTAssertEqual(w.leafCount, 8)
        let payload = try SmashdropCodec.decodeBinary(SmashdropCodec.encodeBinary(XCTUnwrap(send.dropPayload)))
        let restored = try wallet(w.enclave)
        XCTAssertEqual(restored.merkleAnchorHex, w.merkleAnchorHex)
        XCTAssertEqual(restored.notes, w.notes)
        do {
            _ = try await restored.claimDrop(payload, contextHex: String(repeating: "00", count: 128))
            XCTFail("Wrong memo context accepted")
        } catch SmashdropError.invalidMemo {}
        let text = try await restored.claimDrop(payload)
        XCTAssertTrue(text.contains("Something shiny"))
        XCTAssertEqual(restored.balance(for: .mintB), 2_505_000_000)
        XCTAssertEqual(restored.leafCount, 8)
        do {
            _ = try await restored.claimDrop(payload)
            XCTFail("Replayed delivery credited twice")
        } catch {}
        let claimed = try XCTUnwrap(restored.notes.first { $0.commitmentHex == send.shard.mintedCommitmentsHex[0] })
        let recipient = Base58.encode(Data(1...32))
        let withdraw = try await restored.smashAndUnshield(noteId: claimed.id, withdrawAmount: 1_000_000,
            recipientTokenBase58: recipient, sponsoredPaymaster: true)
        try check(restored, withdraw, 3)
        XCTAssertEqual(restored.balance(for: .mintB), 2_504_000_000)
        let quote = try restored.paymasterQuote(withdrawAmount: 1_000_000, recipientTokenBase58: recipient)
        XCTAssertEqual(quote.context.count, 72)
        XCTAssertEqual(quote.net, 999_000)
        let rotations = restored.pirRotations
        try await restored.runBlindEpochPirSync()
        XCTAssertEqual(restored.pirRotations, rotations + 1)
        XCTAssertGreaterThan(restored.lastPirLatencyMs, 0)
        restored.resetSandboxVault()
        XCTAssertEqual(restored.leafCount, 4)
        XCTAssertTrue(restored.smashedShards.isEmpty)
    }

    func testSpotOrderAndAgent() async throws {
        defer { UserDefaults.standard.removePersistentDomain(forName: suite) }
        let w = try wallet()
        let sol = w.spendableNotes(for: .mintA)
        let usdc = w.spendableNotes(for: .mintB)
        let k = UInt128(w.ammReserveA) * UInt128(w.ammReserveB)
        let quote = try w.swapQuote(sellAsset: .mintA, sellAmount: 1_000_000_000, usePropVault: false)
        let swap = try await w.smashAmmSwap(noteId: sol[0].id, sellAmount: 1_000_000_000, usePropVault: false)
        try check(w, swap, 8)
        XCTAssertEqual(swap.forgedNotes[0].rawValue, quote)
        XCTAssertGreaterThanOrEqual(UInt128(w.ammReserveA) * UInt128(w.ammReserveB), k)
        let propQuote = try w.swapQuote(sellAsset: .mintB, sellAmount: 164_200_000, usePropVault: true)
        let prop = try await w.smashAmmSwap(noteId: usdc[0].id, sellAmount: 164_200_000, usePropVault: true)
        try check(w, prop, 15, branch: 1)
        XCTAssertEqual(prop.forgedNotes[0].rawValue, propQuote)
        XCTAssertTrue((990_000_000...1_000_000_000).contains(propQuote))
        let create = try await w.createMiniOrder(noteId: sol[1].id, kind: .limit,
            minOutAmount: 1_600_000_000, lowerPriceE6: 160_000_000, upperPriceE6: 180_000_000)
        try check(w, create, 4)
        let order = try XCTUnwrap(w.orders.first)
        XCTAssertEqual(order.termsBytes.count, 185)
        XCTAssertFalse(w.spendableNotes(for: .mintA).contains { $0.id == order.noteId })
        let cross = try await w.crossMiniOrderWithProp(orderId: order.id)
        try check(w, cross, 16)
        XCTAssertTrue(w.orders[0].isCancelledOrFilled)
        XCTAssertEqual(cross.forgedNotes[0].asset, .mintB)
        XCTAssertGreaterThanOrEqual(cross.forgedNotes[0].rawValue, order.minOutAmount)
        let (collar, grant) = try await w.collarAgentBank(noteId: usdc[1].id, carveAmount: 25_000_000,
            maxSpendCap: 25_000_000, windowSlots: 20, maxConfBps: 50, actionMask: Covenant.defaultAgentActionMask)
        try check(w, collar, 2)
        let agent = try XCTUnwrap(collar.forgedNotes.first)
        XCTAssertEqual(agent.ownerPk, grant.boundOwnerPk)
        XCTAssertEqual(agent.covenant, try Covenant.decodeSuffix(grant.ruleSuffix).left)
        let root = w.merkleAnchorHex
        do {
            _ = try await w.executeWithCollaredBank(noteId: agent.id, attemptIllegalWithdraw: true)
            XCTFail("A collared withdrawal was accepted")
        } catch ProverError.invalid(let detail) { XCTAssertEqual(detail, "covenant") }
        XCTAssertEqual(w.merkleAnchorHex, root)
        XCTAssertEqual(w.notes.first { $0.id == agent.id }, agent)
        let trade = try await w.executeWithCollaredBank(noteId: agent.id, attemptIllegalWithdraw: false)
        try check(w, trade, 8)
        XCTAssertEqual(trade.shard.burnedNullifierHex, agent.nullifierHex)
    }
}

@available(iOS 18, macOS 15, *)
extension WalletStoreTests {
    func testPerpLiquidityHeartbeatCloseAndExpiry() async throws {
        defer { UserDefaults.standard.removePersistentDomain(forName: suite) }
        let w = try wallet()
        let dollars = w.spendableNotes(for: .mintB)
        let lp = try await w.providePerpLP(usdcNoteId: dollars[0].id, amount: 500_000_000)
        try check(w, lp, 11)
        XCTAssertEqual(w.balance(for: .perpLP), 500_000_000)
        XCTAssertEqual(w.perpLpTotal, 50_500_000_000)
        let opened = try await w.openPerpPosition(usdcNoteId: dollars[1].id, isLong: true,
            collateral: 100_000_000, leverageX: 5, maxGainCap: 200_000_000)
        try check(w, opened, 12)
        XCTAssertEqual(w.perpReservedCap, 300_000_000)
        XCTAssertEqual(w.perpLpTotal, 50_600_000_000)
        XCTAssertEqual(w.balance(for: .mintB), 1_900_000_000)
        let p = try XCTUnwrap(w.perpPositions.first)
        XCTAssertEqual(p.positionBytes.count, 104)
        let lease = try XCTUnwrap(w.notes.first { $0.id == p.noteId })
        XCTAssertEqual(lease.salt, SmashiesCrypto.sha256Tagged(SpliffConstants.tagPerpPos, p.positionBytes))
        XCTAssertEqual(lease.rawValue, w.perpReservedCap)
        let resumed = try wallet(w.enclave)
        resumed.currentSlot += 5
        resumed.markPriceE6 = 170_000_000
        let expected = p.evaluation(markPriceE6: resumed.markPriceE6)
        let renew = try await resumed.heartbeatPerpPosition(positionId: p.id)
        try check(resumed, renew, 13, branch: 1)
        let q = try XCTUnwrap(resumed.perpPositions.first)
        XCTAssertGreaterThan(q.maturitySlot, p.maturitySlot)
        XCTAssertEqual(q.maturitySlot, resumed.currentSlot - 1 + SpliffConstants.perpLeaseSlots)
        XCTAssertEqual(q.collateralAtoms, expected.equity)
        XCTAssertEqual(q.entryPriceE6, resumed.markPriceE6)
        XCTAssertEqual(q.maxGainAtoms, expected.remainingGainBack)
        resumed.markPriceE6 = 152_123_456
        let equity = q.evaluation(markPriceE6: resumed.markPriceE6).equity
        let close = try await resumed.closePerpPosition(positionId: p.id)
        try check(resumed, close, 13)
        XCTAssertEqual(resumed.perpReservedCap, 0)
        XCTAssertEqual(resumed.perpLpTotal, 50_600_000_000 - equity)
        XCTAssertEqual(resumed.balance(for: .mintB), 1_900_000_000 + equity)
        XCTAssertTrue(resumed.perpPositions.isEmpty)
        let cash = try XCTUnwrap(resumed.spendableNotes(for: .mintB).first)
        _ = try await resumed.openPerpPosition(usdcNoteId: cash.id, isLong: false, collateral: cash.rawValue,
            leverageX: 2, maxGainCap: 15_000_000)
        let short = try XCTUnwrap(resumed.perpPositions.first)
        resumed.currentSlot = short.maturitySlot + 1
        resumed.markPriceE6 = 100_000_000
        do {
            _ = try await resumed.heartbeatPerpPosition(positionId: short.id)
            XCTFail("Expired lease was rolled")
        } catch {}
        let expiry = try await resumed.closePerpPosition(positionId: short.id)
        try check(resumed, expiry, 14)
        XCTAssertEqual(expiry.forgedNotes.first?.rawValue, cash.rawValue + 15_000_000)
        XCTAssertEqual(resumed.perpReservedCap, 0)
    }

    func testDCAContinuationCancelAndPartition() async throws {
        defer { UserDefaults.standard.removePersistentDomain(forName: suite) }
        let w = try wallet()
        let dollars = w.spendableNotes(for: .mintB)
        _ = try await w.createMiniOrder(noteId: dollars[0].id, kind: .twapDca, minOutAmount: 1,
            lowerPriceE6: 0, upperPriceE6: 170_000_000, slices: 4, intervalSlots: 30)
        let order = try XCTUnwrap(w.orders.first)
        let first = try await w.crossMiniOrderWithProp(orderId: order.id)
        try check(w, first, 16, branch: 128)
        XCTAssertFalse(w.orders[0].isCancelledOrFilled)
        XCTAssertEqual(w.notes.first { $0.id == order.noteId }?.rawValue, 3 * order.sliceAmount)
        let anchor = w.merkleAnchorHex
        do {
            _ = try await w.crossMiniOrderWithProp(orderId: order.id)
            XCTFail("Accepted the next slice too early")
        } catch {}
        XCTAssertEqual(w.merkleAnchorHex, anchor)
        w.currentSlot += 30
        _ = try await w.crossMiniOrderWithProp(orderId: order.id)
        let refund = try await w.cancelMiniOrder(orderId: order.id)
        try check(w, refund, 6)
        XCTAssertEqual(refund.forgedNotes.first?.rawValue, 2 * order.sliceAmount)
        XCTAssertTrue(w.orders[0].isCancelledOrFilled)
        let mint = try await w.mintOutcomePair(usdcNoteId: dollars[1].id, amount: 123_000_000)
        try check(w, mint, 9)
        XCTAssertEqual(w.smashedShards[1].actionCode, 2)
        XCTAssertEqual(w.balance(for: .mintB), 1_627_000_000)
        XCTAssertEqual(w.balance(for: .outcomeYes), 123_000_000)
        XCTAssertEqual(w.balance(for: .outcomeNo), 123_000_000)
        let yes = try XCTUnwrap(w.spendableNotes(for: .outcomeYes).first)
        let no = try XCTUnwrap(w.spendableNotes(for: .outcomeNo).first)
        let redeem = try await w.resolveAndRedeemOutcome(outcomeNoteId: no.id, yesWins: false)
        try check(w, redeem, 10)
        XCTAssertEqual(w.balance(for: .mintB), 1_750_000_000)
        do {
            _ = try await w.resolveAndRedeemOutcome(outcomeNoteId: yes.id, yesWins: true)
            XCTFail("Double redemption")
        } catch {}
        XCTAssertEqual(w.binaryMarketWinner, 3)
        XCTAssertEqual(w.balance(for: .mintB), 1_750_000_000)
    }

    func testTwoInputsFundedFillAndMatchedPair() async throws {
        typealias B = WitnessBuilder
        let pool = Data(1...64)
        let domain = SmashiesCrypto.sha256(pool)
        let a = B.Coin(0, 1_000_000)
        let b = B.Coin(1, 2_000_000)
        let c = B.Coin(0, 3_000_000)
        var tree = MerkleTree4.Sparse()
        for coin in [a, b, c] { try tree.append(coin.commitment(domain)) }
        let builder = try B(pool: pool, tree: tree, slot: 42, price: 2_000_000, conf: 100)
        let left = B.Input(a, index: 0)
        let right = B.Input(b, index: 1)
        let merge = try builder.transfer(left, other: B.Input(c, index: 2), to: B.Coin(0, 4_000_000))
        XCTAssertThrowsError(try builder.transfer(left, other: left, to: B.Coin(0, 2_000_000)))
        let standard = try builder.withdraw(left, amount: 500_000, context: B.random())
        func maker(_ coin: B.Coin, oco: Bool) throws -> B.Order {
            let inbox = B.random()
            let table = Data(repeating: 255, count: 32)
            let policy = try MiniSmashiePolicy(kind: oco ? .oco : .limit, lower: 1, upper: 3_000_000,
                altLower: 1_900_000, altUpper: 2_200_000, maxConfBps: 100, slipBps: 50, locked: coin.value,
                minOut: 1, expiry: 99, inbox: SmashiesCrypto.ownerPk(inbox), allow: table,
                alternative: oco ? table : SmashiesCrypto.zero32)
            return B.Order(policy: policy, inboxKey: inbox)
        }
        let order = try maker(a, oco: true)
        let create = try builder.createOrder(left, order: order)
        let (fill, book) = try builder.fill(left, order: order, book: B.Book(x: 10_000_000, y: 22_000_000), alternate: true)
        XCTAssertEqual(book.y, 20_000_000)
        XCTAssertEqual(fill.statement.branch, 1)
        let salt = B.random()
        let x = try builder.crossPair(left, order: order, received: b.value, lotSalt: salt)
        let y = try builder.crossPair(right, order: maker(b, oco: false), received: a.value, lotSalt: salt)
        XCTAssertEqual(x.context.suffix(32), y.context.suffix(32))
        let venue = B.PropVault(x: 10_000_000, y: 20_000_000, price: 2_000_000)
        let (cross, _) = try builder.prop(left, sold: a.value, market: venue, order: order)
        let statement = cross.statement.encode()
        typealias Tx = SolanaV1TransactionBuilder
        var route = Tx.Route.example()
        route.keys[.program] = pool.prefix(32)
        route.keys[.vault] = Data(pool.suffix(32))
        try route.applyMarketContext(statement: statement, context: cross.context)
        let message = try Tx.settlement(statement: statement, route: route).message
        XCTAssertEqual(message.suffix(33), Data([33]) + cross.context.subdata(in: 176..<208))
        let indices = Array(message.dropLast(33).suffix(10))
        for (offset, key) in [(7, Tx.Key.order), (8, .feed), (9, .venue)] {
            let start = 42 + 32 * Int(indices[offset])
            XCTAssertEqual(message.subdata(in: start..<(start + 32)), route.keys[key])
        }
        route.keys[.newState] = B.random()
        XCTAssertThrowsError(try Tx.settlement(statement: statement, route: route))
        let prover = SmashiesProver(engine: Self.engine)
        for request in [merge, standard, create, fill, x, y] {
            let run = try prover.measured(statement: request.statement.encode(), witness: request.witness)
            XCTAssertEqual(run.proof.count, 40520)
            XCTAssertTrue(SpliffVerifier.verify(statement: run.statement, proof: run.proof))
        }
    }

    func testInvalidPartialSpendIsAtomicAndSparsePathsMatch() async throws {
        defer { UserDefaults.standard.removePersistentDomain(forName: suite) }
        let w = try wallet()
        let old = w.notes
        let anchor = w.merkleAnchorHex
        let usdc = try XCTUnwrap(w.spendableNotes(for: .mintB).first)
        do {
            _ = try await w.openPerpPosition(usdcNoteId: usdc.id, isLong: true, collateral: 100_000_000,
                leverageX: 10, maxGainCap: 100_000_000_000)
            XCTFail("Insufficient market liquidity")
        } catch {}
        XCTAssertEqual(w.notes, old)
        XCTAssertEqual(w.merkleAnchorHex, anchor)
        XCTAssertTrue(w.smashedShards.isEmpty)
        var tree = MerkleTree4.Sparse()
        let leaves = (0..<277).map { SmashiesCrypto.sha256(SmashiesCrypto.le64(UInt64($0))) }
        for leaf in leaves { try tree.append(leaf) }
        let reference = MerkleTree4.buildShards(leaves: leaves)
        XCTAssertEqual(tree.root, reference.root)
        for index in [0, 3, 4, 15, 16, 63, 64, 255, 256, 276] {
            XCTAssertEqual(try tree.shard(index), reference.shards[index])
        }
    }
}

@available(iOS 18, macOS 15, *)
extension WalletStoreTests {
    func testEncryptedStateRejectsTamperAndForeignDelivery() async throws {
        defer { UserDefaults.standard.removePersistentDomain(forName: suite) }
        let sender = try wallet()
        let recipient = try wallet()
        let note = try XCTUnwrap(sender.notes.first)
        let delivery = try await sender.smashAndSend(noteId: note.id, sendAmount: note.rawValue,
            recipientAddress: recipient.createStealthAddress(), memoText: "Private message")
        let frame = try XCTUnwrap(delivery.dropPayload)
        do {
            _ = try await sender.claimDrop(frame)
            XCTFail("A different viewing key opened the drop")
        } catch SmashdropError.invalidDelivery {}
        let before = recipient.balance(for: note.asset)
        let status = try await recipient.claimDrop(frame)
        XCTAssertTrue(status.contains("Private message"))
        XCTAssertEqual(recipient.balance(for: note.asset), before)
        XCTAssertEqual(recipient.leafCount, 4)
        let defaults = try XCTUnwrap(UserDefaults(suiteName: suite))
        let fingerprint = SmashiesCrypto.hexEncode(SmashiesCrypto.sha256(recipient.enclave.backend.recipientPublicKeyX963))
        let key = "smashies.sandbox.wallet.1." + fingerprint
        var ciphertext = try XCTUnwrap(defaults.data(forKey: key))
        XCTAssertNil(ciphertext.range(of: recipient.notes[0].spendSk))
        XCTAssertNil(ciphertext.range(of: Data(recipient.notes[0].spendSk.base64EncodedString().utf8)))
        ciphertext[ciphertext.count - 1] ^= 1
        defaults.set(ciphertext, forKey: key)
        let locked = SmashiesWalletStore(engine: Self.engine, enclave: recipient.enclave, defaults: defaults)
        XCTAssertNotNil(locked.lastError)
        XCTAssertTrue(locked.notes.isEmpty)
        XCTAssertEqual(defaults.data(forKey: key), ciphertext)
    }
}

@available(iOS 18, macOS 15, *)
extension WalletStoreTests {
    func testAmountSelectionConsumesBothBanksInOneProof() async throws {
        defer { UserDefaults.standard.removePersistentDomain(forName: suite) }
        let w = try wallet()
        let sol = w.spendableNotes(for: .mintA)
        let dollars = w.spendableNotes(for: .mintB)
        XCTAssertThrowsError(try w.selectNotes(for: .mintA, amount: 0))
        XCTAssertThrowsError(try w.selectNotes(for: .mintB, amount: .max))
        XCTAssertEqual(try w.selectNotes(for: .mintA, amount: 1), [sol[1]])
        XCTAssertEqual(try w.selectNotes(for: .mintA, amount: 1, preferredNoteId: sol[0].id), [sol[0]])
        XCTAssertEqual(try w.selectNotes(for: .mintA, amount: 1, preferredNoteId: dollars[0].id), [sol[1]])
        XCTAssertEqual(try w.selectNotes(for: .mintA, amount: 11_000_000_000, preferredNoteId: sol[1].id), [sol[0]])
        XCTAssertEqual(try w.selectNotes(for: .mintA, amount: 18_000_000_000), sol)
        let send = try await w.sendAmount(asset: .mintA, rawAmount: 18_000_000_000, memoText: "Gift")
        try check(w, send, 2)
        XCTAssertEqual(w.smashedShards.count, 1)
        XCTAssertEqual(try SpliffStatement.decode(XCTUnwrap(w.lastTranscript).statement).nf1, sol[1].nullifier)
        XCTAssertEqual(send.shard.secondBurnedNullifierHex, sol[1].nullifierHex)
        XCTAssertTrue(w.notes.allSatisfy { !sol.contains($0) })
        XCTAssertEqual(w.availableBalance(for: .mintA), 7_000_000_000)
        let link = SmashdropCodec.encodeURL(try XCTUnwrap(send.dropPayload))
        XCTAssertTrue(link.absoluteString.hasPrefix("smashies://drop?data="))
        let payload = try SmashdropCodec.decodeURL(link)
        XCTAssertEqual(try wallet(w.enclave).pendingCashDrops.first?.payload, payload)
        let other = try wallet()
        let saved = try await other.claimDrop(payload)
        XCTAssertTrue(saved.contains("Gift"))
        XCTAssertEqual(other.availableBalance(for: .mintA), 25_000_000_000)
        let claimed = try await w.claimDrop(payload)
        XCTAssertTrue(claimed.contains("Gift"))
        XCTAssertTrue(w.pendingCashDrops.isEmpty)
        XCTAssertEqual(w.availableBalance(for: .mintA), 25_000_000_000)
        do { _ = try await w.claimDrop(payload); XCTFail("Duplicate claim") } catch {}
        let exit = try await w.unshieldAmount(asset: .mintB, rawAmount: 2_500_000_000,
            recipientTokenBase58: Base58.encode(Data(1...32)), sponsoredPaymaster: true)
        try check(w, exit, 3)
        XCTAssertEqual(w.smashedShards.count, 2)
        XCTAssertEqual(try SpliffStatement.decode(XCTUnwrap(w.lastTranscript).statement).nf1, dollars[1].nullifier)
        XCTAssertEqual(exit.shard.secondBurnedNullifierHex, dollars[1].nullifierHex)
        XCTAssertEqual(w.availableBalance(for: .mintB), 0)
    }

    func testAmountConsolidationAndExactOrder() async throws {
        defer { UserDefaults.standard.removePersistentDomain(forName: suite) }
        let w = try wallet()
        _ = try await w.forgeDeposit(asset: .mintA, rawAmount: 1_000_000_000)
        XCTAssertEqual(try w.selectNotes(for: .mintA, amount: 16_000_000_000).map(\.rawValue),
                       [15_000_000_000, 1_000_000_000])
        let sell: UInt64 = 25_500_000_000
        XCTAssertEqual(try w.selectNotes(for: .mintA, amount: sell).count, 3)
        let old = w.notes
        do {
            _ = try await w.createMiniOrder(sellAsset: .mintA, sellAmount: sell, kind: .limit,
                minOutAmount: 1, lowerPriceE6: 2, upperPriceE6: 1)
            XCTFail("Invalid order accepted")
        } catch {}
        XCTAssertEqual(w.notes, old)
        XCTAssertEqual(w.smashedShards.count, 1)
        let swap = try await w.swapAmount(sellAsset: .mintA, sellAmount: sell, usePropVault: false)
        try check(w, swap, 8)
        XCTAssertEqual(w.smashedShards.map(\.actionCode), [8, 2, 2, 1])
        XCTAssertEqual(w.availableBalance(for: .mintA), 500_000_000)
        XCTAssertEqual(swap.forgedNotes.count, 2)
        let order = try await w.createMiniOrder(sellAsset: .mintA, sellAmount: 400_000_000, kind: .limit,
            minOutAmount: 1, lowerPriceE6: 150_000_000, upperPriceE6: 180_000_000)
        try check(w, order, 4)
        XCTAssertEqual(w.orders.first?.lockedAmount, 400_000_000)
        XCTAssertEqual(w.availableBalance(for: .mintA), 100_000_000)
        XCTAssertThrowsError(try w.selectNotes(for: .mintA, amount: 100_000_001, preferredNoteId: w.orders.first?.noteId))
    }
}

@available(iOS 18, macOS 15, *)
extension WalletStoreTests {
    func testRecursiveAllowanceKeepsChangeOutOfAutoSelection() async throws {
        defer { UserDefaults.standard.removePersistentDomain(forName: suite) }
        let w = try wallet()
        let (mint, grant) = try await w.collarAgentBank(asset: .mintB, carveAmount: 100_000_000,
            maxSpendCap: 25_000_000, windowSlots: 20, maxConfBps: 50,
            actionMask: Covenant.defaultAgentActionMask | Covenant.recursiveChangeFlag)
        let agent = try XCTUnwrap(mint.forgedNotes.first)
        XCTAssertTrue(grant.spec.recursiveChange)
        XCTAssertEqual(w.availableBalance(for: .mintB), 2_400_000_000)
        XCTAssertNotEqual(try w.selectNotes(for: .mintB, amount: 1, preferredNoteId: agent.id).first?.id, agent.id)
        do {
            _ = try await w.smashAmmSwap(noteId: agent.id, sellAmount: 25_000_001, usePropVault: false)
            XCTFail("Exceeded the swap cap")
        } catch {}
        let swap = try await w.executeWithCollaredBank(noteId: agent.id, attemptIllegalWithdraw: false)
        try check(w, swap, 8)
        let change = try XCTUnwrap(swap.forgedNotes.first { $0.isCollaredAgent })
        XCTAssertEqual(change.rawValue, 75_000_000)
        XCTAssertEqual(change.ownerPk, agent.ownerPk)
        XCTAssertEqual(change.covenant, grant.spec)
        XCTAssertEqual(w.availableBalance(for: .mintB), 2_400_000_000)
        XCTAssertFalse(w.spendableNotes(for: .mintB).contains(change))
    }
}
