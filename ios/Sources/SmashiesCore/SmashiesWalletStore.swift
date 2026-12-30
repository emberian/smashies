// SPDX-License-Identifier: AGPL-3.0-only
import CryptoKit
import Combine
import Foundation
import Security
import SmashiesMetal

public enum DragonAsset: UInt8, CaseIterable, Codable, Identifiable, Sendable {
    case mintA = 0        // wSOL (9 decimals) — Electric Dragon-Lime #BAFB60
    case mintB = 1        // USDC (6 decimals) — Cyan-Emerald #45F0C8
    case outcomeYes = 2   // YES Share — Solar Gold #FFC857
    case outcomeNo = 3    // NO Share — Coral #FF947F
    case ammLP = 4        // Dark AMM LP — Amber #FFB347
    case perpPos = 5      // Leveraged Perp Dragon Bank — Crimson Ember #FF6B5B
    case perpLP = 6       // Perp Vault LP — Rose Gold #F4A261
    case propLP = 7       // PropVault LP — Jade #34D399

    public var id: UInt8 { rawValue }
    public var symbol: String {
        ["wSOL", "USDC", "YES", "NO", "AMM-LP", "PERP", "PERP-LP", "PROP-LP"][Int(rawValue)]
    }
    public var decimals: Int { self == .mintA ? 9 : 6 }
    public var dragonTitle: String {
        ["Obsidian Lime Dragon", "Emerald Dragon Bank", "Solar Dragon", "Coral Dragon",
         "Amber Dragon", "Ember Dragon", "Rose Gold Dragon", "Jade Dragon"][Int(rawValue)]
    }

    // The protocol requires collateral in slot zero for both partitions and
    // perpetuals. Keep a single assignment for commitments across all venues.
    fileprivate var wire: UInt8 { rawValue < 2 ? 1 - rawValue : rawValue }
    fileprivate static func fromWire(_ value: UInt8) throws -> Self {
        guard let asset = Self(rawValue: value < 2 ? 1 - value : value) else {
            throw ProverError.invalid("asset")
        }
        return asset
    }

    public func format(_ value: UInt64) -> String {
        let scale: UInt64 = self == .mintA ? 1_000_000_000 : 1_000_000
        var fraction = String(String(value % scale + scale).dropFirst())
        while fraction.count > 2 && fraction.last == "0" { fraction.removeLast() }
        return "\(value / scale).\(fraction) \(symbol)"
    }
}

public struct DragonNote: Identifiable, Codable, Equatable, Sendable {
    public let id: UUID
    public let asset: DragonAsset
    public let rawValue: UInt64
    public let ownerPk: Data          // 32B
    public let spendSk: Data          // 32B
    public let salt: Data             // 32B
    public let commitment: Data       // 32B
    public let nullifier: Data        // 32B
    public let leafIndex: UInt32
    public let createdSlot: UInt64
    public let covenant: Covenant.Spec?
    public let label: String

    public var isCollaredAgent: Bool { covenant != nil }
    public var formattedAmount: String { asset.format(rawValue) }
    public var commitmentHex: String { SmashiesCrypto.hexEncode(commitment) }
    public var nullifierHex: String { SmashiesCrypto.hexEncode(nullifier) }
}

public struct SmashedShardRecord: Identifiable, Codable, Equatable, Sendable {
    public let id: UUID
    public let actionCode: UInt8
    public let actionName: String
    public let asset: DragonAsset
    public let rawValue: UInt64
    public let burnedNullifierHex: String
    public private(set) var secondBurnedNullifierHex: String?
    public let mintedCommitmentsHex: [String]
    public let proofDigestHex: String
    public let proveMs: Double
    public let verifyMs: Double
    public let packetCount: Int
    public let maxPacketBytes: Int
    public let usedGPU: Bool
    public let timestamp: Date
}

public enum MiniOrderKind: UInt8, CaseIterable, Codable, Sendable {
    case limit = 0
    case oco = 1
    case twapDca = 2
    public var title: String { ["Limit", "OCO", "TWAP / DCA"][Int(rawValue)] }
}

public struct RestingOrderRecord: Identifiable, Codable, Equatable, Sendable {
    public let id: UUID
    public let orderPda: Data          // 32B
    public let noteId: UUID
    public let sellAsset: DragonAsset
    public let lockedAmount: UInt64
    public let minOutAmount: UInt64
    public let kind: MiniOrderKind
    public let lowerPriceE6: UInt64
    public let upperPriceE6: UInt64
    public let altLowerPriceE6: UInt64
    public let altUpperPriceE6: UInt64
    public let sliceAmount: UInt64
    public let intervalSlots: UInt64
    public let expirySlot: UInt64
    public let policyCommitHex: String
    public let teeAttestedKeeper: Bool
    public let termsBytes: Data        // 185B
    public let openingSalt: Data       // 32B
    public var isCancelledOrFilled: Bool
}

public typealias PerpHealthEvaluation = PerpPayoffEvaluation

public struct PerpPositionRecord: Identifiable, Codable, Equatable, Sendable {
    public let id: UUID
    public let noteId: UUID
    public let isLong: Bool
    public let sizeAtoms: UInt64
    public let collateralAtoms: UInt64
    public let maxGainAtoms: UInt64
    public let entryPriceE6: UInt64
    public var maturitySlot: UInt64
    public let positionBytes: Data     // 104B
    public func evaluation(markPriceE6: UInt64) -> PerpHealthEvaluation {
        PerpHealthCalculator.evaluate(position: PerpPositionSnapshot(
            longSize: isLong ? sizeAtoms : 0, shortSize: isLong ? 0 : sizeAtoms,
            cash: collateralAtoms, gainCap: maxGainAtoms, entryLongE6: entryPriceE6,
            entryShortE6: entryPriceE6, maturitySlot: maturitySlot), markPriceE6: markPriceE6)
    }
}

public struct SmashOutcome: Sendable {
    public let shard: SmashedShardRecord
    public let forgedNotes: [DragonNote]
    public let dropPayload: SmashdropPayload?
    public let relayReceiptId: String?
}

@available(iOS 18, macOS 15, *)
private typealias Builder = WitnessBuilder
private typealias Crypto = SmashiesCrypto
private typealias Tx = SolanaV1TransactionBuilder

@available(iOS 18, macOS 15, *)
@MainActor
public final class SmashiesWalletStore: ObservableObject {
    @Published public private(set) var notes: [DragonNote] = []
    @Published public private(set) var smashedShards: [SmashedShardRecord] = []
    @Published public private(set) var orders: [RestingOrderRecord] = []
    @Published public private(set) var perpPositions: [PerpPositionRecord] = []
    @Published public private(set) var merkleAnchorHex: String = ""
    @Published public private(set) var leafCount: Int = 0
    @Published public var currentSlot: UInt64 = 400_000_000 { didSet { saveSettings() } }
    @Published public var markPriceE6: UInt64 = 164_200_000 { didSet { saveSettings() } }
    @Published public var confE6: UInt64 = 10_000 { didSet { saveSettings() } }
    @Published public var rpcEndpoint: String = "" { didSet { saveSettings() } }
    @Published public var relayEndpoint: String = "" { didSet { saveSettings() } }
    @Published public var hideBalances: Bool = false { didSet { saveSettings() } }
    @Published public private(set) var busyMessage: String?
    @Published public var lastError: String?
    @Published public private(set) var lastSmash: SmashOutcome?
    @Published public private(set) var pirRotations: Int = 0
    @Published public private(set) var lastPirLatencyMs: Double = 0
    @Published public private(set) var ammReserveA: UInt64 = 0
    @Published public private(set) var ammReserveB: UInt64 = 0
    @Published public private(set) var propReserveA: UInt64 = 0
    @Published public private(set) var propReserveB: UInt64 = 0
    @Published public private(set) var perpLpTotal: UInt64 = 0
    @Published public private(set) var perpReservedCap: UInt64 = 0
    @Published public private(set) var binaryMarketWinner: UInt8 = 0

    public let engine: SmashiesMetalEngine
    public let enclave: SecureEnclaveVault

    private var state = Ledger()
    private let defaults: UserDefaults
    private let storageKey: String
    private var savedCiphertext: Data?
    private var stateKey: SymmetricKey?
    private var viewingKey: DiversifiedStealth.ViewingKey?
    private var publishing = false
    private var unlocked = false
    private(set) var lastTranscript: SmashiesProver.Transcript?

    public convenience init(
        engine: SmashiesMetalEngine = SmashiesMetalEngine(),
        enclave: SecureEnclaveVault = SecureEnclaveVault.makeDefault()
    ) {
        self.init(engine: engine, enclave: enclave, defaults: .standard)
    }

    init(engine: SmashiesMetalEngine, enclave: SecureEnclaveVault, defaults: UserDefaults) {
        self.engine = engine
        self.defaults = defaults
        let namespace = "smashies.sandbox.wallet.1"
        let identity: (vault: SecureEnclaveVault, box: SealedSeedBox, key: String)
        do {
            identity = try Self.identity(enclave, namespace: namespace, defaults: defaults)
        } catch {
            self.enclave = enclave
            self.storageKey = namespace
            lastError = error.localizedDescription
            return
        }
        self.enclave = identity.vault
        self.storageKey = identity.key
        do {
            let box = identity.box
            try self.enclave.withUnsealedMasterSeed(box, vaultId32: DropIdentity.id) { seed in
                stateKey = HKDF<SHA256>.deriveKey(inputKeyMaterial: SymmetricKey(data: seed),
                    salt: DropIdentity.id, info: Data(namespace.utf8), outputByteCount: 32)
                let view = Crypto.sha256Tagged(SpliffConstants.tagStealth, seed, Data("view".utf8))
                viewingKey = DiversifiedStealth.masterKey(seed32: view)
            }
            savedCiphertext = defaults.data(forKey: storageKey)
            if let data = savedCiphertext, let key = stateKey {
                let opened = try AES.GCM.open(AES.GCM.SealedBox(combined: data), using: key,
                                              authenticating: Data(storageKey.utf8))
                let restored = try JSONDecoder().decode(Ledger.self, from: opened)
                publish(restored)
            } else {
                try commit(Ledger.starter())
            }
            unlocked = true
        } catch {
            lastError = error.localizedDescription
        }
    }

    private static func identity(_ initial: SecureEnclaveVault, namespace: String, defaults: UserDefaults)
        throws -> (SecureEnclaveVault, SealedSeedBox, String) {
        var backend = initial
        var key = namespace + "." + Crypto.hexEncode(Crypto.sha256(initial.backend.recipientPublicKeyX963))
        if Bundle.main.bundleURL.pathExtension == "app" && defaults === UserDefaults.standard {
            do {
                let identity = try DropIdentity.load(using: initial)
                return (identity.vault, identity.box, namespace)
            } catch {
                #if targetEnvironment(simulator)
                // Unsigned Simulator apps have no Keychain access group. Give
                // them a separate software identity and never replace app data.
                let failure = error as NSError
                guard failure.domain == NSOSStatusErrorDomain && failure.code == Int(errSecMissingEntitlement)
                else { throw error }
                key = namespace + ".simulator"
                let directory = try FileManager.default.url(for: .applicationSupportDirectory,
                    in: .userDomainMask, appropriateFor: nil, create: true)
                var file = directory.appendingPathComponent(key + ".device")
                if !FileManager.default.fileExists(atPath: file.path) {
                    guard defaults.object(forKey: key + ".box") == nil else { throw error }
                    try Builder.random().write(to: file, options: [.withoutOverwriting, .completeFileProtection])
                    var values = URLResourceValues()
                    values.isExcludedFromBackup = true
                    try file.setResourceValues(values)
                }
                let software = try SoftwareEnclaveBackend(rawPrivateKey32: Data(contentsOf: file))
                backend = SecureEnclaveVault(backend: software)
                #else
                throw error
                #endif
            }
        }
        if let saved = defaults.data(forKey: key + ".box") {
            return (backend, try SealedSeedBox.decode(saved), key)
        }
        guard defaults.object(forKey: key) == nil else { throw SecureEnclaveVaultError.invalidSealedBox }
        var seed = Builder.random()
        defer { seed.resetBytes(in: 0..<seed.count) }
        let box = try backend.sealMasterSeed(seed, vaultId32: DropIdentity.id)
        defaults.set(box.encode(), forKey: key + ".box")
        return (backend, box, key)
    }

    private func commit(_ next: Ledger, settingsOnly: Bool = false) throws {
        guard let stateKey else { throw SecureEnclaveVaultError.authenticationFailed }
        guard defaults.data(forKey: storageKey) == savedCiphertext else {
            throw TransportError.invalid("The wallet changed in another window. Reopen it before spending.")
        }
        let box = try AES.GCM.seal(JSONEncoder().encode(next), using: stateKey, authenticating: Data(storageKey.utf8))
        guard let data = box.combined else { throw SecureEnclaveVaultError.invalidSealedBox }
        defaults.set(data, forKey: storageKey)
        savedCiphertext = data
        if settingsOnly { state = next } else { publish(next) }
    }

    private func saveSettings() {
        guard unlocked && !publishing else { return }
        var next = state
        next.slot = currentSlot
        next.price = markPriceE6
        next.conf = confE6
        next.hide = hideBalances
        next.rpc = rpcEndpoint
        next.relay = relayEndpoint
        do { try commit(next, settingsOnly: true) } catch { lastError = error.localizedDescription }
    }

    private func publish(_ next: Ledger) {
        publishing = true
        defer { publishing = false }
        state = next
        notes = state.notes
        smashedShards = state.history
        orders = state.orders
        perpPositions = state.positions
        leafCount = state.tree.count
        merkleAnchorHex = Crypto.hexEncode(state.tree.root)
        currentSlot = state.slot
        markPriceE6 = state.price
        confE6 = state.conf
        hideBalances = state.hide
        rpcEndpoint = state.rpc
        relayEndpoint = state.relay
        ammReserveA = state.amm.y
        ammReserveB = state.amm.x
        propReserveA = state.prop.reserves.y
        propReserveB = state.prop.reserves.x
        perpLpTotal = state.market.total
        perpReservedCap = state.market.reserved
        binaryMarketWinner = state.winner
        pirRotations = state.rotations
        lastPirLatencyMs = state.latency
    }

    public func resetSandboxVault() {
        guard busyMessage == nil && stateKey != nil else { return }
        do {
            try commit(Ledger.starter())
            unlocked = true
            lastSmash = nil
            lastTranscript = nil
            lastError = nil
        } catch { lastError = error.localizedDescription }
    }

    public func balance(for asset: DragonAsset) -> UInt64 {
        notes.filter { $0.asset == asset }.reduce(0) { $0 + $1.rawValue }
    }

    public func formattedBalance(for asset: DragonAsset) -> String { asset.format(balance(for: asset)) }

    public func spendableNotes(for asset: DragonAsset, includeCollared: Bool = false) -> [DragonNote] {
        notes.filter { $0.asset == asset && asset != .perpPos && (includeCollared || !$0.isCollaredAgent)
            && !state.locked($0.id) }
    }

    public func availableBalance(for asset: DragonAsset) -> UInt64 {
        spendableNotes(for: asset).reduce(0) { $0 + $1.rawValue }
    }

    /// Choose the fewest liquid banks. Among pairs prefer the least change.
    /// Ledger.credit bounds the total for each asset to UInt64.max.
    public func selectNotes(for asset: DragonAsset, amount: UInt64,
                            preferredNoteId: UUID? = nil) throws -> [DragonNote] {
        guard amount > 0 else { throw TransportError.invalid("Enter a positive amount.") }
        let banks = spendableNotes(for: asset).sorted { ($0.rawValue, $0.leafIndex) < ($1.rawValue, $1.leafIndex) }
        if let preferred = banks.first(where: { $0.id == preferredNoteId && $0.rawValue >= amount }) {
            return [preferred]
        }
        if let single = banks.first(where: { $0.rawValue >= amount }) { return [single] }
        var low = 0, high = banks.count - 1
        var best: (sum: UInt64, notes: [DragonNote])?
        while low < high {
            let sum = banks[low].rawValue + banks[high].rawValue
            if sum < amount { low += 1; continue }
            if best.map({ sum < $0.sum }) ?? true { best = (sum, [banks[low], banks[high]]) }
            high -= 1
        }
        if let best { return best.notes.sorted { $0.leafIndex < $1.leafIndex } }
        var sum: UInt64 = 0
        var picked: [DragonNote] = []
        for note in banks.reversed() {
            picked.append(note)
            sum += note.rawValue
            if sum >= amount { return picked }
        }
        throw TransportError.invalid("Not enough available " + asset.symbol + ".")
    }

    public func createStealthAddress() throws -> SmashdropPayload {
        guard let viewingKey, unlocked else { throw SecureEnclaveVaultError.authenticationFailed }
        return .stealthAddress(DiversifiedStealth.address(sk: viewingKey, diversifier16: Builder.random().prefix(16)))
    }
}

@available(iOS 18, macOS 15, *)
private extension DragonNote {
    var input: Builder.Input {
        Builder.Input(Builder.Coin(asset.wire, rawValue, key: spendSk, salt: salt, rule: covenant), index: leafIndex)
    }

    static func make(_ coin: Builder.Coin, domain: Data, index: UInt32, slot: UInt64,
                     label: String = "", id: UUID = UUID()) throws -> DragonNote {
        let asset = try DragonAsset.fromWire(coin.asset)
        let cm = coin.commitment(domain)
        return DragonNote(id: id, asset: asset, rawValue: coin.value, ownerPk: coin.owner, spendSk: coin.key,
            salt: coin.salt, commitment: cm, nullifier: Crypto.nullifier(domain: domain, sk: coin.key, cm: cm, index: index),
            leafIndex: index, createdSlot: slot, covenant: coin.rule, label: label.isEmpty ? asset.dragonTitle : label)
    }
}

private struct PendingDrop: Codable {
    let asset: DragonAsset
    let amount, slot: UInt64
    let index: UInt32
    let commitment: Data
    // Stored inside the encrypted ledger so closing the share card cannot lose a ticket.
    var cashFrame: Data?
}

@available(iOS 18, macOS 15, *)
private struct Ledger: Codable {
    // Sandbox account pins are independent of either network endpoint.
    static let program = Crypto.sha256(Data("smashies/sandbox/program".utf8))
    static let vault = Crypto.sha256(Data("smashies/sandbox/vault".utf8))
    static let pool = program + vault
    static let domain = Crypto.sha256(pool)
    static let atomScale: UInt64 = 1_000_000_000_000_000

    var tree = MerkleTree4.Sparse()
    var source = PirSource(program: program, vault: vault, epoch: 0)
    var notes: [DragonNote] = []
    var history: [SmashedShardRecord] = []
    var orders: [RestingOrderRecord] = []
    var openings: [UUID: Builder.Order] = [:]
    var positions: [PerpPositionRecord] = []
    var leases: [UUID: Builder.Lease] = [:]
    var pending: [Data: PendingDrop] = [:]
    var inbox: [Data: Data] = [:]
    var amm = Builder.Book(x: 16_420_000_000, y: 100_000_000_000)
    var prop = Builder.PropVault(x: 32_840_000_000, y: 200_000_000_000, price: atomScale / 164_200_000)
    var market = Builder.Market(total: 50_000_000_000)
    var partition = Builder.Book(x: 0, y: 0)
    var winner: UInt8 = 0
    var slot: UInt64 = 400_000_000
    var price: UInt64 = 164_200_000
    var conf: UInt64 = 10_000
    var rpc = "", relay = ""
    var hide = false
    var rotations = 0
    var latency = 0.0

    static func starter() throws -> Ledger {
        var ledger = Ledger()
        for coin in [Builder.Coin(1, 15_000_000_000), Builder.Coin(1, 10_000_000_000),
                     Builder.Coin(0, 1_500_000_000), Builder.Coin(0, 1_000_000_000)] {
            let note = try DragonNote.make(coin, domain: domain, index: UInt32(ledger.tree.count), slot: ledger.slot)
            try ledger.tree.append(note.commitment)
            ledger.notes.append(note)
        }
        return ledger
    }

    func locked(_ id: UUID) -> Bool {
        orders.contains { !$0.isCancelledOrFilled && $0.noteId == id }
    }

    func note(_ id: UUID, escrow: Bool = false, position: Bool = false) throws -> DragonNote {
        guard let n = notes.first(where: { $0.id == id }), locked(id) == escrow, (n.asset == .perpPos) == position
        else { throw TransportError.invalid("This note is unavailable or already spent.") }
        return n
    }

    // Spot predicates quote wire-B atoms per wire-A atom. The display and
    // perpetual market use USDC per whole wSOL, both expressed in millionths.
    func builder(spot: Bool = false) throws -> Builder {
        var p = price, c = conf
        if spot {
            guard price > conf && price <= Self.atomScale else { throw ProverError.invalid("mark price") }
            p = Self.atomScale / price
            c = UInt64((UInt128(conf) * UInt128(p) + UInt128(price) - 1) / UInt128(price))
        }
        return try Builder(pool: Self.pool, tree: tree, slot: slot, price: p, conf: c)
    }

    mutating func credit(_ note: DragonNote) throws {
        _ = try notes.filter { $0.asset == note.asset }.reduce(note.rawValue) { try Builder.add($0, $1.rawValue) }
        notes.append(note)
    }
}

// MARK: - Staged ledger changes and proof execution

@available(iOS 18, macOS 15, *)
private struct Step: Sendable {
    let request: Builder.Request
    let asset: DragonAsset
    let amount: UInt64
    let sponsor: PaymasterQuote?

    func prove(_ engine: SmashiesMetalEngine) throws -> (SmashiesProver.Transcript, SmashedShardRecord) {
        let s = request.statement
        let run = try SmashiesProver(engine: engine).measured(statement: s.encode(), witness: request.witness)
        guard run.proof.count == SpliffConstants.wireSize else { throw SpliffVerifyError.invalidProofLength }
        // Only public fields reach the unsigned packet plan. Sandbox addresses
        // stand in for accounts that would be supplied by the deployment.
        let pairs = Tx.Key.allCases.map { ($0, Crypto.sha256(Ledger.pool, Data($0.rawValue.utf8))) }
        var route = Tx.Route(keys: Dictionary(uniqueKeysWithValues: pairs), blockhash: Builder.random(),
                             scratchLamports: SpliffConstants.scratchRentEstimate)
        route.keys[.program] = Ledger.program
        route.keys[.vault] = Ledger.vault
        route.keys[.nf0] = s.nf0
        route.keys[.nf1] = s.nf1
        let ctx = request.context
        switch s.action {
        case 1, 3:
            route.keys[.wallet] = ctx.prefix(32)
            route.sponsor = sponsor
        case 4, 6:
            route.keys[.order] = ctx.prefix(32)
        case 8...10:
            route.keys[.venue] = ctx.prefix(32)
            route.keys[.newState] = ctx.subdata(in: 64..<96)
            route.initialize = ctx[32..<64] == Crypto.zero32
            if route.initialize && s.action == SpliffConstants.actPartitionMint {
                route.strike = s.priceE6
                route.maturity = try Builder.add(s.slot, 1)
            }
        case 11...16:
            try route.applyMarketContext(statement: run.statement, context: ctx)
        default: break
        }
        let packets = try Tx.packetPlan(statement: run.statement, proof: run.proof, route: route)
        let record = SmashedShardRecord(id: UUID(), actionCode: s.action, actionName: request.name,
            asset: asset, rawValue: amount, burnedNullifierHex: Crypto.hexEncode(s.nf0),
            secondBurnedNullifierHex: request.spentNullifiers.count == 2 ? Crypto.hexEncode(s.nf1) : nil,
            mintedCommitmentsHex: [s.cm0, s.cm1].map(Crypto.hexEncode), proofDigestHex: run.digest,
            proveMs: run.proveMs, verifyMs: run.verifyMs, packetCount: packets.count,
            maxPacketBytes: packets.map { $0.bytes.count }.max() ?? 0, usedGPU: run.usedGPU, timestamp: Date())
        return (run, record)
    }
}

@available(iOS 18, macOS 15, *)
private struct Plan {
    var ledger: Ledger
    var steps: [Step] = []
    var drop: SmashdropPayload?
    var forged: [DragonNote] = []

    /// Every output, including zero change and outgoing deliveries, occupies
    /// one leaf. Only owned, positive outputs enter the spendable inventory.
    @discardableResult
    mutating func stage(_ request: Builder.Request, asset: DragonAsset, amount: UInt64,
                        label: String = "", sponsor: PaymasterQuote? = nil,
                        continuation: UUID? = nil) throws -> [DragonNote] {
        let s = request.statement
        guard s.anchor == ledger.tree.root else { throw ProverError.invalid("stale anchor") }
        for nullifier in request.spentNullifiers {
            guard let i = ledger.notes.firstIndex(where: { $0.nullifier == nullifier }) else {
                throw ProverError.invalid("spent input")
            }
            ledger.notes.remove(at: i)
        }
        var created: [DragonNote] = []
        for (offset, coin) in request.outputs.enumerated() {
            guard let index = UInt32(exactly: ledger.tree.count) else { throw ProverError.invalid("full tree") }
            let cm = offset == 0 ? s.cm0 : s.cm1
            try ledger.tree.append(cm)
            guard coin.value > 0 else { continue }
            if offset == 0, let drop {
                var pending = PendingDrop(asset: asset, amount: coin.value, slot: s.slot, index: index, commitment: cm)
                if case .cashDrop = drop { pending.cashFrame = SmashdropCodec.encodeBinary(drop) }
                ledger.pending[coin.owner] = pending
                continue
            }
            let id = offset == 1 ? continuation ?? UUID() : UUID()
            let note = try DragonNote.make(coin, domain: Ledger.domain, index: index, slot: s.slot,
                                           label: offset == 0 ? label : "", id: id)
            try ledger.credit(note)
            created.append(note)
        }
        ledger.slot = try Builder.add(s.slot, 1)
        steps.append(Step(request: request, asset: asset, amount: amount, sponsor: sponsor))
        forged.insert(contentsOf: created, at: 0)
        return created
    }

    /// Cash actions accept a pair directly. Larger sets and single-input venues
    /// consolidate first. The final merge prepares exact collateral or escrow.
    mutating func fund(_ ids: [UUID], amount: UInt64, pair: Bool = false,
                       exact: Bool = false) throws -> (DragonNote, Builder.Input?) {
        guard let first = ids.first, amount > 0 else { throw ProverError.invalid("amount") }
        var n = try ledger.note(first)
        var rest = ids.dropFirst()
        while let id = rest.popFirst() {
            let next = try ledger.note(id)
            guard n.asset == next.asset, !n.isCollaredAgent, !next.isCollaredAgent else {
                throw ProverError.invalid("incompatible banks")
            }
            if pair && ids.count == 2 { return (n, next.input) }
            let total = try Builder.add(n.rawValue, next.rawValue)
            let value = exact && rest.isEmpty ? amount : total
            let merge = try ledger.builder().transfer(n.input, other: next.input, to: Builder.Coin(n.asset.wire, value))
            n = try stage(merge, asset: n.asset, amount: value)[0]
        }
        guard n.rawValue >= amount else { throw TransportError.invalid("Insufficient bank balance.") }
        if exact && n.rawValue != amount {
            guard !n.isCollaredAgent else { throw ProverError.invalid("restricted bank") }
            let split = try ledger.builder().transfer(n.input, to: Builder.Coin(n.asset.wire, amount))
            n = try stage(split, asset: n.asset, amount: amount)[0]
        }
        return (n, nil)
    }

    mutating func collateral(_ ids: [UUID], amount: UInt64) throws -> DragonNote {
        let n = try fund(ids, amount: amount, exact: true).0
        guard n.asset == .mintB && !n.isCollaredAgent else { throw ProverError.invalid("USDC collateral") }
        return n
    }
}

@available(iOS 18, macOS 15, *)
extension SmashiesWalletStore {
    private func begin(_ message: String) throws {
        guard unlocked else { throw SecureEnclaveVaultError.authenticationFailed }
        guard busyMessage == nil else { throw TransportError.invalid("Another wallet operation is in progress.") }
        busyMessage = message
        lastError = nil
    }

    private func transact(_ prepare: (inout Plan) throws -> Void) async throws -> SmashOutcome {
        try begin("Preparing private inputs")
        defer { busyMessage = nil }
        do {
            let start = (currentSlot, markPriceE6, confE6)
            let endpoint = relayEndpoint
            var plan = Plan(ledger: state)
            try prepare(&plan)
            var runs: [SmashiesProver.Transcript] = []
            for step in plan.steps {
                busyMessage = "Proving " + step.request.name
                try Task.checkCancellation()
                let (run, record) = try await Task.detached(priority: .userInitiated) { [engine] in
                    do {
                        return try step.prove(engine)
                    } catch SmashiesMetalError.commandBufferFailed(let detail)
                        where detail.contains("kIOGPUCommandBufferCallbackErrorImpactingInteractivity") {
                        // macOS can preempt a command buffer under display load.
                        // Retry this unpublished step once with fresh prover entropy.
                        try await Task.sleep(for: .milliseconds(150))
                        return try step.prove(engine)
                    }
                }.value
                runs.append(run)
                plan.ledger.history.insert(record, at: 0)
            }
            try Task.checkCancellation()
            guard let record = plan.ledger.history.first, !runs.isEmpty,
                  start == (currentSlot, markPriceE6, confE6), endpoint == relayEndpoint
            else { throw TransportError.invalid("The observation or endpoint changed. Please retry.") }
            plan.ledger.hide = hideBalances
            plan.ledger.rpc = rpcEndpoint
            try commit(plan.ledger)
            lastTranscript = runs.last

            // Publication is independent of local settlement. A failed relay
            // must never cause a second spend or erase a verified local change.
            var receipt: String?
            if !endpoint.isEmpty {
                busyMessage = "Publishing verified proof"
                do {
                    guard let url = URL(string: endpoint) else { throw TransportError.invalid("Invalid relay URL") }
                    let client = try SolanaRpcClient(endpoint: url, relay: url)
                    for run in runs {
                        receipt = try await client.submitRelay(statement: run.statement, proof: run.proof)
                    }
                } catch {
                    receipt = nil
                    lastError = "Saved locally. Relay publication failed. " + error.localizedDescription
                }
            }
            let owned = plan.forged.filter { notes.contains($0) }
            let outcome = SmashOutcome(shard: record, forgedNotes: owned, dropPayload: plan.drop, relayReceiptId: receipt)
            lastSmash = outcome
            return outcome
        } catch {
            lastError = error.localizedDescription
            throw error
        }
    }
}

// MARK: - Vault and private delivery

@available(iOS 18, macOS 15, *)
extension SmashiesWalletStore {
    public func forgeDeposit(asset: DragonAsset, rawAmount: UInt64, label: String = "") async throws -> SmashOutcome {
        try await transact { plan in
            let request = try plan.ledger.builder().deposit(Builder.Coin(asset.wire, rawAmount), wallet: Builder.random())
            try plan.stage(request, asset: asset, amount: rawAmount, label: label)
        }
    }

    public func paymasterQuote(withdrawAmount: UInt64, recipientTokenBase58: String) throws -> PaymasterQuote {
        let recipient = try Base58.decode(recipientTokenBase58)
        return try PaymasterQuote(recipient: recipient, relayerToken: Crypto.sha256(Ledger.vault, Data("sponsor".utf8)),
                                  gross: withdrawAmount, fee: withdrawAmount / 1000)
    }

    public func smashAndUnshield(noteId: UUID, withdrawAmount: UInt64, recipientTokenBase58: String,
                                 sponsoredPaymaster: Bool) async throws -> SmashOutcome {
        try await unshield([noteId], withdrawAmount, recipientTokenBase58, sponsoredPaymaster)
    }

    public func unshieldAmount(asset: DragonAsset, rawAmount: UInt64, recipientTokenBase58: String,
                               sponsoredPaymaster: Bool, preferredNoteId: UUID? = nil) async throws -> SmashOutcome {
        try await unshield(selectNotes(for: asset, amount: rawAmount, preferredNoteId: preferredNoteId).map(\.id),
                           rawAmount, recipientTokenBase58, sponsoredPaymaster)
    }

    private func unshield(_ ids: [UUID], _ withdrawAmount: UInt64, _ recipientTokenBase58: String,
                          _ sponsoredPaymaster: Bool) async throws -> SmashOutcome {
        try await transact { plan in
            let (n, right) = try plan.fund(ids, amount: withdrawAmount, pair: true)
            let quote = sponsoredPaymaster ? try paymasterQuote(withdrawAmount: withdrawAmount,
                recipientTokenBase58: recipientTokenBase58) : nil
            let ctx = try quote?.context ?? Base58.decode(recipientTokenBase58)
            let request = try plan.ledger.builder().withdraw(n.input, other: right, amount: withdrawAmount, context: ctx)
            try plan.stage(request, asset: n.asset, amount: withdrawAmount, sponsor: quote)
        }
    }

    private static func deliveryKeys(_ secret: Data) -> (key: Data, salt: Data) {
        (Crypto.sha256Tagged(SpliffConstants.tagStealth, secret, Data("spend".utf8)),
         Crypto.sha256Tagged(SpliffConstants.tagStealth, secret, Data("salt".utf8)))
    }

    private static func memoContext(_ address: DiversifiedStealth.Address, _ owner: Data) -> Data {
        Ledger.pool + Crypto.sha256(address.bytes) + owner
    }

    public func smashAndSend(noteId: UUID, sendAmount: UInt64, recipientAddress: SmashdropPayload?,
                             memoText: String = "") async throws -> SmashOutcome {
        try await send([noteId], sendAmount, recipientAddress ?? createStealthAddress(), memoText)
    }

    public func sendAmount(asset: DragonAsset, rawAmount: UInt64, recipientAddress: SmashdropPayload? = nil,
                           memoText: String = "", preferredNoteId: UUID? = nil) async throws -> SmashOutcome {
        try await send(selectNotes(for: asset, amount: rawAmount, preferredNoteId: preferredNoteId).map(\.id),
                       rawAmount, recipientAddress, memoText)
    }

    private func send(_ ids: [UUID], _ sendAmount: UInt64, _ recipientAddress: SmashdropPayload?,
                      _ memoText: String) async throws -> SmashOutcome {
        try await transact { plan in
            let (n, right) = try plan.fund(ids, amount: sendAmount, pair: true)
            let address: DiversifiedStealth.Address?
            if let recipientAddress {
                guard case let .stealthAddress(addr) = recipientAddress,
                      let parsed = DiversifiedStealth.Address.parse(addr.bytes)
                else { throw SmashdropError.invalidDelivery }
                address = parsed
            } else {
                guard n.asset.wire <= 1 else { throw SmashdropError.invalidDelivery }
                address = nil
            }
            let secret = Builder.random()
            let keys = Self.deliveryKeys(secret)
            let coin = Builder.Coin(n.asset.wire, sendAmount, key: keys.key, salt: keys.salt)
            let request = try plan.ledger.builder().transfer(n.input, other: right, to: coin)
            let context = address.map { Self.memoContext($0, coin.owner) } ?? (Ledger.pool + request.statement.cm0 + coin.owner)
            var memo: Data?
            if !memoText.isEmpty {
                let bytes = Data(memoText.utf8)
                guard bytes.count <= SpliffConstants.inboxMemoBytes,
                      let sealed = InboxMemo.seal(deliveryKey32: secret, nonce12: Builder.random().prefix(12),
                        context128: context,
                        message20: bytes + Data(count: SpliffConstants.inboxMemoBytes - bytes.count))
                else { throw SmashdropError.invalidMemo }
                memo = sealed
            }
            if let address {
                plan.drop = .stealthDelivery(ciphertext: DiversifiedStealth.seal(address: address, secret32: secret),
                                             inboxMemo48: memo)
            } else {
                plan.drop = .cashDrop(asset: n.asset, amount: sendAmount, ticket: secret, inboxMemo48: memo)
            }
            try plan.stage(request, asset: n.asset, amount: sendAmount)
        }
    }

    public var pendingCashDrops: [(index: UInt32, payload: SmashdropPayload)] {
        state.pending.values.compactMap { item in
            guard let frame = item.cashFrame, let payload = try? SmashdropCodec.decodeBinary(frame)
            else { return nil }
            return (item.index, payload)
        }.sorted { $0.index > $1.index }
    }

    public func claimDrop(_ payload: SmashdropPayload, contextHex: String = "") async throws -> String {
        try begin("Opening private delivery")
        defer { busyMessage = nil }
        do {
            let secret: Data
            let envelope: Data?
            let address: DiversifiedStealth.Address?
            switch payload {
            case .stealthDelivery(let ciphertext, let memo):
                guard let viewingKey, let opened = DiversifiedStealth.open(sk: viewingKey, ciphertext: ciphertext)
                else { throw SmashdropError.invalidDelivery }
                secret = opened.secret32
                address = DiversifiedStealth.address(sk: viewingKey, diversifier16: opened.diversifier)
                envelope = memo
            case .cashDrop(let asset, let amount, let ticket, let memo):
                guard ticket.count == 32, asset.wire <= 1, amount > 0 else { throw SmashdropError.invalidDelivery }
                secret = ticket
                address = nil
                envelope = memo
            default: throw SmashdropError.invalidDelivery
            }
            let keys = Self.deliveryKeys(secret)
            let owner = Crypto.ownerPk(keys.key)
            var text = ""
            var ctx: Data?
            if case let .cashDrop(asset, amount, _, _) = payload {
                let coin = Builder.Coin(asset.wire, amount, key: keys.key, salt: keys.salt)
                let cm = coin.commitment(Ledger.domain)
                if let pending = state.pending[owner], pending.commitment != cm { throw SmashdropError.invalidDelivery }
                ctx = Ledger.pool + cm + owner
            } else if let address {
                ctx = contextHex.isEmpty ? Self.memoContext(address, owner) : Crypto.hexDecode(contextHex)
            }
            if let envelope {
                guard let ctx, let message = InboxMemo.open(deliveryKey32: secret, context128: ctx,
                                                              envelope48: envelope)
                else { throw SmashdropError.invalidMemo }
                text = " " + String(decoding: message.prefix { $0 != 0 }, as: UTF8.self)
            }
            var next = state
            guard next.inbox[owner] == nil else { throw TransportError.invalid("Delivery already claimed.") }
            next.inbox[owner] = SmashdropCodec.encodeBinary(payload)
            var status = "Drop saved. Awaiting a matching ledger commitment."
            if let pending = next.pending.removeValue(forKey: owner) {
                let coin = Builder.Coin(pending.asset.wire, pending.amount, key: keys.key, salt: keys.salt)
                let note = try DragonNote.make(coin, domain: Ledger.domain, index: pending.index, slot: pending.slot)
                let index = Int(pending.index)
                guard pending.commitment == note.commitment,
                      try MerkleTree4.verifyRetrievedShard(rawShard: next.tree.shard(index), index: index,
                        expectedRoot: next.tree.root) == note.commitment else { throw SmashdropError.invalidDelivery }
                try next.credit(note)
                status = "Claimed " + note.formattedAmount + "."
            }
            try commit(next)
            return status + text
        } catch {
            lastError = error.localizedDescription
            throw error
        }
    }
}

// MARK: - Spot venues and escrow

@available(iOS 18, macOS 15, *)
extension SmashiesWalletStore {
    public func swapQuote(sellAsset: DragonAsset, sellAmount: UInt64, usePropVault: Bool) throws -> UInt64 {
        if usePropVault {
            return try state.builder(spot: true).propQuote(asset: sellAsset.wire, sold: sellAmount, market: state.prop)
        }
        return try state.amm.quote(asset: sellAsset.wire, sold: sellAmount)
    }

    public func smashAmmSwap(noteId: UUID, sellAmount: UInt64, usePropVault: Bool) async throws -> SmashOutcome {
        try await swap([noteId], sellAmount, usePropVault)
    }

    public func swapAmount(sellAsset: DragonAsset, sellAmount: UInt64, usePropVault: Bool,
                           preferredNoteId: UUID? = nil) async throws -> SmashOutcome {
        try await swap(selectNotes(for: sellAsset, amount: sellAmount, preferredNoteId: preferredNoteId).map(\.id),
                       sellAmount, usePropVault)
    }

    private func swap(_ ids: [UUID], _ sellAmount: UInt64, _ usePropVault: Bool) async throws -> SmashOutcome {
        try await transact { plan in
            let n = try plan.fund(ids, amount: sellAmount).0
            let builder = try plan.ledger.builder(spot: usePropVault)
            let request: Builder.Request
            if usePropVault {
                (request, plan.ledger.prop) = try builder.prop(n.input, sold: sellAmount, market: plan.ledger.prop)
            } else {
                (request, plan.ledger.amm) = try builder.swap(n.input, sold: sellAmount, book: plan.ledger.amm)
            }
            try plan.stage(request, asset: n.asset, amount: sellAmount)
        }
    }

    public func createMiniOrder(
        noteId: UUID? = nil, sellAsset: DragonAsset? = nil, sellAmount: UInt64? = nil,
        preferredNoteId: UUID? = nil, kind: MiniOrderKind, minOutAmount: UInt64,
        lowerPriceE6: UInt64, upperPriceE6: UInt64,
        altLowerPriceE6: UInt64 = 0, altUpperPriceE6: UInt64 = 0,
        slices: Int = 4, intervalSlots: UInt64 = 30, ttlSlots: UInt64 = 900,
        sealForTeeKeeper: Bool = false
    ) async throws -> SmashOutcome {
        try await transact { plan in
            guard !sealForTeeKeeper else {
                throw TransportError.invalid("Keeper sealing requires an attested keeper and a trusted image policy.")
            }
            let n: DragonNote
            if let noteId {
                n = try plan.ledger.note(noteId)
            } else if let asset = sellAsset, let amount = sellAmount {
                let ids = try selectNotes(for: asset, amount: amount, preferredNoteId: preferredNoteId).map(\.id)
                n = try plan.fund(ids, amount: amount, exact: true).0
            } else { throw TransportError.invalid("Enter a sell amount.") }
            let dca = kind == .twapDca
            guard let policyKind = MiniSmashiePolicy.Kind(rawValue: kind.rawValue),
                  lowerPriceE6 <= upperPriceE6, altLowerPriceE6 <= altUpperPriceE6, ttlSlots > 0,
                  !dca || (slices > 1 && n.rawValue % UInt64(slices) == 0)
            else { throw CovenantError.invalidPolicyTerms }
            func inverse(_ price: UInt64) -> UInt64 {
                price == 0 ? .max : Ledger.atomScale / price
            }
            let inbox = Builder.random()
            let table = Data(repeating: 255, count: 32)
            let p = try MiniSmashiePolicy(kind: policyKind, lower: inverse(upperPriceE6), upper: inverse(lowerPriceE6),
                altLower: kind == .oco ? inverse(altUpperPriceE6) : 0,
                altUpper: kind == .oco ? inverse(altLowerPriceE6) : 0, maxConfBps: 100, slipBps: 500,
                locked: n.rawValue, minOut: minOutAmount, expiry: Builder.add(plan.ledger.slot, ttlSlots),
                slice: dca ? n.rawValue / UInt64(slices) : 0, interval: dca ? intervalSlots : 0,
                inbox: Crypto.ownerPk(inbox), allow: table, alternative: kind == .oco ? table : Crypto.zero32)
            let order = Builder.Order(policy: p, inboxKey: inbox)
            let request = try plan.ledger.builder(spot: true).createOrder(n.input, order: order)
            let escrow = try plan.stage(request, asset: n.asset, amount: n.rawValue)[0]
            let id = UUID()
            plan.ledger.openings[id] = order
            plan.ledger.orders.insert(RestingOrderRecord(id: id, orderPda: order.id, noteId: escrow.id,
                sellAsset: n.asset, lockedAmount: n.rawValue, minOutAmount: minOutAmount, kind: kind,
                lowerPriceE6: lowerPriceE6, upperPriceE6: upperPriceE6, altLowerPriceE6: altLowerPriceE6,
                altUpperPriceE6: altUpperPriceE6, sliceAmount: p.slice, intervalSlots: p.interval,
                expirySlot: p.expiry, policyCommitHex: Crypto.hexEncode(order.digest), teeAttestedKeeper: false,
                termsBytes: p.encode(), openingSalt: order.opening, isCancelledOrFilled: false), at: 0)
        }
    }

    public func cancelMiniOrder(orderId: UUID) async throws -> SmashOutcome {
        try await updateOrder(orderId, cancel: true)
    }

    public func crossMiniOrderWithProp(orderId: UUID) async throws -> SmashOutcome {
        try await updateOrder(orderId, cancel: false)
    }

    private func updateOrder(_ id: UUID, cancel: Bool) async throws -> SmashOutcome {
        try await transact { plan in
            guard let i = plan.ledger.orders.firstIndex(where: { $0.id == id && !$0.isCancelledOrFilled }),
                  var order = plan.ledger.openings[id] else { throw ProverError.invalid("inactive order") }
            let record = plan.ledger.orders[i]
            let n = try plan.ledger.note(record.noteId, escrow: true)
            let builder = try plan.ledger.builder(spot: !cancel)
            let request: Builder.Request
            let amount = !cancel && record.kind == .twapDca ? record.sliceAmount : n.rawValue
            if cancel {
                request = try builder.cancel(n.input, order: order)
            } else {
                // Action 16 only permits the primary branch and DCA continuation.
                guard (record.lowerPriceE6...record.upperPriceE6).contains(plan.ledger.price)
                else { throw ProverError.invalid("order price band") }
                (request, plan.ledger.prop) = try builder.prop(n.input, sold: amount, market: plan.ledger.prop, order: order)
            }
            try plan.stage(request, asset: n.asset, amount: amount, continuation: n.id)
            if request.statement.branch == 128 {
                order.generation = try Builder.add(order.generation, 1)
                order.lastSlot = request.statement.slot
                plan.ledger.openings[id] = order
            } else {
                plan.ledger.orders[i].isCancelledOrFilled = true
                plan.ledger.openings.removeValue(forKey: id)
            }
        }
    }

    public func mintOutcomePair(usdcNoteId: UUID? = nil, preferredNoteId: UUID? = nil, amount: UInt64) async throws -> SmashOutcome {
        try await transact { plan in
            guard plan.ledger.winner == 0 else { throw ProverError.invalid("market already resolved") }
            let ids = try usdcNoteId.map { [$0] } ?? selectNotes(for: .mintB, amount: amount,
                preferredNoteId: preferredNoteId).map(\.id)
            let n = try plan.collateral(ids, amount: amount)
            let (request, next) = try plan.ledger.builder().partition(n.input, book: plan.ledger.partition, winner: 0)
            plan.ledger.partition = next
            try plan.stage(request, asset: n.asset, amount: amount)
        }
    }

    public func resolveAndRedeemOutcome(outcomeNoteId: UUID, yesWins: Bool) async throws -> SmashOutcome {
        try await transact { plan in
            let winner: UInt8 = yesWins ? 2 : 3
            let n = try plan.ledger.note(outcomeNoteId)
            guard plan.ledger.winner == 0 || plan.ledger.winner == winner else {
                throw ProverError.invalid("conflicting resolution")
            }
            let (request, next) = try plan.ledger.builder().partition(n.input, book: plan.ledger.partition, winner: winner)
            plan.ledger.partition = next
            plan.ledger.winner = winner
            try plan.stage(request, asset: n.asset, amount: n.rawValue)
        }
    }
}

// MARK: - Private perpetuals

@available(iOS 18, macOS 15, *)
private extension PerpPositionRecord {
    init(_ lease: Builder.Lease, noteId: UUID, id: UUID = UUID()) {
        self.init(id: id, noteId: noteId, isLong: lease.isLong, sizeAtoms: lease.size,
            collateralAtoms: lease.cash, maxGainAtoms: lease.gain, entryPriceE6: lease.entry,
            maturitySlot: lease.maturity, positionBytes: lease.bytes)
    }
}

@available(iOS 18, macOS 15, *)
extension SmashiesWalletStore {
    public func providePerpLP(usdcNoteId: UUID? = nil, preferredNoteId: UUID? = nil, amount: UInt64) async throws -> SmashOutcome {
        try await transact { plan in
            let ids = try usdcNoteId.map { [$0] } ?? selectNotes(for: .mintB, amount: amount,
                preferredNoteId: preferredNoteId).map(\.id)
            let n = try plan.collateral(ids, amount: amount)
            let (request, next) = try plan.ledger.builder().liquidity(n.input, market: plan.ledger.market)
            plan.ledger.market = next
            try plan.stage(request, asset: n.asset, amount: amount)
        }
    }

    public func openPerpPosition(usdcNoteId: UUID? = nil, preferredNoteId: UUID? = nil, isLong: Bool, collateral: UInt64,
                                 leverageX: Double, maxGainCap: UInt64) async throws -> SmashOutcome {
        try await transact { plan in
            let ids = try usdcNoteId.map { [$0] } ?? selectNotes(for: .mintB, amount: collateral,
                preferredNoteId: preferredNoteId).map(\.id)
            let n = try plan.collateral(ids, amount: collateral)
            let (request, next, lease) = try plan.ledger.builder().open(n.input, market: plan.ledger.market,
                long: isLong, leverage: leverageX, gain: maxGainCap)
            plan.ledger.market = next
            let output = try plan.stage(request, asset: n.asset, amount: collateral)[0]
            let position = PerpPositionRecord(lease, noteId: output.id)
            plan.ledger.leases[position.id] = lease
            plan.ledger.positions.insert(position, at: 0)
        }
    }

    public func heartbeatPerpPosition(positionId: UUID) async throws -> SmashOutcome {
        try await settle(positionId, renew: true)
    }

    public func closePerpPosition(positionId: UUID) async throws -> SmashOutcome {
        try await settle(positionId, renew: false)
    }

    private func settle(_ id: UUID, renew: Bool) async throws -> SmashOutcome {
        try await transact { plan in
            guard let i = plan.ledger.positions.firstIndex(where: { $0.id == id }),
                  let lease = plan.ledger.leases[id] else { throw ProverError.invalid("inactive position") }
            let position = plan.ledger.positions[i]
            let note = try plan.ledger.note(position.noteId, position: true)
            let equity = position.evaluation(markPriceE6: plan.ledger.price).equity
            let (request, next, successor) = try plan.ledger.builder().settle(note.input, market: plan.ledger.market,
                lease: lease, equity: equity, renew: renew)
            plan.ledger.market = next
            let outputs = try plan.stage(request, asset: .mintB, amount: equity)
            plan.ledger.leases[id] = successor
            if let successor {
                plan.ledger.positions[i] = PerpPositionRecord(successor, noteId: outputs[0].id, id: id)
            } else {
                plan.ledger.positions.remove(at: i)
            }
        }
    }
}

// MARK: - Agent custody and authenticated retrieval

@available(iOS 18, macOS 15, *)
extension SmashiesWalletStore {
    public func collarAgentBank(
        noteId: UUID? = nil, asset: DragonAsset = .mintB, preferredNoteId: UUID? = nil, carveAmount: UInt64, maxSpendCap: UInt64, windowSlots: UInt64,
        maxConfBps: UInt32, actionMask: UInt32
    ) async throws -> (SmashOutcome, DelegatedAgentGrant) {
        let key = Builder.random()
        let grant = try OfflineAgentMinter.mintWithdrawalDisabledGrant(delegatedSecretKey32: key,
            maxSpendValue: maxSpendCap, minSlot: currentSlot, maxSlot: Builder.add(currentSlot, windowSlots),
            requestedActionMask: actionMask, maxConfBps: maxConfBps, regimeLut: Data(repeating: 255, count: 32),
            covSalt: Builder.random())
        let result = try await transact { plan in
            let ids = try noteId.map { [$0] } ?? selectNotes(for: asset, amount: carveAmount,
                preferredNoteId: preferredNoteId).map(\.id)
            let (n, right) = try plan.fund(ids, amount: carveAmount, pair: true)
            guard n.asset.wire <= 1, !n.isCollaredAgent, maxSpendCap > 0,
                  (grant.spec.recursiveChange || carveAmount <= maxSpendCap), windowSlots > 0 else {
                throw ProverError.invalid("agent grant amount or duration")
            }
            let coin = Builder.Coin(n.asset.wire, carveAmount, key: key, rule: grant.spec)
            let request = try plan.ledger.builder().transfer(n.input, other: right, to: coin)
            try plan.stage(request, asset: n.asset, amount: carveAmount, label: "Collared Rune Dragon")
        }
        return (result, grant)
    }

    public func executeWithCollaredBank(noteId: UUID, attemptIllegalWithdraw: Bool) async throws -> SmashOutcome {
        let n = try state.note(noteId)
        guard n.isCollaredAgent else { throw ProverError.invalid("missing covenant") }
        if attemptIllegalWithdraw {
            // Exercise the committed owner and spending rule, even if the UI
            // already knows that the action mask excludes withdrawals.
            return try await smashAndUnshield(noteId: noteId, withdrawAmount: n.rawValue,
                recipientTokenBase58: Base58.encode(Builder.random()), sponsoredPaymaster: false)
        }
        let limit = n.covenant?.maxSpendValue ?? 0
        return try await smashAmmSwap(noteId: noteId, sellAmount: min(limit, n.rawValue), usePropVault: false)
    }

    /// Pin independently of the relay. A network retrieval never imports
    /// unverified balances into the local sandbox.
    public func pinPirSource(program: Data, vault: Data, epoch: UInt64) throws {
        guard program.count == 32 && vault.count == 32 && unlocked && busyMessage == nil else {
            throw TransportError.invalid("Invalid PIR account pins or busy wallet.")
        }
        var next = state
        next.source = PirSource(program: program, vault: vault, epoch: epoch)
        try commit(next)
    }

    public func runBlindEpochPirSync() async throws {
        try begin("Checking a private Merkle path")
        defer { busyMessage = nil }
        do {
            let start = DispatchTime.now().uptimeNanoseconds
            let index = state.rotations % min(EpochPir.recordCount, state.tree.count)
            if !rpcEndpoint.isEmpty && !relayEndpoint.isEmpty {
                guard let rpc = URL(string: rpcEndpoint), let relay = URL(string: relayEndpoint) else {
                    throw TransportError.invalid("Invalid RPC or relay URL")
                }
                let client = try SolanaRpcClient(endpoint: rpc, relay: relay)
                let source = state.source
                _ = try await client.fetchShard(epoch: source.epoch, index: UInt8(index), program: source.program,
                                                vault: source.vault, engine: engine)
            } else {
                let tree = state.tree
                try await Task.detached(priority: .userInitiated) { [engine] in
                    let shards = try (0..<EpochPir.recordCount).map(tree.shard)
                    let recovered = try EpochPir.syncDatabase(seed: Builder.random(), expectedRoot: tree.root,
                                                              shards: shards, index: index, engine: engine)
                    guard recovered?.shardBytes == shards[index] else { throw ProverError.invalid("PIR path") }
                }.value
            }
            var next = state
            next.latency = Double(DispatchTime.now().uptimeNanoseconds - start) / 1_000_000
            next.rotations += 1
            try commit(next)
        } catch {
            lastError = error.localizedDescription
            throw error
        }
    }
}

private struct PirSource: Codable {
    let program, vault: Data
    let epoch: UInt64
}
