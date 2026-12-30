// SPDX-License-Identifier: AGPL-3.0-only
import Foundation
import SmashiesCore

/// A single canonical origin is used for the native prompt, connection and grant.
/// Hosts come from WebKit and URL, never the script's message body.
struct BrowserOrigin: Hashable, Identifiable {
    static let studio = BrowserOrigin(URL(string: "smashies://studio")!)!
    let id: String

    init?(_ url: URL) {
        guard let scheme = url.scheme?.lowercased(), let host = url.host?.lowercased(),
              !host.isEmpty, url.user == nil, url.password == nil, !host.contains("%"),
              (1...65535).contains(url.port ?? 1) else { return nil }
        switch scheme {
        case "smashies":
            guard host == "studio", url.port == nil, url.query == nil, url.fragment == nil,
                  url.path.isEmpty || url.path == "/" else { return nil }
        case "https": break
        case "http": guard host == "127.0.0.1" else { return nil }
        default: return nil
        }
        let defaultPort = scheme == "https" ? 443 : 80
        let port = url.port.flatMap { $0 == defaultPort ? nil : ":\($0)" } ?? ""
        id = scheme + "://" + host + port
    }

    static func destination(_ text: String) -> URL? {
        let query = text.trimmingCharacters(in: .whitespacesAndNewlines)
        guard !query.isEmpty else { return nil }
        if !query.contains("://") && (query.contains(" ") || !query.contains(".")) {
            guard !query.contains(":") else { return nil }
            var search = URLComponents(string: "https://duckduckgo.com/")
            search?.queryItems = [URLQueryItem(name: "q", value: query)]
            return search?.url
        }
        let full = query.contains("://") ? query : "https://" + query
        guard let url = URL(string: full), BrowserOrigin(url) != nil else { return nil }
        return url
    }
}

@available(iOS 18, macOS 15, *)
struct SessionGrant: Identifiable {
    let id = UUID()
    let origin: BrowserOrigin
    let expires: Date
    let allowsTransfers: Bool
    var remaining: UInt64 // millionths of a US dollar, using the sandbox mark

    func active(for site: BrowserOrigin, now: Date = .now) -> Bool {
        origin == site && now < expires && remaining > 0
    }

    /// Reserve before the first suspension. Roll back only the same grant on failure.
    mutating func reserve(for site: BrowserOrigin, asset: DragonAsset, amount: UInt64, transfer: Bool,
                          price: UInt64, now: Date = .now) -> UInt64? {
        guard active(for: site, now: now), !transfer || allowsTransfers, amount > 0 else { return nil }
        let cost: UInt64
        switch asset {
        case .mintB: cost = amount
        case .mintA:
            let value = UInt128(amount) * UInt128(price)
            guard price > 0, let rounded = UInt64(exactly: (value + 999_999_999) / 1_000_000_000)
            else { return nil }
            cost = rounded
        default: return nil
        }
        guard cost <= remaining else { return nil }
        remaining -= cost
        return cost
    }
}

struct BrowserError: LocalizedError {
    let message: String
    init(_ message: String) { self.message = message }
    var errorDescription: String? { message }
}

@available(iOS 18, macOS 15, *)
struct BrowserIntent {
    enum Action {
        case transfer(SmashdropPayload, String)
        case swap(prop: Bool, output: UInt64)
        case perp(long: Bool, leverage: Double, gain: UInt64)
        case order(minimum: UInt64, low: UInt64, high: UInt64)
    }

    let asset: DragonAsset
    let amount: UInt64
    let action: Action
    let detail: String
    let anchor: String
    let price: UInt64
    let confidence: UInt64
    let relay: String

    var isTransfer: Bool {
        if case .transfer = action { return true }
        return false
    }

    @MainActor init(_ fields: [String: Any], store: SmashiesWalletStore) throws {
        let kind = fields["kind"] as? String
        guard kind != "withdraw" && kind != "unshield" else {
            throw BrowserError("Browser withdrawals are disabled.")
        }
        let invalid = BrowserError("Check the action, asset and amount.")
        func number(_ key: String, decimals: Int, fallback: UInt64? = nil) throws -> UInt64 {
            if fields[key] == nil, let fallback { return fallback }
            let text: String
            if let value = fields[key] as? String { text = value }
            else if let value = fields[key] as? NSNumber, CFGetTypeID(value) != CFBooleanGetTypeID() {
                text = value.stringValue
            } else { throw invalid }
            guard text.utf8.count <= 32, !text.contains(","),
                  let n = TokenAmount.parse(text, decimals: decimals), n > 0 else { throw invalid }
            return n
        }
        func allow(_ extras: String...) throws {
            guard Set(fields.keys).isSubset(of: ["kind", "asset", "amount"] + extras) else {
                throw BrowserError("Unsupported transaction option.")
            }
        }
        guard let asset = [DragonAsset.mintA, .mintB].first(where: { $0.symbol == fields["asset"] as? String })
        else { throw invalid }
        let amount = try number("amount", decimals: asset.decimals)
        _ = try store.selectNotes(for: asset, amount: amount)
        self.asset = asset
        self.amount = amount
        anchor = store.merkleAnchorHex
        price = store.markPriceE6
        confidence = store.confE6
        relay = store.relayEndpoint
        switch kind {
        case "transfer":
            try allow("recipientAddress", "memoText")
            guard let destination = fields["recipientAddress"] as? String, destination.utf8.count <= 4300,
                  let payload = try? decodeDrop(destination), case .stealthAddress(let address) = payload,
                  let memo = (fields["memoText"] ?? "") as? String, memo.utf8.count <= SpliffConstants.inboxMemoBytes
            else { throw BrowserError("Provide a recipient stealth address and a short memo.") }
            action = .transfer(payload, memo)
            let fingerprint = SmashiesCrypto.hexEncode(SmashiesCrypto.sha256(address.bytes))
            detail = "Private transfer · Recipient " + fingerprint.prefix(20) + (memo.isEmpty ? "" : "\nMemo · " + memo)
        case "swap":
            try allow("usePropVault", "minOut")
            let quotes = SpotRoutes(store: store, asset: asset, amount: amount)
            let prop: Bool
            if let option = fields["usePropVault"] {
                guard let flag = option as? NSNumber, CFGetTypeID(flag) == CFBooleanGetTypeID() else { throw invalid }
                prop = flag.boolValue
            } else { prop = quotes.best }
            let minimum = try number("minOut", decimals: asset.opposite.decimals, fallback: 1)
            guard let output = quotes[prop], output >= minimum else { throw BrowserError("No matching swap quote.") }
            action = .swap(prop: prop, output: output)
            detail = "+ " + asset.opposite.amount(output) + (prop ? " · PropVault" : " · Shielded AMM")
        case "perpOpen":
            try allow("side", "leverage", "maxGain")
            guard asset == .mintB, let side = (fields["side"] ?? "long") as? String, ["long", "short"].contains(side)
            else { throw invalid }
            let leverage = Double(try number("leverage", decimals: 6, fallback: 3_000_000)) / 1e6
            let gain = try number("maxGain", decimals: 6, fallback: amount)
            guard (1...20).contains(leverage) else { throw invalid }
            action = .perp(long: side == "long", leverage: leverage, gain: gain)
            detail = "SOL-PERP · \(side) · \(leverage)× at $\(TokenAmount.format(price))\nGain cap · \(asset.amount(gain))"
        case "miniOrder":
            try allow("minOut", "lowerPrice", "upperPrice")
            let low = try number("lowerPrice", decimals: 6, fallback: 150_000_000)
            let high = try number("upperPrice", decimals: 6, fallback: 180_000_000)
            let minimum = try number("minOut", decimals: asset.opposite.decimals)
            guard low <= high else { throw invalid }
            action = .order(minimum: minimum, low: low, high: high)
            detail = "Lock for 900 slots · Minimum \(asset.opposite.amount(minimum))\n$\(TokenAmount.format(low)) – $\(TokenAmount.format(high)) per wSOL"
        default: throw BrowserError("This action is unavailable in Browser.")
        }
    }

    @MainActor func execute(_ store: SmashiesWalletStore) async throws -> SmashOutcome {
        guard store.merkleAnchorHex == anchor, price == store.markPriceE6, confidence == store.confE6,
              store.relayEndpoint == relay else { throw BrowserError("Wallet changed. Request a fresh quote.") }
        switch action {
        case .transfer(let address, let memo):
            return try await store.sendAmount(asset: asset, rawAmount: amount, recipientAddress: address, memoText: memo)
        case .swap(let prop, let output):
            guard try store.swapQuote(sellAsset: asset, sellAmount: amount, usePropVault: prop) == output
            else { throw BrowserError("Quote changed.") }
            return try await store.swapAmount(sellAsset: asset, sellAmount: amount, usePropVault: prop)
        case .perp(let long, let leverage, let gain):
            return try await store.openPerpPosition(isLong: long, collateral: amount, leverageX: leverage, maxGainCap: gain)
        case .order(let minimum, let low, let high):
            return try await store.createMiniOrder(sellAsset: asset, sellAmount: amount, kind: .limit,
                minOutAmount: minimum, lowerPriceE6: low, upperPriceE6: high)
        }
    }
}
