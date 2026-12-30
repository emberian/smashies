// SPDX-License-Identifier: AGPL-3.0-only
import CryptoKit
import Foundation
import SmashiesMetal

public enum Base58 {
    private static let alphabet = Array("123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".utf8)

    private static func convert(_ bytes: [UInt8], from: Int, to: Int) -> [UInt8] {
        let zeros = bytes.prefix { $0 == 0 }.count
        var digits: [UInt8] = []
        for x in bytes.dropFirst(zeros) {
            var carry = Int(x)
            for i in digits.indices {
                carry += from * Int(digits[i])
                digits[i] = UInt8(carry % to)
                carry /= to
            }
            while carry > 0 {
                digits.append(UInt8(carry % to))
                carry /= to
            }
        }
        return [UInt8](repeating: 0, count: zeros) + digits.reversed()
    }

    public static func encode(_ data: Data) -> String {
        let digits = convert(Array(data), from: 256, to: 58)
        return String(decoding: digits.map { alphabet[Int($0)] }, as: UTF8.self)
    }

    public static func decode(_ string: String, size: Int = 32) throws -> Data {
        guard (1...64).contains(size), (size...size * 2).contains(string.utf8.count) else {
            throw TransportError.invalid("Invalid base58 length")
        }
        let digits = string.utf8.compactMap { alphabet.firstIndex(of: $0).map(UInt8.init) }
        let raw = convert(digits, from: 58, to: 256)
        guard digits.count == string.utf8.count && raw.count == size else {
            throw TransportError.invalid("Invalid base58 data")
        }
        return Data(raw)
    }
}

public enum DepositWallet: String, CaseIterable, Sendable {
    case phantom, solflare

    private func url(_ method: String, _ fields: [(String, String)], customScheme: Bool) throws -> URL {
        let host = self == .phantom ? "phantom.app" : "solflare.com"
        let prefix = customScheme ? rawValue + "://" : "https://" + host + "/"
        // Phantom and Solflare specify a versioned universal-link endpoint.
        let apiVersion = 1
        guard var c = URLComponents(string: prefix + "ul/v\(apiVersion)/" + method) else {
            throw TransportError.invalid("Invalid wallet URL")
        }
        c.queryItems = fields.map { URLQueryItem(name: $0.0, value: $0.1) }
        c.percentEncodedQuery = c.percentEncodedQuery?.replacingOccurrences(of: "+", with: "%2B")
        guard let result = c.url else { throw TransportError.invalid("Invalid wallet parameters") }
        return result
    }

    /// The wallet adapter owns the session and supplies its encryption public key.
    public func connect(
        app: URL, redirect: URL, encryptionKey: Data, cluster: String = "devnet",
        customScheme: Bool = false
    ) throws -> URL {
        guard encryptionKey.count == 32, encryptionKey != SmashiesCrypto.zero32,
            ["devnet", "testnet", "mainnet-beta"].contains(cluster),
            app.scheme == redirect.scheme,
            app.scheme == "smashies"
                || (app.scheme == "https" && app.host != nil && app.host == redirect.host
                    && app.port == redirect.port)
        else { throw TransportError.invalid("Invalid wallet connection") }
        return try url(
            "connect",
            [
                ("app_url", app.absoluteString), ("redirect_link", redirect.absoluteString),
                ("dapp_encryption_public_key", Base58.encode(encryptionKey)), ("cluster", cluster),
            ], customScheme: customScheme)
    }

    /// Takes an already encrypted wallet request. No clear transaction, session or witness is added to the URL.
    public func depositURL(
        redirect: URL, encryptionKey: Data, nonce: Data, encryptedPayload: Data,
        customScheme: Bool = false
    ) throws -> URL {
        guard encryptionKey.count == 32, nonce.count == 24, encryptedPayload.count > 16,
            encryptedPayload.count <= 8192, ["https", "smashies"].contains(redirect.scheme)
        else {
            throw TransportError.invalid("Invalid encrypted wallet request")
        }
        return try url(
            "signAndSendTransaction",
            [
                ("dapp_encryption_public_key", Base58.encode(encryptionKey)),
                ("nonce", Base58.encode(nonce)), ("redirect_link", redirect.absoluteString),
                ("payload", Base58.encode(encryptedPayload)),
            ], customScheme: customScheme)
    }
}

private final class NoRedirect: NSObject, URLSessionTaskDelegate {
    func urlSession(
        _ session: URLSession, task: URLSessionTask,
        willPerformHTTPRedirection response: HTTPURLResponse, newRequest request: URLRequest,
        completionHandler: @escaping @Sendable (URLRequest?) -> Void
    ) {
        completionHandler(nil)
    }
}

public struct SolanaRpcClient: Sendable {
    public typealias Packet = SolanaV1TransactionBuilder.Packet
    public let endpoint: URL
    public let relay: URL?
    private let session: URLSession
    private let pirCache = EpochPir.Cache()

    public static func validate(_ url: URL) throws {
        guard let host = url.host, !host.isEmpty, url.user == nil, url.password == nil, url.fragment == nil,
            url.scheme == "https" || (url.scheme == "http" && host == "127.0.0.1")
        else {
            throw TransportError.invalid("Use HTTPS or HTTP on 127.0.0.1")
        }
    }

    public init(endpoint: URL, relay: URL? = nil, configuration: URLSessionConfiguration = .ephemeral) throws {
        try Self.validate(endpoint)
        if let relay { try Self.validate(relay) }
        self.endpoint = endpoint
        self.relay = relay
        configuration.httpCookieStorage = nil
        configuration.httpShouldSetCookies = false
        configuration.urlCache = nil
        configuration.urlCredentialStorage = nil
        configuration.timeoutIntervalForRequest = 15
        configuration.timeoutIntervalForResource = 30
        session = URLSession(configuration: configuration, delegate: NoRedirect(), delegateQueue: nil)
    }

    private func post(_ url: URL, _ body: Data, type: String = "application/json", status: Int = 200) async throws
        -> Data
    {
        var req = URLRequest(url: url, cachePolicy: .reloadIgnoringLocalCacheData)
        req.httpMethod = "POST"
        req.setValue(type, forHTTPHeaderField: "Content-Type")
        req.httpBody = body
        let (data, response) = try await session.data(for: req)
        guard let http = response as? HTTPURLResponse, http.statusCode == status else {
            throw TransportError.invalid(
                "Unexpected HTTP response (\((response as? HTTPURLResponse)?.statusCode ?? 0))")
        }
        return data
    }

    private typealias JSON = [String: Any]
    private func rpc(_ method: String, _ params: [Any]) async throws -> Any {
        let body: JSON = ["jsonrpc": "2.0", "id": 1, "method": method, "params": params]
        let raw = try await post(endpoint, JSONSerialization.data(withJSONObject: body))
        guard let object = try JSONSerialization.jsonObject(with: raw) as? JSON,
            object["jsonrpc"] as? String == "2.0", object["id"] as? Int == 1
        else {
            throw TransportError.invalid("Malformed RPC envelope")
        }
        if let error = object["error"] as? JSON {
            throw TransportError.rpc(error["code"] as? Int ?? -1, error["message"] as? String ?? "Request failed")
        }
        guard let result = object["result"] else { throw TransportError.invalid("Missing RPC result") }
        return result
    }

    public func getLatestBlockhash() async throws -> Data {
        let result = try await rpc("getLatestBlockhash", [["commitment": "confirmed"]]) as? JSON
        guard let hash = (result?["value"] as? JSON)?["blockhash"] as? String else {
            throw TransportError.invalid("Missing blockhash")
        }
        return try Base58.decode(hash)
    }

    public struct AccountInfo: Sendable {
        public let owner, data: Data
        public let executable: Bool
        public let lamports: UInt64
    }

    public func getAccountInfo(_ key: Data, finalized: Bool = false) async throws -> AccountInfo? {
        guard key.count == 32 else { throw TransportError.invalid("Invalid account key") }
        let result =
            try await rpc(
                "getAccountInfo", [Base58.encode(key), ["encoding": "base64", "commitment": finalized ? "finalized" : "confirmed"]]) as? JSON
        if result?["value"] is NSNull { return nil }
        guard let account = result?["value"] as? JSON, let owner = account["owner"] as? String,
            let encoded = account["data"] as? [String], encoded.count == 2, encoded[1] == "base64",
            let data = Data(base64Encoded: encoded[0]), let executable = account["executable"] as? Bool,
            let balance = account["lamports"] as? UInt64
        else { throw TransportError.invalid("Malformed account") }
        return try AccountInfo(owner: Base58.decode(owner), data: data, executable: executable, lamports: balance)
    }

    public func sendTransaction(_ signed: Data) async throws -> String {
        let raw = Data(signed)
        guard (118...4096).contains(raw.count), raw[0] == 129, (1...12).contains(raw[1]),
            raw.count >= 54 + 32 * Int(raw[41]) + 64 * Int(raw[1])
        else {
            throw TransportError.invalid("Invalid transaction")
        }
        let first = raw.count - 64 * Int(raw[1])
        for i in stride(from: first, to: raw.count, by: 64) {
            guard raw[i..<(i + 64)].contains(where: { $0 != 0 }) else {
                throw TransportError.invalid("Unsigned packet")
            }
        }
        let options: JSON = ["encoding": "base64", "skipPreflight": false, "preflightCommitment": "confirmed"]
        guard let signature = try await rpc("sendTransaction", [raw.base64EncodedString(), options]) as? String,
            signature == Base58.encode(raw.subdata(in: first..<(first + 64)))
        else {
            throw TransportError.invalid("RPC returned the wrong signature")
        }
        return signature
    }

    private func confirm(_ signature: String) async throws {
        for _ in 0..<60 {
            let result = try await rpc("getSignatureStatuses", [[signature]]) as? JSON
            guard let statuses = result?["value"] as? [Any], statuses.count == 1 else {
                throw TransportError.invalid("Malformed signature status")
            }
            if let value = statuses[0] as? JSON {
                guard value["err"] is NSNull else {
                    throw TransportError.invalid("Transaction failed — " + signature)
                }
                if let state = value["confirmationStatus"] as? String, ["confirmed", "finalized"].contains(state) {
                    return
                }
            }
            try await Task.sleep(for: .milliseconds(500))
        }
        throw TransportError.invalid("Confirmation timed out — " + signature)
    }

    /// Advance only after confirmation. Equal continuation instructions need
    /// distinct blockhashes or the validator will deduplicate their signatures.
    public func submit(
        _ plan: [Packet], sign: @Sendable (Packet) async throws -> [Data],
        confirmed: @Sendable (Int, String) -> Void = { _, _ in }
    ) async throws -> [String] {
        var sent = Set<Data>()
        var ids: [String] = []
        for (index, template) in plan.enumerated() {
            try Task.checkCancellation()
            var packet = try await template.refreshed(getLatestBlockhash())
            for _ in 0..<20 where sent.contains(packet.message) {
                try await Task.sleep(for: .milliseconds(400))
                packet = try await template.refreshed(getLatestBlockhash())
            }
            guard sent.insert(packet.message).inserted else { throw TransportError.invalid("Stale blockhash") }
            let signatures = try await sign(packet)
            let id = try await sendTransaction(packet.signed(signatures))
            try await confirm(id)
            ids.append(id)
            confirmed(index, id)
        }
        return ids
    }

    public static func relayEnvelope(statement: Data, proof: Data) throws -> Data {
        try SpliffVerifier.verifyOrThrow(statement: statement, proof: proof)
        let fields: JSON = [
            "version": 1, "statement": SmashiesCrypto.hexEncode(statement),
            "proof": SmashiesCrypto.hexEncode(proof),
        ]
        return try JSONSerialization.data(withJSONObject: fields, options: .sortedKeys)
    }

    public func submitRelay(statement: Data, proof: Data) async throws -> String {
        guard let relay else { throw TransportError.invalid("Set a relay URL first") }
        let body = try Self.relayEnvelope(statement: statement, proof: proof)
        let response = try await post(relay.appendingPathComponent("relay"), body, status: 202)
        let object = try JSONSerialization.jsonObject(with: response) as? JSON
        guard let id = object?["id"] as? String,
            id == SmashiesCrypto.hexEncode(SmashiesCrypto.sha256(statement, proof))
        else {
            throw TransportError.invalid("Relay receipt mismatch")
        }
        return id
    }

    /// The application pins the vault, program and (for historical or gap pages)
    /// account address independently. Refresh the finalized pin on each call.
    public func fetchShard(
        epoch: UInt64, index: UInt8, first: UInt32 = 0, program: Data, vault: Data,
        account: Data? = nil, gapShard: UInt8? = nil, stateless: Bool = false, engine: SmashiesMetalEngine
    ) async throws -> EpochPir.SyncOutcome {
        let address = account ?? vault
        guard let relay, relay.query == nil, relay.host != endpoint.host || relay.port != endpoint.port,
            first % 256 == 0, vault.count == 32, program.count == 32,
            let pin = try await getAccountInfo(address, finalized: true), pin.owner == program, !pin.executable
        else { throw TransportError.invalid("Missing independent finalized account") }
        if stateless {
            guard gapShard == nil else { throw TransportError.invalid("Gap pages need a hint") }
            let root = Data(pin.data.dropFirst(address == vault ? 104 : 48).prefix(32))
            try EpochPir.checkNoteAnchor(root, epoch: epoch, vault: vault, address: address, data: pin.data)
            let (body, z) = EpochPir.packedRequest(epoch: epoch, first: first, index: index)
            let response = try await post(
                relay.appendingPathComponent("pir/query"), body, type: "application/octet-stream")
            return try EpochPir.recoverPacked(response, z: z, index: Int(first) + Int(index), root: root)
        }
        let selector = gapShard.map { 1 + 256 * UInt32($0) } ?? first
        let setup = EpochPir.header("EPIR", epoch, selector)
        let id = setup + address + Data([gapShard == nil ? 0 : 1])
        let hint: EpochPir.Hint
        if let cached = await pirCache.read(id) {
            hint = cached
        } else {
            let raw = try await post(relay.appendingPathComponent("pir/epoch"), setup, type: "application/octet-stream")
            hint = try EpochPir.Hint(raw: raw, epoch: epoch, first: selector, gaps: gapShard != nil)
        }
        try EpochPir.checkAnchor(hint, epoch: epoch, first: first, vault: vault, address: address,
            shard: gapShard, account: pin.data)
        await pirCache.store(id, hint)
        let seed = SymmetricKey(size: .bits256).withUnsafeBytes { Data($0) }
        let (body, request) = EpochPir.foldedRequest(
            seed: seed, epoch: epoch, first: selector, index: index, root: hint.root)
        let response = try await post(
            relay.appendingPathComponent("pir/query"), body, type: "application/octet-stream")
        return try EpochPir.recoverCompressed(response, request, Int(first) + Int(index), hint, engine)
    }
}
