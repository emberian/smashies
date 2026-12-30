// SPDX-License-Identifier: AGPL-3.0-only
import CryptoKit
import Foundation

public enum TeeError: Error {
    case malformed, certificate, signature, policy, expired, registry
}

/// Each instance owns one relying-party challenge. Send only nonce to the
/// keeper. Select the registry account, trusted image and TCB independently.
public actor TeeQuoteVerifier {
    private typealias C = SmashiesCrypto
    public struct Policy: Sendable {
        public let platform: UInt64
        public let image, floor: Data
        public let maxAgeMs, skewMs: UInt64
        public init(
            platform: UInt64, image: Data, floor: Data, maxAgeMs: UInt64 = 120000, skewMs: UInt64 = 5000
        ) {
            self.platform = platform
            self.image = image
            self.floor = Data(floor)
            self.maxAgeMs = maxAgeMs
            self.skewMs = skewMs
        }
    }
    /// JSON Data values are base64. The detached path is empty for Nitro and TDX.
    public struct Bundle: Codable, Sendable {
        public let address, quote: Data
        public let certificates: [Data]
        public init(address: Data, quote: Data, certificates: [Data] = []) {
            self.address = address
            self.quote = quote
            self.certificates = certificates
        }
    }
    static let production: [UInt64: [String]] = [
        1: [
            "9f056bee44377e29308cb5ffa895bdfb62d18881fa6bed8d6f075b0204089cb9",
            "429a69c9422aa258ee4d8db5fcda9c6470ef15f8cd5a9cebd6cbc7d90b863831",
        ],
        2: ["f2caf5ecc6190b4a8399b78bc58a2bbcd0382375db8a1bfd78a82743874fd225"],
        3: ["a0af031289f5d5d4132f9186068a7fc13628633ba235777472e29b6b6c67a49e"],
    ]
    public nonisolated let nonce: Data
    private let issued = ContinuousClock.now
    private var used = false

    public init() {
        nonce = SymmetricKey(size: .bits256).withUnsafeBytes { Data($0) }
    }

    /// Consume the challenge, check the live account owner and hardware path,
    /// then encrypt the private opening directly to the verified recipient.
    public func delegateMinismash(
        _ opening: Data, rpc: SolanaRpcClient, program: Data, keeper: Data,
        endpoint: Data, bundle: Bundle, policy: Policy
    ) async throws -> Data {
        guard !used, !opening.isEmpty, opening.count <= 65536 else { throw TeeError.policy }
        used = true
        guard program.count == 32, let account = try await rpc.getAccountInfo(keeper),
            account.owner == program, !account.executable
        else { throw TeeError.registry }
        guard issued.duration(to: .now) < .seconds(120) else { throw TeeError.expired }
        let recipient = try Self.validate(
            node: account.data, endpoint: endpoint, bundle: bundle, policy: policy,
            challenge: nonce, now: UInt64(Date().timeIntervalSince1970 * 1000), roots: Self.production)
        return try Self.seal(opening, recipient: recipient)
    }

    static func seal(_ opening: Data, recipient: (DiversifiedStealth.Address, Data)) throws -> Data {
        let key = SymmetricKey(size: .bits256)
        var secret = key.withUnsafeBytes { Data($0) }
        defer { secret.resetBytes(in: 0..<secret.count) }
        let delivery = DiversifiedStealth.seal(address: recipient.0, secret32: secret)
        guard let body = try AES.GCM.seal(opening, using: key, authenticating: recipient.1).combined
        else { throw TeeError.malformed }
        return Data("SPLFMIN1".utf8) + delivery.bytes + body
    }

    /// Offline verification using the built-in hardware pins.
    public static func verify(
        node: Data, endpoint: Data, bundle: Bundle, policy: Policy, challenge: Data
    ) throws {
        _ = try validate(
            node: node, endpoint: endpoint, bundle: bundle, policy: policy, challenge: challenge,
            now: UInt64(Date().timeIntervalSince1970 * 1000), roots: production)
    }

    static func validate(
        node raw: Data, endpoint: Data, bundle: Bundle, policy: Policy, challenge: Data,
        now: UInt64, roots: [UInt64: [String]]
    ) throws -> (DiversifiedStealth.Address, Data) {
        let n = Data(raw)
        let p = policy.platform
        guard let pins = roots[p], n.count == SpliffConstants.keeperNodeLen,
            n.prefix(8) == Data("SPLFKPR1".utf8), C.readLE64(n, at: 216) == 1,
            C.readLE64(n, at: 72) >= SpliffConstants.minKeeperBondDregg, C.readLE64(n, at: 80) > 0,
            C.readLE64(n, at: 96) == p, n[104..<152] == policy.image,
            policy.image.contains(where: { $0 != 0 }),
            !endpoint.isEmpty, endpoint.count <= 4096, n[184..<216] == C.sha256(endpoint),
            challenge.count == 32, challenge != C.zero32, bundle.quote.count <= 65536,
            bundle.certificates.count == (p == 1 ? 3 : 0),
            let addr = DiversifiedStealth.Address.parse(Data(bundle.address))
        else { throw TeeError.registry }
        let binding = C.sha256Tagged(
            SpliffConstants.tagTeeAttest, C.le64(p), policy.image, bundle.address)
        guard binding == n[152..<184] else { throw TeeError.registry }
        let report = binding + challenge
        let b = Data(bundle.quote)
        switch p {
        case 1: try snp(b, bundle.certificates, report, policy, now, pins)
        case 2: try nitro(b, report: report, policy: policy, now: now, pins: pins)
        case 3: try tdx(b, report, policy, now, pins)
        default: throw TeeError.policy
        }
        return (addr, binding)
    }

    private static func snp(
        _ b: Data, _ chain: [Data], _ report: Data, _ policy: Policy, _ now: UInt64, _ pins: [String]
    ) throws {
        guard b.count == 1184, C.readLE32(b, at: 0) >= 2, C.readLE64(b, at: 8) & 0xc0000 == 0,
            C.readLE32(b, at: 48) == 0, C.readLE32(b, at: 52) == 1, b[72] & 28 == 0,
            b[80..<144] == report, b[144..<192] == policy.image, policy.floor.count == 4,
            b[720..<744].allSatisfy({ $0 == 0 }), b[792...].allSatisfy({ $0 == 0 })
        else { throw TeeError.policy }
        let leaf = try TeeCertificate.chain(chain, pins: pins, now: now)
        let amd = "2b060104019c7801"
        guard let chip = leaf.extensions[amd + "04"], chip == b[416..<480],
            chip.contains(where: { $0 != 0 })
        else { throw TeeError.policy }
        for (i, k) in [0, 1, 6, 7].enumerated() {
            let n = b[384 + k]
            let oid = amd + "030" + String([1, 2, 3, 8][i])
            guard n >= policy.floor[i], b[56 + k] >= policy.floor[i],
                leaf.extensions[oid] == (n < 128 ? Data([2, 1, n]) : Data([2, 2, 0, n]))
            else { throw TeeError.policy }
        }
        try leaf.verify384(b.prefix(672), Data(b[672..<720].reversed()) + Data(b[744..<792].reversed()))
    }

    private static func pckPath(_ bytes: Data) throws -> [Data] {
        guard var text = String(data: bytes, encoding: .utf8) else { throw TeeError.certificate }
        if text.last == "\0" { text.removeLast() }
        let start = "-----BEGIN CERTIFICATE-----"
        let end = "-----END CERTIFICATE-----"
        var path = [Data]()
        for _ in 0..<3 {
            text = text.trimmingCharacters(in: .whitespacesAndNewlines)
            guard text.hasPrefix(start), let marker = text.range(of: end) else {
                throw TeeError.certificate
            }
            let body = text[..<marker.lowerBound].dropFirst(start.count).filter { !$0.isWhitespace }
            guard let cert = Data(base64Encoded: String(body)) else { throw TeeError.certificate }
            path.append(cert)
            text = String(text[marker.upperBound...])
        }
        guard text.allSatisfy({ $0.isWhitespace }) else { throw TeeError.certificate }
        return path
    }

    private static func tdx(
        _ b: Data, _ report: Data, _ policy: Policy, _ now: UInt64, _ pins: [String]
    ) throws {
        func short(_ d: Data, _ i: Int) -> Int { Int(d[i]) + 256 * Int(d[i + 1]) }
        guard b.count > 1226, short(b, 0) == 4, short(b, 2) == 2, C.readLE32(b, at: 4) == 129,
            C.hexEncode(b[12..<28]) == "939a7233f79c4ca9940a0db3957f0607",
            policy.floor.count == 16, zip(b[48..<64], policy.floor).allSatisfy({ $0 >= $1 }),
            C.readLE64(b, at: 168) & 0x1000_0001 == 0x1000_0000, b[184..<232] == policy.image,
            b[568..<632] == report,
            C.readLE32(b, at: 632) == b.count - 636, short(b, 764) == 6,
            C.readLE32(b, at: 766) == b.count - 770
        else { throw TeeError.policy }
        let qe = b.subdata(in: 770..<1154)
        let key = b.subdata(in: 700..<764)
        let end = 1220 + short(b, 1218)
        guard end + 6 < b.count, short(b, end) == 5, C.readLE32(b, at: end + 2) == b.count - end - 6,
            C.readLE32(qe, at: 16) == 0, C.readLE64(qe, at: 48) & ~UInt64(4) == 17,
            C.hexEncode(qe[128..<160])
                == "dc9e2a7c6f948f17474e34a7fc43ed030f7c1563f1babddf6340c82e0e54a8c5",
            short(qe, 256) == 2, short(qe, 258) >= 4, qe[320..<352] == C.sha256(key, b[1220..<end]),
            qe[352...] == C.zero32
        else { throw TeeError.policy }
        let leaf = try TeeCertificate.chain(pckPath(b[(end + 6)...]), pins: pins, now: now)
        guard leaf.extensions["2a864886f84d010d01"] != nil else { throw TeeError.certificate }
        let pck = try P256.Signing.PublicKey(derRepresentation: leaf.spki)
        let att = try P256.Signing.PublicKey(rawRepresentation: key)
        guard
            try pck.isValidSignature(
                P256.Signing.ECDSASignature(rawRepresentation: b[1154..<1218]), for: qe),
            try att.isValidSignature(
                P256.Signing.ECDSASignature(rawRepresentation: b[636..<700]), for: b.prefix(632))
        else {
            throw TeeError.signature
        }
    }
}
