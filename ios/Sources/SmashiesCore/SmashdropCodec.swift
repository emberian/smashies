// SPDX-License-Identifier: AGPL-3.0-only
// Compact `.smashdrop` URL / AirDrop / iMessage / NFC NDEF payload codec.
//
// Binary frame layout:
//   [0..<4]   Magic ASCII "SMDR"
//   [4]       Version = 1
//   [5]       PayloadKind (1 = StealthAddress 2096 B, 2 = StealthDelivery 3088 B + optional 48 B memo,
//                          3 = AgentCovenantGrant 96 B spec + 32 B boundOwnerPk,
//                          4 = MiniSmashiePolicy 185 B + 32 B commit,
//                          5 = Cash Drop (asset, amount, 32 B bearer ticket, optional memo))
//   [6..<8]   Flags (u16 LE; bit 0 = hasInboxMemo48)
//   [8..<12]  BodyLength (u32 LE)
//   [12..<12+len] Body bytes
//   [12+len..<20+len] 8-byte truncated SHA-256 integrity tag over header + body

import CryptoKit
import Foundation
import SmashiesMetal

public enum SmashdropError: Error, LocalizedError, Sendable {
    case invalidMagicOrVersion
    case invalidLength
    case checksumMismatch
    case unsupportedKind(UInt8)
    case invalidURL
    case invalidBase64URL
    case invalidNDEFRecord
    case invalidDelivery
    case invalidMemo

    public var errorDescription: String? {
        switch self {
        case .invalidMagicOrVersion: return "Invalid .smashdrop header magic or version"
        case .invalidLength: return "Truncated or malformed .smashdrop payload"
        case .checksumMismatch: return ".smashdrop SHA-256 integrity check failed"
        case .unsupportedKind(let k): return "Unsupported .smashdrop payload kind \(k)"
        case .invalidURL: return "Invalid Smashies drop URL"
        case .invalidBase64URL: return "Malformed base64url payload"
        case .invalidDelivery: return "This delivery could not be opened with the local viewing key."
        case .invalidMemo: return "The memo needs the matching 128-byte inbox context."
        case .invalidNDEFRecord: return "Invalid NFC NDEF record encoding"
        }
    }
}

public enum SmashdropPayload: Sendable, Equatable {
    case stealthAddress(DiversifiedStealth.Address)
    case stealthDelivery(ciphertext: DiversifiedStealth.Ciphertext, inboxMemo48: Data?)
    case cashDrop(asset: DragonAsset, amount: UInt64, ticket: Data, inboxMemo48: Data?)
    case agentCovenant(spec: Covenant.Spec, boundOwnerPk: Data)
    case miniSmashiePolicy(policyBytes185: Data, policyCommit32: Data)

    public var kindCode: UInt8 {
        switch self {
        case .stealthAddress: return 1
        case .stealthDelivery: return 2
        case .cashDrop: return 5
        case .agentCovenant: return 3
        case .miniSmashiePolicy: return 4
        }
    }

    public var displayTitle: String {
        switch self {
        case .stealthAddress: return "Post-Quantum Stealth Address"
        case .stealthDelivery: return "Private delivery"
        case .cashDrop: return "Cash Drop"
        case .agentCovenant: return "Offline Agent Grant"
        case .miniSmashiePolicy: return "MiniSmashie Order Policy"
        }
    }
}

public enum SmashdropCodec {
    public static let magic = Data("SMDR".utf8)
    public static let version: UInt8 = 1
    public static let urlPrefix = "smashies://drop?data="
    public static let mimeType = "application/vnd.smashies.drop"
    public static let fileExtension = "smashdrop"

    /// Encodes a `.smashdrop` binary frame suitable for AirDrop, Messages attachments, or NFC MIME records.
    public static func encodeBinary(_ payload: SmashdropPayload) -> Data {
        var flags: UInt16 = 0
        var body = Data()

        switch payload {
        case .stealthAddress(let addr):
            body = addr.bytes
        case .stealthDelivery(let ct, let memo):
            body.append(ct.bytes)
            if let memo, memo.count == SpliffConstants.inboxEnvelopeBytes {
                flags |= 1
                body.append(memo)
            }
        case .cashDrop(let asset, let amount, let ticket, let memo):
            body.append(asset.rawValue)
            body.append(SmashiesCrypto.le64(amount))
            body.append(ticket)
            if let memo {
                flags = 1
                body.append(memo)
            }
        case .agentCovenant(let spec, let boundOwnerPk):
            precondition(boundOwnerPk.count == 32)
            body.append(spec.encode())
            body.append(boundOwnerPk)
        case .miniSmashiePolicy(let policyBytes185, let policyCommit32):
            precondition(policyBytes185.count == 185 && policyCommit32.count == 32)
            body.append(policyBytes185)
            body.append(policyCommit32)
        }

        var frame = Data(capacity: 12 + body.count + 8)
        frame.append(magic)
        frame.append(version)
        frame.append(payload.kindCode)
        var leFlags = flags.littleEndian
        withUnsafeBytes(of: &leFlags) { frame.append(contentsOf: $0) }
        frame.append(SmashiesCrypto.le32(UInt32(body.count)))
        frame.append(body)

        let digest = SmashiesCrypto.sha256(frame)
        frame.append(digest.prefix(8))
        return frame
    }

    public static func decodeBinary(_ data: Data) throws -> SmashdropPayload {
        let data = Data(data)
        guard (20...3156).contains(data.count) else { throw SmashdropError.invalidLength }
        guard data.prefix(4) == magic && data[data.startIndex + 4] == version else {
            throw SmashdropError.invalidMagicOrVersion
        }
        let kind = data[data.startIndex + 5]
        let flags = UInt16(data[data.startIndex + 6]) | (UInt16(data[data.startIndex + 7]) << 8)
        guard flags == 0 || ((kind == 2 || kind == 5) && flags == 1) else { throw SmashdropError.invalidLength }
        let bodyLen = Int(SmashiesCrypto.readLE32(data, at: 8))
        guard data.count == 12 + bodyLen + 8 else { throw SmashdropError.invalidLength }

        let headerAndBody = data.subdata(in: 0..<(12 + bodyLen))
        let tag = data.subdata(in: (12 + bodyLen)..<data.count)
        let expectedTag = SmashiesCrypto.sha256(headerAndBody).prefix(8)
        guard SmashiesCrypto.constantTimeEqual(tag, expectedTag) else {
            throw SmashdropError.checksumMismatch
        }

        let body = data.subdata(in: 12..<(12 + bodyLen))
        switch kind {
        case 1:
            guard let addr = DiversifiedStealth.Address.parse(body) else {
                throw SmashdropError.invalidLength
            }
            return .stealthAddress(addr)
        case 2:
            let hasMemo = (flags & 1) != 0
            let expectedLen = SpliffConstants.stealthCiphertextBytes + (hasMemo ? SpliffConstants.inboxEnvelopeBytes : 0)
            guard body.count == expectedLen else { throw SmashdropError.invalidLength }
            guard let ct = DiversifiedStealth.Ciphertext.parse(body.subdata(in: 0..<SpliffConstants.stealthCiphertextBytes)) else {
                throw SmashdropError.invalidLength
            }
            let memo: Data? = hasMemo ? body.subdata(in: SpliffConstants.stealthCiphertextBytes..<expectedLen) : nil
            return .stealthDelivery(ciphertext: ct, inboxMemo48: memo)
        case 5:
            guard body.count == (flags == 0 ? 41 : 89), let asset = DragonAsset(rawValue: body[0]),
                  asset == .mintA || asset == .mintB else { throw SmashdropError.invalidLength }
            let amount = SmashiesCrypto.readLE64(body, at: 1)
            guard amount > 0 else { throw SmashdropError.invalidDelivery }
            return .cashDrop(asset: asset, amount: amount, ticket: body.subdata(in: 9..<41),
                             inboxMemo48: flags == 0 ? nil : body.subdata(in: 41..<89))
        case 3:
            guard body.count == Covenant.encodedSpecBytes + 32 else {
                throw SmashdropError.invalidLength
            }
            let spec = try Covenant.Spec.decode(body.subdata(in: 0..<Covenant.encodedSpecBytes))
            let ownerPk = body.subdata(in: Covenant.encodedSpecBytes..<(Covenant.encodedSpecBytes + 32))
            return .agentCovenant(spec: spec, boundOwnerPk: ownerPk)
        case 4:
            guard body.count == 185 + 32 else { throw SmashdropError.invalidLength }
            return .miniSmashiePolicy(
                policyBytes185: body.subdata(in: 0..<185),
                policyCommit32: body.subdata(in: 185..<217)
            )
        default:
            throw SmashdropError.unsupportedKind(kind)
        }
    }

    // MARK: - URL-Safe Base64url (`smashies://drop?data=<b64url>`) for iMessage & Universal Links

    public static func encodeURL(_ payload: SmashdropPayload) -> URL {
        let bin = encodeBinary(payload)
        let b64url = base64URLEncode(bin)
        return URL(string: urlPrefix + b64url)!
    }

    // MSMessage.url permits data: URLs up to 5,000 characters.
    public static func messageURL(_ payload: SmashdropPayload) -> URL {
        URL(string: "data:" + mimeType + ";base64," + encodeBinary(payload).base64EncodedString())!
    }

    public static func decodeMessageURL(_ url: URL) throws -> SmashdropPayload {
        let prefix = "data:" + mimeType + ";base64,"
        let str = url.absoluteString
        guard str.utf8.count <= 5000 else { throw SmashdropError.invalidURL }
        guard str.hasPrefix(prefix) else { return try decodeURL(url) }
        let text = String(str.dropFirst(prefix.count))
        guard let frame = Data(base64Encoded: text), frame.base64EncodedString() == text else {
            throw SmashdropError.invalidBase64URL
        }
        return try decodeBinary(frame)
    }

    public static func queryURL(_ payload: SmashdropPayload) -> URL {
        encodeURL(payload)
    }

    public static func decodeURL(_ url: URL) throws -> SmashdropPayload {
        let str = url.absoluteString
        guard str.utf8.count <= 4300 else { throw SmashdropError.invalidURL }
        guard str.hasPrefix(urlPrefix) else { throw SmashdropError.invalidURL }
        let encoded = String(str.dropFirst(urlPrefix.count))
        guard let bin = base64URLDecode(encoded), base64URLEncode(bin) == encoded else {
            throw SmashdropError.invalidBase64URL
        }
        return try decodeBinary(bin)
    }

    public static func importDrop(_ url: URL) throws -> SmashdropPayload {
        if !url.isFileURL { return try decodeURL(url) }
        guard url.pathExtension.lowercased() == fileExtension else { throw SmashdropError.invalidURL }
        let access = url.startAccessingSecurityScopedResource()
        defer { if access { url.stopAccessingSecurityScopedResource() } }
        let handle = try FileHandle(forReadingFrom: url)
        defer { try? handle.close() }
        return try decodeBinary(handle.read(upToCount: 3157) ?? Data())
    }

    public struct Claim: Sendable {
        public let delivery: DiversifiedStealth.OpenedDelivery
        public let memo: Data?
    }

    /// The frame checksum detects transport errors. Claiming requires exact
    /// re-encryption under this recipient's key and authentication of any memo.
    public static func claim(_ payload: SmashdropPayload, key: DiversifiedStealth.ViewingKey,
                             context: Data? = nil) throws -> Claim {
        guard case let .stealthDelivery(ciphertext, envelope) = payload,
              let opened = DiversifiedStealth.open(sk: key, ciphertext: ciphertext) else {
            throw SmashdropError.invalidDelivery
        }
        if let envelope {
            guard let context, let memo = InboxMemo.open(deliveryKey32: opened.secret32,
                context128: context, envelope48: envelope) else { throw SmashdropError.invalidMemo }
            return Claim(delivery: opened, memo: memo)
        }
        return Claim(delivery: opened, memo: nil)
    }

    // MARK: - NFC Forum NDEF MIME Media Record (TNF = 0x02)

    /// Encodes a single-record NDEF message (MB=1, ME=1, TNF=0x02 MIME `application/vnd.smashies.drop`).
    /// Payload lengths up to 255 bytes occupy one byte (SR=1), larger lengths four (SR=0).
    public static func encodeNDEFMessage(_ payload: SmashdropPayload) -> Data {
        let body = encodeBinary(payload)
        let typeBytes = Data(mimeType.utf8)
        let isShort = body.count <= 255
        // MB=1 (0x80), ME=1 (0x40), CF=0, SR=(isShort ? 0x10 : 0), IL=0, TNF=0x02 (Media-type)
        let headerByte: UInt8 = 0x80 | 0x40 | (isShort ? 0x10 : 0x00) | 0x02
        var ndef = Data(capacity: 6 + typeBytes.count + body.count)
        ndef.append(headerByte)
        ndef.append(UInt8(typeBytes.count))
        if isShort {
            ndef.append(UInt8(body.count))
        } else {
            var beLen = UInt32(body.count).bigEndian
            withUnsafeBytes(of: &beLen) { ndef.append(contentsOf: $0) }
        }
        ndef.append(typeBytes)
        ndef.append(body)
        return ndef
    }

    public static func decodeNDEFMessage(_ ndef: Data) throws -> SmashdropPayload {
        guard ndef.count >= 4 else { throw SmashdropError.invalidNDEFRecord }
        let header = ndef[ndef.startIndex]
        let tnf = header & 0x07
        let isShort = (header & 0x10) != 0
        let hasId = (header & 0x08) != 0
        guard tnf == 0x02 && !hasId else { throw SmashdropError.invalidNDEFRecord }

        let typeLen = Int(ndef[ndef.startIndex + 1])
        let payloadLen: Int
        let cursor: Int
        if isShort {
            payloadLen = Int(ndef[ndef.startIndex + 2])
            cursor = 3
        } else {
            guard ndef.count >= 6 else { throw SmashdropError.invalidNDEFRecord }
            let b0 = UInt32(ndef[ndef.startIndex + 2]) << 24
            let b1 = UInt32(ndef[ndef.startIndex + 3]) << 16
            let b2 = UInt32(ndef[ndef.startIndex + 4]) << 8
            let b3 = UInt32(ndef[ndef.startIndex + 5])
            payloadLen = Int(b0 | b1 | b2 | b3)
            cursor = 6
        }

        guard ndef.count == cursor + typeLen + payloadLen else {
            throw SmashdropError.invalidNDEFRecord
        }
        let mime = String(decoding: ndef.subdata(in: cursor..<(cursor + typeLen)), as: UTF8.self)
        guard mime == mimeType else { throw SmashdropError.invalidNDEFRecord }
        let body = ndef.subdata(in: (cursor + typeLen)..<ndef.count)
        return try decodeBinary(body)
    }

    // MARK: - Base64URL Helpers

    public static func base64URLEncode(_ data: Data) -> String {
        data.base64EncodedString()
            .replacingOccurrences(of: "+", with: "-")
            .replacingOccurrences(of: "/", with: "_")
            .replacingOccurrences(of: "=", with: "")
    }

    public static func base64URLDecode(_ text: String) -> Data? {
        var s = text
            .replacingOccurrences(of: "-", with: "+")
            .replacingOccurrences(of: "_", with: "/")
        let rem = s.count % 4
        if rem == 1 { return nil }
        if rem > 0 { s.append(String(repeating: "=", count: 4 - rem)) }
        return Data(base64Encoded: s)
    }
}
