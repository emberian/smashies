import CryptoKit
// SPDX-License-Identifier: AGPL-3.0-only
import Foundation
import Security

// Only short definite-length DER values are needed by these paths.
struct TeeReader {
    let data: Data
    var pos = 0
    var done: Bool { pos == data.count }
    var peek: UInt8? { done ? nil : data[pos] }

    init(_ input: Data) { data = Data(input) }
    mutating func take(_ n: Int) throws -> Data {
        guard n >= 0, n <= data.count - pos else { throw TeeError.malformed }
        defer { pos += n }
        return data.subdata(in: pos..<(pos + n))
    }
    mutating func byte() throws -> UInt8 {
        guard let b = peek else { throw TeeError.malformed }
        pos += 1
        return b
    }
    mutating func der(_ tag: UInt8, raw: Bool = false) throws -> Data {
        let start = pos
        guard try byte() == tag else { throw TeeError.certificate }
        var n = Int(try byte())
        if n >= 128 {
            let w = n - 128
            guard (1...2).contains(w), peek != 0 else { throw TeeError.certificate }
            n = try take(w).reduce(0) { $0 * 256 + Int($1) }
            guard n >= 128 else { throw TeeError.certificate }
        }
        let value = try take(n)
        return raw ? data.subdata(in: start..<pos) : value
    }
    static func sequence(_ b: Data) throws -> TeeReader {
        var outer = TeeReader(b)
        let seq = try outer.der(48)
        guard outer.done else { throw TeeError.certificate }
        return TeeReader(seq)
    }
    mutating func date() throws -> UInt64 {
        guard let tag = peek, tag == 23 || tag == 24 else { throw TeeError.certificate }
        let bytes = try der(tag)
        guard bytes.count == (tag == 23 ? 13 : 15), bytes.last == 90,
            bytes.dropLast().allSatisfy({ (48...57).contains($0) })
        else { throw TeeError.certificate }
        var s = String(decoding: bytes, as: UTF8.self)
        if tag == 23 { s = (s.prefix(2) < "50" ? "20" : "19") + s }
        let fmt = DateFormatter()
        fmt.locale = Locale(identifier: "en_US_POSIX")
        fmt.timeZone = TimeZone(secondsFromGMT: 0)
        fmt.dateFormat = "yyyyMMddHHmmss'Z'"
        guard let d = fmt.date(from: s), fmt.string(from: d) == s else { throw TeeError.certificate }
        return UInt64(max(0, d.timeIntervalSince1970 * 1000))
    }
}

struct TeeCertificate {
    private typealias C = SmashiesCrypto
    let message, signature, issuer, subject, spki: Data
    let algorithm: String
    let extensions: [String: Data]

    private init(_ der: Data, depth: Int, now: UInt64) throws {
        guard der.count <= 8192 else { throw TeeError.certificate }
        var outer = try TeeReader.sequence(der)
        message = try outer.der(48, raw: true)
        algorithm = C.hexEncode(try outer.der(48, raw: true))
        let bits = try outer.der(3)
        guard outer.done, bits.first == 0 else { throw TeeError.certificate }
        signature = Data(bits.dropFirst())
        var cert = try TeeReader.sequence(message)
        guard try cert.der(160) == Data([2, 1, 2]) else { throw TeeError.certificate }
        let serial = try cert.der(2)
        guard let first = serial.first, first < 128,
            C.hexEncode(try cert.der(48, raw: true)) == algorithm
        else { throw TeeError.certificate }
        issuer = try cert.der(48, raw: true)
        var validity = TeeReader(try cert.der(48))
        guard try validity.date() <= now, try validity.date() >= now, validity.done else {
            throw TeeError.expired
        }
        subject = try cert.der(48, raw: true)
        spki = try cert.der(48, raw: true)
        var fields = [String: Data]()
        if !cert.done {
            var list = try TeeReader.sequence(cert.der(163))
            while !list.done {
                var e = TeeReader(try list.der(48))
                let oid = C.hexEncode(try e.der(6))
                guard fields[oid] == nil else { throw TeeError.certificate }
                if e.peek == 1 {
                    guard try e.der(1) == Data([255]), ["551d13", "551d0f"].contains(oid) else {
                        throw TeeError.certificate
                    }
                }
                fields[oid] = try e.der(4)
                guard e.done else { throw TeeError.certificate }
            }
        }
        guard cert.done else { throw TeeError.certificate }
        var ca = false
        if let ext = fields["551d13"] {
            var basic = try TeeReader.sequence(ext)
            if !basic.done {
                guard try basic.der(1) == Data([255]) else { throw TeeError.certificate }
                ca = true
                if !basic.done {
                    let n = try basic.der(2)
                    guard n.count == 1, n[0] < 128, depth - 1 <= Int(n[0]) else { throw TeeError.certificate }
                }
                guard basic.done else { throw TeeError.certificate }
            }
        }
        guard ca == (depth > 0) else { throw TeeError.certificate }
        if let usage = fields["551d0f"] {
            var reader = TeeReader(usage)
            let flags = try reader.der(3)
            guard reader.done, flags.count >= 2, flags[0] < 8,
                ca ? flags[1] & 4 != 0 : flags[1] & 132 == 128
            else { throw TeeError.certificate }
        }
        extensions = fields
    }

    private func verify(under parent: Self) throws {
        guard issuer == parent.subject else { throw TeeError.certificate }
        let ok: Bool
        switch algorithm {
        case "300a06082a8648ce3d040302":
            let key = try P256.Signing.PublicKey(derRepresentation: parent.spki)
            ok = try key.isValidSignature(
                P256.Signing.ECDSASignature(derRepresentation: signature), for: message)
        case "300a06082a8648ce3d040303":
            let key = try P384.Signing.PublicKey(derRepresentation: parent.spki)
            ok = try key.isValidSignature(
                P384.Signing.ECDSASignature(derRepresentation: signature), for: message)
        default:
            // Apple Security supplies RSA-PSS for the AMD endorsement CAs.
            let params =
                "a00f300d06096086480165030402020500a11c301a06092a864886f70d010108300d06096086480165030402020500a203020130"
            guard
                algorithm == "304606092a864886f70d01010a3039" + params + "a303020101"
                    || algorithm == "304106092a864886f70d01010a3034" + params
            else { throw TeeError.certificate }
            var keyInfo = try TeeReader.sequence(parent.spki)
            guard C.hexEncode(try keyInfo.der(48)) == "06092a864886f70d0101010500" else {
                throw TeeError.certificate
            }
            let bits = try keyInfo.der(3)
            let attrs =
                [kSecAttrKeyType: kSecAttrKeyTypeRSA, kSecAttrKeyClass: kSecAttrKeyClassPublic]
                as CFDictionary
            guard bits.first == 0, keyInfo.done,
                let key = SecKeyCreateWithData(Data(bits.dropFirst()) as CFData, attrs, nil),
                SecKeyGetBlockSize(key) >= 384
            else { throw TeeError.certificate }
            ok = SecKeyVerifySignature(
                key, .rsaSignatureMessagePSSSHA384, message as CFData, signature as CFData, nil)
        }
        guard ok else { throw TeeError.signature }
    }

    static func chain(_ ders: [Data], pins: [String], now: UInt64) throws -> Self {
        guard (2...8).contains(ders.count) else { throw TeeError.certificate }
        let path = try ders.enumerated().map { try Self($0.element, depth: $0.offset, now: now) }
        guard let root = path.last, pins.contains(C.hexEncode(C.sha256(root.spki))),
            Set(path.map(\.spki)).count == path.count
        else { throw TeeError.certificate }
        for (i, cert) in path.enumerated() { try cert.verify(under: path[min(i + 1, path.count - 1)]) }
        return path[0]
    }
    func verify384(_ msg: Data, _ sig: Data) throws {
        let key = try P384.Signing.PublicKey(derRepresentation: spki)
        guard try key.isValidSignature(P384.Signing.ECDSASignature(rawRepresentation: sig), for: msg)
        else { throw TeeError.signature }
    }
}
