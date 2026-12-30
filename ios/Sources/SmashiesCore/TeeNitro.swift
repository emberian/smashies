// SPDX-License-Identifier: AGPL-3.0-only
import Foundation

private enum Key: Hashable {
    case number(UInt64)
    case text(String)
}
private enum Item {
    case number(UInt64)
    case text(String)
    case bytes(Data)
    case array([Item])
    case map([Key: Item])
    case null
    static func decode(_ data: Data, tagged: Bool = false) throws -> Item {
        var reader = TeeReader(data)
        if tagged, reader.peek == 210 { _ = try reader.byte() }
        let item = try read(&reader, 4)
        guard reader.done else { throw TeeError.malformed }
        return item
    }
    private static func read(_ reader: inout TeeReader, _ fuel: Int) throws -> Item {
        guard fuel > 0 else { throw TeeError.malformed }
        let head = try reader.byte()
        let arg = Int(head & 31)
        guard arg <= 27 else { throw TeeError.malformed }
        var n = UInt64(arg)
        if arg >= 24 {
            let width = 1 << (arg - 24)
            n = try reader.take(width).reduce(UInt64(0)) { $0 << 8 | UInt64($1) }
            guard n >= (width == 1 ? 24 : 1 << (4 * width)) else { throw TeeError.malformed }
        }
        switch head >> 5 {
        case 0: return .number(n)
        case 2, 3:
            guard n <= 65536 else { throw TeeError.malformed }
            let v = try reader.take(Int(n))
            if head >> 5 == 2 { return .bytes(v) }
            guard let s = String(data: v, encoding: .utf8) else { throw TeeError.malformed }
            return .text(s)
        case 4 where n <= 32:
            return .array(try (0..<n).map { _ in try read(&reader, fuel - 1) })
        case 5 where n <= 32:
            var map = [Key: Item]()
            for _ in 0..<n {
                let key: Key
                switch try read(&reader, fuel - 1) {
                case .number(let i): key = .number(i)
                case .text(let s): key = .text(s)
                default: throw TeeError.malformed
                }
                guard map[key] == nil else { throw TeeError.malformed }
                map[key] = try read(&reader, fuel - 1)
            }
            return .map(map)
        case 7 where n == 22: return .null
        default: throw TeeError.malformed
        }
    }
    static func bstr(_ b: Data) throws -> Data {
        let n = b.count
        guard n < 65536 else { throw TeeError.malformed }
        if n < 24 { return Data([UInt8(64 + n)]) + b }
        if n < 256 { return Data([88, UInt8(n)]) + b }
        return Data([89, UInt8(n >> 8), UInt8(n & 255)]) + b
    }
}
extension TeeQuoteVerifier {
    static func nitro(_ b: Data, report: Data, policy: Policy, now: UInt64, pins: [String]) throws {
        guard case .array(let items) = try Item.decode(b, tagged: true), items.count == 4,
            case .bytes(let header) = items[0], header == Data([161, 1, 56, 34]),
            case .map(let headers) = items[1], headers.isEmpty,
            case .bytes(let payload) = items[2], case .bytes(let sig) = items[3], sig.count == 96,
            case .map(let doc) = try Item.decode(payload),
            case .text(let name) = doc[.text("module_id")], !name.isEmpty,
            case .text("SHA384") = doc[.text("digest")],
            case .number(let ts) = doc[.text("timestamp")], ts > 0,
            case .bytes(let data) = doc[.text("user_data")], data == report,
            case .map(let pcrs) = doc[.text("pcrs")],
            case .bytes(let cert) = doc[.text("certificate")],
            case .array(let bundle) = doc[.text("cabundle")]
        else { throw TeeError.malformed }
        guard ts > now ? ts - now <= policy.skewMs : now - ts <= policy.maxAgeMs else {
            throw TeeError.expired
        }
        for (key, item) in pcrs {
            guard case .number(let i) = key, i < 32, case .bytes(let pcr) = item, pcr.count == 48 else {
                throw TeeError.malformed
            }
        }
        for i: UInt64 in 0...2 {
            guard case .bytes(let pcr) = pcrs[.number(i)], pcr.contains(where: { $0 != 0 }),
                i != 0 || pcr == policy.image
            else { throw TeeError.policy }
        }
        var path = [cert]
        for item in bundle.reversed() {
            guard case .bytes(let der) = item else { throw TeeError.certificate }
            path.append(der)
        }
        let leaf = try TeeCertificate.chain(path, pins: pins, now: now)
        var msg = Data([132, 106]) + Data("Signature1".utf8)
        msg += try Item.bstr(header)
        msg.append(64)
        msg += try Item.bstr(payload)
        try leaf.verify384(msg, sig)
    }
}
