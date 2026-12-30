// SPDX-License-Identifier: AGPL-3.0-only
import Compression
import Foundation

/// A pin covers the entire indexed program. It does not attest to venue policy.
@available(iOS 18, macOS 15, *)
public enum SmshProgram {
    public static func digest(_ program: Data) throws -> Data {
        _ = try parse(Array(program))
        return H.sha256(program)
    }

    fileprivate static func parse(_ bytes: [UInt8]) throws -> ([Int], [UInt16], [Int8]) {
        let start = 8 + 4 * (C.spliffM + 1)
        try requireProof(bytes.count >= start + C.spliffM, "short program")
        func half(_ i: Int) -> Int { Int(bytes[i]) | Int(bytes[i + 1]) << 8 }
        func offset(_ row: Int) -> Int { half(8 + row * 4) | half(10 + row * 4) << 16 }
        try requireProof(bytes.starts(with: "SMSH".utf8) && half(4) == 0
            && half(6) == C.spliffM && offset(0) == start && offset(C.spliffM) == bytes.count,
            "invalid program header or index")
        var offsets = [0]
        var edges: [UInt16] = []
        var coefficients: [Int8] = []
        var pos = start
        for i in 0..<C.spliffM {
            try requireProof(pos < bytes.count, "missing row")
            let count = Int(bytes[pos])
            try requireProof(pos + 1 + count * 3 == offset(i + 1) && offset(i + 1) <= bytes.count,
                "invalid row boundary")
            pos += 1
            var weight = 0
            for _ in 0..<count {
                let wire = half(pos)
                let scale = Int8(bitPattern: bytes[pos + 2])
                weight += abs(Int(scale))
                try requireProof((wire == 65535 || wire < C.spliffM + i) && weight <= C.maxConeL1, "cone edge")
                try requireProof(scale == 1 || scale == -1 || scale == -2 || scale == -4, "coefficient")
                edges.append(UInt16(wire))
                coefficients.append(scale)
                pos += 3
            }
            offsets.append(edges.count)
        }
        return (offsets, edges, coefficients)
    }
}

@available(iOS 18, macOS 15, *)
public struct ConeEvaluator: Sendable {
    private static let cached = Result { try ConeEvaluator() }
    public static func load() throws -> ConeEvaluator { try cached.get() }

    private let rows: [Int]
    private let wires: [UInt16]
    private let scales: [Int8]
    private let ports: [Int]
    let cuts: [UInt128]

    private init() throws {
        guard let url = Bundle.module.url(forResource: "program", withExtension: "deflate") else {
            throw ProverError.invalid("missing parameters")
        }
        let packed = try Data(contentsOf: url)
        var bytes = [UInt8](repeating: 0, count: 521197)
        let size = packed.withUnsafeBytes {
            compression_decode_buffer(
                &bytes, 521197, $0.bindMemory(to: UInt8.self).baseAddress!,
                packed.count, nil, COMPRESSION_ZLIB)
        }
        bytes.removeLast()
        try requireProof(
            size == bytes.count
                && H.hexEncode(H.sha256(Data(bytes)))
                    == "066197aca7a0456c5c4db73e678ccbddcde18b7dc90538690302e5b287ae7e66",
            "parameter digest")
        var pos = 515782
        (rows, wires, scales) = try SmshProgram.parse(Array(bytes.prefix(pos)))
        func half(_ i: Int) -> Int { Int(bytes[i]) | Int(bytes[i + 1]) << 8 }
        // Digest, product, selected bit, nine 66-bit sums, then the finite CDT cuts.
        ports = (0..<(256 + 80 + 1 + 594)).map { half(pos + 2 * $0) }
        pos += 2 * ports.count
        cuts = bytes.withUnsafeBytes { raw in
            stride(from: pos, to: size, by: 16).map {
                UInt128(littleEndian: raw.loadUnaligned(fromByteOffset: $0, as: UInt128.self))
            }
        }
    }

    public struct Trace: Sendable {
        public let active, scheduled: Int
        public let w, v: [UInt128]
    }

    public func buildTrace(statement s: SpliffStatement, witness: Witness) throws -> Trace {
        let schedule = try witness.schedule(s)
        var w = [UInt128](repeating: 0, count: C.spliffM)
        var v = w
        func put(_ start: Int, _ width: Int, _ x: UInt128, _ mask: UInt128) {
            for i in 0..<width {
                w[start + i] |= (0 &- UInt128((x >> i) & 1)) & mask
            }
        }
        var states: [[UInt32]] = []
        for msg in schedule.messages {
            var block = msg
            block.append(128)
            block += Data(count: (119 - msg.count % 64) % 64)
            block += H.le64(UInt64(msg.count * 8).byteSwapped)
            var state = SHACompression.initial
            for offset in stride(from: 0, to: block.count, by: 64) {
                let mask = UInt128(1) << states.count
                let words = (0..<16).map { H.readLE32(block, at: offset + 4 * $0).byteSwapped }
                for (i, x) in (state + words).enumerated() { put(32 * i, 32, UInt128(x), mask) }
                state = SHACompression.next(state, words)
                states.append(state)
            }
            let digest = H.sha256(msg)
            for i in 0..<8 {
                try requireProof(state[i] == H.readLE32(digest, at: i * 4).byteSwapped, "SHA chaining")
            }
        }
        let active = states.count
        let scheduled = active + schedule.reserved
        try requireProof(scheduled <= C.spliffK, "compression schedule")
        let one = UInt128.max >> (UInt128.bitWidth - active)
        put(29840, 8, UInt128(s.regime), one)
        // The base table fills every column without a dedicated override.
        let overrides = (UInt128(1) << schedule.tables.count) - 2
        for (i, table) in schedule.tables.enumerated() {
            let mask = i == 0 ? one & ~overrides : (1 << i)
            for j in 0..<32 { put(29848 + 8 * j, 8, UInt128(table[j]), mask) }
        }
        for (i, (x, y)) in schedule.sums.enumerated() {
            put(30869 + 198 * i, 66, x, one)
            put(30935 + 198 * i, 66, y, one)
        }
        var products: [UInt128] = []
        for k in 0..<scheduled {
            let (x, y) = schedule.products[k / 4]
            let shift = 16 * (k % 4)
            let acc = ((x % (1 << shift)) * y) >> shift
            let mask = one & (1 << k)
            put(27648, 16, x >> shift, mask)
            put(27664, 64, y, mask)
            put(27728, 64, acc, mask)
            products.append((acc + ((x >> shift) & 65535) * y) * UInt128(mask >> k))
        }
        // Three words hold parity and the two carries. Every operation
        // covers 128 columns. Complemented inputs borrow across the words.
        for i in w.indices {
            let start = rows[i]
            let end = rows[i + 1]
            if start == end {
                v[i] = w[i]
                continue
            }
            let wide = scales[start] == -4
            var a: UInt128 = 0
            var b: UInt128 = 0
            var c: UInt128 = 0
            for k in (start + (wide ? 2 : 1))..<end {
                let j = Int(wires[k])
                let x = j == 65535 ? one : j < C.spliffM ? w[j] : v[j - C.spliffM]
                let sign = scales[k] < 0 ? UInt128.max : 0
                let carry = (a ^ sign) & x
                c ^= (b ^ sign) & carry
                b ^= carry
                a ^= x
            }
            if wide {
                w[i - 1] = b
                v[i - 1] = b
            } else {
                try requireProof(c == 0, "carry range")
            }
            w[i] = wide ? c : b
            v[i] = a
        }
        func read(_ col: Int, _ start: Int, _ count: Int) -> UInt128 {
            var value: UInt128 = 0
            for i in 0..<count {
                let j = ports[start + i]
                let word = j < C.spliffM ? w[j] : v[j - C.spliffM]
                value |= UInt128((word >> col) & 1) << i
            }
            return value
        }
        for k in 0..<scheduled {
            try requireProof(read(k, 256, 80) == products[k], "product routing")
            if k < active {
                for i in 0..<8 {
                    try requireProof(read(k, i * 32, 32) == states[k][i], "digest routing")
                }
            }
        }
        for (i, (x, y)) in schedule.sums.enumerated() {
            try requireProof(read(0, 337 + 66 * i, 66) == x + y, "sum routing")
        }
        for (i, table) in schedule.tables.enumerated() {
            try requireProof(read(i, 336, 1) == table.bit(s.regime), "lookup routing")
        }
        return Trace(active: active, scheduled: scheduled, w: w, v: v)
    }

    func routes(_ tr: Trace, _ challenge: Fp3) -> [Fp3] {
        var result = [Fp3](repeating: .zero, count: C.spliffK)
        for i in 0..<256 {
            let word = tr.v[ports[i] - C.spliffM]
            for k in 0..<tr.scheduled {
                result[k] = result[k] * challenge + Fp3(a: UInt64((word >> k) & 1), b: 0, c: 0)
            }
        }
        return result
    }

    func evaluate(_ w: [Int], one: Int) -> [Int] {
        var v = [Int](repeating: 0, count: C.spliffM)
        for i in w.indices {
            var x = rows[i] == rows[i + 1] ? w[i] : 0
            for k in rows[i]..<rows[i + 1] {
                let j = Int(wires[k])
                x += Int(scales[k]) * (j == 65535 ? one : j < C.spliffM ? w[j] : v[j - C.spliffM])
            }
            v[i] = x
        }
        return v
    }

    func adjoint(_ challenges: [Fp3]) -> ([Fp3], Fp3) {
        var v = [Fp3.one]
        var bias = Fp3.zero
        for r in challenges {
            let n = v.count
            for i in 0..<n {
                let t = v[i] * r
                v[i] = v[i] - t
                v.append(t)
            }
        }
        var w = [Fp3](repeating: .zero, count: C.spliffM)
        for i in v.indices.reversed() {
            let r = v[i]
            if rows[i] == rows[i + 1] { w[i] = w[i] + r }
            for k in rows[i]..<rows[i + 1] {
                let j = Int(wires[k])
                let t = r.scaled(Int(scales[k]))
                if j == 65535 {
                    bias = bias + t
                } else if j < C.spliffM {
                    w[j] = w[j] + t
                } else {
                    v[j - C.spliffM] = v[j - C.spliffM] + t
                }
            }
        }
        return (w, bias)
    }
}

// Materialize the intermediate SHA-256 states required by the cone.
private enum SHACompression {
    static let initial: [UInt32] = [
        0x6a09_e667, 0xbb67_ae85, 0x3c6e_f372, 0xa54f_f53a, 0x510e_527f, 0x9b05_688c, 0x1f83_d9ab, 0x5be0_cd19,
    ]
    static let constants: [UInt32] = [
        0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5, 0x3956_c25b, 0x59f1_11f1, 0x923f_82a4, 0xab1c_5ed5,
        0xd807_aa98, 0x1283_5b01, 0x2431_85be, 0x550c_7dc3, 0x72be_5d74, 0x80de_b1fe, 0x9bdc_06a7, 0xc19b_f174,
        0xe49b_69c1, 0xefbe_4786, 0x0fc1_9dc6, 0x240c_a1cc, 0x2de9_2c6f, 0x4a74_84aa, 0x5cb0_a9dc, 0x76f9_88da,
        0x983e_5152, 0xa831_c66d, 0xb003_27c8, 0xbf59_7fc7, 0xc6e0_0bf3, 0xd5a7_9147, 0x06ca_6351, 0x1429_2967,
        0x27b7_0a85, 0x2e1b_2138, 0x4d2c_6dfc, 0x5338_0d13, 0x650a_7354, 0x766a_0abb, 0x81c2_c92e, 0x9272_2c85,
        0xa2bf_e8a1, 0xa81a_664b, 0xc24b_8b70, 0xc76c_51a3, 0xd192_e819, 0xd699_0624, 0xf40e_3585, 0x106a_a070,
        0x19a4_c116, 0x1e37_6c08, 0x2748_774c, 0x34b0_bcb5, 0x391c_0cb3, 0x4ed8_aa4a, 0x5b9c_ca4f, 0x682e_6ff3,
        0x748f_82ee, 0x78a5_636f, 0x84c8_7814, 0x8cc7_0208, 0x90be_fffa, 0xa450_6ceb, 0xbef9_a3f7, 0xc671_78f2,
    ]

    static func next(_ state: [UInt32], _ words: [UInt32]) -> [UInt32] {
        func rot(_ x: UInt32, _ n: Int) -> UInt32 { (x >> n) | (x << (32 - n)) }
        var w = words
        for i in 16..<64 {
            let x = w[i - 15]
            let y = w[i - 2]
            let s = rot(x, 7) ^ rot(x, 18) ^ (x >> 3)
            let t = rot(y, 17) ^ rot(y, 19) ^ (y >> 10)
            w.append(w[i - 16] &+ s &+ w[i - 7] &+ t)
        }
        var a = state[0]
        var b = state[1]
        var c = state[2]
        var d = state[3]
        var e = state[4]
        var f = state[5]
        var g = state[6]
        var h = state[7]
        for i in 0..<64 {
            let t = h &+ (rot(e, 6) ^ rot(e, 11) ^ rot(e, 25)) &+ ((e & f) ^ (~e & g)) &+ constants[i] &+ w[i]
            let u = (rot(a, 2) ^ rot(a, 13) ^ rot(a, 22)) &+ ((a & b) ^ (a & c) ^ (b & c))
            (a, b, c, d, e, f, g, h) = (t &+ u, a, b, c, d &+ t, e, f, g)
        }
        return zip(state, [a, b, c, d, e, f, g, h]).map { $0 &+ $1 }
    }
}
