// SPDX-License-Identifier: AGPL-3.0-only
import CryptoKit
import Foundation

@available(iOS 18, macOS 15, *)
extension Fp3 {
    static func scalar(_ x: Int128) -> Self {
        let p = Int128(p61)
        return Self(a: UInt64((x % p + p) % p), b: 0, c: 0)
    }

    func scaled(_ x: Int) -> Self {
        let t = Self.scalar(Int128(x)).a
        return Self(a: Self.mul61(a, t), b: Self.mul61(b, t), c: Self.mul61(c, t))
    }

}

extension Fp3 {
    init(challenge: Data) {
        self.init(
            a: challenge.word(0) & Self.p61, b: challenge.word(8) & Self.p61,
            c: challenge.word(16) & Self.p61)
    }

    var bytes: Data { H.le64(a) + H.le64(b) + H.le64(c) }
}

@available(iOS 18, macOS 15, *)
public struct SmashiesProver: Sendable {
    public enum Fixture: String, Sendable {
        case limit, transfer

        public func inputs() throws -> (statement: Data, witness: Data, seed: Data) {
            guard let url = Bundle.module.url(forResource: rawValue, withExtension: "bin") else {
                throw ProverError.invalid("missing public example")
            }
            let data = try Data(contentsOf: url)
            try requireProof(data.count > C.statementBytes, "example size")
            let statement = data.prefix(C.statementBytes)
            return (
                statement, Data(data.dropFirst(C.statementBytes)),
                H.sha256(Data("public test vector".utf8), statement)
            )
        }
    }

    public struct Transcript: Sendable {
        public let statement, proof: Data
        public let proveMs, verifyMs: Double
        public let usedGPU: Bool
        public let active, scheduled, attempts: Int
        public var digest: String { H.hexEncode(H.sha256(proof)) }
    }

    let engine: SmashiesMetalEngine
    public init(engine: SmashiesMetalEngine = SmashiesMetalEngine()) { self.engine = engine }

    public func prove(statement: Data, witness: Data) throws -> Data {
        try measured(statement: statement, witness: witness).proof
    }

    public func prove(statement: SpliffStatement, witness: Witness) throws -> Data {
        try run(statement, witness, Self.entropy()).proof
    }

    public func measured(statement: Data, witness: Data) throws -> Transcript {
        try run(SpliffStatement.decode(statement), Witness(witness), Self.entropy())
    }

    private static func entropy() -> Data {
        SymmetricKey(size: .bits256).withUnsafeBytes { Data($0) }
    }

    /// Explicit entropy is for reproducible compatibility vectors only.
    public static func proveWithSeed(
        statement: Data, witness: Data, seed: Data,
        engine: SmashiesMetalEngine = SmashiesMetalEngine()
    ) throws -> Data {
        try Self(engine: engine).proveWithSeed(statement: statement, witness: witness, seed: seed)
    }

    public func proveWithSeed(statement: Data, witness: Data, seed: Data) throws -> Data {
        try proveWithSeed(statement: SpliffStatement.decode(statement), witness: Witness(witness), seed: seed)
    }

    public func proveWithSeed(statement: SpliffStatement, witness: Witness, seed: Data) throws -> Data {
        try run(statement, witness, seed).proof
    }

    private func run(_ s: SpliffStatement, _ witness: Witness, _ seed: Data) throws -> Transcript {
        let start = DispatchTime.now().uptimeNanoseconds
        try requireProof(seed.count == 32, "seed length")
        let statement = s.encode()
        let cone = try ConeEvaluator.load()
        let tr = try cone.buildTrace(statement: s, witness: witness)
        let masks = (0..<32).map { Fp3(challenge: H.sha256(seed, Data([1]), H.le32(UInt32($0)))) }
        var bank: [Int8] = []
        for mask in masks { appendFp(mask, to: &bank) }
        let packed = columns(tr.w)
        var gpu = true
        let bits = packedWitness(packed)
        let u1 = try columnRoot(bits, (tr.scheduled * C.spliffM + 2) / 3, bank, H.sha256(seed, Data([0])), &gpu)
        var proof = Data(C.proofMagic + [0, 0, 0])
        proof.append(pack(u1, width: C.rootBits))
        let t = H.sha256Tagged(C.tagFsU1, statement, proof)
        let g = gram(columns(tr.v), tr.scheduled)
        let j = Self.stream(t, blocks: 65536)
        let y = try projection(j, packed, tr.scheduled)
        let routes = cone.routes(tr, Fp3(challenge: H.sha256(t, Data([1]))))
        let meta = metadata(g, y, routes)
        let child = try layer(meta, meta.count, H.sha256(seed, Data([6])), &gpu)
        let u2 = try commit(child, H.sha256(seed, Data([7])), &gpu)
        let root = pack(u2, width: C.rootBits)
        proof.append(root)
        let h = H.sha256Tagged(C.tagFsU2, t, root)
        let alpha = PLSArithmetic.randomSmall(seed: Data([C.tagFsAlpha]) + h, count: C.spliffK * C.spliffTau, base: 255)
        let (z, foldedOnGPU) = try autoreleasepool {
            try engine.fold(rows: tr.w, weights: alpha, scheduled: tr.scheduled)
        }
        gpu = gpu && foldedOnGPU
        let first = try rounds(&proof, cone, tr.active, h, z, alpha, g, y, j, masks)
        let pads = (0..<36).map { Fp3(challenge: H.sha256(seed, Data([8]), H.le32(UInt32($0)))) }
        var digits = try foldedDigits(z, y, first, pads)
        let u3 = try columnRoot(digits, digits.count, [], H.sha256(seed, Data([9])), &gpu)
        proof.append(pack(u3, width: C.rootBits))
        try outerRounds(statement, &proof, first, masks, pads)
        let (bridge, targets) = SpliffVerifier.bridge(statement, proof, u1, u2, u3, first.xEnd, first.yEnd)
        digits += meta
        digits += bank
        digits += bits
        let attempts = try openLeaf(statement, &proof, seed, digits, bridge, targets, cone.cuts)
        let built = DispatchTime.now().uptimeNanoseconds
        try SpliffVerifier.verifyOrThrow(statement: statement, proof: proof)
        let end = DispatchTime.now().uptimeNanoseconds
        return Transcript(
            statement: statement, proof: proof, proveMs: Double(built - start) / 1e6,
            verifyMs: Double(end - built) / 1e6, usedGPU: gpu,
            active: tr.active, scheduled: tr.scheduled, attempts: attempts)
    }

    static func stream(_ seed: Data, blocks: Int) -> [UInt64] {
        var words = [UInt64]()
        words.reserveCapacity(4 * blocks)
        var input = Array(seed) + [0, 0, 0, 0]
        for i in 0..<blocks {
            for k in 0..<4 { input[seed.count + k] = UInt8(truncatingIfNeeded: i >> (8 * k)) }
            SHA256.hash(data: input).withUnsafeBytes { bytes in
                for k in 0..<4 {
                    words.append(UInt64(littleEndian: bytes.loadUnaligned(fromByteOffset: k * 8, as: UInt64.self)))
                }
            }
        }
        return words
    }

    func pack(_ values: [UInt32], width: Int) -> Data {
        var out = Data(capacity: values.count * width / 8)
        let mask: UInt64 = (1 << width) - 1
        var acc: UInt64 = 0
        var bits = 0
        for value in values {
            acc |= (UInt64(value) & mask) << bits
            bits += width
            while bits >= 8 {
                out.append(UInt8(truncatingIfNeeded: acc))
                acc >>= 8
                bits -= 8
            }
        }
        return out
    }

    // Transpose each 64x64 tile, with row 0 in the low bit.
    private func columns(_ rows: [UInt128]) -> [UInt64] {
        let strideWords = C.spliffM / 64
        var result = [UInt64](repeating: 0, count: C.spliffK * strideWords)
        var tile = [UInt64](repeating: 0, count: 64)
        for column in stride(from: 0, to: C.spliffK, by: 64) {
            for base in stride(from: 0, to: rows.count, by: 64) {
                for i in tile.indices { tile[i] = UInt64(truncatingIfNeeded: rows[base + i] >> column) }
                var mask: UInt64 = 0xffff_ffff
                var shift = 32
                while shift > 0 {
                    for i in stride(from: 0, to: 64, by: 2 * shift) {
                        for k in i..<(i + shift) {
                            let t = ((tile[k] >> shift) ^ tile[k + shift]) & mask
                            tile[k] ^= t << shift
                            tile[k + shift] ^= t
                        }
                    }
                    shift >>= 1
                    mask ^= mask << shift
                }
                for i in tile.indices { result[strideWords * (column + i) + base / 64] = tile[i] }
            }
        }
        return result
    }

    private func commit(_ data: [Int8], _ seed: Data, _ gpu: inout Bool) throws -> [UInt32] {
        let block = PLSArithmetic.prepareBlock(values: data.map(Int32.init), seed: seed)
        let batch = try autoreleasepool { try engine.blockCommitBatch([block]) }
        gpu = gpu && batch.usedGPU
        return batch.roots[0]
    }

    private func layer(_ data: [Int8], _ used: Int, _ seed: Data, _ gpu: inout Bool) throws -> [Int8] {
        try layer(count: data.count, used: used, seed: seed, gpu: &gpu) { Int32(data[$0]) }
    }

    private func layer(count: Int, used: Int, seed: Data, gpu: inout Bool,
                       digit: (Int) -> Int32) throws -> [Int8] {
        let width = C.blkDataRings * C.ringDeg
        let blockCount = (count + width - 1) / width
        var out: [Int8] = []
        out.reserveCapacity(blockCount * C.nsis * C.pbDigits)
        // Retain every blinding seed and block counter, even for scheduled padding.
        for base in stride(from: 0, to: blockCount, by: 3) {
            let blocks = (base..<min(base + 3, blockCount)).map { i in
                let start = i * width
                let end = min(count, start + width)
                return PLSArithmetic.prepareBlock(
                    values: (start..<end).map(digit),
                    seed: seed + H.le32(UInt32(i)), used: min(width, max(0, used - start)))
            }
            let batch = try autoreleasepool { try engine.blockCommitBatch(blocks) }
            gpu = gpu && batch.usedGPU
            for root in batch.roots {
                for x in root { appendDigits(Int(PLSArithmetic.centered(x)), 8, to: &out) }
            }
        }
        return out
    }

    private func packedWitness(_ packed: [UInt64]) -> [Int8] {
        let bitCount = C.spliffK * C.spliffM
        return stride(from: 0, to: bitCount, by: 3).map { start in
            var digit: Int8 = 0
            for bit in start..<min(start + 3, bitCount) {
                digit = 2 * digit + Int8((packed[bit >> 6] >> (bit & 63)) & 1)
            }
            return digit
        }
    }

    private func columnRoot(
        _ data: [Int8], _ used: Int, _ bank: [Int8], _ seed: Data, _ gpu: inout Bool
    ) throws -> [UInt32] {
        let a = try layer(data, used, seed + Data([0]), &gpu)
        let b = try layer(a, a.count, seed + Data([1]), &gpu)
        let c = try layer(b, b.count, seed + Data([2]), &gpu)
        return try commit(c + bank, seed + Data([3]), &gpu)
    }

    func appendDigits(_ value: Int, _ count: Int, to out: inout [Int8]) {
        var x = value
        for _ in 0..<count {
            let r = (x + 7) % 15
            let d = r + ((r >> 63) & 15) - 7
            out.append(Int8(d))
            x = (x - d) / 15
        }
    }

    private func appendFp(_ x: Fp3, to out: inout [Int8]) {
        for limb in [x.a, x.b, x.c] { appendDigits(Int(limb), 16, to: &out) }
    }

    private func gram(_ v: [UInt64], _ scheduled: Int) -> [Int] {
        var g = [Int](repeating: 0, count: C.spliffK * C.spliffK)
        for i in 0..<scheduled {
            for j in i..<scheduled {
                var dot = 0
                for k in 0..<512 { dot += (v[512 * i + k] & v[512 * j + k]).nonzeroBitCount }
                g[i * C.spliffK + j] = dot
                g[j * C.spliffK + i] = dot
            }
        }
        return g
    }

    private func projection(_ j: [UInt64], _ w: [UInt64], _ scheduled: Int) throws -> [Int] {
        var y = [Int](repeating: 0, count: C.spliffK * C.bin1Rows)
        for i in 0..<scheduled {
            var sq = 0
            for row in 0..<256 {
                var x = 0
                for k in 0..<512 {
                    let bits = w[512 * i + k]
                    let p = 1024 * row + 2 * k
                    x += (j[p] & bits).nonzeroBitCount - (j[p + 1] & bits).nonzeroBitCount
                }
                try requireProof(abs(x) <= 1687, "projection digit")
                sq += x * x
                y[256 * i + row] = x
            }
            try requireProof(sq <= 6552 * 6552, "projection norm")
        }
        return y
    }

    private func metadata(_ g: [Int], _ y: [Int], _ routes: [Fp3]) -> [Int8] {
        var data: [Int8] = []
        data.reserveCapacity(5 * C.spliffK * (C.spliffK + 1) / 2 + 3 * y.count + 48 * routes.count)
        for i in 0..<C.spliffK {
            for j in i..<C.spliffK { appendDigits(g[i * C.spliffK + j], 5, to: &data) }
        }
        for x in y { appendDigits(x, 3, to: &data) }
        for x in routes { appendFp(x, to: &data) }
        return data
    }

    private func combine<T: FixedWidthInteger>(_ z: [T], _ coeff: [Int32]) -> [Int] {
        (0..<(z.count / 14)).map { i in
            var x = 0
            for k in 0..<14 { x += Int(z[14 * i + k]) * Int(coeff[k]) }
            return x
        }
    }

    private func projectionTie(_ j: [UInt64], _ left: [Int], _ y: [Int], _ u: [Int]) throws {
        for r in 0..<256 {
            var sum = 0
            for i in 0..<C.spliffK { sum -= y[256 * i + r] * u[i] }
            for k in 0..<512 {
                let p = 1024 * r + 2 * k
                let a = j[p]
                let b = j[p + 1]
                for f in 0..<64 {
                    sum += left[64 * k + f] * (Int((a >> f) & 1) - Int((b >> f) & 1))
                }
            }
            try requireProof(sum == 0, "projection tie")
        }
    }

    private struct First {
        let xs, ys, rs: [Fp3]
        let correction, xEnd, yEnd, mEnd: Fp3
        let u: [Int]
        let claim: Int128
    }

    private func rounds(
        _ proof: inout Data, _ cone: ConeEvaluator, _ active: Int, _ h: Data,
        _ z: [Int16], _ alpha: [Int32], _ g: [Int], _ y: [Int], _ j: [UInt64],
        _ masks: [Fp3]
    ) throws -> First {
        func draw(_ i: UInt8, _ n: Int) -> [Int32] {
            PLSArithmetic.randomSmall(seed: h + Data([i]), count: n, base: 255)
        }
        let rho = draw(0, 14)
        let sigma = draw(1, 14)
        let lambda = Int(draw(2, 1)[0])
        let left = combine(z, rho)
        let right = combine(z, sigma)
        let u = combine(alpha, rho)
        let v = combine(alpha, sigma)
        try projectionTie(j, left, y, u)
        var claim: Int128 = 0
        var leftOne = 0
        var rightOne = 0
        for i in 0..<C.spliffK {
            let mask = (i - active) >> 63
            leftOne += u[i] & mask
            rightOne += v[i] & mask
            var inner = lambda * g[(C.spliffK + 1) * i]
            for k in 0..<C.spliffK { inner += g[C.spliffK * i + k] * v[k] }
            claim += Int128(inner) * Int128(u[i])
        }
        var xs = cone.evaluate(left, one: leftOne).map { Fp3.scalar(Int128($0)) }
        var ys = cone.evaluate(right, one: rightOne).map { Fp3.scalar(Int128($0 + lambda)) }
        let inputs = (xs, ys)
        var seed = h
        var expected = Fp3.zero
        var correction = Fp3.scalar(-claim)
        var challenges: [Fp3] = []
        for round in 0..<15 {
            let m = masks[2 * round]
            let n = masks[2 * round + 1]
            let half = correction.scaled(1 << 60)
            var a = half - m
            var b = m + m - n
            var c = n
            let size = C.spliffM >> round
            for i in stride(from: 0, to: size, by: 2) {
                let x0 = xs[i]
                let y0 = ys[i]
                let dx = xs[i + 1] - x0
                let dy = ys[i + 1] - y0
                a = a + x0 * y0
                b = b + dx * y0 + x0 * dy
                c = c + dx * dy
                xs[i + 1] = dx
                ys[i + 1] = dy
            }
            try requireProof(a + a + b + c == expected, "sumcheck endpoints")
            let msg = a.bytes + c.bytes
            proof.append(msg)
            seed = H.sha256Tagged(C.tagFsSumcheck, seed, msg)
            let r = Fp3(challenge: seed)
            challenges.append(r)
            expected = a + r * (b + r * c)
            correction = half + m * (r + r - Fp3.one) + n * (r * r - r)
            for i in stride(from: 0, to: size, by: 2) {
                xs[i / 2] = xs[i] + xs[i + 1] * r
                ys[i / 2] = ys[i] + ys[i + 1] * r
            }
        }
        let (weights, bias) = cone.adjoint(challenges)
        var x = bias.scaled(leftOne)
        var y = bias.scaled(rightOne) + Fp3.scalar(Int128(lambda))
        for i in weights.indices {
            x = x + weights[i].scaled(left[i])
            y = y + weights[i].scaled(right[i])
        }
        try requireProof(x == xs[0] && y == ys[0] && x * y + correction == expected, "adjoint terminal")
        let l = x + masks[30]
        let r = y + masks[31]
        proof += l.bytes + r.bytes + (expected - l * r).bytes
        return First(xs: inputs.0, ys: inputs.1, rs: challenges, correction: correction,
                     xEnd: l, yEnd: r, mEnd: expected - l * r, u: u, claim: claim)
    }

    private func foldedDigits(_ z: [Int16], _ y: [Int], _ first: First, _ pads: [Fp3]) throws -> [Int8] {
        var data: [Int8] = []
        data.reserveCapacity(4 * z.count + 3 * 257 + 48 * pads.count)
        for k in 0..<C.spliffTau {
            for i in 0..<C.spliffM {
                let x = Int(z[C.spliffTau * i + k])
                try requireProof(abs(x) <= C.zMax, "folded coefficient")
                appendDigits(x, 4, to: &data)
            }
        }
        func quotient(_ n: Int128, _ p: UInt64) -> Int {
            let d = Int128(p)
            return Int((n - ((n % d + d) % d)) / d)
        }
        for i in 0..<C.bin1Rows {
            var dot = 0
            for k in 0..<C.spliffK { dot += y[k * C.bin1Rows + i] * first.u[k] }
            appendDigits(quotient(Int128(dot), C.pLS64), 3, to: &data)
        }
        appendDigits(quotient(first.claim, C.p61), 3, to: &data)
        for pad in pads { appendFp(pad, to: &data) }
        return data
    }

    private func outerRounds(_ statement: Data, _ proof: inout Data, _ first: First,
                             _ masks: [Fp3], _ pads: [Fp3]) throws {
        var seed = H.sha256Tagged(C.tagFsU3, statement, proof)
        let beta = Fp3(challenge: seed)
        var expected = SpliffVerifier.batch(beta, first.xEnd, first.yEnd, first.mEnd)
        func weights(_ rs: ArraySlice<Fp3>) -> [Fp3] {
            var w = [Fp3.one]
            for t in rs {
                let high = w.map { $0 * t }
                for i in w.indices { w[i] = w[i] - high[i] }
                w += high
            }
            return w
        }
        let count = C.outerRounds
        func pad(_ start: Int) -> [Fp3] {
            var v = [Fp3.zero]
            for i in 0..<count {
                let a = pads[start + i]
                let b = a * first.rs[i]
                v = v.map { $0 - b }
                v += v.map { $0 + a }
            }
            return v
        }
        var x = pad(0), y = pad(count), m = pad(2 * count)
        var w = weights(first.rs.prefix(count))
        let high = weights(first.rs.dropFirst(count))
        let l = masks[30], r = masks[31]
        var f: [Fp3] = []
        for i in w.indices {
            var u = Fp3.zero, v = Fp3.zero
            for j in high.indices {
                u = u + first.xs[j * C.leafScalars + i] * high[j]
                v = v + first.ys[j * C.leafScalars + i] * high[j]
            }
            x[i] = x[i] + u + l
            y[i] = y[i] + v + r
            m[i] = m[i] + first.correction - l * v - r * u - l * r
            f.append(SpliffVerifier.batch(beta, x[i], y[i], m[i]))
        }
        for j in 0..<count {
            let pairs = stride(from: 0, to: C.leafScalars >> j, by: 2)
            var a = Fp3.zero, b = Fp3.zero, c = Fp3.zero
            for i in pairs {
                let du = w[i + 1] - w[i], dv = f[i + 1] - f[i]
                a = a + w[i] * f[i]
                b = b + du * f[i] + w[i] * dv
                c = c + du * dv
            }
            try requireProof(a + a + b + c == expected, "outer endpoint")
            let msg = a.bytes + c.bytes
            proof.append(msg)
            seed = H.sha256Tagged(C.tagFsSumcheck, seed, msg)
            let t = Fp3(challenge: seed)
            expected = a + t * (b + t * c)
            func collapse(_ values: inout [Fp3]) {
                for i in pairs { values[i / 2] = values[i] + (values[i + 1] - values[i]) * t }
            }
            collapse(&w)
            collapse(&f)
            collapse(&x)
            collapse(&y)
            collapse(&m)
        }
        try requireProof(w[0] * SpliffVerifier.batch(beta, x[0], y[0], m[0]) == expected, "outer terminal")
        proof += x[0].bytes + y[0].bytes + m[0].bytes
    }
}
