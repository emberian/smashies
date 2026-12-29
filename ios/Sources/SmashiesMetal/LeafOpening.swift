// SPDX-License-Identifier: AGPL-3.0-only
import Foundation

@available(iOS 18, macOS 15, *)
extension SmashiesProver {
    private func foldStripes(
        _ z: [Int16], _ meta: [Int8], _ bank: [Int8],
        _ h: Data, _ targets: [UInt32], _ seed: Data
    ) throws -> [Int32] {
        let length = 10 * C.ringDeg
        let total = 4 * z.count + meta.count + bank.count
        let weights = PLSArithmetic.randomSmall(seed: h + Data([0]), count: (total + length - 1) / length, base: 3)
        var coeff = [Int32](repeating: 0, count: length)
        // Stream the column-major digits directly into the ten folded rings.
        var pos = 0
        func push(_ digit: Int32) {
            coeff[pos % length] += weights[pos / length] * digit
            pos += 1
        }
        for k in 0..<C.spliffTau {
            for row in 0..<C.spliffM {
                var x = Int32(z[14 * row + k])
                try requireProof(abs(x) <= C.zMax, "folded coefficient")
                for _ in 0..<4 {
                    let r = (x + 7) % 15
                    let d = r + ((r >> 31) & 15) - 7
                    push(d)
                    x = (x - d) / 15
                }
            }
        }
        for digit in meta { push(Int32(digit)) }
        for digit in bank { push(Int32(digit)) }
        let current = SpliffVerifier.evaluateBridge(PLSArithmetic.nttAll(coeff))
        var delta = [UInt32](repeating: 0, count: 256)
        for i in 0..<128 {
            delta[i] = PLSArithmetic.sub(i % 32 == 0 ? targets[i / 32] : 0, current[i])
        }
        for (k, x) in PLSArithmetic.ntt(delta, inverse: true).enumerated() {
            for (i, d) in PLSArithmetic.balancedDigits15(x).enumerated() { coeff[256 * i + k] += d }
        }
        coeff += PLSArithmetic.randomSmall(seed: seed + Data([0]), count: 1536, base: 15)
        return coeff
    }

    private func gaussian(_ seed: Data, cuts: [UInt128]) -> [Int32] {
        let words = Self.stream(seed, blocks: C.leafScalars * 5)
        var result = [Int32](repeating: 0, count: C.leafScalars)
        for i in result.indices {
            var x: Int32 = 0
            for k in 0...C.cdtLevel {
                let offset = i * 20 + k * 2
                let draw = UInt128(words[offset]) | (UInt128(words[offset + 1]) << 64)
                var lo = 0
                var hi = cuts.count
                while lo < hi {
                    let mid = (lo + hi) / 2
                    if draw < cuts[mid] { hi = mid } else { lo = mid + 1 }
                }
                x = 3 * x + Int32(lo) - 112
            }
            result[i] = x
        }
        return result
    }

    private func accept(_ y: [Int32], _ z: [Int32], _ uniform: Data) -> Bool {
        guard SpliffVerifier.checkNorm(z) else { return false }
        let d = 2 * C.cdtVar
        var num = Int64(d)
        var norm: UInt64 = 0
        for i in z.indices {
            let a = Int64(z[i])
            let b = Int64(y[i])
            num += a * a - b * b
            norm += UInt64((a - b) * (a - b))
        }
        guard 144 * norm <= C.cdtVar * UInt64(C.leafScalars) else { return false }
        if num <= 0 { return true }
        if num >= 96 * d { return false }
        // Reproduce expNeg192 with integer floors after each division and squaring.
        var term = Wide(words: [0, 0, 0, 1])
        var sum = term
        for i in 1...48 {
            term = (term * Wide(UInt128(num))) / (d * 256 * UInt64(i))
            sum = i % 2 == 1 ? sum - term : sum + term
        }
        for _ in 0..<8 { sum = (sum * sum).dropping(3) }
        let u = uniform.amount(0) | (uniform.amount(8) << 64)
        return Wide(u) < sum.dropping(1)
    }

    func openLeaf(
        _ statement: Data, _ proof: inout Data, _ seed: Data, _ z: [Int16],
        _ meta: [Int8], _ bank: [Int8], _ h: Data, _ targets: [UInt32],
        _ cuts: [UInt128]
    ) throws -> Int {
        let coeff = try foldStripes(z, meta, bank, h, targets, H.sha256(seed, Data([3])))
        let values = PLSArithmetic.nttAll(coeff)
        let bridge = SpliffVerifier.evaluateBridge(values)
        for i in 0..<128 {
            try requireProof(bridge[i] == (i % 32 == 0 ? targets[i / 32] : 0), "bridge correction")
        }
        let key = PLSArithmetic.leafKey
        proof += pack(PLSArithmetic.matVec(key: key, v: values), width: C.rootBits)
        for attempt in 0..<128 {
            try Task.checkCancellation()
            let ctr = H.le32(UInt32(attempt))
            let y = gaussian(H.sha256(seed, Data([4]), ctr), cuts: cuts)
            let mask = PLSArithmetic.nttAll(y)
            let d = SpliffVerifier.evaluateBridge(mask)
            let t = PLSArithmetic.matVec(key: key, v: mask)
            let challenge = H.sha256Tagged(
                C.tagFsGauss, statement, proof,
                SpliffVerifier.encodePLS(t), SpliffVerifier.encodePLS([d[0], d[32], d[64], d[96]]))
            guard let c = try? SpliffVerifier.expandSparseChallenge(seed32: challenge) else { continue }
            var response = y
            for k in c.indices where c[k] != 0 {
                for i in coeff.indices {
                    let wrap = (i % 256 + k) >= 256
                    response[i + k - (wrap ? 256 : 0)] += (wrap ? -c[k] : c[k]) * coeff[i]
                }
            }
            if accept(y, response, H.sha256(seed, Data([5]), ctr)) {
                proof += challenge
                proof += pack(response.map(UInt32.init(bitPattern:)), width: C.responseBits)
                return attempt + 1
            }
        }
        throw ProverError.invalid("terminal rejection limit")
    }
}
