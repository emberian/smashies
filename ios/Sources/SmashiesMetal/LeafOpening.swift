// SPDX-License-Identifier: AGPL-3.0-only
import Foundation

@available(iOS 18, macOS 15, *)
extension SmashiesProver {
    private func foldStripes(
        _ digits: [Int8], _ h: Data, _ targets: [UInt32], _ seed: Data
    ) -> [Int32] {
        let length = C.leafScalars
        let weights = PLSArithmetic.randomSmall(
            seed: h + Data([0]), count: (digits.count + length - 1) / length, base: 3)
        var coeff = [Int32](repeating: 0, count: length - 1536)
        coeff += PLSArithmetic.randomSmall(seed: seed + Data([0]), count: 1536, base: C.radix)
        for pos in digits.indices {
            coeff[pos % length] += weights[pos / length] * Int32(digits[pos])
        }
        let current = SpliffVerifier.evaluateBridge(PLSArithmetic.nttAll(coeff))
        var delta = [UInt32](repeating: 0, count: 256)
        for i in 0..<C.ringDeg {
            delta[i] = PLSArithmetic.sub(i % 32 == 0 ? targets[i / 32] : 0, current[i])
        }
        for (k, x) in PLSArithmetic.ntt(delta, inverse: true).enumerated() {
            for (i, d) in PLSArithmetic.balancedDigits15(x).enumerated() { coeff[256 * i + k] += d }
        }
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
        _ statement: Data, _ proof: inout Data, _ seed: Data, _ digits: [Int8],
        _ h: Data, _ targets: [UInt32],
        _ cuts: [UInt128]
    ) throws -> Int {
        let coeff = foldStripes(digits, h, targets, H.sha256(seed, Data([3])))
        let values = PLSArithmetic.nttAll(coeff)
        let bridge = SpliffVerifier.evaluateBridge(values)
        for i in 0..<C.ringDeg {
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
                SpliffVerifier.rankDigest(t), SpliffVerifier.encodePLS(d))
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
