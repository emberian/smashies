// SPDX-License-Identifier: AGPL-3.0-only
// Exact P_LS = 2^31 - 399 partial NTT, slot-product matVec, and blockCommit reference arithmetic.

import CryptoKit
import Foundation

public enum PLSArithmetic {
    public static let pLS: UInt32 = 2_147_483_249
    public static let pLS64: UInt64 = 2_147_483_249
    public static let zeta16: UInt32 = 2_056_890_868
    public static let slotCount: Int = 8
    public static let slotDeg: Int = 32
    public static let ringDeg: Int = 256
    public static let kappa: Int = 7
    public static let nsis: Int = 1_792
    public static let blockRings: Int = 256
    public static let blockDataRings: Int = 250
    public static let leafRings: Int = 16
    public static let radix: Int = 15
    public static let digitBound: Int = 7
    public static let pbDigits: Int = 8
    public static let pirDelta: UInt32 = pLS / 256 // 8,388,606
    public static let pirRadius: UInt32 = pirDelta / 2 // 4,194,303

    private static let reverse3: [Int] = [0, 4, 2, 6, 1, 5, 3, 7]

    @inline(__always)
    public static func canon(_ x: UInt32) -> UInt32 {
        x >= pLS ? (x - pLS) : x
    }

    @inline(__always)
    public static func fromSigned(_ x: Int32) -> UInt32 {
        if x >= 0 {
            let u = UInt32(x)
            return u >= pLS ? (u % pLS) : u
        } else {
            let m = Int64(x) % Int64(pLS)
            return UInt32(m < 0 ? m + Int64(pLS) : m)
        }
    }

    @inline(__always)
    public static func centered(_ x: UInt32) -> Int32 {
        x <= (pLS / 2) ? Int32(x) : (Int32(x) - Int32(pLS))
    }

    @inline(__always)
    public static func add(_ a: UInt32, _ b: UInt32) -> UInt32 {
        canon(a &+ b)
    }

    @inline(__always)
    public static func sub(_ a: UInt32, _ b: UInt32) -> UInt32 {
        canon(a &+ pLS &- b)
    }

    @inline(__always)
    public static func mul(_ a: UInt32, _ b: UInt32) -> UInt32 {
        UInt32((UInt64(a) &* UInt64(b)) % pLS64)
    }

    public static func pow(_ base: UInt32, _ exp: UInt32) -> UInt32 {
        var result: UInt32 = 1
        var x = base % pLS
        var e = exp
        while e != 0 {
            if (e & 1) != 0 {
                result = mul(result, x)
            }
            x = mul(x, x)
            e >>= 1
        }
        return result
    }

    public static let zetas: [UInt32] = (0..<slotCount).map { s in
        pow(zeta16, UInt32(2 * s + 1))
    }

    public static let forwardRoots: [UInt32] = (0..<slotCount).map { i in
        pow(zeta16, UInt32(2 * i))
    }

    public static let forwardTwist: [UInt32] = (0..<slotCount).map { i in
        pow(zeta16, UInt32(i))
    }

    private static let invZeta16: UInt32 = pow(zeta16, pLS - 2)
    private static let invSlots: UInt32 = pow(UInt32(slotCount), pLS - 2)

    public static let backwardRoots: [UInt32] = (0..<slotCount).map { i in
        pow(invZeta16, UInt32(2 * i))
    }

    public static let backwardTwist: [UInt32] = (0..<slotCount).map { i in
        mul(pow(invZeta16, UInt32(i)), invSlots)
    }

    /// 24-word table consumed by Metal `pls_ntt_transform_batch`: twist[8], roots[8], zetas[8].
    public static let forwardTables24: [UInt32] = forwardTwist + forwardRoots + zetas

    /// 3-level radix-2 partial NTT over Z_q[X]/(X^256 + 1) leaving degree-32 slots intact.
    public static func ntt(_ coefficients: [Int32], inverse: Bool = false) -> [UInt32] {
        precondition(coefficients.count == ringDeg, "Expected 256 ring coefficients")
        var a = [UInt32](repeating: 0, count: ringDeg)
        let roots = inverse ? backwardRoots : forwardRoots
        let twist = inverse ? backwardTwist : forwardTwist

        for i in 0..<slotCount {
            let dstSlot = reverse3[i] * slotDeg
            let srcSlot = i * slotDeg
            let tw = twist[i]
            if inverse {
                for j in 0..<slotDeg {
                    a[dstSlot + j] = fromSigned(coefficients[srcSlot + j])
                }
            } else {
                for j in 0..<slotDeg {
                    a[dstSlot + j] = mul(fromSigned(coefficients[srcSlot + j]), tw)
                }
            }
        }

        var half = 1
        while half < slotCount {
            let step = slotCount / (2 * half)
            var i = 0
            while i < slotCount {
                for j in 0..<half {
                    let w = roots[j * step]
                    let base0 = (i + j) * slotDeg
                    let base1 = (i + j + half) * slotDeg
                    for k in 0..<slotDeg {
                        let x = a[base0 + k]
                        let y = mul(a[base1 + k], w)
                        a[base0 + k] = add(x, y)
                        a[base1 + k] = sub(x, y)
                    }
                }
                i += 2 * half
            }
            half <<= 1
        }

        if inverse {
            for i in 0..<ringDeg {
                a[i] = mul(a[i], twist[i >> 5])
            }
        }
        return a
    }

    public static func ntt(_ coefficients: [UInt32], inverse: Bool = false) -> [UInt32] {
        precondition(coefficients.count == ringDeg, "Expected 256 ring coefficients")
        var a = [UInt32](repeating: 0, count: ringDeg)
        let roots = inverse ? backwardRoots : forwardRoots
        let twist = inverse ? backwardTwist : forwardTwist

        for i in 0..<slotCount {
            let dstSlot = reverse3[i] * slotDeg
            let srcSlot = i * slotDeg
            let tw = twist[i]
            if inverse {
                for j in 0..<slotDeg {
                    a[dstSlot + j] = coefficients[srcSlot + j]
                }
            } else {
                for j in 0..<slotDeg {
                    a[dstSlot + j] = mul(coefficients[srcSlot + j], tw)
                }
            }
        }

        var half = 1
        while half < slotCount {
            let step = slotCount / (2 * half)
            var i = 0
            while i < slotCount {
                for j in 0..<half {
                    let w = roots[j * step]
                    let base0 = (i + j) * slotDeg
                    let base1 = (i + j + half) * slotDeg
                    for k in 0..<slotDeg {
                        let x = a[base0 + k]
                        let y = mul(a[base1 + k], w)
                        a[base0 + k] = add(x, y)
                        a[base1 + k] = sub(x, y)
                    }
                }
                i += 2 * half
            }
            half <<= 1
        }

        if inverse {
            for i in 0..<ringDeg {
                a[i] = mul(a[i], twist[i >> 5])
            }
        }
        return a
    }

    public static func nttAll(_ coefficients: [Int32]) -> [UInt32] {
        precondition(coefficients.count % ringDeg == 0)
        var out = [UInt32](repeating: 0, count: coefficients.count)
        for ringStart in stride(from: 0, to: coefficients.count, by: ringDeg) {
            let slice = Array(coefficients[ringStart..<(ringStart + ringDeg)])
            let t = ntt(slice)
            for j in 0..<ringDeg {
                out[ringStart + j] = t[j]
            }
        }
        return out
    }

    /// Multiply two transformed 256-coefficient rings in slot-product form.
    public static func ringProduct(_ a: [UInt32], _ b: [UInt32]) -> [UInt32] {
        precondition(a.count == ringDeg && b.count == ringDeg)
        var out = [UInt32](repeating: 0, count: ringDeg)
        var rhs = [UInt32](repeating: 0, count: 64)

        for slot in 0..<slotCount {
            let base = slot * slotDeg
            let zeta = zetas[slot]
            for j in 0..<slotDeg {
                rhs[j] = mul(b[base + j], zeta)
                rhs[slotDeg + j] = b[base + j]
            }
            for k in 0..<slotDeg {
                var acc: UInt64 = 0
                let rOff = slotDeg + k
                var j = 0
                while j < slotDeg {
                    acc = (acc
                        &+ UInt64(a[base + j]) &* UInt64(rhs[rOff - j])
                        &+ UInt64(a[base + j + 1]) &* UInt64(rhs[rOff - j - 1])
                        &+ UInt64(a[base + j + 2]) &* UInt64(rhs[rOff - j - 2])
                        &+ UInt64(a[base + j + 3]) &* UInt64(rhs[rOff - j - 3])) % pLS64
                    j += 4
                }
                out[base + k] = UInt32(acc)
            }
        }
        return out
    }

    /// Negacyclic product in Z_q[X]/(X^256 + 1) using partial NTT.
    public static func polyMulMod(_ a: [Int32], _ b: [Int32]) -> [UInt32] {
        ntt(ringProduct(ntt(a), ntt(b)), inverse: true)
    }

    /// Matrix-vector slot product over `rows` rows of `v.count / 256` rings.
    /// Skips only public padding rings `[padStartRing, padEndRing)`.
    public static func matVec(
        key: [UInt32],
        v: [UInt32],
        padStartRing: Int = 0,
        padEndRing: Int = 0
    ) -> [UInt32] {
        precondition(v.count > 0 && v.count % ringDeg == 0)
        precondition(key.count % v.count == 0)
        let rows = key.count / v.count
        let rings = v.count / ringDeg
        precondition(padStartRing >= 0 && padStartRing <= padEndRing && padEndRing <= rings)

        var rhs = [UInt32](repeating: 0, count: v.count * 2)
        for ring in 0..<rings {
            if ring >= padStartRing && ring < padEndRing { continue }
            for slot in 0..<slotCount {
                let i = ring * ringDeg + slot * slotDeg
                let zeta = zetas[slot]
                for j in 0..<slotDeg {
                    rhs[2 * i + j] = mul(v[i + j], zeta)
                    rhs[2 * i + slotDeg + j] = v[i + j]
                }
            }
        }

        var out = [UInt32](repeating: 0, count: rows * ringDeg)
        for row in 0..<rows {
            let keyRowBase = row * v.count
            let outRowBase = row * ringDeg
            for slot in 0..<slotCount {
                let slotOff = slot * slotDeg
                for k in 0..<slotDeg {
                    var acc: UInt64 = 0
                    for ring in 0..<rings {
                        if ring >= padStartRing && ring < padEndRing { continue }
                        let left = keyRowBase + ring * ringDeg + slotOff
                        let right = 2 * (ring * ringDeg + slotOff) + slotDeg + k
                        var j = 0
                        while j < slotDeg {
                            acc = (acc
                                &+ UInt64(key[left + j]) &* UInt64(rhs[right - j])
                                &+ UInt64(key[left + j + 1]) &* UInt64(rhs[right - j - 1])
                                &+ UInt64(key[left + j + 2]) &* UInt64(rhs[right - j - 2])
                                &+ UInt64(key[left + j + 3]) &* UInt64(rhs[right - j - 3])) % pLS64
                            j += 4
                        }
                    }
                    out[outRowBase + slotOff + k] = UInt32(acc)
                }
            }
        }
        return out
    }

    /// Deterministically expands `A_blk` (`width = 256`) or `A_leaf` (`width = 16`) matching `SpliffKeys.lean`.
    public static func deriveKey(name: String, width: Int) -> [UInt32] {
        let label = Array(("Smashies/SPLIFF/" + name).utf8)
        let total = nsis * width
        var key = [UInt32]()
        key.reserveCapacity(total)

        var input = [UInt8](repeating: 0, count: label.count + 4)
        for i in 0..<label.count {
            input[i] = label[i]
        }

        var counter: UInt32 = 0
        let twoP: UInt64 = 2 * pLS64
        while key.count < total {
            var leCtr = counter.littleEndian
            withUnsafeBytes(of: &leCtr) { bytes in
                for b in 0..<4 {
                    input[label.count + b] = bytes[b]
                }
            }
            let digest = Array(SHA256.hash(data: input))
            for j in stride(from: 0, to: 32, by: 4) {
                let x = UInt32(digest[j])
                    | (UInt32(digest[j + 1]) << 8)
                    | (UInt32(digest[j + 2]) << 16)
                    | (UInt32(digest[j + 3]) << 24)
                if UInt64(x) < twoP {
                    key.append(x >= pLS ? (x - pLS) : x)
                    if key.count == total {
                        break
                    }
                }
            }
            counter &+= 1
        }
        return key
    }

    public static let blockKey: [UInt32] = deriveKey(name: "A_blk", width: blockRings)
    public static let leafKey: [UInt32] = deriveKey(name: "A_leaf", width: leafRings)

    /// Balanced radix-15 signed digit expansion matching `SpliffField.digits15`.
    public static func balancedDigits15(_ word: UInt32, count: Int = pbDigits) -> [Int32] {
        var x = Int64(centered(word))
        var out = [Int32](repeating: 0, count: count)
        for i in 0..<count {
            var r = (x + Int64(digitBound)) % Int64(radix)
            if r < 0 { r += Int64(radix) }
            let d = r - Int64(digitBound)
            out[i] = Int32(d)
            x = (x - d) / Int64(radix)
        }
        precondition(x == 0, "Balanced radix-15 digit overflow")
        return out
    }

    /// Deterministic small signed sampler matching `SpliffOpening.randomSmall`.
    public static func randomSmall(seed: Data, count: Int, base: Int) -> [Int32] {
        precondition(base > 0 && base <= 256)
        if count == 0 { return [] }
        let limit = 256 - (256 % base)
        let half = base >> 1
        var out = [Int32]()
        out.reserveCapacity(count)

        var input = [UInt8](seed)
        input.append(contentsOf: [0, 0, 0, 0])
        let baseLen = seed.count

        var ctr: UInt32 = 0
        while out.count < count {
            guard ctr < max(128, count) else { return [] }
            input[baseLen] = UInt8(ctr & 0xff)
            input[baseLen + 1] = UInt8((ctr >> 8) & 0xff)
            input[baseLen + 2] = UInt8((ctr >> 16) & 0xff)
            input[baseLen + 3] = UInt8((ctr >> 24) & 0xff)
            let digest = SHA256.hash(data: input)
            for byte in digest {
                let v = Int(byte)
                if v < limit {
                    out.append(Int32((v % base) - half))
                    if out.count == count { break }
                }
            }
            ctr &+= 1
        }
        return out
    }

    /// Prepared 256-ring block (250 data rings + 6 blinding rings) with public padding range.
    public struct PreparedBlock: Sendable {
        public let data: [Int32] // 65,536 signed coordinates
        public let beginRing: Int
        public let endRing: Int

        public init(data: [Int32], beginRing: Int, endRing: Int) {
            precondition(data.count == PLSArithmetic.blockRings * PLSArithmetic.ringDeg)
            precondition(beginRing >= 0 && beginRing <= endRing && endRing <= PLSArithmetic.blockDataRings)
            self.data = data
            self.beginRing = beginRing
            self.endRing = endRing
        }
    }

    public static func prepareBlock(values: [Int32], seed: Data, used: Int? = nil) -> PreparedBlock {
        let dataCap = blockDataRings * ringDeg // 64,000
        let totalCap = blockRings * ringDeg    // 65,536
        let activeCount = used ?? values.count
        precondition(values.count <= dataCap && activeCount >= 0 && activeCount <= dataCap)

        var buf = [Int32](repeating: 0, count: totalCap)
        for i in 0..<values.count {
            buf[i] = values[i]
        }
        let blinders = randomSmall(seed: seed, count: totalCap - dataCap, base: radix)
        for i in 0..<blinders.count {
            buf[dataCap + i] = blinders[i]
        }
        let beginRing = (activeCount + ringDeg - 1) / ringDeg
        return PreparedBlock(data: buf, beginRing: beginRing, endRing: blockDataRings)
    }

    /// CPU reference `blockCommit` matching `SpliffOpening.blockCommit` bit-for-bit.
    public static func blockCommitCPU(_ block: PreparedBlock) -> [UInt32] {
        var transformed = [UInt32](repeating: 0, count: block.data.count)
        for ring in 0..<blockRings {
            if ring >= block.beginRing && ring < block.endRing { continue }
            let start = ring * ringDeg
            let t = ntt(Array(block.data[start..<(start + ringDeg)]))
            for j in 0..<ringDeg {
                transformed[start + j] = t[j]
            }
        }
        return matVec(
            key: blockKey,
            v: transformed,
            padStartRing: block.beginRing,
            padEndRing: block.endRing
        )
    }

    public static func blockCommitCPU(values: [Int32], seed: Data, used: Int? = nil) -> [UInt32] {
        blockCommitCPU(prepareBlock(values: values, seed: seed, used: used))
    }

    /// CPU reference for 256-entry `EpochPIR` inner products over `P_LS`.
    public static func epochInnerCPU(rows: [Int32], vector: [Int32]) -> [UInt32] {
        precondition(vector.count == ringDeg && rows.count % ringDeg == 0)
        let rowCount = rows.count / ringDeg
        let vecMod = vector.map(fromSigned)
        var out = [UInt32](repeating: 0, count: rowCount)
        for r in 0..<rowCount {
            let base = r * ringDeg
            var acc: UInt64 = 0
            var j = 0
            while j < ringDeg {
                acc = (acc
                    &+ UInt64(fromSigned(rows[base + j])) &* UInt64(vecMod[j])
                    &+ UInt64(fromSigned(rows[base + j + 1])) &* UInt64(vecMod[j + 1])
                    &+ UInt64(fromSigned(rows[base + j + 2])) &* UInt64(vecMod[j + 2])
                    &+ UInt64(fromSigned(rows[base + j + 3])) &* UInt64(vecMod[j + 3])) % pLS64
                j += 4
            }
            out[r] = UInt32(acc)
        }
        return out
    }
}
