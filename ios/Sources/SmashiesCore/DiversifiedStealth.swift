// SPDX-License-Identifier: AGPL-3.0-only
// Rank-2 DiversifiedStealth (X^256 = -1 mod P_LS) matching `lean/Smashies/Protocol/DiversifiedStealth.lean`
// and `web/src/private-sync.js` byte-for-byte.

import CryptoKit
import Foundation
import SmashiesMetal

public enum DiversifiedStealth {
    public struct ViewingKey: Sendable, Equatable {
        public let s0: [Int32] // 256 signed coefficients in [-3, 3]
        public let s1: [Int32] // 256 signed coefficients in [-3, 3]

        public init(s0: [Int32], s1: [Int32]) {
            precondition(s0.count == 256 && s1.count == 256)
            self.s0 = s0
            self.s1 = s1
        }

        public var flatSecret512: [Int32] {
            s0 + s1
        }

        public func secretBytes() -> (Data, Data) {
            let b0 = Data(s0.map { UInt8($0 + 3) })
            let b1 = Data(s1.map { UInt8($0 + 3) })
            return (b0, b1)
        }
    }

    public struct Address: Sendable, Equatable {
        public let diversifier: Data // 16 bytes
        public let rho: Data         // 32 bytes
        public let t0: [UInt32]      // 256 canonical residues < P_LS
        public let t1: [UInt32]      // 256 canonical residues < P_LS

        public init(diversifier: Data, rho: Data, t0: [UInt32], t1: [UInt32]) {
            precondition(diversifier.count == 16 && rho.count == 32 && t0.count == 256 && t1.count == 256)
            self.diversifier = diversifier
            self.rho = rho
            self.t0 = t0
            self.t1 = t1
        }

        public var bytes: Data {
            var out = Data(capacity: SpliffConstants.stealthAddressBytes)
            out.append(diversifier)
            out.append(rho)
            appendPolyLE(t0, to: &out)
            appendPolyLE(t1, to: &out)
            return out
        }

        public static func parse(_ data: Data) -> Address? {
            guard data.count == SpliffConstants.stealthAddressBytes else { return nil }
            let d = data.subdata(in: 0..<16)
            let rho = data.subdata(in: 16..<48)
            guard let t0 = readCanonicalPoly(data, offset: 48),
                  let t1 = readCanonicalPoly(data, offset: 1_072) else {
                return nil
            }
            return Address(diversifier: d, rho: rho, t0: t0, t1: t1)
        }
    }

    public struct Ciphertext: Sendable, Equatable {
        public let u0: [UInt32]
        public let u1: [UInt32]
        public let v: [UInt32]
        public let maskedDiversifier: Data // 16 bytes

        public init(u0: [UInt32], u1: [UInt32], v: [UInt32], maskedDiversifier: Data) {
            precondition(u0.count == 256 && u1.count == 256 && v.count == 256 && maskedDiversifier.count == 16)
            self.u0 = u0
            self.u1 = u1
            self.v = v
            self.maskedDiversifier = maskedDiversifier
        }

        public var bytes: Data {
            var out = Data(capacity: SpliffConstants.stealthCiphertextBytes)
            appendPolyLE(u0, to: &out)
            appendPolyLE(u1, to: &out)
            appendPolyLE(v, to: &out)
            out.append(maskedDiversifier)
            return out
        }

        public static func parse(_ data: Data) -> Ciphertext? {
            guard data.count == SpliffConstants.stealthCiphertextBytes else { return nil }
            guard let u0 = readCanonicalPoly(data, offset: 0),
                  let u1 = readCanonicalPoly(data, offset: 1_024),
                  let v = readCanonicalPoly(data, offset: 2_048) else {
                return nil
            }
            let masked = data.subdata(in: 3_072..<3_088)
            return Ciphertext(u0: u0, u1: u1, v: v, maskedDiversifier: masked)
        }
    }

    public struct ScanCandidate: Sendable, Equatable {
        public let message: Data      // 32 bytes
        public let diversifier: Data  // 16 bytes
    }

    public struct OpenedDelivery: Sendable, Equatable {
        public let secret32: Data     // 32 bytes
        public let diversifier: Data  // 16 bytes
    }

    // MARK: - Internal Samplers (byte-identical to `DiversifiedStealth.lean`)

    private static func blockHash(seed: Data, label: UInt8, index: Int) -> Data {
        var hasher = SHA256()
        let header: [UInt8] = [SpliffConstants.tagStealth, label]
        hasher.update(data: header)
        hasher.update(data: seed)
        var idxByte = UInt8(index)
        withUnsafeBytes(of: &idxByte) { hasher.update(bufferPointer: $0) }
        return Data(hasher.finalize())
    }

    @inline(__always)
    private static func weight3(_ x: UInt8) -> Int32 {
        Int32(x & 1) + Int32((x >> 1) & 1) + Int32((x >> 2) & 1)
    }

    private static func sampleSmall(seed: Data, label: UInt8) -> [Int32] {
        var out = [Int32](repeating: 0, count: 256)
        for i in 0..<256 {
            let b = blockHash(seed: seed, label: label, index: i)[0]
            out[i] = weight3(b) - weight3(b >> 3)
        }
        return out
    }

    private static func uniformPoly(rho: Data, domain: UInt8) -> [UInt32] {
        var out = [UInt32](repeating: 0, count: 256)
        let p = PLSArithmetic.pLS64
        for i in 0..<256 {
            let bytes = blockHash(seed: rho, label: domain, index: i)
            var x: UInt64 = 0
            for j in stride(from: 31, through: 0, by: -1) {
                x = (256 &* x &+ UInt64(bytes[j])) % p
            }
            out[i] = UInt32(x)
        }
        return out
    }

    private static func expandMatrix(_ rho: Data) -> (a1: [UInt32], a2: [UInt32], a3: [UInt32], a4: [UInt32]) {
        (
            uniformPoly(rho: rho, domain: 1),
            uniformPoly(rho: rho, domain: 2),
            uniformPoly(rho: rho, domain: 3),
            uniformPoly(rho: rho, domain: 4)
        )
    }

    private static func ringDot(_ x0: [UInt32], _ x1: [UInt32], _ y0: [UInt32], _ y1: [UInt32]) -> [UInt32] {
        let p0 = PLSArithmetic.ringProduct(PLSArithmetic.ntt(x0), PLSArithmetic.ntt(y0))
        let p1 = PLSArithmetic.ringProduct(PLSArithmetic.ntt(x1), PLSArithmetic.ntt(y1))
        var sumHat = [UInt32](repeating: 0, count: 256)
        for i in 0..<256 {
            sumHat[i] = PLSArithmetic.add(p0[i], p1[i])
        }
        return PLSArithmetic.ntt(sumHat, inverse: true)
    }

    private static func addNoise(_ base: [UInt32], _ err: [Int32]) -> [UInt32] {
        var out = [UInt32](repeating: 0, count: 256)
        for i in 0..<256 {
            out[i] = PLSArithmetic.add(base[i], PLSArithmetic.fromSigned(err[i]))
        }
        return out
    }

    private static func appendPolyLE(_ poly: [UInt32], to out: inout Data) {
        for word in poly {
            var le = word.littleEndian
            withUnsafeBytes(of: &le) { out.append(contentsOf: $0) }
        }
    }

    private static func readCanonicalPoly(_ data: Data, offset: Int) -> [UInt32]? {
        var poly = [UInt32](repeating: 0, count: 256)
        for i in 0..<256 {
            let w = SmashiesCrypto.readLE32(data, at: offset + i * 4)
            guard w < PLSArithmetic.pLS else { return nil }
            poly[i] = w
        }
        return poly
    }

    public static func maskDiversifier(message32: Data, diversifier16: Data) -> Data {
        precondition(message32.count == 32 && diversifier16.count == 16)
        let h = SmashiesCrypto.sha256(message32)
        var out = Data(count: 16)
        for i in 0..<16 {
            out[i] = diversifier16[diversifier16.startIndex + i] ^ h[h.startIndex + i]
        }
        return out
    }

    // MARK: - Public Stealth Protocol API

    public static func masterKey(seed32: Data) -> ViewingKey {
        precondition(seed32.count == 32)
        return ViewingKey(
            s0: sampleSmall(seed: seed32, label: 5),
            s1: sampleSmall(seed: seed32, label: 6)
        )
    }

    private static func deriveSubseed(sk: ViewingKey, diversifier16: Data, purpose: UInt8) -> Data {
        let (sb0, sb1) = sk.secretBytes()
        return SmashiesCrypto.sha256Tagged(
            SpliffConstants.tagStealth,
            Data([purpose]),
            sb0,
            sb1,
            diversifier16
        )
    }

    /// Derives a diversified 2,096-byte post-quantum stealth address.
    public static func address(sk: ViewingKey, diversifier16: Data) -> Address {
        precondition(diversifier16.count == 16)
        let rho = SmashiesCrypto.ownerPk(deriveSubseed(sk: sk, diversifier16: diversifier16, purpose: 7))
        let mat = expandMatrix(rho)
        let eSeed = deriveSubseed(sk: sk, diversifier16: diversifier16, purpose: 8)
        let e0 = sampleSmall(seed: eSeed, label: 9)
        let e1 = sampleSmall(seed: eSeed, label: 10)

        let s0u = sk.s0.map(PLSArithmetic.fromSigned)
        let s1u = sk.s1.map(PLSArithmetic.fromSigned)
        let t0 = addNoise(ringDot(s0u, s1u, mat.a1, mat.a2), e0)
        let t1 = addNoise(ringDot(s0u, s1u, mat.a3, mat.a4), e1)
        return Address(diversifier: diversifier16, rho: rho, t0: t0, t1: t1)
    }

    /// Seals a 32-byte secret to a diversified stealth address, producing a 3,088-byte ciphertext.
    public static func seal(address: Address, secret32: Data) -> Ciphertext {
        precondition(secret32.count == 32)
        let addrBytes = address.bytes
        let seed = SmashiesCrypto.sha256(secret32, SmashiesCrypto.sha256(addrBytes))

        let r0 = sampleSmall(seed: seed, label: 11).map(PLSArithmetic.fromSigned)
        let r1 = sampleSmall(seed: seed, label: 12).map(PLSArithmetic.fromSigned)
        let e10 = sampleSmall(seed: seed, label: 13)
        let e11 = sampleSmall(seed: seed, label: 14)
        let e2 = sampleSmall(seed: seed, label: 15)

        let mat = expandMatrix(address.rho)
        // Transpose A: row 0 = (a1, a3), row 1 = (a2, a4)
        let u0 = addNoise(ringDot(r0, r1, mat.a1, mat.a3), e10)
        let u1 = addNoise(ringDot(r0, r1, mat.a2, mat.a4), e11)

        var v = addNoise(ringDot(r0, r1, address.t0, address.t1), e2)
        let half = (PLSArithmetic.pLS - 1) / 2 // 1,073,741,624
        for i in 0..<256 {
            let bit = (secret32[secret32.startIndex + (i >> 3)] >> (i & 7)) & 1
            if bit != 0 {
                v[i] = PLSArithmetic.add(v[i], half)
            }
        }

        let masked = maskDiversifier(message32: secret32, diversifier16: address.diversifier)
        return Ciphertext(u0: u0, u1: u1, v: v, maskedDiversifier: masked)
    }

    /// Trial decodes a single ciphertext without FO re-encryption.
    public static func trialDecode(sk: ViewingKey, ciphertext: Ciphertext) -> ScanCandidate {
        let s0u = sk.s0.map(PLSArithmetic.fromSigned)
        let s1u = sk.s1.map(PLSArithmetic.fromSigned)
        let phase = ringDot(s0u, s1u, ciphertext.u0, ciphertext.u1)

        let edge = PLSArithmetic.pLS >> 2
        let upper = PLSArithmetic.pLS - edge
        var msg = [UInt8](repeating: 0, count: 32)
        for i in 0..<256 {
            let diff = PLSArithmetic.sub(ciphertext.v[i], phase[i])
            if diff > edge && diff < upper {
                msg[i >> 3] |= UInt8(1 << (i & 7))
            }
        }
        let m = Data(msg)
        let d = maskDiversifier(message32: m, diversifier16: ciphertext.maskedDiversifier)
        return ScanCandidate(message: m, diversifier: d)
    }

    /// Full Fujisaki-Okamoto decapsulation: decodes candidate `(m, d)` and verifies exact
    /// re-encryption equality against `ciphertext`. Rejects any tampered or foreign ciphertext.
    public static func open(sk: ViewingKey, ciphertext: Ciphertext) -> OpenedDelivery? {
        let cand = trialDecode(sk: sk, ciphertext: ciphertext)
        let expected = seal(address: address(sk: sk, diversifier16: cand.diversifier), secret32: cand.message)
        guard SmashiesCrypto.constantTimeEqual(expected.bytes, ciphertext.bytes) else {
            return nil
        }
        return OpenedDelivery(secret32: cand.message, diversifier: cand.diversifier)
    }

    public static func open(sk: ViewingKey, ciphertextBytes: Data) -> OpenedDelivery? {
        guard let ct = Ciphertext.parse(ciphertextBytes) else { return nil }
        return open(sk: sk, ciphertext: ct)
    }

    /// Batched Metal-accelerated (or bit-identical CPU fallback) trial scan over `count` packed
    /// 3,088-byte ciphertexts. Returns candidate `(message, diversifier)` for every ciphertext.
    public static func scanBatch(
        sk: ViewingKey,
        packedCiphertexts: Data,
        count: Int,
        engine: SmashiesMetalEngine
    ) throws -> (candidates: [ScanCandidate], usedGPU: Bool) {
        let result = try engine.scanStealthBatch(
            secret512: sk.flatSecret512,
            packedCiphertexts: packedCiphertexts,
            count: count
        )
        var candidates = [ScanCandidate]()
        candidates.reserveCapacity(count)
        for i in 0..<count {
            let maskedStart = i * 3_088 + 3_072
            let masked = packedCiphertexts.subdata(in: maskedStart..<(maskedStart + 16))
            let msg = result.candidateMessages[i]
            let d = maskDiversifier(message32: msg, diversifier16: masked)
            candidates.append(ScanCandidate(message: msg, diversifier: d))
        }
        return (candidates, result.usedGPU)
    }
}
