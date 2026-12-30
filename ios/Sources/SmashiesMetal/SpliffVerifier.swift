// SPDX-License-Identifier: AGPL-3.0-only
// Full SPLF (288-byte statement, 40,520-byte proof) verifier + Metal-accelerated blockCommit
// matching `lean/Smashies/Spliff/SpliffOpening.lean` and `web/src/smashies-prover.js` byte-for-byte.

import CryptoKit
import Foundation

public enum SpliffVerifyError: Error, LocalizedError, Sendable {
    case invalidStatementLength
    case invalidStatementMagic
    case invalidStatementField(String)
    case invalidProofLength
    case invalidProofMagic
    case nonCanonicalRoot
    case nonCanonicalFp3
    case sumcheckMismatch
    case responseOutOfBounds
    case insufficientChallengeWeight
    case challengeMismatch

    public var errorDescription: String? {
        switch self {
        case .invalidStatementLength: return "SPLF statement must be exactly 288 bytes"
        case .invalidStatementMagic: return "Invalid SPLF statement magic"
        case .invalidStatementField(let detail): return "Invalid SPLF statement: \(detail)"
        case .invalidProofLength: return "SPLF proof must be exactly 40,520 bytes"
        case .invalidProofMagic: return "Invalid SPLF proof header"
        case .nonCanonicalRoot: return "Noncanonical P_LS residue in packed root"
        case .nonCanonicalFp3: return "Noncanonical Mersenne-61 Fp3 limb"
        case .sumcheckMismatch: return "Terminal sumcheck evaluation mismatch"
        case .responseOutOfBounds: return "Terminal Gaussian response exceeds L_inf or L2^2 bound"
        case .insufficientChallengeWeight: return "Sparse challenge expansion failed to reach weight 23"
        case .challengeMismatch: return "Fiat-Shamir terminal challenge digest mismatch"
        }
    }
}

public struct SpliffStatement: Sendable, Equatable {
    public let action: UInt8
    public let asset: UInt8
    public let branch: UInt8
    public let domain: Data
    public let anchor: Data
    public let nf0: Data
    public let nf1: Data
    public let cm0: Data
    public let cm1: Data
    public let terms: Data
    public let amountIn: UInt64
    public let amountOut: UInt64
    public let priceE6: UInt64
    public let confE6: UInt64
    public let slot: UInt64
    public let remaining: UInt64
    public let nextSlot: UInt64

    public static func decode(_ bytes: Data) throws -> SpliffStatement {
        guard bytes.count == SpliffConstants.statementBytes else {
            throw SpliffVerifyError.invalidStatementLength
        }
        for i in SpliffConstants.proofMagic.indices {
            guard bytes[bytes.startIndex + i] == SpliffConstants.proofMagic[i] else {
                throw SpliffVerifyError.invalidStatementMagic
            }
        }
        let bytes = Data(bytes)
        let action = bytes[bytes.startIndex + 5]
        let asset = bytes[bytes.startIndex + 6]
        let branch = bytes[bytes.startIndex + 7]

        let domain = bytes.subdata(in: 8..<40)
        let anchor = bytes.subdata(in: 40..<72)
        let nf0 = bytes.subdata(in: 72..<104)
        let nf1 = bytes.subdata(in: 104..<136)
        let cm0 = bytes.subdata(in: 136..<168)
        let cm1 = bytes.subdata(in: 168..<200)
        let terms = bytes.subdata(in: 200..<232)

        let amountIn = SmashiesCrypto.readLE64(bytes, at: 232)
        let amountOut = SmashiesCrypto.readLE64(bytes, at: 240)
        let priceE6 = SmashiesCrypto.readLE64(bytes, at: 248)
        let confE6 = SmashiesCrypto.readLE64(bytes, at: 256)
        let slot = SmashiesCrypto.readLE64(bytes, at: 264)
        let remaining = SmashiesCrypto.readLE64(bytes, at: 272)
        let nextSlot = SmashiesCrypto.readLE64(bytes, at: 280)

        guard action >= SpliffConstants.actShieldDeposit && action <= SpliffConstants.actPropAmm else {
            throw SpliffVerifyError.invalidStatementField("action out of range")
        }
        guard asset < SpliffConstants.numShieldedAssets else {
            throw SpliffVerifyError.invalidStatementField("asset out of range")
        }

        let validBranch = (branch == 0)
            || (action == SpliffConstants.actFillOrder && (branch == 1 || branch == 128))
            || (branch == 1 && (action == SpliffConstants.actPerpSettle || action == SpliffConstants.actPropAmm))
        guard validBranch else {
            throw SpliffVerifyError.invalidStatementField("invalid branch")
        }

        guard (amountIn > 0) == (action == SpliffConstants.actShieldDeposit),
              (amountOut > 0) == (action == SpliffConstants.actShieldWithdraw),
              remaining == 0 && nextSlot == 0 else {
            throw SpliffVerifyError.invalidStatementField("invalid public amount or schedule")
        }

        func isNonZero(_ d: Data) -> Bool { d.contains(where: { $0 != 0 }) }
        guard isNonZero(domain), isNonZero(nf0), isNonZero(nf1), isNonZero(cm0), isNonZero(cm1),
              nf0 != nf1, cm0 != cm1 else {
            throw SpliffVerifyError.invalidStatementField("invalid commitments or nullifiers")
        }

        if action == SpliffConstants.actFillOrder || action == SpliffConstants.actCrossPair {
            guard priceE6 > 0 else {
                throw SpliffVerifyError.invalidStatementField("missing priceE6")
            }
        }
        if action >= SpliffConstants.actCreateOrder && action <= SpliffConstants.actCrossPair {
            guard isNonZero(terms) else {
                throw SpliffVerifyError.invalidStatementField("missing policy commitment")
            }
        }

        return SpliffStatement(
            action: action,
            asset: asset,
            branch: branch,
            domain: domain,
            anchor: anchor,
            nf0: nf0,
            nf1: nf1,
            cm0: cm0,
            cm1: cm1,
            terms: terms,
            amountIn: amountIn,
            amountOut: amountOut,
            priceE6: priceE6,
            confE6: confE6,
            slot: slot,
            remaining: remaining,
            nextSlot: nextSlot
        )
    }
}

public enum SpliffVerifier {
    // MARK: - Little-Bit-First Fixed-Width Unpacking (`w = 31` roots, `w = 22` signed responses)

    public static func unpackUnsigned(
        from data: Data,
        offset: Int,
        count: Int,
        bitWidth: Int
    ) -> [UInt32]? {
        let totalBits = count * bitWidth
        guard totalBits % 8 == 0 else { return nil }
        let byteLen = totalBits / 8
        guard offset + byteLen <= data.count else { return nil }

        var out = [UInt32]()
        out.reserveCapacity(count)
        let mask: UInt64 = (1 << bitWidth) - 1
        var acc: UInt64 = 0
        var bits = 0
        var pos = data.startIndex + offset

        for _ in 0..<count {
            while bits < bitWidth {
                acc |= UInt64(data[pos]) << bits
                pos += 1
                bits += 8
            }
            out.append(UInt32(acc & mask))
            acc >>= bitWidth
            bits -= bitWidth
        }
        guard bits == 0 else { return nil }
        return out
    }

    public static func unpackSigned22(from data: Data, offset: Int, count: Int) -> [Int32]? {
        guard let unsigned = unpackUnsigned(from: data, offset: offset, count: count, bitWidth: 22) else {
            return nil
        }
        let signBit: UInt32 = 1 << 21
        let modulus: Int32 = 1 << 22
        return unsigned.map { x in
            x < signBit ? Int32(x) : (Int32(x) - modulus)
        }
    }

    static func readCanonicalRoot(from proof: Data, at offset: Int) throws -> [UInt32] {
        guard let words = unpackUnsigned(
            from: proof,
            offset: offset,
            count: SpliffConstants.nsis,
            bitWidth: SpliffConstants.rootBits
        ) else {
            throw SpliffVerifyError.nonCanonicalRoot
        }
        for w in words where w >= PLSArithmetic.pLS {
            throw SpliffVerifyError.nonCanonicalRoot
        }
        return words
    }

    static func checkNorm(_ z: [Int32]) -> Bool {
        guard z.count == SpliffConstants.leafScalars else { return false }
        var sumSq: UInt64 = 0
        let maxAbs = SpliffConstants.respLInfMax
        let maxL2Sq = SpliffConstants.respL2SqMax
        for x in z {
            if x > maxAbs || x < -maxAbs { return false }
            let ax = UInt64(abs(Int64(x)))
            sumSq &+= ax &* ax
            if sumSq > maxL2Sq { return false }
        }
        return true
    }

    static func expandSparseChallenge(seed32: Data) throws -> [Int32] {
        var c = [Int32](repeating: 0, count: SpliffConstants.ringDeg)
        var count = 0
        var input = Data(capacity: 37)
        input.append(seed32)
        input.append(0)
        input.append(contentsOf: [0, 0, 0, 0])

        for i in 0..<16 {
            if count == SpliffConstants.chalWeight { break }
            var leI = UInt32(i).littleEndian
            withUnsafeBytes(of: &leI) { bytes in
                for b in 0..<4 { input[33 + b] = bytes[b] }
            }
            let buf = Array(SHA256.hash(data: input))
            var j = 0
            while j < 32 && count < SpliffConstants.chalWeight {
                let pos = Int(buf[j])
                if c[pos] == 0 {
                    c[pos] = (buf[j + 1] & 1) != 0 ? -1 : 1
                    count += 1
                }
                j += 2
            }
        }
        guard count == SpliffConstants.chalWeight else {
            throw SpliffVerifyError.insufficientChallengeWeight
        }
        return c
    }

    static func evaluateBridge(_ zHat: [UInt32]) -> [UInt32] {
        var out = [UInt32](repeating: 0, count: SpliffConstants.ringDeg)
        let radix = UInt32(SpliffConstants.radix)
        for i in stride(from: C.leafRings - 1, through: 0, by: -1) {
            let base = i * SpliffConstants.ringDeg
            for k in 0..<SpliffConstants.ringDeg {
                out[k] = PLSArithmetic.add(PLSArithmetic.mul(out[k], radix), zHat[base + k])
            }
        }
        return out
    }

    static func encodePLS(_ words: [UInt32]) -> Data {
        var out = Data(capacity: words.count * 4)
        for w in words {
            var le = w.littleEndian
            withUnsafeBytes(of: &le) { out.append(contentsOf: $0) }
        }
        return out
    }

    static func rankDigest(_ words: [UInt32]) -> Data {
        let bytes = encodePLS(words)
        var acc = Data(count: 32)
        for start in [0, 1024, 3072, 5120] {
            acc = H.sha256(acc, bytes.subdata(in: start..<(start + (start == 0 ? 1024 : 2048))))
        }
        return acc
    }

    static func batch(_ beta: Fp3, _ x: Fp3, _ y: Fp3, _ m: Fp3) -> Fp3 {
        x + beta * (y + beta * m)
    }

    private static func checkOuter(_ statement: Data, _ proof: Data, _ rs: [Fp3]) throws {
        var seed = H.sha256Tagged(C.tagFsU3, statement, proof.prefix(C.wireOuter))
        let beta = Fp3(challenge: seed)
        func field(_ off: Int) throws -> Fp3 {
            guard let x = Fp3.decode(from: proof, at: off) else { throw SpliffVerifyError.nonCanonicalFp3 }
            return x
        }
        func readBatch(_ off: Int) throws -> Fp3 {
            try batch(beta, field(off), field(off + 24), field(off + 48))
        }
        var claim = try readBatch(C.wireTerminal)
        var eq = Fp3.one
        for j in 0..<C.outerRounds {
            let pos = C.wireOuter + 48 * j
            let a = try field(pos)
            let c = try field(pos + 24)
            let b = claim - a - a - c
            seed = H.sha256Tagged(C.tagFsSumcheck, seed, proof.subdata(in: pos..<(pos + 48)))
            let t = Fp3(challenge: seed)
            claim = a + t * (b + t * c)
            eq = eq * (rs[j] * t + (Fp3.one - rs[j]) * (Fp3.one - t))
        }
        guard claim == eq * (try readBatch(C.wirePost)) else { throw SpliffVerifyError.sumcheckMismatch }
    }

    // MARK: - Full SPLF Transcript Verification

    /// Verifies a 288-byte `SpliffStatement` and 40,520-byte `SPLF` proof transcript.
    /// Throws `SpliffVerifyError` with exact reason on rejection.
    public static func verifyOrThrow(statement: Data, proof: Data) throws {
        _ = try SpliffStatement.decode(statement)
        let proof = Data(proof)

        guard proof.count == SpliffConstants.wireSize else {
            throw SpliffVerifyError.invalidProofLength
        }
        for i in SpliffConstants.proofMagic.indices {
            guard proof[proof.startIndex + i] == SpliffConstants.proofMagic[i] else {
                throw SpliffVerifyError.invalidProofMagic
            }
        }
        guard proof[proof.startIndex + 5] == 0,
              proof[proof.startIndex + 6] == 0,
              proof[proof.startIndex + 7] == 0 else {
            throw SpliffVerifyError.invalidProofMagic
        }

        // 1. Validate canonical roots u1, u2, u3, leaf0
        let u1Root = try readCanonicalRoot(from: proof, at: SpliffConstants.wireU1)
        let u2Root = try readCanonicalRoot(from: proof, at: SpliffConstants.wireU2)
        let u3Root = try readCanonicalRoot(from: proof, at: C.wireU3)
        let leaf0Root = try readCanonicalRoot(from: proof, at: SpliffConstants.wireLeaf0)

        // 2. Verify 15 Mersenne-61 Fp3 sumcheck rounds
        let tHash = SmashiesCrypto.sha256Tagged(
            SpliffConstants.tagFsU1,
            statement,
            proof.subdata(in: 0..<SpliffConstants.wireU2)
        )
        var seed = SmashiesCrypto.sha256Tagged(
            SpliffConstants.tagFsU2,
            tHash,
            proof.subdata(in: SpliffConstants.wireU2..<SpliffConstants.wireRounds)
        )
        var claim = Fp3.zero
        var rs: [Fp3] = []

        for pos in stride(from: SpliffConstants.wireRounds, to: SpliffConstants.wireTerminal, by: 48) {
            guard let a = Fp3.decode(from: proof, at: pos),
                  let c = Fp3.decode(from: proof, at: pos + 24) else {
                throw SpliffVerifyError.nonCanonicalFp3
            }
            let b = (claim - (a + a)) - c
            let roundBytes = proof.subdata(in: pos..<(pos + 48))
            let next = SmashiesCrypto.sha256Tagged(SpliffConstants.tagFsSumcheck, seed, roundBytes)
            let r = Fp3(
                a: SmashiesCrypto.readLE64(next, at: 0) & SpliffConstants.p61,
                b: SmashiesCrypto.readLE64(next, at: 8) & SpliffConstants.p61,
                c: SmashiesCrypto.readLE64(next, at: 16) & SpliffConstants.p61
            )
            rs.append(r)
            claim = a + (r * (b + (c * r)))
            seed = next
        }

        guard let term0 = Fp3.decode(from: proof, at: SpliffConstants.wireTerminal),
              let term1 = Fp3.decode(from: proof, at: SpliffConstants.wireTerminal + 24),
              let maskFp = Fp3.decode(from: proof, at: SpliffConstants.wireMask) else {
            throw SpliffVerifyError.nonCanonicalFp3
        }
        guard claim == (term0 * term1) + maskFp else {
            throw SpliffVerifyError.sumcheckMismatch
        }

        try checkOuter(statement, proof, rs)

        // 3. Verify terminal response bounds and cascade bridge targets
        let challengeSeed = proof.subdata(in: SpliffConstants.wireChallenge..<SpliffConstants.wireResponse)
        guard let z = unpackSigned22(
            from: proof,
            offset: SpliffConstants.wireResponse,
            count: SpliffConstants.leafScalars
        ), checkNorm(z) else {
            throw SpliffVerifyError.responseOutOfBounds
        }

        let (_, targets) = bridge(statement, proof, u1Root, u2Root, u3Root, term0, term1)

        // 4. Partial NTT on sparse challenge c and 16-ring response z; recover all rank and projection coefficients
        let cPoly = try expandSparseChallenge(seed32: challengeSeed)
        let cHat = PLSArithmetic.ntt(cPoly)
        let zHat = PLSArithmetic.nttAll(z)

        let bridge = evaluateBridge(zHat)
        let d = bridge.indices.map { i in
            PLSArithmetic.sub(bridge[i], PLSArithmetic.mul(cHat[i], targets[i / C.slotDeg]))
        }

        let az = PLSArithmetic.matVec(key: PLSArithmetic.leafKey, v: zHat)
        let leafC = PLSArithmetic.matVec(key: leaf0Root, v: cHat)
        var tVec = [UInt32](repeating: 0, count: SpliffConstants.nsis)
        for i in 0..<SpliffConstants.nsis {
            tVec[i] = PLSArithmetic.sub(az[i], leafC[i])
        }

        let expectedSeed = SmashiesCrypto.sha256Tagged(
            SpliffConstants.tagFsGauss,
            statement,
            proof.subdata(in: 0..<SpliffConstants.wireChallenge),
            rankDigest(tVec),
            encodePLS(d)
        )
        guard SmashiesCrypto.constantTimeEqual(challengeSeed, expectedSeed) else {
            throw SpliffVerifyError.challengeMismatch
        }
    }

    static func bridge(_ statement: Data, _ proof: Data, _ u1Root: [UInt32], _ u2Root: [UInt32], _ u3Root: [UInt32],
                       _ term0: Fp3, _ term1: Fp3) -> (Data, [UInt32]) {
        let cascadeH = SmashiesCrypto.sha256Tagged(
            SpliffConstants.tagFsCascade,
            statement,
            proof.subdata(in: 0..<SpliffConstants.wireLeaf0)
        )
        var targets = [UInt32](repeating: 0, count: C.slotCount)
        let p = PLSArithmetic.pLS64
        for j in targets.indices {
            let term = (j % 2 == 0) ? term0 : term1
            let u1w = UInt64(u1Root[Int(cascadeH[j])])
            let u2w = UInt64(u2Root[Int(cascadeH[8 + j])])
            let u3w = UInt64(u3Root[Int(cascadeH[16 + j])])
            let hWord = UInt64(SmashiesCrypto.readLE32(cascadeH, at: 4 * j))
            var x = (u1w + u2w + u3w + hWord) % p
            x = (x + (term.a % p)) % p
            x = (x + 15 * (term.b % p)) % p
            x = (x + 225 * (term.c % p)) % p
            targets[j] = UInt32(x)
        }

        return (cascadeH, targets)
    }

    public static func verify(statement: Data, proof: Data) -> Bool {
        do {
            try verifyOrThrow(statement: statement, proof: proof)
            return true
        } catch {
            return false
        }
    }

    // MARK: - Metal-Accelerated blockCommit Convenience

    public static func blockCommit(
        values: [Int32],
        seed: Data,
        used: Int? = nil,
        engine: SmashiesMetalEngine
    ) throws -> (root: [UInt32], usedGPU: Bool) {
        let prepared = PLSArithmetic.prepareBlock(values: values, seed: seed, used: used)
        let batch = try engine.blockCommitBatch([prepared])
        return (batch.roots[0], batch.usedGPU)
    }

    public static func blockCommitBatch(
        blocks: [PLSArithmetic.PreparedBlock],
        engine: SmashiesMetalEngine
    ) throws -> BlockCommitBatchResult {
        try engine.blockCommitBatch(blocks)
    }
}
