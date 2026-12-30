// SPDX-License-Identifier: AGPL-3.0-only
// EpochPIR + vPIR client/server arithmetic, 1568-byte shard verification, and Tachyon gap digests
// matching `lean/Smashies/Protocol/EpochPir.lean` and `web/src/private-sync.js` byte-for-byte.

import CryptoKit
import Foundation
import SmashiesMetal

public enum EpochPir {
    public static let shardSize = SpliffConstants.epochPirShardBytes // 1568 bytes
    public static let recordCount = SpliffConstants.epochPirRecordCount // 256
    public static let epochBytes = SpliffConstants.epochPirEpochBytes // 401,408 bytes

    public struct EncryptedMask: Sendable {
        public let a: [UInt32] // 256 canonical residues
        public let b: [UInt32] // 256 canonical residues
    }

    public struct PreparedDatabase: Sendable {
        public let dbRowsFlat: [Int32]   // 1568 * 256 (bytes 0..255)
        public let uMatrixFlat: [Int32]  // 1568 * 256 (canonical < P_LS)
        public let vMatrixFlat: [UInt32] // 1568 * 256 (canonical < P_LS)
    }

    public struct QueryPacket: Sendable {
        public let rotation: Int         // 0 ..< 256
        public let query: [Int32]        // 256 canonical residues
        public let zWeights: [Int32]     // 256 signed rotation weights for client recovery
    }

    public struct SyncOutcome: Sendable {
        public let leafCommitment: Data  // 32-byte authenticated leaf
        public let shardBytes: Data      // 1568-byte authenticated shard
        public let usedGPU: Bool
    }

    // MARK: - Samplers & Negacyclic Ring Helpers

    private static func draw(seed: Data, label: UInt8, index: Int) -> Data {
        var hasher = SHA256()
        hasher.update(data: Data([SpliffConstants.tagEpochPir, label]))
        hasher.update(data: seed)
        hasher.update(data: Data([UInt8(index)]))
        return Data(hasher.finalize())
    }

    public static func publicPoly(seed: Data, label: UInt8) -> [UInt32] {
        var out = [UInt32](repeating: 0, count: 256)
        let p = PLSArithmetic.pLS64
        for i in 0..<256 {
            let bytes = draw(seed: seed, label: label, index: i)
            var x: UInt64 = 0
            for j in stride(from: 31, through: 0, by: -1) {
                x = (256 &* x &+ UInt64(bytes[j])) % p
            }
            out[i] = UInt32(x)
        }
        return out
    }

    public static func smallPoly(seed: Data, label: UInt8) -> [Int32] {
        var out = [Int32](repeating: 0, count: 256)
        for i in 0..<256 {
            let b = draw(seed: seed, label: label, index: i)
            out[i] = Int32(b[0] & 3) - Int32(b[1] & 3)
        }
        return out
    }

    /// Negacyclic adjoint: `rev(p)[0] = p[0]`, `rev(p)[j] = -p[256 - j]` for `j > 0`.
    public static func conjugate(_ p: [UInt32]) -> [UInt32] {
        precondition(p.count == 256)
        var out = [UInt32](repeating: 0, count: 256)
        out[0] = p[0]
        for j in 1..<256 {
            out[j] = PLSArithmetic.sub(0, p[256 - j])
        }
        return out
    }

    /// Positive negacyclic shift `X^k * p mod (X^256 + 1)`.
    public static func negacyclicShift(_ p: [UInt32], by k: Int) -> [UInt32] {
        precondition(p.count == 256 && k >= 0 && k < 256)
        var out = [UInt32](repeating: 0, count: 256)
        for i in 0..<256 {
            if i < k {
                out[i] = PLSArithmetic.sub(0, p[256 + i - k])
            } else {
                out[i] = p[i - k]
            }
        }
        return out
    }

    /// Signed client rotation weights such that `inner(u, weights) == mul(z, u)[rotation]`.
    public static func rotationWeights(z: [Int32], rotation: Int) -> [Int32] {
        precondition(z.count == 256 && rotation >= 0 && rotation < 256)
        var w = [Int32](repeating: 0, count: 256)
        for i in 0..<256 {
            if i <= rotation {
                w[i] = z[rotation - i]
            } else {
                w[i] = -z[256 + rotation - i]
            }
        }
        return w
    }

    // MARK: - Canonical 256-Note Research Fixture (matches `EpochPir.fixture` in Lean)

    public static func fixture(domain: Data = SmashiesCrypto.sha256(Data("epoch".utf8))) -> (root: Data, shards: [Data]) {
        precondition(domain.count == 32)
        var leaves = [Data]()
        leaves.reserveCapacity(recordCount)
        for i in 0..<recordCount {
            let pk = SmashiesCrypto.ownerPk(SmashiesCrypto.sha256(SmashiesCrypto.le32(UInt32(i))))
            let salt = SmashiesCrypto.sha256(SmashiesCrypto.le32(UInt32(256 + i)))
            let cm = SmashiesCrypto.noteCommit(
                domain: domain,
                asset: SpliffConstants.assetMintA,
                value: UInt64(1 + i),
                pk: pk,
                salt: salt
            )
            leaves.append(cm)
        }
        return MerkleTree4.buildShards(leaves: leaves)
    }

    // MARK: - Setup, Query, Serve, and Authenticated Recovery

    public static func encryptMask(
        a: [UInt32],
        z: [Int32],
        mask: [UInt32],
        err: [Int32]
    ) -> EncryptedMask {
        let za = PLSArithmetic.ntt(
            PLSArithmetic.ringProduct(PLSArithmetic.ntt(z), PLSArithmetic.ntt(a)),
            inverse: true
        )
        let revMask = conjugate(mask)
        var b = [UInt32](repeating: 0, count: 256)
        for i in 0..<256 {
            let sum = PLSArithmetic.add(za[i], revMask[i])
            b[i] = PLSArithmetic.add(sum, PLSArithmetic.fromSigned(err[i]))
        }
        return EncryptedMask(a: a, b: b)
    }

    public static func prepareDatabase(shards: [Data], mask: EncryptedMask) -> PreparedDatabase {
        prepareRows(shards: shards, mask: mask, rows: 0..<shardSize)
    }

    private static func prepareRows(shards: [Data], mask: EncryptedMask, rows: Range<Int>) -> PreparedDatabase {
        precondition(shards.count == recordCount)
        let aHat = PLSArithmetic.ntt(mask.a)
        let bHat = PLSArithmetic.ntt(mask.b)

        var dbRowsFlat = [Int32](repeating: 0, count: rows.count * recordCount)
        var uMatrixFlat = [Int32](repeating: 0, count: rows.count * recordCount)
        var vMatrixFlat = [UInt32](repeating: 0, count: rows.count * recordCount)

        var rowU32 = [UInt32](repeating: 0, count: recordCount)
        for (row, j) in rows.enumerated() {
            let base = row * recordCount
            for i in 0..<recordCount {
                let byteVal = shards[i][shards[i].startIndex + j]
                dbRowsFlat[base + i] = Int32(byteVal)
                rowU32[i] = UInt32(byteVal)
            }
            let rowHat = PLSArithmetic.ntt(rowU32)
            let uRow = PLSArithmetic.ntt(PLSArithmetic.ringProduct(rowHat, aHat), inverse: true)
            let vRow = PLSArithmetic.ntt(PLSArithmetic.ringProduct(rowHat, bHat), inverse: true)
            for i in 0..<recordCount {
                uMatrixFlat[base + i] = Int32(uRow[i])
                vMatrixFlat[base + i] = vRow[i]
            }
        }
        return PreparedDatabase(
            dbRowsFlat: dbRowsFlat,
            uMatrixFlat: uMatrixFlat,
            vMatrixFlat: vMatrixFlat
        )
    }

    static func makeQuery(seed: Data, index: Int) -> (EncryptedMask, QueryPacket) {
        let k = Int(SmashiesCrypto.sha256(seed)[0])
        let z = smallPoly(seed: seed, label: 1)
        let a = publicPoly(seed: seed, label: 2)
        let publicA = publicPoly(seed: Data("smashies-epoch-public".utf8), label: 3)
        let s = smallPoly(seed: seed, label: 4)
        let mask = PLSArithmetic.ntt(
            PLSArithmetic.ringProduct(PLSArithmetic.ntt(s), PLSArithmetic.ntt(publicA)),
            inverse: true
        )
        let setup = encryptMask(a: a, z: z, mask: mask, err: smallPoly(seed: seed, label: 5))

        let shiftedMask = negacyclicShift(mask, by: k)
        let qErr = smallPoly(seed: seed, label: 6)
        var query = [Int32](repeating: 0, count: 256)
        for i in 0..<256 {
            var v = PLSArithmetic.add(shiftedMask[i], PLSArithmetic.fromSigned(qErr[i]))
            if i == index {
                v = PLSArithmetic.add(v, PLSArithmetic.pirDelta)
            }
            query[i] = Int32(v)
        }
        let zWeights = rotationWeights(z: z, rotation: k)

        return (setup, QueryPacket(rotation: k, query: query, zWeights: zWeights))
    }

    /// Runs a complete blind EpochPIR retrieval + 16-level 4-ary SHA-256 vPIR Merkle check
    /// using the Metal `pls_epoch_pir_batch` kernel (or CPU fallback).
    public static func syncDatabase(
        seed: Data,
        expectedRoot: Data,
        shards: [Data],
        index: Int,
        engine: SmashiesMetalEngine,
        tamperFirstByte: Bool = false,
        onBuffersLive: () -> Void = {}
    ) throws -> SyncOutcome? {
        guard shards.count == recordCount,
              expectedRoot.count == 32,
              index >= 0 && index < recordCount,
              shards.allSatisfy({ $0.count == shardSize }) else {
            return nil
        }

        let (setup, request) = makeQuery(seed: seed, index: index)
        // Use one rotation for the whole record, including the last short
        // batch. Bound the three host matrices and two Metal copies together.
        let batchRows = 128
        var recovered = Data(count: shardSize)
        var usedGPU = true
        for start in stride(from: 0, to: shardSize, by: batchRows) {
            let rows = start..<min(start + batchRows, shardSize)
            let batch = try autoreleasepool {
                let db = prepareRows(shards: shards, mask: setup, rows: rows)
                var v = (0..<rows.count).map { db.vMatrixFlat[$0 * recordCount + request.rotation] }
                if tamperFirstByte && start == 0 {
                    v[0] = PLSArithmetic.sub(v[0], PLSArithmetic.pirDelta)
                }
                return try engine.epochPirBatch(
                    dbRows: db.dbRowsFlat, uMatrix: db.uMatrixFlat, vAtRot: v,
                    query: request.query, zWeights: request.zWeights, onBuffersLive: onBuffersLive)
            }
            usedGPU = usedGPU && batch.usedGPU
            for (offset, word) in batch.decodedWords.enumerated() {
                guard word <= 255 else { return nil }
                recovered[start + offset] = UInt8(word)
            }
        }

        guard let leaf = MerkleTree4.verifyRetrievedShard(
            rawShard: recovered,
            index: index,
            expectedRoot: expectedRoot
        ) else {
            return nil
        }

        return SyncOutcome(leafCommitment: leaf, shardBytes: recovered, usedGPU: usedGPU)
    }

    // MARK: - Tachyon Non-Membership Gap Transport Digests (`TAG_TACHYON = 0x3A`)

    /// Builds 256 sorted Tachyon gap-interval digests matching `private-sync.js`'s `gapShards`.
    public static func tachyonGapDigests(spentNullifiers32: [Data]) -> [Data] {
        // Sort unique 32-byte big-endian digests ascending; add 1 to each cut as 33-byte LE.
        let unique = Array(Set(spentNullifiers32.filter { $0.count == 32 })).sorted { a, b in
            for i in 0..<32 {
                let x = a[a.startIndex + i]
                let y = b[b.startIndex + i]
                if x != y { return x < y }
            }
            return false
        }
        precondition(unique.count < 256, "Tachyon gap window full")

        func be32PlusOneAsLE33(_ d: Data) -> Data {
            var out = Data(repeating: 0, count: 33)
            var carry: UInt16 = 1
            for i in 0..<32 {
                let v = UInt16(d[d.startIndex + (31 - i)]) + carry
                out[i] = UInt8(v & 0xff)
                carry = v >> 8
            }
            out[32] = UInt8(carry)
            return out
        }

        var ends = [Data]()
        ends.reserveCapacity(unique.count + 2)
        ends.append(Data(repeating: 0, count: 33)) // 0
        for item in unique {
            ends.append(be32PlusOneAsLE33(item))
        }
        var maxEnd = Data(repeating: 0, count: 33)
        maxEnd[0] = 1
        maxEnd[32] = 1 // 2^256 + 1
        ends.append(maxEnd)

        let padDigest = SmashiesCrypto.sha256Tagged(SpliffConstants.tagTachyon)
        var out = [Data]()
        out.reserveCapacity(256)
        for i in 0..<256 {
            if i < ends.count - 1 {
                out.append(SmashiesCrypto.sha256Tagged(SpliffConstants.tagTachyon, ends[i], ends[i + 1]))
            } else {
                out.append(padDigest)
            }
        }
        return out
    }
}
