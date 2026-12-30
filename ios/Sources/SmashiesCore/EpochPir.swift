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

    static func makeQuery(seed: Data, index: Int, publicSeed: Data? = nil) -> (EncryptedMask, QueryPacket) {
        let k = Int(SmashiesCrypto.sha256(seed)[0])
        let z = smallPoly(seed: seed, label: 1)
        let a = publicPoly(seed: publicSeed ?? seed, label: 2)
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

extension EpochPir {
    public static let onlineBytes = shardSize * 10 / 8
    static let variableBytes = 32 + 4 * 96
    static let packedRows = variableBytes * recordCount * 19 / 8
    static let hintBytes = packedRows + shardSize - variableBytes

    static func header(_ name: String, _ epoch: UInt64, _ first: UInt32) -> Data {
        Data(name.utf8) + Data([0]) + SmashiesCrypto.le64(epoch) + SmashiesCrypto.le32(first)
    }

    static func seedA(_ root: Data) -> Data {
        SmashiesCrypto.sha256(Data([SpliffConstants.tagEpochPir, 7]), root)
    }

    static func packSwitched(_ words: [UInt32], bits: Int) throws -> Data {
        let p = PLSArithmetic.pLS64
        guard [10, 14, 19].contains(bits), words.count * bits % 8 == 0 else {
            throw TransportError.invalid("Bad packed dimensions")
        }
        var bytes = Data(capacity: words.count * bits / 8)
        var acc: UInt64 = 0
        var n = 0
        let levels = UInt64(1) << bits
        for x in words {
            guard x < PLSArithmetic.pLS else { throw TransportError.invalid("Noncanonical coefficient") }
            let y = ((UInt64(x) * levels + p / 2) / p) % levels
            acc |= y << n
            n += bits
            while n >= 8 {
                bytes.append(UInt8(truncatingIfNeeded: acc))
                acc >>= 8
                n -= 8
            }
        }
        return bytes
    }

    static func lift(_ bytes: Data, bits: Int) -> [UInt32] {
        var words: [UInt32] = []
        words.reserveCapacity(bytes.count * 8 / bits)
        var acc: UInt64 = 0
        var n = 0
        let levels = UInt64(1) << bits
        for b in bytes {
            acc |= UInt64(b) << n
            n += 8
            if n >= bits {
                let x = acc & (levels - 1)
                words.append(UInt32((x * PLSArithmetic.pLS64 + levels / 2) / levels))
                acc >>= bits
                n -= bits
            }
        }
        return words
    }

    public static func encodeReply(_ words: [UInt32]) throws -> Data {
        guard words.count == shardSize else { throw TransportError.invalid("Invalid row count") }
        return try Data("EPQR\0".utf8) + packSwitched(words, bits: 10)
    }

    public static func decodeReply(_ raw: Data) throws -> [UInt32] {
        guard raw.count == 5 + onlineBytes, raw.starts(with: "EPQR\0".utf8) else {
            throw TransportError.invalid("Invalid PIR reply")
        }
        return lift(raw.dropFirst(5), bits: 10)
    }

    struct Hint: Sendable {
        let root, witness: Data
        let rows: [Int32]
        init(raw: Data, epoch: UInt64, first: UInt32, gaps: Bool) throws {
            let end = 81 + hintBytes
            guard (end...(end + (gaps ? 8703 : 0))).contains(raw.count),
                raw.starts(with: header("EPQH", epoch, first)) else {
                throw TransportError.invalid("Invalid hint frame")
            }
            root = Data(raw.dropFirst(17).prefix(32))
            guard root != SmashiesCrypto.zero32, raw.dropFirst(49).prefix(32) == seedA(root) else {
                throw TransportError.invalid("Invalid hint seed")
            }
            witness = Data(raw.dropFirst(end))
            var expanded = lift(raw.dropFirst(81).prefix(packedRows), bits: 19).map(Int32.init)
            expanded.reserveCapacity(epochBytes)
            let a = publicPoly(seed: seedA(root), label: 2)
            let ones = [UInt32](repeating: 1, count: recordCount)
            let unit = PLSArithmetic.ntt(
                PLSArithmetic.ringProduct(PLSArithmetic.ntt(ones), PLSArithmetic.ntt(a)), inverse: true)
            // The shared upper path encodes constant rows. Reconstruct and
            // round the same polynomial for every occurrence of a byte.
            var byByte: [UInt8: [Int32]] = [:]
            for d in raw.dropFirst(81 + packedRows).prefix(shardSize - variableBytes) {
                if byByte[d] == nil {
                    let row = unit.map { UInt32(UInt64(d) * UInt64($0) % PLSArithmetic.pLS64) }
                    byByte[d] = try lift(packSwitched(row, bits: 19), bits: 19).map(Int32.init)
                }
                expanded.append(contentsOf: byByte[d]!)
            }
            rows = expanded
        }
    }

    actor Cache {
        private var entry: (Data, Hint)?
        func read(_ id: Data) -> Hint? { entry?.0 == id ? entry?.1 : nil }
        func store(_ id: Data, _ value: Hint) { entry = (id, value) }
    }

    static func foldedRequest(
        seed: Data, epoch: UInt64, first: UInt32, index: UInt8, root: Data
    ) -> (Data, QueryPacket) {
        let (mask, request) = makeQuery(seed: seed, index: Int(index), publicSeed: seedA(root))
        let k = request.rotation
        var raw = header("EPQQ", epoch, first)
        for i in 0..<256 {
            let term = i <= k ? mask.b[k-i] : PLSArithmetic.sub(0, mask.b[256+k-i])
            raw.append(SmashiesCrypto.le32(PLSArithmetic.sub(UInt32(request.query[i]), term)))
        }
        return (raw, request)
    }

    static func recoverCompressed(
        _ response: Data, _ request: QueryPacket, _ index: Int, _ hint: Hint, _ engine: SmashiesMetalEngine
    ) throws -> SyncOutcome {
        let words = try decodeReply(response)
        let (products, gpu) = try engine.epochPirInnerProducts(rows: hint.rows, vector: request.zWeights)
        var record = Data(capacity: shardSize)
        for (w, h) in zip(words, products) {
            let phase = PLSArithmetic.add(w, h)
            let x = PLSArithmetic.add(phase, PLSArithmetic.pirRadius) / PLSArithmetic.pirDelta
            guard x < 256 else { throw TransportError.invalid("PIR decoding failed") }
            record.append(UInt8(x))
        }
        guard let leaf = MerkleTree4.verifyRetrievedShard(rawShard: record, index: index, expectedRoot: hint.root)
        else { throw TransportError.invalid("PIR path mismatch") }
        return SyncOutcome(leafCommitment: leaf, shardBytes: record, usedGPU: gpu)
    }

    private static func checkGaps(_ hint: Hint, account: Data) throws {
        let tag = SpliffConstants.tagTachyon
        func parent(_ a: Data, _ b: Data) -> Data { SmashiesCrypto.sha256(Data([tag, 1]), a, b) }
        var pos = 0
        var leaves: [Data] = []
        let raw = hint.witness
        func walk(_ depth: Int) throws -> Data {
            guard depth < 256, pos < raw.count else { throw TransportError.invalid("Invalid gap tree") }
            let kind = raw[pos]
            pos += 1
            if kind == 1 {
                let left = try walk(depth + 1)
                return try parent(left, walk(depth + 1))
            }
            guard kind == 0, pos + 32 <= raw.count, leaves.count < 256 else {
                throw TransportError.invalid("Invalid gap leaf")
            }
            let leaf = raw.subdata(in: pos..<(pos + 32))
            leaves.append(leaf)
            pos += 32
            return leaf
        }
        let pad = SmashiesCrypto.sha256(Data([tag]))
        var root = try walk(0)
        var blank = pad
        for _ in 0..<account[41] {
            root = parent(root, blank)
            blank = parent(blank, blank)
        }
        guard pos == raw.count, root == account[56..<88] else { throw TransportError.invalid("Gap root mismatch") }
        while leaves.count < 256 { leaves.append(pad) }
        guard MerkleTree4.buildShards(leaves: leaves).root == hint.root else {
            throw TransportError.invalid("Gap delivery root mismatch")
        }
    }

    static func checkAnchor(
        _ hint: Hint, epoch: UInt64, first: UInt32, vault: Data, address: Data, shard: UInt8?, account: Data
    ) throws {
        let data = Data(account)
        let error = TransportError.invalid("Wrong finalized PIR anchor")
        if let shard {
            guard first == 0, data.count == 120, data.starts(with: "SPLFTCH1".utf8), data[8..<40] == vault,
                data[40] == shard, (1...24).contains(data[41]), SmashiesCrypto.readLE64(data, at: 48) == epoch
            else { throw error }
            try checkGaps(hint, account: data)
        } else {
            try checkNoteAnchor(hint.root, epoch: epoch, vault: vault, address: address, data: data)
        }
    }

    static func checkNoteAnchor(_ root: Data, epoch: UInt64, vault: Data, address: Data, data: Data) throws {
        let error = TransportError.invalid("Wrong finalized note root")
        guard root.count == 32, root != SmashiesCrypto.zero32 else { throw error }
        if address == vault {
            let history = 392 + SpliffConstants.treeDepth * 4 * 32
            guard data.count == history + 32 * SpliffConstants.rootHistory, data.starts(with: "SPLFVLT1".utf8),
                SmashiesCrypto.readLE64(data, at: 136) >> 34 == epoch,
                stride(from: history, to: data.count, by: 32).contains(where: { data[$0..<($0+32)] == root })
            else { throw error }
        } else {
            guard data.count == 80, data.starts(with: "SPLFEPC1".utf8), data[8..<40] == vault,
                SmashiesCrypto.readLE64(data, at: 40) == epoch, data.suffix(32) == root
            else { throw error }
        }
    }
}

extension EpochPir {
    // The lower four path levels vary within a page. Pack these and the
    // commitment as 832 nibbles in four rings. The upper path is common.
    static func packedRequest(epoch: UInt64, first: UInt32, index: UInt8) -> (Data, [Int32]) {
        let seed = SymmetricKey(size: .bits256).withUnsafeBytes { Data($0) }
        let secret = SymmetricKey(size: .bits256).withUnsafeBytes { Data($0) }
        let z = smallPoly(seed: secret, label: 1)
        let zHat = PLSArithmetic.ntt(z)
        var body = header("EPQS", epoch, first) + seed
        body.reserveCapacity(262193)
        for i in 0..<256 {
            let a = publicPoly(seed: seed, label: UInt8(i))
            let error = smallPoly(seed: SmashiesCrypto.sha256(secret, Data([UInt8(i)])), label: 5)
            let product = PLSArithmetic.ntt(
                PLSArithmetic.ringProduct(zHat, PLSArithmetic.ntt(a)), inverse: true)
            for j in 0..<256 {
                let value = PLSArithmetic.add(product[j], PLSArithmetic.fromSigned(error[j]))
                let selector: UInt32 = j == 0 && i == Int(index) ? PLSArithmetic.pLS / 16 : 0
                body.append(SmashiesCrypto.le32(PLSArithmetic.add(value, selector)))
            }
        }
        return (body, z)
    }

    static func recoverPacked(_ response: Data, z: [Int32], index: Int, root: Data) throws -> SyncOutcome {
        guard response.count == 4229, response.starts(with: "EPQP\0".utf8) else {
            throw TransportError.invalid("Invalid packed reply")
        }
        let u = lift(response.dropFirst(5).prefix(1792), bits: 14)
        let v = lift(response.dropFirst(1797).prefix(1280), bits: 10)
        let unit = PLSArithmetic.pLS / 16
        let zHat = PLSArithmetic.ntt(z)
        var record = Data(count: variableBytes)
        for start in stride(from: 0, to: 1024, by: 256) {
            let a = PLSArithmetic.ntt(Array(u[start..<(start + 256)]))
            let mask = PLSArithmetic.ntt(PLSArithmetic.ringProduct(zHat, a), inverse: true)
            for j in 0..<256 {
                let pos = start + j
                let phase = PLSArithmetic.sub(v[pos], mask[j])
                let x = PLSArithmetic.add(phase, unit / 2) / unit
                guard x < 16, pos < 832 || x == 0 else { throw TransportError.invalid("Invalid digit") }
                if pos < 832 { record[pos / 2] |= UInt8(x) << (4 * (pos % 2)) }
            }
        }
        record.append(response.dropFirst(3077))
        guard let leaf = MerkleTree4.verifyRetrievedShard(rawShard: record, index: index, expectedRoot: root)
        else { throw TransportError.invalid("PIR path mismatch") }
        return SyncOutcome(leafCommitment: leaf, shardBytes: record, usedGPU: false)
    }
}
