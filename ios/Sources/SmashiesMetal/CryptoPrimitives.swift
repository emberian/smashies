// SPDX-License-Identifier: AGPL-3.0-only
// Cryptographic primitives: SHA-256 helpers, Fp3 over P61 = 2^61 - 1, 4-ary Merkle tree,
// note commitments, nullifiers, and exact wide-integer comparisons.

import CryptoKit
import Foundation

public enum SmashiesCrypto {
    public static let zero32 = Data(repeating: 0, count: 32)

    @inline(__always)
    public static func sha256(_ parts: Data...) -> Data {
        var hasher = SHA256()
        for part in parts {
            hasher.update(data: part)
        }
        return Data(hasher.finalize())
    }

    @inline(__always)
    public static func sha256Array(_ parts: [Data]) -> Data {
        var hasher = SHA256()
        for part in parts {
            hasher.update(data: part)
        }
        return Data(hasher.finalize())
    }

    @inline(__always)
    public static func sha256Tagged(_ tag: UInt8, _ parts: Data...) -> Data {
        var hasher = SHA256()
        var t = tag
        withUnsafeBytes(of: &t) { hasher.update(bufferPointer: $0) }
        for part in parts {
            hasher.update(data: part)
        }
        return Data(hasher.finalize())
    }

    @inline(__always)
    public static func le32(_ value: UInt32) -> Data {
        var v = value.littleEndian
        return withUnsafeBytes(of: &v) { Data($0) }
    }

    @inline(__always)
    public static func le64(_ value: UInt64) -> Data {
        var v = value.littleEndian
        return withUnsafeBytes(of: &v) { Data($0) }
    }

    @inline(__always)
    public static func readLE32(_ data: Data, at offset: Int) -> UInt32 {
        let b0 = UInt32(data[data.startIndex + offset])
        let b1 = UInt32(data[data.startIndex + offset + 1]) << 8
        let b2 = UInt32(data[data.startIndex + offset + 2]) << 16
        let b3 = UInt32(data[data.startIndex + offset + 3]) << 24
        return b0 | b1 | b2 | b3
    }

    @inline(__always)
    public static func readLE64(_ data: Data, at offset: Int) -> UInt64 {
        var acc: UInt64 = 0
        let base = data.startIndex + offset
        for i in 0..<8 {
            acc |= UInt64(data[base + i]) << (8 * i)
        }
        return acc
    }

    public static func hexEncode(_ data: Data) -> String {
        let lut: [UInt8] = Array("0123456789abcdef".utf8)
        var out = [UInt8]()
        out.reserveCapacity(data.count * 2)
        for byte in data {
            out.append(lut[Int(byte >> 4)])
            out.append(lut[Int(byte & 0x0f)])
        }
        return String(decoding: out, as: UTF8.self)
    }

    public static func hexDecode(_ hex: String) -> Data? {
        let chars = Array(hex.utf8)
        guard chars.count % 2 == 0 else { return nil }
        var out = Data(capacity: chars.count / 2)
        func nib(_ c: UInt8) -> UInt8? {
            if c >= 48 && c <= 57 { return c - 48 }
            if c >= 97 && c <= 102 { return c - 87 }
            if c >= 65 && c <= 70 { return c - 55 }
            return nil
        }
        var i = 0
        while i < chars.count {
            guard let hi = nib(chars[i]), let lo = nib(chars[i + 1]) else { return nil }
            out.append((hi << 4) | lo)
            i += 2
        }
        return out
    }

    /// Constant-time equality over equal-length byte buffers.
    public static func constantTimeEqual(_ a: Data, _ b: Data) -> Bool {
        guard a.count == b.count else { return false }
        var diff: UInt8 = 0
        for (x, y) in zip(a, b) {
            diff |= x ^ y
        }
        return diff == 0
    }

    /// Exact unsigned 128-bit comparison: `a * b <= c * d`.
    public static func mulLE(_ a: UInt64, _ b: UInt64, _ c: UInt64, _ d: UInt64) -> Bool {
        let lhs = a.multipliedFullWidth(by: b)
        let rhs = c.multipliedFullWidth(by: d)
        if lhs.high != rhs.high {
            return lhs.high < rhs.high
        }
        return lhs.low <= rhs.low
    }

    // MARK: - Domain-Separated Commitments

    public static func ownerPk(_ sk: Data) -> Data {
        precondition(sk.count == 32)
        return sha256Tagged(SpliffConstants.tagOwnerPk, sk)
    }

    public static func noteCommit(
        domain: Data,
        asset: UInt8,
        value: UInt64,
        pk: Data,
        salt: Data
    ) -> Data {
        precondition(domain.count == 32 && pk.count == 32 && salt.count == 32)
        return sha256Tagged(
            SpliffConstants.tagNoteCommit,
            domain,
            Data([asset]),
            le64(value),
            pk,
            salt
        )
    }

    public static func nullifier(
        domain: Data,
        sk: Data,
        cm: Data,
        index: UInt32,
        dummy: Bool = false
    ) -> Data {
        precondition(domain.count == 32 && sk.count == 32 && cm.count == 32)
        let tag = dummy ? SpliffConstants.tagDummyNf : SpliffConstants.tagNullifier
        return sha256Tagged(tag, domain, sk, cm, le32(index))
    }

    public static func regimeIndex(slot: UInt64, priceE6: UInt64, confE6: UInt64) -> Int? {
        guard priceE6 > 0 else { return nil }
        // ceil(confE6 * 10000 / priceE6) clamped to 15 without overflow
        let prod = confE6.multipliedFullWidth(by: 10_000)
        // Compute (prod + priceE6 - 1) / priceE6; clamp early if >= 15
        let threshold = priceE6.multipliedFullWidth(by: 15)
        let volBucket: Int
        let numeratorAdd = prod.low.addingReportingOverflow(priceE6 - 1)
        let numHigh = prod.high &+ (numeratorAdd.overflow ? 1 : 0)
        let numLow = numeratorAdd.partialValue
        if numHigh > threshold.high || (numHigh == threshold.high && numLow >= threshold.low) {
            volBucket = 15
        } else {
            let (q, _) = priceE6.dividingFullWidth((high: numHigh, low: numLow))
            volBucket = min(15, Int(q))
        }
        let timeBucket = Int((slot / 9_000) % 16)
        return timeBucket * 16 + volBucket
    }
}

// MARK: - Mersenne-61 Cubic Extension Fp3 = F_{2^61 - 1}[X] / (X^3 - 5)

public struct Fp3: Equatable, Sendable {
    public let a: UInt64
    public let b: UInt64
    public let c: UInt64

    public static let p61: UInt64 = SpliffConstants.p61
    public static let zero = Fp3(a: 0, b: 0, c: 0)
    public static let one = Fp3(a: 1, b: 0, c: 0)

    public init(a: UInt64, b: UInt64, c: UInt64) {
        self.a = Fp3.reduce61(a)
        self.b = Fp3.reduce61(b)
        self.c = Fp3.reduce61(c)
    }

    @inline(__always)
    public static func reduce61(_ x: UInt64) -> UInt64 {
        let t = (x & p61) &+ (x >> 61)
        return t >= p61 ? (t &- p61) : t
    }

    @inline(__always)
    public static func add61(_ x: UInt64, _ y: UInt64) -> UInt64 {
        let s = x &+ y
        let t = (s & p61) &+ (s >> 61)
        return t >= p61 ? (t &- p61) : t
    }

    @inline(__always)
    public static func sub61(_ x: UInt64, _ y: UInt64) -> UInt64 {
        add61(x, p61 &- y)
    }

    @inline(__always)
    public static func mul61(_ x: UInt64, _ y: UInt64) -> UInt64 {
        let (hi, lo) = x.multipliedFullWidth(by: y)
        // x, y < 2^61 => x*y < 2^122 => hi < 2^58 => (hi << 3) < 2^61
        let sum = (lo & p61) &+ (lo >> 61) &+ (hi << 3)
        let t = (sum & p61) &+ (sum >> 61)
        return t >= p61 ? (t &- p61) : t
    }

    public static func + (lhs: Fp3, rhs: Fp3) -> Fp3 {
        Fp3(
            a: add61(lhs.a, rhs.a),
            b: add61(lhs.b, rhs.b),
            c: add61(lhs.c, rhs.c)
        )
    }

    public static func - (lhs: Fp3, rhs: Fp3) -> Fp3 {
        Fp3(
            a: sub61(lhs.a, rhs.a),
            b: sub61(lhs.b, rhs.b),
            c: sub61(lhs.c, rhs.c)
        )
    }

    public static func * (lhs: Fp3, rhs: Fp3) -> Fp3 {
        if #available(iOS 18, macOS 15, *) {
            // The largest product sum is < 11 * 2^122. Fold twice at bit 61.
            func reduce(_ x: UInt128) -> UInt64 {
                let t = (x & UInt128(p61)) + (x >> 61)
                return reduce61(UInt64(t & UInt128(p61)) + UInt64(t >> 61))
            }
            let a = UInt128(lhs.a), b = UInt128(lhs.b), c = UInt128(lhs.c)
            let d = UInt128(rhs.a), e = UInt128(rhs.b), f = UInt128(rhs.c)
            return Fp3(a: reduce(a*d + 5*(b*f + c*e)),
                       b: reduce(a*e + b*d + 5*c*f), c: reduce(a*f + b*e + c*d))
        }
        let nr = SpliffConstants.fp3Nonresidue
        let aa = mul61(lhs.a, rhs.a)
        let bfce = add61(mul61(lhs.b, rhs.c), mul61(lhs.c, rhs.b))
        let r0 = add61(aa, mul61(nr, bfce))

        let aebd = add61(mul61(lhs.a, rhs.b), mul61(lhs.b, rhs.a))
        let cf = mul61(lhs.c, rhs.c)
        let r1 = add61(aebd, mul61(nr, cf))

        let afbe = add61(mul61(lhs.a, rhs.c), mul61(lhs.b, rhs.b))
        let r2 = add61(afbe, mul61(lhs.c, rhs.a))
        return Fp3(a: r0, b: r1, c: r2)
    }

    public static func decode(from data: Data, at offset: Int) -> Fp3? {
        guard offset + 24 <= data.count else { return nil }
        let a = SmashiesCrypto.readLE64(data, at: offset)
        let b = SmashiesCrypto.readLE64(data, at: offset + 8)
        let c = SmashiesCrypto.readLE64(data, at: offset + 16)
        guard a < p61 && b < p61 && c < p61 else { return nil }
        return Fp3(a: a, b: b, c: c)
    }
}

// MARK: - 4-ary SHA-256 Shielded Note Merkle Tree (Depth 7, Capacity 16,384)

public enum MerkleTree4 {
    public static func parent(_ c0: Data, _ c1: Data, _ c2: Data, _ c3: Data) -> Data {
        precondition(c0.count == 32 && c1.count == 32 && c2.count == 32 && c3.count == 32)
        return SmashiesCrypto.sha256Tagged(SpliffConstants.tagMerkleNode, c0, c1, c2, c3)
    }

    public static let emptyRoots: [Data] = {
        var roots = [SmashiesCrypto.zero32]
        for _ in 0..<SpliffConstants.treeDepth {
            let prev = roots[roots.count - 1]
            roots.append(parent(prev, prev, prev, prev))
        }
        return roots
    }()

    /// Reconstructs the 4-ary depth-7 Merkle root from a leaf, index, and 21 sibling 32-byte digests.
    public static func pathRoot(leaf: Data, index: Int, siblings21: [Data]) -> Data? {
        guard leaf.count == 32,
              index >= 0 && index < SpliffConstants.treeCapacity,
              siblings21.count == SpliffConstants.treeDepth * 3 else {
            return nil
        }
        var node = leaf
        var idx = index
        for level in 0..<SpliffConstants.treeDepth {
            let base = level * 3
            let slot = idx & 3
            var children = [Data]()
            children.reserveCapacity(4)
            var sibCursor = 0
            for j in 0..<4 {
                if j == slot {
                    children.append(node)
                } else {
                    let s = siblings21[base + sibCursor]
                    guard s.count == 32 else { return nil }
                    children.append(s)
                    sibCursor += 1
                }
            }
            node = parent(children[0], children[1], children[2], children[3])
            idx >>= 2
        }
        return node
    }

    /// Verifies a packed 704-byte EpochPIR shard (`leaf[32] || 7 * 96-byte sibling frames`)
    /// against an independently pinned L1 root. Matches `EpochPir.localCheck` in Lean.
    public static func verifyRetrievedShard(
        rawShard: Data,
        index: Int,
        expectedRoot: Data
    ) -> Data? {
        guard rawShard.count == SpliffConstants.epochPirShardBytes,
              expectedRoot.count == 32,
              index >= 0 && index < SpliffConstants.treeCapacity else {
            return nil
        }
        let leaf = rawShard.subdata(in: 0..<32)
        var siblings = [Data]()
        siblings.reserveCapacity(SpliffConstants.treeDepth * 3)
        for i in stride(from: 32, to: rawShard.count, by: 32) {
            siblings.append(rawShard.subdata(in: i..<(i + 32)))
        }
        guard let computed = pathRoot(leaf: leaf, index: index, siblings21: siblings),
              SmashiesCrypto.constantTimeEqual(computed, expectedRoot) else {
            return nil
        }
        return leaf
    }

    /// Builds a full 4-ary depth-7 tree and returns `(root, packed704ByteShards)` for the leaves.
    public static func buildShards(leaves: [Data]) -> (root: Data, shards: [Data]) {
        precondition(leaves.count <= SpliffConstants.treeCapacity)
        var layers: [[Data]] = [leaves]
        for level in 0..<SpliffConstants.treeDepth {
            let row = layers[level]
            let pad = emptyRoots[level]
            let nextCount = max(1, (row.count + 3) / 4)
            var next = [Data]()
            next.reserveCapacity(nextCount)
            for j in 0..<nextCount {
                let c0 = (4 * j < row.count) ? row[4 * j] : pad
                let c1 = (4 * j + 1 < row.count) ? row[4 * j + 1] : pad
                let c2 = (4 * j + 2 < row.count) ? row[4 * j + 2] : pad
                let c3 = (4 * j + 3 < row.count) ? row[4 * j + 3] : pad
                next.append(parent(c0, c1, c2, c3))
            }
            layers.append(next)
        }
        let root = layers[SpliffConstants.treeDepth][0]
        var shards = [Data]()
        shards.reserveCapacity(leaves.count)
        for idx in 0..<leaves.count {
            var shard = Data(capacity: SpliffConstants.epochPirShardBytes)
            shard.append(leaves[idx])
            var cur = idx
            for level in 0..<SpliffConstants.treeDepth {
                let row = layers[level]
                let pad = emptyRoots[level]
                let groupBase = (cur / 4) * 4
                let selfSlot = cur % 4
                for j in 0..<4 where j != selfSlot {
                    let pos = groupBase + j
                    shard.append(pos < row.count ? row[pos] : pad)
                }
                cur /= 4
            }
            shards.append(shard)
        }
        return (root, shards)
    }
}
