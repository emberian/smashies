// SPDX-License-Identifier: AGPL-3.0-only
import Foundation

typealias C = SpliffConstants
typealias H = SmashiesCrypto

public enum ProverError: LocalizedError {
    case invalid(String)
    public var errorDescription: String? {
        switch self {
        case .invalid(let reason): return "SPLF rejected " + reason
        }
    }
}

@inline(__always)
func requireProof(_ condition: Bool, _ reason: String) throws {
    if !condition { throw ProverError.invalid(reason) }
}

extension Data {
    func field(_ i: Int, _ count: Int = 32) -> Data {
        subdata(in: (startIndex + i)..<(startIndex + i + count))
    }
    var present: Bool { contains { $0 != 0 } }
    func word(_ i: Int) -> UInt64 { H.readLE64(self, at: i) }
    func bit(_ i: Int) -> UInt8 { (self[startIndex + i / 8] >> (i % 8)) & 1 }
}

extension SpliffStatement {
    public func encode() -> Data {
        var bytes = Data(C.proofMagic + [action, asset, branch])
        for field in [domain, anchor, nf0, nf1, cm0, cm1, terms] { bytes.append(field) }
        for word in [amountIn, amountOut, priceE6, confE6, slot, remaining, nextSlot] {
            bytes.append(H.le64(word))
        }
        return bytes
    }

    var regime: Int {
        H.regimeIndex(slot: slot, priceE6: priceE6, confE6: confE6) ?? Int(slot / 9_000 % 16) * 16
    }
}

// Decode by the disjoint wire sizes, never by searching private data for a marker.
@available(iOS 18, macOS 15, *)
public struct Witness: Sendable {
    struct Note {
        let asset: UInt8
        let value: UInt128
        let pk, salt, bytes: Data
        init(_ data: Data) throws {
            bytes = data
            asset = data[0]
            try requireProof(asset < C.numShieldedAssets, "note asset")
            value = data.amount(1)
            pk = data.field(9)
            salt = data.field(41)
        }

        func message(_ domain: Data) -> Data { Data([C.tagNoteCommit]) + domain + bytes }
    }

    struct Spend {
        let note: Note
        let key, path: Data
        let index: UInt32
        init(_ data: Data) throws {
            note = try Note(data.field(0, 73))
            key = data.field(73)
            index = H.readLE32(data, at: 105)
            try requireProof(index < C.treeCapacity, "leaf index")
            path = data.field(109, C.treeDepth * 128)
        }
    }

    let pool, context, tail, terms, opening: Data
    let left, right: Spend
    let out0, out1: Note
    let sold, received, earliest: UInt128
    let rules: [Covenant.Spec?]
    var domain: Data { H.sha256(pool) }
    var vault: Data { pool.field(32) }

    public static func decode(_ bytes: Data) throws -> Self { try Self(bytes) }

    private static let tailBySuffix: [Int: Int] = {
        var widths: [Int: Int] = [:]
        for spec in ActionSpec.all {
            for count in spec.contexts { widths[count + spec.tailBytes] = spec.tailBytes }
        }
        return widths
    }()

    public init(_ bytes: Data) throws {
        let prefix = C.witnessPrefixBytes
        let base = Self.tailBySuffix[bytes.count - prefix] == nil ? bytes.count - Covenant.suffixBytes : bytes.count
        guard let tailBytes = Self.tailBySuffix[base - prefix] else { throw ProverError.invalid("witness size") }
        let end = base - tailBytes
        pool = bytes.field(0, 64)
        left = try Spend(bytes.field(64, C.spendBytes))
        right = try Spend(bytes.field(64 + C.spendBytes, C.spendBytes))
        let outputs = 64 + 2 * C.spendBytes
        out0 = try Note(bytes.field(outputs, 73))
        out1 = try Note(bytes.field(outputs + 73, 73))
        terms = bytes.field(outputs + 146, 185)
        opening = bytes.field(prefix - 56)
        sold = bytes.amount(prefix - 24)
        received = bytes.amount(prefix - 16)
        earliest = bytes.amount(prefix - 8)
        context = bytes.field(prefix, end - prefix)
        tail = bytes.field(end, base - end)
        if base != bytes.count {
            let pair = try Covenant.decodeSuffix(bytes.field(base, Covenant.suffixBytes))
            rules = [pair.left, pair.right]
        } else {
            rules = [nil, nil]
        }
    }

    // Explicitly pinned venues keep their LP commitments separate even
    // when two independent registrations select the same program.
    static func noteDomains(pool: Data, context: Data, action: UInt8, asset: UInt8, branch: UInt8)
        -> (pool: Data, left: Data, out0: Data) {
        let d = H.sha256(pool)
        guard action == C.actPropAmm, branch == 0, context.field(120).present else { return (d, d, d) }
        let shares = H.sha256(pool, context.field(0))
        return (d, asset == C.assetPropLP ? shares : d, asset == 0 ? shares : d)
    }

    func schedule(_ s: SpliffStatement) throws -> CompressionSchedule {
        guard let spec = ActionSpec.forAction(s.action) else { throw ProverError.invalid("action") }
        let perp = spec.venue == .perpMarket
        let cross = spec.venue == .crossMiniProp
        try requireProof(spec.contexts.contains(context.count), "context length")
        try requireProof(tail.count == spec.tailBytes, "private tail")
        let notes = [left.note, right.note, out0, out1]
        try requireProof(perp || notes.allSatisfy { $0.asset != C.assetPerpPos }, "unleased position")
        try requireProof(s.domain == H.sha256(pool, context), "action domain")
        let domains = Self.noteDomains(pool: pool, context: context, action: s.action, asset: s.asset, branch: s.branch)
        let base = spec.venue == .propVault && s.branch == 1 ? tail.field(152) : terms.field(s.branch == 1 ? 153 : 121)
        var tables = [base, rules[0]?.regimeLut ?? base, rules[1]?.regimeLut ?? base]
        if cross { tables.append(tail.field(152)) }
        var budget = spec.covenantBudget(s, contextBytes: context.count)
        var ms: [Data] = []
        let omitRight = spec.omitRightPath(s)
        var requiredChange: UInt128 = 0
        for (side, spend) in [left, right].enumerated() {
            let rule = rules[side]
            let sk = spend.key
            let n = spend.note
            try requireProof(Covenant.ownerPk(sk32: sk, spec: rule) == n.pk, "owner")
            if let rule {
                try requireProof(
                    rule.permitsSpend(
                        action: s.action, inputAsset: n.asset, inputValue: UInt64(n.value), inputPk: n.pk,
                        out0Asset: out0.asset, out1Asset: out1.asset, out1Value: UInt64(out1.value), out1Pk: out1.pk,
                        amountOut: s.amountOut, slot: s.slot, priceE6: s.priceE6, confE6: s.confE6), "covenant")
                if rule.recursiveChange && n.value > UInt128(rule.maxSpendValue) {
                    requiredChange += n.value - UInt128(rule.maxSpendValue)
                }
            }
            if let rule, budget > 0 {
                ms.append(Data([C.tagCovenant]) + sk + rule.commit())
                ms.append(Data([C.tagCovSpec]) + rule.encode())
                budget -= 1
            } else {
                ms.append(Data([C.tagOwnerPk]) + sk)
            }
            let d = side == 0 ? domains.left : domains.pool
            let pre = n.message(d)
            var node = H.sha256(pre)
            var index = Int(spend.index)
            let nf = Data([n.value == 0 ? C.tagDummyNf : C.tagNullifier]) + d + sk + node + H.le32(spend.index)
            try requireProof(H.sha256(nf) == (side == 0 ? s.nf0 : s.nf1), "nullifier")
            ms += [pre, nf]
            if side == 1 && omitRight {
                try requireProof(n.value == 0, "second input")
                continue
            }
            for level in 0..<C.treeDepth {
                var quad = spend.path.field(level * 128, 128)
                let slot = 32 * (index & 3)
                quad.replaceSubrange(slot..<(slot + 32), with: node)
                let msg = Data([C.tagMerkleNode]) + quad
                ms.append(msg)
                node = H.sha256(msg)
                index >>= 2
            }
            try requireProof(n.value == 0 || node == s.anchor, "Merkle path")
        }
        try requireProof(requiredChange <= out1.value, "combined change")
        for (note, cm, d) in [(out0, s.cm0, domains.out0), (out1, s.cm1, domains.pool)] {
            let msg = note.message(d)
            try requireProof(H.sha256(msg) == cm, "output commitment")
            ms.append(msg)
        }
        var sums = [
            (left.note.value, right.note.value), (out0.value, out1.value),
            (sold, out1.value), (earliest, terms.amount(81)),
        ]
        for i in UInt8(0)..<5 {
            sums.append((left.note.asset == i ? left.note.value : 0, right.note.asset == i ? right.note.value : 0))
        }
        let price = UInt128(s.priceE6)
        var products: [Operands] = [
            (price, sold), (UInt128(s.confE6), 10000),
            (price, terms.amount(33)), (received, 1_000_000),
        ]
        switch spec.venue {
        case .perpMarket:
            try checkPerp(s, messages: &ms, sums: &sums, products: &products)
            products += Array(repeating: (0, 0), count: C.spliffK / 4 - products.count)
        case .propVault, .crossMiniProp:
            if cross { try checkOrder(s, spec, messages: &ms) }
            try checkProp(s, cross: cross, messages: &ms, products: &products)
            if cross {
                products += [(sold, price), (price, terms.amount(33)), (received, 1_000_000)]
            }
            products += Array(repeating: (sold, price), count: C.spliffK / 4 - products.count)
        case .coreShield, .miniOrder, .ammPartition:
            try checkCash(s, spec, messages: &ms, products: &products)
            for i in products.count..<(C.spliffK / 4) { products.append((terms.amount(73), UInt128(i))) }
        }
        ms.append(pool + context)
        return CompressionSchedule(
            messages: ms, reserved: s.priceE6 > 0 ? budget * 3 : 0,
            products: products, sums: sums, tables: tables)
    }

    private func checkCash(_ s: SpliffStatement, _ spec: ActionSpec, messages: inout [Data], products: inout [Operands]) throws {
        let asset = s.asset
        let x = left.note
        let y = right.note
        let primary = x.asset == asset && y.value == 0
        var balance = [Int128](repeating: 0, count: Int(C.numShieldedAssets))
        func adjust(_ id: UInt8, _ value: UInt128, _ credit: Bool) {
            balance[Int(id)] += credit ? Int128(value) : -Int128(value)
        }
        for n in [x, y] { adjust(n.asset, n.value, true) }
        for n in [out0, out1] { adjust(n.asset, n.value, false) }
        if spec.venue == .miniOrder { try checkOrder(s, spec, messages: &messages) }
        if spec.kind == .fillOrder && context.count != spec.contexts[0] {
            products += [(0, 0), asset == 0 ? (sold, 0) : (0, sold)]
        } else if spec.kind == .fillOrder || spec.venue == .ammPartition {
            try checkVenue(s, spec.kind, messages: &messages, products: &products)
        }
        switch spec.kind {
        case .deposit:
            try requireProof(asset <= 1 && x.value == 0 && y.value == 0, "deposit")
            adjust(asset, UInt128(s.amountIn), true)
        case .transfer: try requireProof(x.value + y.value > 0, "empty transfer")
        case .withdraw:
            try requireProof(asset <= 1, "withdrawal")
            adjust(asset, UInt128(s.amountOut), false)
        case .createOrder: try requireProof(out1.asset == asset && out1.value == terms.amount(49), "escrow")
        case .cancelOrder: try requireProof(primary && x.value > 0, "cancellation")
        case .fillOrder, .crossPair, .ammSwap:
            try requireProof(asset <= 1 && sold > 0 && received > 0, "exchange amounts")
            if spec.kind == .ammSwap && !context.field(32).present {
                try requireProof(
                    asset == 0 && x.asset == 0 && y.asset == 1 && x.value == sold && y.value == received,
                    "initial reserves")
                adjust(1, received, false)
            } else {
                try requireProof(primary, "exchange input")
                adjust(1 - asset, received, true)
            }
            adjust(asset, sold, false)
        case .partitionMint:
            try requireProof(asset == 0 && sold > 0, "partition mint")
            adjust(2, sold, true)
            adjust(3, sold, true)
            adjust(0, sold, false)
        case .partitionRedeem:
            try requireProof(
                asset == 0 && sold > 0 && [2, 3].contains(x.asset) && context.word(96) == x.asset, "redemption")
            adjust(0, sold, true)
            adjust(x.asset, sold, false)
        default: throw ProverError.invalid("action")
        }
        try requireProof(balance.allSatisfy { $0 == 0 }, "unbalanced notes")
    }

    private func checkOrder(_ s: SpliffStatement, _ spec: ActionSpec, messages: inout [Data]) throws {
        let t = terms
        let before = left.note.value
        let locked = t.amount(49)
        let slice = t.amount(73)
        guard let kind = MiniSmashiePolicy.Kind(rawValue: t[0]) else { throw CovenantError.invalidPolicyTerms }
        let p = try MiniSmashiePolicy(
            kind: kind, lower: t.word(1), upper: t.word(9),
            altLower: t.word(17), altUpper: t.word(25), maxConfBps: t.word(33), slipBps: t.word(41),
            locked: t.word(49), minOut: t.word(57), expiry: t.word(65), slice: t.word(73),
            interval: t.word(81), inbox: t.field(89), allow: t.field(121), alternative: t.field(153))
        let msg = Data([C.tagOrderPol]) + opening + t
        let cross = spec.venue == .crossMiniProp
        let offset = cross ? 32 : 0
        try requireProof(H.sha256(msg) == (cross ? context.field(32) : s.terms), "policy commitment")
        messages.append(msg)
        if spec.kind == .createOrder { return }
        let generation = context.amount(offset + 64)
        let last = context.amount(offset + 72)
        try requireProof(context.field(offset + 32) == H.sha256(left.note.message(domain)), "escrow commitment")
        if cross && s.branch == 128 { try requireProof(out1.pk == left.note.pk, "continuation owner") }
        if kind == .dca {
            try requireProof(
                generation * slice + before == locked
                    && (generation == 0 ? last == 0 : last + t.amount(81) <= earliest), "generation")
        } else {
            try requireProof(generation == 0 && before == locked, "locked amount")
        }
        if spec.kind == .cancelOrder {
            if context.count != spec.contexts[0] {
                try requireProof(out0.pk == p.inbox && out0.asset == s.asset && out0.value == before
                    && out1.value == 0, "delegated refund")
            }
            return
        }
        let alt = s.branch == 1
        let price = UInt128(s.priceE6)
        try requireProof(
            s.asset <= 1 && out0.pk == p.inbox && out0.asset == 1 - s.asset && out0.value == received
                && out1.asset == s.asset && out1.value + sold == before, "fill notes")
        try requireProof(
            (!alt || kind == .oco) && price >= (alt ? p.altLower : p.lower)
                && price <= (alt ? p.altUpper : p.upper) && (alt ? p.alternative : p.allow).bit(s.regime) == 1
                && UInt128(s.confE6) * 10000 <= price * t.amount(33) && earliest <= s.slot && s.slot <= p.expiry
                && received >= p.minOut, "order limits")
        let forward = s.asset == 0
        let input = sold * (forward ? price : 1_000_000)
        let output = received * (forward ? 1_000_000 : price)
        let external = spec.kind == .fillOrder && context.count != spec.contexts[0]
        let decA = external ? Int(context[176]) : 0
        let decB = external ? Int(context[177]) : 0
        try requireProof(decA <= 18 && decB <= 18 && abs(decA - decB) <= 12, "mint decimals")
        let factor = (0..<abs(decA - decB)).reduce(UInt128(1)) { x, _ in x * 10 }
        let scaleA = Wide(decB > decA ? factor : 1)
        let scaleB = Wide(decA > decB ? factor : 1)
        let debit = Wide(input) * (forward ? scaleA : scaleB) * Wide(10000 - t.amount(41))
        let credit = Wide(output) * (forward ? scaleB : scaleA) * Wide(10000)
        try requireProof(debit <= credit, "slippage")
        if (forward || cross) && kind == .dca {
            try requireProof(
                sold == slice && before <= locked && before % slice == 0
                    && (sold < before
                        ? s.branch == 128 && UInt128(s.slot) + t.amount(81) <= UInt64.max
                        : s.branch == 0),
                "slice")
        } else {
            try requireProof(sold == locked && before == locked && s.branch <= 1, "fill amount")
        }
        if spec.kind == .crossPair || external {
            let lot =
                Data([C.tagCrossLot]) + H.le64(UInt64(forward ? sold : received))
                + H.le64(UInt64(forward ? received : sold)) + right.note.salt
            if external {
                try requireProof(right.note.salt.present && context.field(80).present
                    && context.field(112) == H.sha256(lot) && context.field(144, 8) == Data("SPLFDEX1".utf8)
                    && context.amount(152) == sold && context.amount(160) == received
                    && context.word(168) == p.expiry && !context.field(178, 6).present
                    && !tail.present, "external fill")
            } else {
                try requireProof(input == output && context.field(80) == H.sha256(lot), "lot")
            }
            messages.append(lot)
        }
    }

    private func checkVenue(_ s: SpliffStatement, _ kind: ActionSpec.Kind, messages: inout [Data], products: inout [Operands]) throws {
        let fill = kind == .fillOrder
        let ctx = fill ? context.field(80, 96) : context
        let x = fill ? tail.amount(0) : terms.amount(1)
        let y = fill ? tail.amount(8) : terms.amount(9)
        let old = ctx.field(32)
        let next = ctx.field(64)
        let forward = s.asset == 0
        var a = x
        var b = y
        if fill || kind == .ammSwap {
            if fill {
                try requireProof(
                    ctx.field(0).present && old.present && next.present && next != old && x > 0 && y > 0
                        && received < (forward ? y : x), "funded pool")
            }
            if !old.present {
                a = sold
                b = received
            } else {
                let src = forward ? x : y
                let dst = forward ? y : x
                try requireProof(src > 0 && dst >= received, "reserves")
                if !fill { try requireProof(received == dst * sold / (src + sold), "swap output") }
                (a, b) = forward ? (x + sold, y - received) : (x - received, y + sold)
            }
            products += [(x, y), (a, b)]
        } else if kind == .partitionMint {
            try requireProof(x == y, "partition balance")
            a += sold
            b += sold
        } else if left.note.asset == 2 {
            try requireProof(x >= sold, "reserve A")
            a -= sold
        } else {
            try requireProof(y >= sold, "reserve B")
            b -= sold
        }
        try requireProof(
            a <= UInt64.max && b <= UInt64.max && (kind == .partitionRedeem || fill || ctx.word(96) == 0),
            "reserve range")
        if fill || kind == .ammSwap { try requireProof(x * y <= a * b, "constant product") }
        func state(_ u: UInt128, _ v: UInt128) -> Data {
            Data([C.tagAmmState]) + H.le64(UInt64(u)) + H.le64(UInt64(v)) + vault
        }
        if old.present {
            let msg = state(x, y)
            try requireProof(H.sha256(msg) == old, "old reserve commitment")
            messages.append(msg)
        } else {
            try requireProof(x == 0 && y == 0, "initial pool")
        }
        let msg = state(a, b)
        try requireProof(H.sha256(msg) == next, "new reserve commitment")
        messages.append(msg)
    }
}

@available(iOS 18, macOS 15, *)
extension Data {
    func amount(_ offset: Int) -> UInt128 { UInt128(word(offset)) }
}

@available(iOS 18, macOS 15, *)
typealias Operands = (UInt128, UInt128)

@available(iOS 18, macOS 15, *)
struct CompressionSchedule {
    let messages: [Data]
    let reserved: Int
    let products, sums: [Operands]
    let tables: [Data]
}
