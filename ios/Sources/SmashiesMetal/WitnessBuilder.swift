// SPDX-License-Identifier: AGPL-3.0-only
import CryptoKit
import Foundation

/// The same packed rows supply the witness quads and the shorter PIR frames.
/// Only the populated prefix of each level is stored. Missing children use
/// that level's empty root, even for a partially filled last group.
extension MerkleTree4 {
    package struct Sparse: Codable, Sendable {
        private var rows = Array(repeating: Data(), count: C.treeDepth + 1)
        package init() {}
        package var count: Int { rows[0].count / 32 }
        package var root: Data { node(C.treeDepth, 0) }

        private func node(_ level: Int, _ index: Int) -> Data {
            let row = rows[level]
            return index < row.count / 32 ? row.field(index * 32) : MerkleTree4.emptyRoots[level]
        }

        package mutating func append(_ leaf: Data) throws {
            try requireProof(leaf.count == 32 && count < C.treeCapacity, "tree capacity")
            var index = count
            rows[0].append(leaf)
            for level in 0..<C.treeDepth {
                let base = index & ~3
                let digest = MerkleTree4.parent(node(level, base), node(level, base + 1),
                    node(level, base + 2), node(level, base + 3))
                index >>= 2
                let start = index * 32
                let end = min(start + 32, rows[level + 1].count)
                rows[level + 1].replaceSubrange(start..<end, with: digest)
            }
        }

        fileprivate func path(_ index: Int, siblingsOnly: Bool) -> Data {
            var data = Data()
            var cursor = index
            for level in 0..<C.treeDepth {
                for j in 0..<4 where !siblingsOnly || j != (cursor & 3) {
                    data.append(node(level, (cursor & ~3) + j))
                }
                cursor >>= 2
            }
            return data
        }

        package func shard(_ index: Int) throws -> Data {
            try requireProof((0..<C.treeCapacity).contains(index), "PIR index")
            return node(0, index) + path(index, siblingsOnly: true)
        }

        package func encode(to encoder: Encoder) throws {
            var box = encoder.singleValueContainer()
            try box.encode(rows[0])
        }

        package init(from decoder: Decoder) throws {
            let leaves = try decoder.singleValueContainer().decode(Data.self)
            try requireProof(leaves.count % 32 == 0, "tree encoding")
            for offset in stride(from: 0, to: leaves.count, by: 32) {
                try append(leaves.field(offset))
            }
        }
    }
}

@available(iOS 18, macOS 15, *)
package struct WitnessBuilder: Sendable {
    package static func random() -> Data {
        SymmetricKey(size: .bits256).withUnsafeBytes { Data($0) }
    }

    private static func words(_ values: UInt64...) -> Data {
        values.reduce(into: Data()) { $0.append(H.le64($1)) }
    }

    private static func narrow(_ value: UInt128) throws -> UInt64 {
        guard let n = UInt64(exactly: value) else { throw ProverError.invalid("amount overflow") }
        return n
    }

    package static func add(_ a: UInt64, _ b: UInt64) throws -> UInt64 {
        try narrow(UInt128(a) + UInt128(b))
    }

    package struct Coin: Sendable {
        package let asset: UInt8
        package let value: UInt64
        package let key, salt: Data
        package let rule: Covenant.Spec?
        package var owner: Data { Covenant.ownerPk(sk32: key, spec: rule) }

        package init(_ asset: UInt8, _ value: UInt64, key: Data = WitnessBuilder.random(),
                     salt: Data = WitnessBuilder.random(), rule: Covenant.Spec? = nil) {
            self.asset = asset
            self.value = value
            self.key = key
            self.salt = salt
            self.rule = rule
        }

        fileprivate var bytes: Data { Data([asset]) + H.le64(value) + owner + salt }

        /// Reuse only the owner and asset. Each return gets fresh note randomness.
        fileprivate func recursiveReturn(_ amount: UInt64) -> Coin? {
            guard rule?.recursiveChange == true else { return nil }
            return Coin(asset, amount, key: key, rule: rule)
        }

        package func commitment(_ domain: Data) -> Data {
            H.noteCommit(domain: domain, asset: asset, value: value, pk: owner, salt: salt)
        }
    }

    package struct Input: Sendable {
        let coin: Coin
        let index: UInt32
        package init(_ coin: Coin, index: UInt32) {
            self.coin = coin
            self.index = index
        }
        static func dummy(key: Data = WitnessBuilder.random(), salt: Data = WitnessBuilder.random()) -> Self {
            Self(Coin(0, 0, key: key, salt: salt), index: 0)
        }
    }

    package struct Request: Sendable {
        package let statement: SpliffStatement
        package let witness, context: Data
        package let outputs: [Coin]
        package let spentNullifiers: [Data]
        package var name: String { ActionSpec.forAction(statement.action)?.name ?? "Unknown" }
    }

    let pool: Data
    let tree: MerkleTree4.Sparse
    let slot, price, conf: UInt64
    private var domain: Data { H.sha256(pool) }
    private var vault: Data { pool.field(32) }

    package init(pool: Data, tree: MerkleTree4.Sparse, slot: UInt64, price: UInt64, conf: UInt64) throws {
        try requireProof(pool.count == 64, "pool")
        self.pool = pool
        self.tree = tree
        self.slot = slot
        self.price = price
        self.conf = conf
    }

    /// Encode once and check the exact same predicate the prover will use.
    /// This also rejects invalid later steps before proving a preliminary split.
    private func build(_ action: UInt8, asset: UInt8, branch: UInt8 = 0,
                       left: Input, right: Input = .dummy(), first: Coin, second: Coin = Coin(0, 0),
                       amountIn: UInt64 = 0, amountOut: UInt64 = 0,
                       sold: UInt64 = 0, received: UInt64 = 0, earliest: UInt64 = 0,
                       terms: Data = Data(count: 185), opening: Data = H.zero32, policy: Data = H.zero32,
                       context: Data = Data(), tail: Data = Data()) throws -> Request {
        guard let spec = ActionSpec.forAction(action) else { throw ProverError.invalid("action") }
        try requireProof(spec.contexts.contains(context.count) && spec.tailBytes == tail.count
            && terms.count == 185 && opening.count == 32 && policy.count == 32, "witness layout")
        for n in [left.coin, right.coin, first, second] {
            try requireProof(n.key.count == 32 && n.salt.count == 32 && n.rule?.isValid != false, "note data")
        }
        var witness = pool
        let domains = Witness.noteDomains(pool: pool, context: context, action: action, asset: asset, branch: branch)
        func spend(_ input: Input, domain: Data) throws -> Data {
            let n = input.coin
            let dummy = n.value == 0
            try requireProof(dummy || Int(input.index) < tree.count, "missing leaf")
            witness += n.bytes + n.key + H.le32(input.index)
            witness += dummy ? Data(count: C.treeDepth * 128) : tree.path(Int(input.index), siblingsOnly: false)
            return H.nullifier(domain: domain, sk: n.key, cm: n.commitment(domain), index: input.index, dummy: dummy)
        }
        let nf0 = try spend(left, domain: domains.left)
        let nf1 = try spend(right, domain: domains.pool)
        witness += first.bytes + second.bytes + terms + opening
        witness += Self.words(sold, received, earliest) + context + tail
        witness += Covenant.encodeSuffix(left: left.coin.rule, right: right.coin.rule)
        let s = SpliffStatement(action: action, asset: asset, branch: branch,
            domain: H.sha256(pool, context), anchor: tree.root, nf0: nf0, nf1: nf1,
            cm0: first.commitment(domains.out0), cm1: second.commitment(domains.pool), terms: policy,
            amountIn: amountIn, amountOut: amountOut, priceE6: price, confE6: conf, slot: slot,
            remaining: 0, nextSlot: 0)
        try requireProof([left.coin.rule, right.coin.rule].compactMap { $0 }.count
            <= spec.covenantBudget(s, contextBytes: context.count), "covenant capacity")
        _ = try SpliffStatement.decode(s.encode())
        _ = try Witness(witness).schedule(s)
        return Request(statement: s, witness: witness, context: context, outputs: [first, second],
                       spentNullifiers: (left.coin.value == 0 ? [] : [nf0]) + (right.coin.value == 0 ? [] : [nf1]))
    }

    package func deposit(_ coin: Coin, wallet: Data) throws -> Request {
        try build(C.actShieldDeposit, asset: coin.asset, left: .dummy(), first: coin,
                  amountIn: coin.value, context: wallet)
    }

    package func transfer(_ input: Input, other: Input? = nil, to output: Coin) throws -> Request {
        let total = try Self.add(input.coin.value, other?.coin.value ?? 0)
        try requireProof(output.value > 0 && output.value <= total, "transfer amount")
        let balance = total - output.value
        let change = input.coin.recursiveReturn(balance) ?? other?.coin.recursiveReturn(balance)
        return try build(C.actShieldTransfer, asset: input.coin.asset, left: input, right: other ?? .dummy(),
                         first: output, second: change ?? Coin(input.coin.asset, balance))
    }

    package func withdraw(_ input: Input, other: Input? = nil, amount: UInt64, context: Data) throws -> Request {
        let n = input.coin
        let total = try Self.add(n.value, other?.coin.value ?? 0)
        try requireProof(amount > 0 && amount <= total, "withdrawal amount")
        if context.count == 72 {
            try requireProof(context.field(0) != context.field(32) && context.word(64) <= amount, "paymaster")
        }
        let balance = total - amount
        let change = n.recursiveReturn(balance) ?? other?.coin.recursiveReturn(balance)
        return try build(C.actShieldWithdraw, asset: n.asset, left: input, right: other ?? .dummy(),
                         first: Coin(n.asset, change == nil ? balance : 0), second: change ?? Coin(0, 0),
                         amountOut: amount, context: context)
    }
}

// MARK: - Orders and reserve commitments

@available(iOS 18, macOS 15, *)
extension WitnessBuilder {
    package struct Book: Codable, Sendable {
        package let id: Data
        package let x, y: UInt64

        package init(id: Data = WitnessBuilder.random(), x: UInt64, y: UInt64) {
            self.id = id
            self.x = x
            self.y = y
        }

        private func commitment(_ vault: Data) -> Data {
            H.sha256Tagged(C.tagAmmState, H.le64(x), H.le64(y), vault)
        }

        fileprivate func transition(_ next: Book, vault: Data) -> Data {
            let prior = x == 0 && y == 0 ? H.zero32 : commitment(vault)
            return id + prior + next.commitment(vault)
        }

        fileprivate var terms: Data { Data([0]) + words(x, y) + Data(count: 168) }

        package func quote(asset: UInt8, sold: UInt64) throws -> UInt64 {
            let (src, dst) = asset == 0 ? (x, y) : (y, x)
            try requireProof(asset <= 1 && sold > 0 && src > 0, "swap amount")
            let total = try add(src, sold)
            let out = UInt64(UInt128(dst) * UInt128(sold) / UInt128(total))
            try requireProof(out > 0 && out < dst, "swap output")
            return out
        }

        fileprivate func exchanged(_ asset: UInt8, _ sold: UInt64, _ received: UInt64) throws -> Self {
            try requireProof(asset <= 1 && received < (asset == 0 ? y : x), "available reserves")
            return asset == 0 ? try Self(id: id, x: add(x, sold), y: y - received)
                              : try Self(id: id, x: x - received, y: add(y, sold))
        }
    }

    package func swap(_ input: Input, sold: UInt64, book: Book) throws -> (Request, Book) {
        let n = input.coin
        try requireProof(sold <= n.value, "insufficient input")
        let out = try book.quote(asset: n.asset, sold: sold)
        let next = try book.exchanged(n.asset, sold, out)
        let request = try build(C.actAmmSwap, asset: n.asset, left: input, first: Coin(1 - n.asset, out),
            second: Coin(n.asset, n.value - sold, key: n.key, rule: n.rule), sold: sold, received: out,
            terms: book.terms, context: book.transition(next, vault: vault) + H.le64(0))
        return (request, next)
    }

    package func partition(_ input: Input, book: Book, winner: UInt8) throws -> (Request, Book) {
        let n = input.coin
        let mint = winner == 0
        let next: Book
        if mint {
            next = try Book(id: book.id, x: Self.add(book.x, n.value), y: Self.add(book.y, n.value))
        } else {
            try requireProof(n.asset == winner && [2, 3].contains(winner)
                && (winner == 2 ? book.x : book.y) >= n.value, "winning reserve")
            next = Book(id: book.id, x: book.x - (winner == 2 ? n.value : 0),
                        y: book.y - (winner == 3 ? n.value : 0))
        }
        let request = try build(mint ? C.actPartitionMint : C.actPartitionRedeem, asset: 0,
            left: input, first: Coin(mint ? 2 : 0, n.value), second: mint ? Coin(3, n.value) : Coin(0, 0),
            sold: n.value, terms: book.terms, context: book.transition(next, vault: vault) + H.le64(UInt64(winner)))
        return (request, next)
    }

    package struct Order: Codable, Sendable {
        package let id, opening, inboxKey: Data
        package let policy: MiniSmashiePolicy
        package var lastSlot: UInt64 = 0
        package var generation: UInt64 = 0
        package var digest: Data { policy.commit(opening32: opening) }
        package init(policy: MiniSmashiePolicy, inboxKey: Data) {
            self.id = WitnessBuilder.random()
            self.opening = WitnessBuilder.random()
            self.policy = policy
            self.inboxKey = inboxKey
        }
        fileprivate func snapshot(_ n: Coin, _ domain: Data, cross: Bool = false) -> Data {
            id + (cross ? digest : Data()) + n.commitment(domain) + words(generation, lastSlot)
        }
        fileprivate var earliest: UInt64 {
            get throws { generation == 0 ? 0 : try add(lastSlot, policy.interval) }
        }
    }

    package func createOrder(_ input: Input, order: Order) throws -> Request {
        let n = input.coin
        try requireProof(order.policy.locked == n.value && n.asset <= 1, "escrow amount")
        return try build(C.actCreateOrder, asset: n.asset, left: input, first: Coin(n.asset, 0),
            second: Coin(n.asset, n.value), terms: order.policy.encode(), opening: order.opening,
            policy: order.digest, context: order.id)
    }

    package func cancel(_ input: Input, order: Order) throws -> Request {
        let n = input.coin
        return try build(C.actCancelOrder, asset: n.asset, left: input, first: Coin(n.asset, n.value, key: order.inboxKey),
            earliest: order.earliest, terms: order.policy.encode(), opening: order.opening, policy: order.digest,
            context: order.snapshot(n, domain))
    }

    /// A funded fill carries the old reserve opening in the 16-byte private tail.
    package func fill(_ input: Input, order: Order, book: Book, alternate: Bool = false) throws -> (Request, Book) {
        let n = input.coin
        let sold = order.policy.kind == .dca && n.asset == 0 ? order.policy.slice : n.value
        try requireProof(n.value >= sold, "fill amount")
        let out = try book.quote(asset: n.asset, sold: sold)
        let next = try book.exchanged(n.asset, sold, out)
        let request = try build(C.actFillOrder, asset: n.asset, branch: sold < n.value ? 128 : (alternate ? 1 : 0),
            left: input, first: Coin(1 - n.asset, out, key: order.inboxKey),
            second: n.recursiveReturn(n.value - sold) ?? Coin(n.asset, n.value - sold, key: n.key), sold: sold, received: out,
            earliest: order.earliest, terms: order.policy.encode(), opening: order.opening, policy: order.digest,
            context: order.snapshot(n, domain) + book.transition(next, vault: vault), tail: Self.words(book.x, book.y))
        return (request, next)
    }

    /// Both makers use the same lot salt and opposite amounts. The guest settles the pair together.
    package func crossPair(_ input: Input, order: Order, received: UInt64, lotSalt: Data) throws -> Request {
        let n = input.coin
        try requireProof(n.asset <= 1 && lotSalt.count == 32 && lotSalt.present, "lot")
        let amounts = n.asset == 0 ? Self.words(n.value, received) : Self.words(received, n.value)
        let lot = H.sha256Tagged(C.tagCrossLot, amounts, lotSalt)
        return try build(C.actCrossPair, asset: n.asset, left: input, right: .dummy(salt: lotSalt),
            first: Coin(1 - n.asset, received, key: order.inboxKey), second: Coin(n.asset, 0),
            sold: n.value, received: received, earliest: order.earliest, terms: order.policy.encode(),
            opening: order.opening, policy: order.digest, context: order.snapshot(n, domain) + lot)
    }
}

// MARK: - PropVault

@available(iOS 18, macOS 15, *)
extension WitnessBuilder {
    /// Fixed spread with inventory skew, zero quadratic impact in atom units.
    /// Funding a curve commits its private regime table and blinding salt once.
    package struct PropVault: Codable, Sendable {
        private static let fairness: UInt64 = 500
        private static let drawdown: UInt64 = 1000
        package private(set) var reserves: Book
        private let curve: Data
        private let supply: UInt64
        private var peak: UInt128
        private var salt = WitnessBuilder.random()
        private var priorSlot: UInt64 = 0
        private var buys: UInt64 = 0
        private var sells: UInt64 = 0

        package init(x: UInt64, y: UInt64, price: UInt64) {
            reserves = Book(x: x, y: y)
            supply = min(x, y)
            peak = UInt128(x) * UInt128(price) + UInt128(y) * 1_000_000
            curve = words(5, 0, 3) + Data(repeating: 255, count: 32) + WitnessBuilder.random()
        }

        fileprivate var bytes: Data {
            let low = UInt64(truncatingIfNeeded: peak)
            let high = UInt64(peak >> 64)
            let state = words(reserves.x, reserves.y, supply, low, high, priorSlot, buys, sells)
            return state + H.sha256(curve) + salt
        }

        fileprivate func exchange(asset: UInt8, sold: UInt64, price: UInt64, conf: UInt64, slot: UInt64)
            throws -> (received: UInt64, next: Self, context: Data, tail: Data) {
            try requireProof(asset <= 1 && sold > 0 && price > conf && slot >= priorSlot, "PropVault observation")
            let forward = asset == 0
            let a = UInt128(reserves.x) * UInt128(price)
            let b = UInt128(reserves.y) * 1_000_000
            let heavy = forward ? a >= b : b >= a
            let uncertainty = (UInt128(conf) * 10000 + UInt128(price) - 1) / UInt128(price)
            let spread = curve.amount(0) + uncertainty + (heavy ? curve.amount(16) : 0)
            let unit = 1_000_000 + spread * 100
            let amount = forward ? UInt128(sold) * UInt128(price) / unit
                : UInt128(sold) * 1_000_000_000_000 / (UInt128(price) * unit)
            let out = try narrow(amount)
            try requireProof(out > 0, "PropVault output")
            var next = self
            next.reserves = try reserves.exchanged(asset, sold, out)
            let (nav, overflow) = a.addingReportingOverflow(b)
            try requireProof(!overflow, "NAV overflow")
            next.peak = max(peak, nav)
            // Suppress quotes that would fail the independently checked risk limits.
            let input = UInt128(sold) * (forward ? UInt128(price) : 1_000_000)
            let output = amount * (forward ? 1_000_000 : UInt128(price))
            let gap = max(input, output) - min(input, output)
            let after = Wide(UInt128(next.reserves.x) * UInt128(price)) + Wide(UInt128(next.reserves.y) * 1_000_000)
            try requireProof(Wide(gap) * Wide(10000) <= Wide(UInt128(Self.fairness)) * Wide(output)
                && Wide(10000 - UInt128(Self.drawdown)) * Wide(next.peak) <= Wide(10000) * after,
                "PropVault fairness or drawdown")
            next.buys = try add(slot == priorSlot ? buys : 0, forward ? 0 : out)
            next.sells = try add(slot == priorSlot ? sells : 0, forward ? out : 0)
            next.priorSlot = slot
            next.salt = WitnessBuilder.random()
            // Zero matcher digest selects the built-in cone. The local observation has age zero.
            var context = reserves.id + H.sha256Tagged(C.tagPropState, bytes)
            context += H.sha256Tagged(C.tagPropState, next.bytes)
            context += words(Self.fairness, Self.drawdown, 10) + H.zero32 + H.le64(0)
            return (out, next, context, bytes + curve + next.salt + H.le64(0))
        }
    }

    package func propQuote(asset: UInt8, sold: UInt64, market: PropVault) throws -> UInt64 {
        try market.exchange(asset: asset, sold: sold, price: price, conf: conf, slot: slot).received
    }

    package func prop(_ input: Input, sold: UInt64, market: PropVault, order: Order? = nil)
        throws -> (Request, PropVault) {
        let n = input.coin
        try requireProof(n.value >= sold, "PropVault input")
        let swap = try market.exchange(asset: n.asset, sold: sold, price: price, conf: conf, slot: slot)
        let cross = order != nil
        let head = order?.snapshot(n, domain, cross: true) ?? Data()
        let request = try build(cross ? C.actCrossMiniProp : C.actPropAmm, asset: n.asset,
            branch: cross ? (n.value > sold ? 128 : 0) : 1, left: input,
            first: Coin(1 - n.asset, swap.received, key: order?.inboxKey ?? Self.random()),
            second: Coin(n.asset, n.value - sold, key: n.key, rule: n.rule),
            sold: sold, received: swap.received, earliest: order?.earliest ?? 0,
            terms: order?.policy.encode() ?? Data(count: 185), opening: order?.opening ?? H.zero32,
            policy: swap.context.field(120), context: head + swap.context, tail: swap.tail)
        return (request, swap.next)
    }
}

// MARK: - Perpetuals

@available(iOS 18, macOS 15, *)
extension WitnessBuilder {
    /// The sandbox leaves both cumulative funding indices at zero.
    package struct Market: Codable, Sendable {
        let id: Data
        package fileprivate(set) var total, reserved, supply: UInt64
        fileprivate var slot: UInt64 = 0
        fileprivate var salt = WitnessBuilder.random()

        package init(total: UInt64) {
            self.id = WitnessBuilder.random()
            self.total = total
            reserved = 0
            supply = total
        }

        fileprivate var bytes: Data { words(total, reserved, supply, 0, 0, slot) + salt }
    }

    package struct Lease: Codable, Sendable {
        package let id, beneficiaryKey: Data
        package let isLong: Bool
        package let size, cash, gain, entry, maturity: UInt64
        fileprivate let salt: Data

        package var bytes: Data {
            words(isLong ? size : 0, isLong ? 0 : size, cash, gain, entry, entry, 0, 0, maturity) + salt
        }
        fileprivate var position: Coin {
            Coin(C.assetPerpPos, cash + gain, key: id, salt: H.sha256Tagged(C.tagPerpPos, bytes))
        }
    }

    private func perp(_ action: UInt8, _ input: Input, _ output: Coin, old: Market, next: Market,
                      prior: Lease? = nil, successor: Lease? = nil) throws -> (Request, Market) {
        var next = next
        next.slot = slot
        next.salt = Self.random()
        var context = old.id + H.sha256Tagged(C.tagPerpState, vault, old.bytes)
        context += H.sha256Tagged(C.tagPerpState, vault, next.bytes)
        var auth = Input.dummy()
        if let lease = prior ?? successor {
            context += lease.id + (prior == nil ? H.zero32 : input.coin.commitment(domain))
            context += H.ownerPk(lease.beneficiaryKey) + Self.words(prior?.maturity ?? 0, successor?.maturity ?? 0)
            if action == C.actPerpSettle { auth = .dummy(key: lease.beneficiaryKey) }
        }
        let absent = Data(count: 104)
        let tail = old.bytes + next.bytes + (prior?.bytes ?? absent) + (successor?.bytes ?? absent)
        let request = try build(action, asset: action == C.actPerpLP ? input.coin.asset : 0,
            branch: prior != nil && successor != nil ? 1 : 0, left: input, right: auth, first: output,
            sold: input.coin.value, received: output.value, context: context, tail: tail)
        return (request, next)
    }

    package func liquidity(_ input: Input, market: Market) throws -> (Request, Market) {
        let n = input.coin
        let mint = n.asset == 0
        let denominator = mint ? market.total : market.supply
        try requireProof(denominator > 0, "empty LP market")
        let out = try Self.narrow(UInt128(n.value) * UInt128(mint ? market.supply : market.total) / UInt128(denominator))
        var next = market
        if mint {
            next.total = try Self.add(market.total, n.value)
            next.supply = try Self.add(market.supply, out)
        } else {
            try requireProof(n.value <= market.supply && out <= market.total, "LP redemption")
            next.total -= out
            next.supply -= n.value
        }
        let coin = Coin(mint ? C.assetPerpLP : 0, out, key: n.key, rule: n.rule)
        return try perp(C.actPerpLP, input, coin, old: market, next: next)
    }

    package func open(_ input: Input, market: Market, long: Bool, leverage: Double, gain: UInt64)
        throws -> (Request, Market, Lease) {
        try requireProof(leverage.isFinite && (1...20).contains(leverage) && price > conf, "leverage or price")
        let n = input.coin
        let claim = try Self.add(n.value, gain)
        let scaled = UInt128(n.value) * UInt128((leverage * 1_000_000).rounded())
        let minimum = (UInt128(n.value) * 1_000_000 + UInt128(price) - 1) / UInt128(price)
        let size = try Self.narrow(max(minimum, scaled / UInt128(price)))
        let lease = try Lease(id: Self.random(), beneficiaryKey: n.key, isLong: long, size: size, cash: n.value,
            gain: gain, entry: price, maturity: Self.add(slot, C.perpLeaseSlots), salt: Self.random())
        var next = market
        next.total = try Self.add(market.total, n.value)
        next.reserved = try Self.add(market.reserved, claim)
        let result = try perp(C.actPerpOpen, input, lease.position, old: market, next: next, successor: lease)
        return (result.0, result.1, lease)
    }

    /// The caller supplies the calculator's clamped equity. checkPerp independently
    /// recomputes it from the private position opening before any proof is run.
    package func settle(_ input: Input, market: Market, lease: Lease, equity: UInt64, renew: Bool)
        throws -> (Request, Market, Lease?) {
        let claim = input.coin.value
        try requireProof(claim <= market.reserved && equity <= claim, "reserved claim")
        let action = slot > lease.maturity ? C.actPerpExpire : C.actPerpSettle
        try requireProof(!renew || action == C.actPerpSettle, "expired lease")
        var next = market
        var successor: Lease?
        if renew {
            successor = try Lease(id: lease.id, beneficiaryKey: lease.beneficiaryKey, isLong: lease.isLong,
                size: lease.size, cash: equity, gain: claim - equity, entry: price,
                maturity: Self.add(slot, C.perpLeaseSlots), salt: Self.random())
        } else {
            next.total -= equity
            next.reserved -= claim
        }
        let output = successor?.position ?? Coin(0, equity, key: lease.beneficiaryKey)
        let result = try perp(action, input, output, old: market, next: next, prior: lease, successor: successor)
        return (result.0, result.1, successor)
    }
}
