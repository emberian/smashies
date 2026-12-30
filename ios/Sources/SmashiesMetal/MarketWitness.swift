// SPDX-License-Identifier: AGPL-3.0-only
import Foundation

@available(iOS 18, macOS 15, *)
extension Witness {
    private struct Market {
        let bytes: Data
        var total: UInt128 { bytes.amount(0) }
        var reserved: UInt128 { bytes.amount(8) }
        var supply: UInt128 { bytes.amount(16) }
        var long: Int128 { Int128(Int64(bitPattern: bytes.word(24))) }
        var short: Int128 { Int128(Int64(bitPattern: bytes.word(32))) }
        var slot: UInt128 { bytes.amount(40) }
        var salt: Data { bytes.field(48) }
    }

    private struct Position {
        let bytes: Data
        var long: UInt128 { bytes.amount(0) }
        var short: UInt128 { bytes.amount(8) }
        var cash: UInt128 { bytes.amount(16) }
        var gain: UInt128 { bytes.amount(24) }
        var entryL: UInt128 { bytes.amount(32) }
        var entryS: UInt128 { bytes.amount(40) }
        var snapL: Int128 { Int128(Int64(bitPattern: bytes.word(48))) }
        var snapS: Int128 { Int128(Int64(bitPattern: bytes.word(56))) }
        var maturity: UInt128 { bytes.amount(64) }
        var salt: Data { bytes.field(72) }
        var message: Data { Data([C.tagPerpPos]) + bytes }

        func matches(_ note: Note, _ id: Data) -> Bool {
            note.asset == C.assetPerpPos && note.value == cash + gain && note.value > 0 && note.pk == H.ownerPk(id)
                && note.salt == H.sha256(message) && salt.present
        }

        func equity(_ m: Market, _ price: UInt128) -> UInt128 {
            // Split each signed product before adding the funding legs.
            // Euclidean remainders preserve Lean's floor on negative PnL.
            func split(_ size: UInt128, _ delta: Int128) -> (Int128, Int128) {
                let product = size * delta.magnitude
                let q = Int128(product / 1_000_000)
                let r = Int128(product % 1_000_000)
                if delta >= 0 { return (q, r) }
                return r == 0 ? (-q, 0) : (-q - 1, 1_000_000 - r)
            }
            let l = split(long, m.long - snapL)
            let r = split(short, m.short - snapS)
            let cost = l.0 + r.0 + (l.1 + r.1) / 1_000_000
            let pnl =
                split(long, Int128(price) - Int128(entryL)).0 + split(short, Int128(entryS) - Int128(price)).0
            return min(cash + gain, UInt128(max(0, Int128(cash) + pnl - cost)))
        }
    }

    func checkPerp(
        _ s: SpliffStatement, messages: inout [Data],
        sums: inout [Operands], products: inout [Operands]
    ) throws {
        let m = Market(bytes: tail.field(0, 80))
        let n = Market(bytes: tail.field(80, 80))
        let p = Position(bytes: tail.field(160, 104))
        let q = Position(bytes: tail.field(264, 104))
        let x = left.note
        let auth = right.note
        let y = out0
        let price = UInt128(s.priceE6)
        let slot = UInt128(s.slot)
        let prior = context.field(32)
        let after = context.field(64)
        let lp = s.action == C.actPerpLP
        let old = Data([C.tagPerpState]) + vault + m.bytes
        let next = Data([C.tagPerpState]) + vault + n.bytes
        messages += [old, next, p.message, q.message]
        sums = [
            (p.cash, p.gain), (q.cash, q.gain), (p.long, p.short), (q.long, q.short), (m.total, x.value),
            (m.reserved, y.value), (n.total, y.value), (n.reserved, x.value), (m.supply, y.value),
        ]
        products = [
            (p.long, price), (p.short, price), (p.long, p.entryL), (p.short, p.entryS), (q.long, price),
            (q.short, price), (x.value, m.supply), (x.value, m.total), (y.value, 10000),
            (p.cash, 20), (q.cash, 20), (y.value, m.total),
        ]
        try requireProof(
            !s.terms.present && x.value == sold && y.value == received && price > s.confE6 && auth.value == 0
                && auth.asset == 0 && out1.value == 0 && out1.asset == 0, "market notes")
        try requireProof(
            context.field(0).present && m.reserved <= m.total && n.reserved <= n.total && n.slot == slot
                && n.salt.present && n.salt != m.salt && after.present && after != prior
                && after == H.sha256(next), "market opening")
        if prior.present {
            try requireProof(m.salt.present && prior == H.sha256(old) && m.slot <= slot, "market history")
            let bound = UInt128(C.perpMaxFundStep) * (slot - m.slot)
            try requireProof(
                (n.long - m.long).magnitude <= bound && (n.short - m.short).magnitude <= bound, "funding")
        } else {
            try requireProof(lp && !m.bytes.present && n.long == 0 && n.short == 0, "market genesis")
        }
        if lp {
            try requireProof(
                !p.bytes.present && !q.bytes.present && m.reserved == n.reserved && sold > 0 && received > 0
                    && x.pk == y.pk && s.asset == x.asset, "LP inputs")
            if s.asset == 0 {
                let valid =
                    m.supply == 0
                    ? m.total == 0 && received == sold : m.total > 0 && received == sold * m.supply / m.total
                try requireProof(
                    y.asset == C.assetPerpLP && valid && n.total == m.total + sold
                        && n.supply == m.supply + received, "LP mint")
            } else {
                try requireProof(
                    s.asset == C.assetPerpLP && y.asset == 0 && n.supply + sold == m.supply
                        && received == sold * m.total / m.supply && n.total + received == m.total, "LP burn")
            }
            return
        }
        let id = context.field(96)
        let cm = context.field(128)
        let pk = context.field(160)
        let maturity = context.amount(192)
        let successor = context.amount(200)
        try requireProof(s.asset == 0 && id.present && pk.present && m.supply == n.supply && m.supply > 0, "lease")
        if s.action == C.actPerpOpen || s.branch == 1 {
            try requireProof(
                q.entryL == price && q.entryS == price && q.snapL == n.long && q.snapS == n.short
                    && q.maturity == successor && successor == slot + UInt128(C.perpLeaseSlots) && q.matches(y, id)
                    && q.salt != p.salt, "position successor")
        }
        if s.action == C.actPerpOpen {
            let amount = Wide(q.long + q.short) * Wide(price)
            try requireProof(
                !p.bytes.present && !cm.present && maturity == 0 && x.asset == 0 && x.pk == pk && sold == q.cash
                    && q.cash > 0 && q.gain > 0 && Wide(q.cash * 1_000_000) <= amount
                    && amount <= Wide(q.cash * 20_000_000) && n.total == m.total + sold
                    && n.reserved == m.reserved + received, "position opening")
            return
        }
        try requireProof(
            p.matches(x, id) && cm == H.sha256(x.message(domain)) && maturity == p.maturity && sold <= m.reserved,
            "prior position")
        try requireProof(
            s.action == C.actPerpExpire ? slot > maturity && s.branch == 0 : slot <= maturity && auth.pk == pk,
            "lease window")
        let equity = p.equity(n, price)
        if s.branch == 1 {
            let gross = (Wide(p.long + p.short) * Wide(price) + Wide(999999)) / 1_000_000
            try requireProof(
                Wide(equity * 10000) >= gross * Wide(UInt128(C.perpMmBps)) && q.long == p.long
                    && q.short == p.short && q.cash == equity && q.gain == sold - equity && n.total == m.total
                    && n.reserved == m.reserved, "maintenance")
        } else {
            try requireProof(
                !q.bytes.present && successor == 0 && y.asset == 0 && y.pk == pk && received == equity
                    && n.total + equity == m.total && n.reserved + sold == m.reserved, "cash settlement")
        }
    }

    func checkProp(_ s: SpliffStatement, cross: Bool, messages: inout [Data], products: inout [Operands]) throws {
        let context = cross ? self.context.field(112, 160) : self.context
        let x = tail.amount(0)
        let y = tail.amount(8)
        let supply = tail.amount(16)
        let peak = tail.amount(24) | (tail.amount(32) << 64)
        let priorSlot = tail.amount(40)
        let buy = s.slot == priorSlot ? tail.amount(48) : 0
        let sell = s.slot == priorSlot ? tail.amount(56) : 0
        let curve = tail.field(128, 88)
        let salt = tail.field(216)
        let shares = tail.amount(248)
        let price = UInt128(s.priceE6)
        let conf = UInt128(s.confE6)
        let forward = s.asset == 0
        let fill = cross || s.branch == 1
        let burn = s.asset == C.assetPropLP
        let prior = context.field(32)
        let fair = context.amount(96)
        let dd = context.amount(104)
        let stale = context.amount(112)
        let age = context.amount(152)
        let salts = [tail.field(96), salt, curve.field(56)]
        try requireProof(
            price > conf && fair < 10000 && dd < 10000 && stale <= 10000 && age <= 30 && s.slot >= priorSlot
                && context.field(0).present && H.sha256(curve) == tail.field(64) && salts.allSatisfy(\.present)
                && Set(salts).count == 3, "curve opening")
        func valid(_ a: UInt128, _ b: UInt128, _ n: UInt128, _ hw: UInt128) -> Bool {
            n == 0 ? a == 0 && b == 0 && hw == 0 : a > 0 && b > 0 && hw > 0
        }
        try requireProof(valid(x, y, supply, peak), "prior NAV")
        let a: UInt128
        let b: UInt128
        let n: UInt128
        if fill {
            try requireProof(
                s.asset <= 1 && shares == 0 && sold > 0 && received > 0 && received < (forward ? y : x)
                    && left.note.asset == s.asset && out0.asset == 1 - s.asset && out0.value == received
                    && out1.asset == s.asset && out1.value + sold == left.note.value
                    && curve.field(24).bit(s.regime) == 1, "trade")
            (a, b, n) = forward ? (x + sold, y - received, supply) : (x - received, y + sold, supply)
        } else if burn {
            try requireProof(
                shares > 0 && shares <= supply && sold == shares * x / supply && received == shares * y / supply
                    && left.note.asset == s.asset && left.note.value == shares && out0.asset == 0
                    && out0.value == sold && out1.asset == 1 && out1.value == received, "share redemption")
            (a, b, n) = (x - sold, y - received, supply - shares)
        } else {
            let minted = supply == 0 ? min(sold, received) : min(sold * supply / x, received * supply / y)
            try requireProof(
                forward && sold > 0 && received > 0 && left.note.asset == 0 && left.note.value == sold
                    && right.note.asset == 1 && right.note.value == received && out0.asset == C.assetPropLP
                    && out0.value == shares && out1.value == 0 && shares > 0 && shares == minted, "share mint")
            (a, b, n) = (x + sold, y + received, supply + shares)
        }
        let buys = buy + (fill && !forward ? received : 0)
        let sells = sell + (fill && forward ? received : 0)
        try requireProof([a, b, n, buys, sells].allSatisfy { $0 <= UInt64.max }, "market range")
        let before = Wide(x * price) + Wide(y * 1_000_000)
        let after = Wide(a * price) + Wide(b * 1_000_000)
        let high = max(Wide(peak), before)
        var hw = fill ? high : after
        if !fill && supply != 0 { hw = max(after, (high * Wide(n) + Wide(supply - 1)) / UInt64(supply)) }
        guard let nextPeak = hw.narrow, valid(a, b, n, nextPeak) else {
            throw ProverError.invalid("successor NAV")
        }
        let flow = forward ? sell : buy
        if fill {
            let heavy = forward ? x * price >= y * 1_000_000 : y * 1_000_000 >= x * price
            let spread =
                100 * (curve.amount(0) + (conf * 10000 + price - 1) / price + (heavy ? curve.amount(16) : 0))
                + stale * age
            let cost =
                Wide(received) * Wide(1_000_000 + spread) + Wide(100 * curve.amount(8)) * Wide(2 * flow + received)
                * Wide(received)
            let unitOut = forward ? 1_000_000 : price
            let input = sold * (forward ? price : 1_000_000)
            let output = received * unitOut
            try requireProof(
                Wide(unitOut) * cost <= Wide(input) * Wide(1_000_000)
                    && Wide(max(input, output) - min(input, output)) * Wide(10000) <= Wide(fair) * Wide(output)
                    && Wide(10000 - dd) * high <= Wide(10000) * after, "quote or risk limits")
        }
        let old = Data([C.tagPropState]) + tail.field(0, 128)
        var next = Data([C.tagPropState])
        for v in [a, b, n, nextPeak, nextPeak >> 64, UInt128(s.slot), buys, sells] {
            next.append(H.le64(UInt64(truncatingIfNeeded: v)))
        }
        next += tail.field(64) + salt
        let successor = context.field(64)
        try requireProof(successor.present && successor != prior && successor == H.sha256(next), "PropVault state")
        if prior.present {
            try requireProof(prior == H.sha256(old) && s.terms == context.field(120), "PropVault history")
            messages.append(old)
        } else {
            try requireProof(
                !fill && supply == 0 && priorSlot == 0 && tail.amount(48) == 0 && tail.amount(56) == 0
                    && !s.terms.present, "PropVault genesis")
        }
        messages.append(next)
        if fill { messages.append(curve) }
        products = [
            (x, price), (a, price), (2 * flow + received, received), (sold, supply), (received, supply),
            (shares, x), (shares, y), (conf, 10000),
        ]
    }
}
