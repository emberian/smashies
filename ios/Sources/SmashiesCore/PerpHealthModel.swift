// SPDX-License-Identifier: AGPL-3.0-only
// Private Perpetuals Health Model (matching `lean/Smashies/Protocol/Perps.lean` & `web/src/markets.js`)
// and Blind EpochPIR Live Activity state model for iOS Dynamic Island / Lock Screen widgets.
//
// All intermediate notional, PnL, and funding products execute in exact widening 192-bit
// signed arithmetic (`BigInt192`) so `|size * deltaPrice| >= 2^63` and `Int64.min` never trap
// or lose precision, matching Lean's unbounded `Int` and Rust's `i128` across iOS 17+ / macOS 14+.

import Foundation

public struct PerpPositionSnapshot: Sendable, Equatable, Codable {
    public let longSize: UInt64
    public let shortSize: UInt64
    public let cash: UInt64
    public let gainCap: UInt64
    public let entryLongE6: UInt64
    public let entryShortE6: UInt64
    public let snapFundLong: Int64
    public let snapFundShort: Int64
    public let maturitySlot: UInt64

    public init(
        longSize: UInt64,
        shortSize: UInt64,
        cash: UInt64,
        gainCap: UInt64,
        entryLongE6: UInt64,
        entryShortE6: UInt64,
        snapFundLong: Int64 = 0,
        snapFundShort: Int64 = 0,
        maturitySlot: UInt64
    ) {
        self.longSize = longSize
        self.shortSize = shortSize
        self.cash = cash
        self.gainCap = gainCap
        self.entryLongE6 = entryLongE6
        self.entryShortE6 = entryShortE6
        self.snapFundLong = snapFundLong
        self.snapFundShort = snapFundShort
        self.maturitySlot = maturitySlot
    }
}

public struct PerpPayoffEvaluation: Sendable, Equatable, Codable {
    public let pnl: Int64
    public let funding: Int64
    public let equity: UInt64
    public let remainingGainBack: UInt64
    public let grossNotional: UInt64
    public let maintenanceSatisfied: Bool
    public let marginRatioBps: UInt64

    public var healthFraction: Double {
        guard grossNotional > 0 else { return 1.0 }
        // Normalize so maintenance (500 bps = 5%) sits at 0.25 and 20% equity sits at 1.0.
        return min(1.0, max(0.0, Double(marginRatioBps) / 2_000.0))
    }
}

/// Exact widening 192-bit signed integer (sign + 3 little-endian `UInt64` limbs).
/// Eliminates all 64-bit intermediate overflow traps on iOS 17+ / macOS 14+.
internal struct BigInt192: Equatable, Sendable {
    var isNegative: Bool
    var w0: UInt64
    var w1: UInt64
    var w2: UInt64

    static let zero = BigInt192(isNegative: false, w0: 0, w1: 0, w2: 0)

    init(isNegative: Bool, w0: UInt64, w1: UInt64, w2: UInt64) {
        if w0 == 0 && w1 == 0 && w2 == 0 {
            self.isNegative = false
            self.w0 = 0
            self.w1 = 0
            self.w2 = 0
        } else {
            self.isNegative = isNegative
            self.w0 = w0
            self.w1 = w1
            self.w2 = w2
        }
    }

    init(_ value: UInt64) {
        self.init(isNegative: false, w0: value, w1: 0, w2: 0)
    }

    init(_ value: Int64) {
        self.init(isNegative: value < 0, w0: value.magnitude, w1: 0, w2: 0)
    }

    static func diff(_ a: UInt64, _ b: UInt64) -> BigInt192 {
        if a >= b {
            return BigInt192(isNegative: false, w0: a &- b, w1: 0, w2: 0)
        } else {
            return BigInt192(isNegative: true, w0: b &- a, w1: 0, w2: 0)
        }
    }

    static func diff(_ a: Int64, _ b: Int64) -> BigInt192 {
        let bias: UInt64 = 1 << 63
        let ua = UInt64(bitPattern: a) ^ bias
        let ub = UInt64(bitPattern: b) ^ bias
        return diff(ua, ub)
    }

    static func mulUnsigned(_ a: UInt64, _ b: BigInt192) -> BigInt192 {
        let (h0, l0) = a.multipliedFullWidth(by: b.w0)
        let (h1, l1) = a.multipliedFullWidth(by: b.w1)
        let (_, l2) = a.multipliedFullWidth(by: b.w2)

        let s1 = l1.addingReportingOverflow(h0)
        let c1: UInt64 = s1.overflow ? 1 : 0
        let w2 = l2 &+ h1 &+ c1
        return BigInt192(isNegative: b.isNegative, w0: l0, w1: s1.partialValue, w2: w2)
    }

    private static func compareMag(_ a: BigInt192, _ b: BigInt192) -> Int {
        if a.w2 != b.w2 { return a.w2 < b.w2 ? -1 : 1 }
        if a.w1 != b.w1 { return a.w1 < b.w1 ? -1 : 1 }
        if a.w0 != b.w0 { return a.w0 < b.w0 ? -1 : 1 }
        return 0
    }

    private static func addMag(_ a: BigInt192, _ b: BigInt192) -> (UInt64, UInt64, UInt64) {
        let s0 = a.w0.addingReportingOverflow(b.w0)
        let c0: UInt64 = s0.overflow ? 1 : 0
        let s1a = a.w1.addingReportingOverflow(b.w1)
        let s1b = s1a.partialValue.addingReportingOverflow(c0)
        let c1: UInt64 = (s1a.overflow ? 1 : 0) &+ (s1b.overflow ? 1 : 0)
        let w2 = a.w2 &+ b.w2 &+ c1
        return (s0.partialValue, s1b.partialValue, w2)
    }

    /// Requires `compareMag(a, b) >= 0`.
    private static func subMag(_ a: BigInt192, _ b: BigInt192) -> (UInt64, UInt64, UInt64) {
        let d0 = a.w0.subtractingReportingOverflow(b.w0)
        let b0: UInt64 = d0.overflow ? 1 : 0
        let d1a = a.w1.subtractingReportingOverflow(b.w1)
        let d1b = d1a.partialValue.subtractingReportingOverflow(b0)
        let b1: UInt64 = (d1a.overflow ? 1 : 0) &+ (d1b.overflow ? 1 : 0)
        let w2 = a.w2 &- b.w2 &- b1
        return (d0.partialValue, d1b.partialValue, w2)
    }

    static func + (lhs: BigInt192, rhs: BigInt192) -> BigInt192 {
        if lhs.isNegative == rhs.isNegative {
            let (r0, r1, r2) = addMag(lhs, rhs)
            return BigInt192(isNegative: lhs.isNegative, w0: r0, w1: r1, w2: r2)
        }
        let cmp = compareMag(lhs, rhs)
        if cmp == 0 { return .zero }
        if cmp > 0 {
            let (r0, r1, r2) = subMag(lhs, rhs)
            return BigInt192(isNegative: lhs.isNegative, w0: r0, w1: r1, w2: r2)
        } else {
            let (r0, r1, r2) = subMag(rhs, lhs)
            return BigInt192(isNegative: rhs.isNegative, w0: r0, w1: r1, w2: r2)
        }
    }

    static func - (lhs: BigInt192, rhs: BigInt192) -> BigInt192 {
        lhs + BigInt192(isNegative: !rhs.isNegative, w0: rhs.w0, w1: rhs.w1, w2: rhs.w2)
    }

    /// Exact Euclidean floor division by a positive `UInt64` divisor matching Lean `Int.ediv`.
    func floorDiv(by divisor: UInt64) -> BigInt192 {
        precondition(divisor > 0)
        let q2 = w2 / divisor
        let r2 = w2 % divisor
        let (q1, r1) = divisor.dividingFullWidth((high: r2, low: w1))
        let (q0, r0) = divisor.dividingFullWidth((high: r1, low: w0))
        if !isNegative || r0 == 0 {
            return BigInt192(isNegative: isNegative, w0: q0, w1: q1, w2: q2)
        }
        let (m0, m1, m2) = BigInt192.addMag(
            BigInt192(isNegative: false, w0: q0, w1: q1, w2: q2),
            BigInt192(1 as UInt64)
        )
        return BigInt192(isNegative: true, w0: m0, w1: m1, w2: m2)
    }

    /// Exact ceiling division for nonnegative values: `ceil(self / divisor)`.
    func ceilDivNonNegative(by divisor: UInt64) -> BigInt192 {
        precondition(!isNegative && divisor > 0)
        let q2 = w2 / divisor
        let r2 = w2 % divisor
        let (q1, r1) = divisor.dividingFullWidth((high: r2, low: w1))
        let (q0, r0) = divisor.dividingFullWidth((high: r1, low: w0))
        if r0 == 0 {
            return BigInt192(isNegative: false, w0: q0, w1: q1, w2: q2)
        }
        let (m0, m1, m2) = BigInt192.addMag(
            BigInt192(isNegative: false, w0: q0, w1: q1, w2: q2),
            BigInt192(1 as UInt64)
        )
        return BigInt192(isNegative: false, w0: m0, w1: m1, w2: m2)
    }

    static func <= (lhs: BigInt192, rhs: BigInt192) -> Bool {
        if lhs.isNegative != rhs.isNegative {
            return lhs.isNegative
        }
        let cmp = compareMag(lhs, rhs)
        return lhs.isNegative ? (cmp >= 0) : (cmp <= 0)
    }

    func clampedToInt64() -> Int64 {
        if isNegative {
            if w2 > 0 || w1 > 0 || w0 >= UInt64(Int64.max) &+ 1 {
                return Int64.min
            }
            return -Int64(w0)
        } else {
            if w2 > 0 || w1 > 0 || w0 >= UInt64(Int64.max) {
                return Int64.max
            }
            return Int64(w0)
        }
    }

    func clampedToUInt64() -> UInt64 {
        if isNegative { return 0 }
        if w2 > 0 || w1 > 0 { return UInt64.max }
        return w0
    }
}

public enum PerpHealthCalculator {
    private static let scaleE6: UInt64 = 1_000_000

    /// Exact Euclidean floor division by 1,000,000 matching Lean `Int.ediv` and `markets.js`'s `floorE6`.
    /// Safe across the entire `Int64` domain including `Int64.min`.
    @inline(__always)
    public static func floorE6(_ x: Int64) -> Int64 {
        if x >= 0 {
            return x / Int64(scaleE6)
        }
        let mag = x.magnitude
        let q = mag / scaleE6
        let r = mag % scaleE6
        let rounded = q &+ (r == 0 ? 0 : 1)
        return -Int64(rounded)
    }

    public static func evaluate(
        position: PerpPositionSnapshot,
        markPriceE6: UInt64,
        marketFundLong: Int64 = 0,
        marketFundShort: Int64 = 0
    ) -> PerpPayoffEvaluation {
        let fundLongTerm = BigInt192.mulUnsigned(
            position.longSize,
            BigInt192.diff(marketFundLong, position.snapFundLong)
        )
        let fundShortTerm = BigInt192.mulUnsigned(
            position.shortSize,
            BigInt192.diff(marketFundShort, position.snapFundShort)
        )
        let fundingWide = (fundLongTerm + fundShortTerm).floorDiv(by: scaleE6)

        let longPnlWide = BigInt192.mulUnsigned(
            position.longSize,
            BigInt192.diff(markPriceE6, position.entryLongE6)
        ).floorDiv(by: scaleE6)
        let shortPnlWide = BigInt192.mulUnsigned(
            position.shortSize,
            BigInt192.diff(position.entryShortE6, markPriceE6)
        ).floorDiv(by: scaleE6)

        let pnlWide = (longPnlWide + shortPnlWide) - fundingWide

        let claimWide = BigInt192(position.cash) + BigInt192(position.gainCap)
        let rawEquityWide = BigInt192(position.cash) + pnlWide
        let clampedEquityWide: BigInt192
        if rawEquityWide.isNegative {
            clampedEquityWide = .zero
        } else if claimWide <= rawEquityWide {
            clampedEquityWide = claimWide
        } else {
            clampedEquityWide = rawEquityWide
        }
        let clampedEquity = clampedEquityWide.clampedToUInt64()
        let remainingBack = (claimWide - clampedEquityWide).clampedToUInt64()

        let grossSizeWide = BigInt192(position.longSize) + BigInt192(position.shortSize)
        let grossWide = BigInt192.mulUnsigned(markPriceE6, grossSizeWide).ceilDivNonNegative(by: scaleE6)
        let gross = grossWide.clampedToUInt64()

        // Gross before scaling is at most (2^65 - 2) * (2^64 - 1).
        // Even multiplying by 10,000 fits in 143 bits. Compare before
        // narrowing either operand to its display value.
        let scaledEquity = BigInt192.mulUnsigned(10_000, clampedEquityWide)
        let maintenance = BigInt192.mulUnsigned(SpliffConstants.perpMmBps, grossWide) <= scaledEquity
        var marginBps: UInt64 = 0
        var upper: UInt64 = 10_000
        // Largest feasible whole basis point. Zero gross also returns the cap.
        while marginBps < upper {
            let mid = (marginBps + upper + 1) / 2
            if BigInt192.mulUnsigned(mid, grossWide) <= scaledEquity {
                marginBps = mid
            } else {
                upper = mid - 1
            }
        }

        return PerpPayoffEvaluation(
            pnl: pnlWide.clampedToInt64(),
            funding: fundingWide.clampedToInt64(),
            equity: clampedEquity,
            remainingGainBack: remainingBack,
            grossNotional: gross,
            maintenanceSatisfied: maintenance,
            marginRatioBps: marginBps
        )
    }
}

/// Codable, Sendable state model powering iOS ActivityKit Live Activities for
/// Private Perp Lease Health + Blind EpochPIR Sync status.
public struct PerpLiveActivityState: Sendable, Equatable, Codable {
    public enum SyncState: String, Sendable, Codable {
        case idle
        case syncingBlindPIR
        case verifiedMerkleRoot
        case tamperRejected
    }

    public let marketLabel: String
    public let currentSlot: UInt64
    public let maturitySlot: UInt64
    public let markPriceE6: UInt64
    public let evaluation: PerpPayoffEvaluation
    public let pirSyncState: SyncState
    public let pirRotationsUsed: Int
    public let pinnedRootPrefixHex: String
    public let lastSyncLatencyMs: Double

    public var slotsRemaining: UInt64 {
        maturitySlot > currentSlot ? (maturitySlot - currentSlot) : 0
    }

    public var needsHeartbeatSoon: Bool {
        slotsRemaining <= 15 || !evaluation.maintenanceSatisfied
    }

    public init(
        marketLabel: String,
        currentSlot: UInt64,
        maturitySlot: UInt64,
        markPriceE6: UInt64,
        evaluation: PerpPayoffEvaluation,
        pirSyncState: SyncState,
        pirRotationsUsed: Int,
        pinnedRootPrefixHex: String,
        lastSyncLatencyMs: Double
    ) {
        self.marketLabel = marketLabel
        self.currentSlot = currentSlot
        self.maturitySlot = maturitySlot
        self.markPriceE6 = markPriceE6
        self.evaluation = evaluation
        self.pirSyncState = pirSyncState
        self.pirRotationsUsed = pirRotationsUsed
        self.pinnedRootPrefixHex = pinnedRootPrefixHex
        self.lastSyncLatencyMs = lastSyncLatencyMs
    }
}
