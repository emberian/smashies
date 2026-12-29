// SPDX-License-Identifier: AGPL-3.0-only
import Foundation

// Exact nonnegative arithmetic for the 192-bit rejection threshold and
// products in the order and market predicates. Limbs are least significant first.
@available(iOS 18, macOS 15, *)
struct Wide: Comparable {
    private var words: [UInt64]

    init(_ value: UInt128) {
        self.init(words: [UInt64(truncatingIfNeeded: value), UInt64(value >> 64)])
    }

    init(words: [UInt64]) {
        self.words = words
        while self.words.last == 0 { self.words.removeLast() }
    }

    var narrow: UInt128? {
        guard words.count <= 2 else { return nil }
        return UInt128(words.first ?? 0) | (words.count == 2 ? UInt128(words[1]) << 64 : 0)
    }

    func dropping(_ count: Int) -> Wide { Wide(words: Array(words.dropFirst(count))) }

    static func < (x: Wide, y: Wide) -> Bool {
        if x.words.count != y.words.count { return x.words.count < y.words.count }
        return x.words.reversed().lexicographicallyPrecedes(y.words.reversed())
    }

    static func + (x: Wide, y: Wide) -> Wide {
        var result: [UInt64] = []
        var carry: UInt128 = 0
        for i in 0..<max(x.words.count, y.words.count) {
            if i < x.words.count { carry += UInt128(x.words[i]) }
            if i < y.words.count { carry += UInt128(y.words[i]) }
            result.append(UInt64(truncatingIfNeeded: carry))
            carry >>= 64
        }
        result.append(UInt64(carry))
        return Wide(words: result)
    }

    static func - (x: Wide, y: Wide) -> Wide {
        precondition(x >= y)
        var result = x.words
        var borrow: UInt128 = 0
        for i in result.indices {
            let rhs = i < y.words.count ? y.words[i] : 0
            let diff = (1 << 64) + UInt128(result[i]) - UInt128(rhs) - borrow
            result[i] = UInt64(truncatingIfNeeded: diff)
            borrow = 1 - (diff >> 64)
        }
        return Wide(words: result)
    }

    static func * (x: Wide, y: Wide) -> Wide {
        var result = [UInt64](repeating: 0, count: x.words.count + y.words.count)
        for (i, a) in x.words.enumerated() {
            var carry: UInt128 = 0
            for (j, b) in y.words.enumerated() {
                carry += UInt128(a) * UInt128(b) + UInt128(result[i + j])
                result[i + j] = UInt64(truncatingIfNeeded: carry)
                carry >>= 64
            }
            result[i + y.words.count] = UInt64(carry)
        }
        return Wide(words: result)
    }

    static func / (x: Wide, d: UInt64) -> Wide {
        var result = x.words
        var rem: UInt64 = 0
        for i in result.indices.reversed() {
            (result[i], rem) = d.dividingFullWidth((high: rem, low: result[i]))
        }
        return Wide(words: result)
    }
}
