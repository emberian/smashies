// SPDX-License-Identifier: AGPL-3.0-only
// Covenant.Spec (`TAG_COVENANT = 0x24`, `TAG_COV_SPEC = 0x25`), withdrawal-disabled offline
// agent minter, RULE witness suffix codec, and MiniSmashie order policy commitments.

import CryptoKit
import Foundation

public enum CovenantError: Error, LocalizedError, Sendable {
    case invalidRegimeLutLength
    case invalidSalt
    case invertedSlotWindow
    case confidenceOutOfRange
    case withdrawalActionForbidden
    case emptyActionMask
    case invalidSuffixMagic
    case invalidPolicyTerms

    public var errorDescription: String? {
        switch self {
        case .invalidRegimeLutLength: return "Regime LUT must be exactly 32 bytes (256 bits)"
        case .invalidSalt: return "Invalid Spending Rule data."
        case .invertedSlotWindow: return "The Spending Rule must end after it starts."
        case .confidenceOutOfRange: return "Maximum price uncertainty must be at most 100%."
        case .withdrawalActionForbidden: return "Agent Grants cannot withdraw funds."
        case .emptyActionMask: return "Choose at least one trading action."
        case .invalidSuffixMagic: return "Invalid Spending Rule format"
        case .invalidPolicyTerms: return "Invalid MiniSmashie order policy terms"
        }
    }
}

public enum Covenant {
    public static let ruleMagic = Data("RULE".utf8)
    public static let encodedSpecBytes: Int = 96
    public static let suffixBytes: Int = 196 // 4 ("RULE") + 96 + 96

    /// Bitmask for `ACT_SHIELD_WITHDRAW = 3` (`1 << 3 = 0x08`).
    public static let withdrawActionBit: UInt32 = 1 << UInt32(SpliffConstants.actShieldWithdraw)

    public static let recursiveChangeFlag: UInt32 = 1 << 30
    public static let assetPreservingFlag: UInt32 = 1 << 31

    /// Default safe trading mask for offline agents: FillOrder (5), AmmSwap (8), PerpSettle (13), PropAmm (15).
    /// Explicitly excludes `ACT_SHIELD_WITHDRAW` (3) and `ACT_SHIELD_TRANSFER` (2).
    public static let defaultAgentActionMask: UInt32 =
        (1 << UInt32(SpliffConstants.actFillOrder))
        | (1 << UInt32(SpliffConstants.actAmmSwap))
        | (1 << UInt32(SpliffConstants.actPerpSettle))
        | (1 << UInt32(SpliffConstants.actPropAmm))

    public struct Spec: Sendable, Equatable, Codable {
        public let maxSpendValue: UInt64
        public let minSlot: UInt64
        public let maxSlot: UInt64
        public let allowedActionMask: UInt32
        public let maxConfBps: UInt32
        public let regimeLut: Data // 32 bytes
        public let covSalt: Data   // 32 nonzero bytes

        public init(
            maxSpendValue: UInt64,
            minSlot: UInt64,
            maxSlot: UInt64,
            allowedActionMask: UInt32,
            maxConfBps: UInt32,
            regimeLut: Data,
            covSalt: Data
        ) throws {
            guard minSlot <= maxSlot else { throw CovenantError.invertedSlotWindow }
            guard maxConfBps <= 10_000 else { throw CovenantError.confidenceOutOfRange }
            guard regimeLut.count == 32 else { throw CovenantError.invalidRegimeLutLength }
            guard covSalt.count == 32 && covSalt.contains(where: { $0 != 0 }) else {
                throw CovenantError.invalidSalt
            }
            self.maxSpendValue = maxSpendValue
            self.minSlot = minSlot
            self.maxSlot = maxSlot
            self.allowedActionMask = allowedActionMask
            self.maxConfBps = maxConfBps
            self.regimeLut = regimeLut
            self.covSalt = covSalt
        }

        public var isWithdrawalDisabled: Bool {
            (allowedActionMask & Covenant.withdrawActionBit) == 0
        }

        public var recursiveChange: Bool { (allowedActionMask & Covenant.recursiveChangeFlag) != 0 }
        public var assetPreserving: Bool { (allowedActionMask & Covenant.assetPreservingFlag) != 0 }

        public func permitsSpend(
            action: UInt8, inputAsset: UInt8, inputValue: UInt64, inputPk: Data,
            out0Asset: UInt8, out1Asset: UInt8, out1Value: UInt64, out1Pk: Data,
            amountOut: UInt64, slot: UInt64, priceE6: UInt64, confE6: UInt64
        ) -> Bool {
            if assetPreserving {
                guard amountOut == 0, out0Asset < SpliffConstants.numShieldedAssets,
                      out1Asset < SpliffConstants.numShieldedAssets else { return false }
            }
            var charged = inputValue
            if recursiveChange {
                guard out1Asset == inputAsset, out1Pk == inputPk else { return false }
                charged = inputValue > out1Value ? inputValue - out1Value : 0
            }
            return permits(action: action, value: charged, slot: slot, priceE6: priceE6, confE6: confE6)
        }

        public var isValid: Bool {
            minSlot <= maxSlot
                && maxConfBps <= 10_000
                && regimeLut.count == 32
                && covSalt.count == 32
                && covSalt.contains(where: { $0 != 0 })
        }

        /// Fixed 96-byte encoding matching `Covenant.Spec.encode` in `Covenant.lean`.
        public func encode() -> Data {
            var out = Data(capacity: Covenant.encodedSpecBytes)
            out.append(SmashiesCrypto.le64(maxSpendValue))
            out.append(SmashiesCrypto.le64(minSlot))
            out.append(SmashiesCrypto.le64(maxSlot))
            out.append(SmashiesCrypto.le32(allowedActionMask))
            out.append(SmashiesCrypto.le32(maxConfBps))
            out.append(regimeLut)
            out.append(covSalt)
            return out
        }

        public static func decode(_ data: Data) throws -> Spec {
            guard data.count == Covenant.encodedSpecBytes else {
                throw CovenantError.invalidSuffixMagic
            }
            let maxSpend = SmashiesCrypto.readLE64(data, at: 0)
            let minSlot = SmashiesCrypto.readLE64(data, at: 8)
            let maxSlot = SmashiesCrypto.readLE64(data, at: 16)
            let mask = SmashiesCrypto.readLE32(data, at: 24)
            let conf = SmashiesCrypto.readLE32(data, at: 28)
            let lut = data.subdata(in: 32..<64)
            let salt = data.subdata(in: 64..<96)
            return try Spec(
                maxSpendValue: maxSpend,
                minSlot: minSlot,
                maxSlot: maxSlot,
                allowedActionMask: mask,
                maxConfBps: conf,
                regimeLut: lut,
                covSalt: salt
            )
        }

        /// `SHA256(TAG_COV_SPEC (0x25) || encode())`.
        public func commit() -> Data {
            SmashiesCrypto.sha256Tagged(SpliffConstants.tagCovSpec, encode())
        }

        /// Checks an already charged amount. Use permitsSpend for a note spend.
        public func permits(
            action: UInt8,
            value: UInt64,
            slot: UInt64,
            priceE6: UInt64,
            confE6: UInt64
        ) -> Bool {
            guard isValid, action >= 1, action <= SpliffConstants.actCrossMiniProp else { return false }
            guard (allowedActionMask & (1 << UInt32(action))) != 0 else { return false }
            guard value <= maxSpendValue, slot >= minSlot, slot <= maxSlot else { return false }
            guard priceE6 > 0, SmashiesCrypto.mulLE(confE6, 10_000, priceE6, UInt64(maxConfBps)) else {
                return false
            }
            guard let idx = SmashiesCrypto.regimeIndex(slot: slot, priceE6: priceE6, confE6: confE6) else {
                return false
            }
            let byte = regimeLut[regimeLut.startIndex + (idx >> 3)]
            return ((byte >> (idx & 7)) & 1) == 1
        }
    }

    /// `SHA256(0x21 || sk)` when `spec == nil`, or `SHA256(0x24 || sk || spec.commit())` when bound.
    public static func ownerPk(sk32: Data, spec: Spec?) -> Data {
        precondition(sk32.count == 32)
        if let spec {
            return SmashiesCrypto.sha256Tagged(SpliffConstants.tagCovenant, sk32, spec.commit())
        }
        return SmashiesCrypto.ownerPk(sk32)
    }

    /// Encodes optional `RULE` 196-byte witness suffix (`"RULE" || left:96 || right:96`).
    public static func encodeSuffix(left: Spec?, right: Spec?) -> Data {
        guard left != nil || right != nil else { return Data() }
        var out = Data(capacity: suffixBytes)
        out.append(ruleMagic)
        out.append(left?.encode() ?? Data(repeating: 0, count: encodedSpecBytes))
        out.append(right?.encode() ?? Data(repeating: 0, count: encodedSpecBytes))
        return out
    }

    public static func decodeSuffix(_ data: Data) throws -> (left: Spec?, right: Spec?) {
        guard data.count == suffixBytes, data.prefix(4) == ruleMagic else {
            throw CovenantError.invalidSuffixMagic
        }
        let leftRaw = data.subdata(in: 4..<100)
        let rightRaw = data.subdata(in: 100..<196)
        let left = leftRaw.contains(where: { $0 != 0 }) ? try Spec.decode(leftRaw) : nil
        let right = rightRaw.contains(where: { $0 != 0 }) ? try Spec.decode(rightRaw) : nil
        guard left != nil || right != nil else {
            throw CovenantError.invalidSuffixMagic
        }
        return (left, right)
    }
}

// MARK: - Withdrawal-Disabled Offline Agent Minter

public struct DelegatedAgentGrant: Sendable, Equatable, Codable {
    public let spec: Covenant.Spec
    public let specCommitment: Data      // 32-byte `TAG_COV_SPEC` hash
    public let boundOwnerPk: Data        // 32-byte `TAG_COVENANT` hash
    public let ruleSuffix: Data          // 196-byte `RULE` wire record (left slot populated)

    public var isWithdrawalBlocked: Bool {
        spec.isWithdrawalDisabled
    }
}

/// Offline agent minter that enforces at construction time that `ACT_SHIELD_WITHDRAW` (action 3)
/// can NEVER be authorized on any minted agent delegation covenant.
public enum OfflineAgentMinter {
    public static func mintWithdrawalDisabledGrant(
        delegatedSecretKey32: Data,
        maxSpendValue: UInt64,
        minSlot: UInt64,
        maxSlot: UInt64,
        requestedActionMask: UInt32,
        maxConfBps: UInt32,
        regimeLut: Data,
        covSalt: Data
    ) throws -> DelegatedAgentGrant {
        precondition(delegatedSecretKey32.count == 32)
        // Hard refusal if caller attempts to request ACT_SHIELD_WITHDRAW.
        guard (requestedActionMask & Covenant.withdrawActionBit) == 0 else {
            throw CovenantError.withdrawalActionForbidden
        }
        // Keep the two rule flags, but require an actual action as well.
        let validActionBits: UInt32 = 0x0001_FFF6 // actions 1 through 16 except withdrawal
        let flags = Covenant.recursiveChangeFlag | Covenant.assetPreservingFlag
        let sanitizedMask = requestedActionMask & (validActionBits | flags)
        guard sanitizedMask & validActionBits != 0 else {
            throw CovenantError.emptyActionMask
        }

        let spec = try Covenant.Spec(
            maxSpendValue: maxSpendValue,
            minSlot: minSlot,
            maxSlot: maxSlot,
            allowedActionMask: sanitizedMask,
            maxConfBps: maxConfBps,
            regimeLut: regimeLut,
            covSalt: covSalt
        )
        let commit = spec.commit()
        let owner = Covenant.ownerPk(sk32: delegatedSecretKey32, spec: spec)
        let suffix = Covenant.encodeSuffix(left: spec, right: nil)
        return DelegatedAgentGrant(
            spec: spec,
            specCommitment: commit,
            boundOwnerPk: owner,
            ruleSuffix: suffix
        )
    }
}

// MARK: - MiniSmashie Order Policy (`TAG_ORDER_POL = 0x30`, `TAG_FILL_SALT = 0x31`)

public struct MiniSmashiePolicy: Sendable, Equatable, Codable {
    public enum Kind: UInt8, Sendable, Codable, CaseIterable {
        case limit = 0
        case oco = 1
        case dca = 2
    }

    public let kind: Kind
    public let lower: UInt64
    public let upper: UInt64
    public let altLower: UInt64
    public let altUpper: UInt64
    public let maxConfBps: UInt64
    public let slipBps: UInt64
    public let locked: UInt64
    public let minOut: UInt64
    public let expiry: UInt64
    public let slice: UInt64
    public let interval: UInt64
    public let inbox: Data       // 32 bytes
    public let allow: Data       // 32 bytes
    public let alternative: Data // 32 bytes

    public init(
        kind: Kind,
        lower: UInt64,
        upper: UInt64,
        altLower: UInt64 = 0,
        altUpper: UInt64 = 0,
        maxConfBps: UInt64,
        slipBps: UInt64,
        locked: UInt64,
        minOut: UInt64,
        expiry: UInt64,
        slice: UInt64 = 0,
        interval: UInt64 = 0,
        inbox: Data,
        allow: Data,
        alternative: Data = SmashiesCrypto.zero32
    ) throws {
        guard lower <= upper,
              altLower <= altUpper,
              maxConfBps <= 10_000,
              slipBps <= 10_000,
              locked > 0,
              minOut > 0,
              expiry > 0,
              inbox.count == 32 && inbox.contains(where: { $0 != 0 }),
              allow.count == 32 && allow.contains(where: { $0 != 0 }),
              alternative.count == 32,
              (kind == .oco) == alternative.contains(where: { $0 != 0 }) else {
            throw CovenantError.invalidPolicyTerms
        }
        if kind == .dca {
            guard slice > 0 && slice < locked && (locked % slice == 0) && interval > 0 else {
                throw CovenantError.invalidPolicyTerms
            }
        } else {
            guard slice == 0 && interval == 0 else {
                throw CovenantError.invalidPolicyTerms
            }
        }
        self.kind = kind
        self.lower = lower
        self.upper = upper
        self.altLower = altLower
        self.altUpper = altUpper
        self.maxConfBps = maxConfBps
        self.slipBps = slipBps
        self.locked = locked
        self.minOut = minOut
        self.expiry = expiry
        self.slice = slice
        self.interval = interval
        self.inbox = inbox
        self.allow = allow
        self.alternative = alternative
    }

    /// 185-byte binary policy encoding matching `encodeTerms` in `spliff-wire.js` & `Cli.lean`.
    public func encode() -> Data {
        var out = Data(capacity: 185)
        out.append(kind.rawValue)
        for v in [lower, upper, altLower, altUpper, maxConfBps, slipBps, locked, minOut, expiry, slice, interval] {
            out.append(SmashiesCrypto.le64(v))
        }
        out.append(inbox)
        out.append(allow)
        out.append(alternative)
        return out
    }

    public func commit(opening32: Data) -> Data {
        precondition(opening32.count == 32)
        return SmashiesCrypto.sha256Tagged(SpliffConstants.tagOrderPol, opening32, encode())
    }

    public func deriveOpening(walletKey32: Data, salt32: Data) -> Data {
        precondition(walletKey32.count == 32 && salt32.count == 32)
        return SmashiesCrypto.sha256Tagged(
            SpliffConstants.tagFillSalt,
            walletKey32,
            salt32,
            SmashiesCrypto.sha256(encode())
        )
    }
}
