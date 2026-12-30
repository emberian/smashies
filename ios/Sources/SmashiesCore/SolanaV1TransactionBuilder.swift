// SPDX-License-Identifier: AGPL-3.0-only
import Foundation
import SmashiesMetal

public enum TransportError: LocalizedError {
    case invalid(String)
    case rpc(Int, String)
    public var errorDescription: String? {
        switch self {
        case .invalid(let message): return message
        case .rpc(let code, let message): return "RPC error \(code) — \(message)"
        }
    }
}

public struct PaymasterQuote: Sendable {
    public let recipient, relayerToken: Data
    public let gross, fee: UInt64
    public var net: UInt64 { gross - fee }
    public var context: Data { recipient + relayerToken + SmashiesCrypto.le64(fee) }

    public init(recipient: Data, relayerToken: Data, gross: UInt64, fee: UInt64) throws {
        guard recipient.count == 32, relayerToken.count == 32, recipient != relayerToken,
            gross > 0, fee <= gross
        else { throw TransportError.invalid("Invalid sponsored withdrawal") }
        self.recipient = recipient
        self.relayerToken = relayerToken
        self.gross = gross
        self.fee = fee
    }
}

/// Single-instruction messages. Signatures follow the message in signer order.
public enum SolanaV1TransactionBuilder {
    public enum Key: String, CaseIterable, Sendable {
        case program, payer, vault, scratch, receipt, vk, smsh, nf0, nf1, wallet, reserve, mint, authority, token
        case order, feed, venue, newState, payer2, receipt2, scratch2, nf20, nf21, order2, lot, lease, beneficiary
        case sellReserve, buyReserve, sellDestination, buyInventory, ticket
    }

    public enum Exit: Sendable {
        case request
        case force(age: UInt64)
    }

    public struct Route: Sendable {
        public var keys: [Key: Data]
        public var blockhash: Data
        public var scratchLamports: UInt64
        public var initialize = false, preallocatedReceipt = false
        public var propConfig: Data?
        public var strike, maturity, nextMaturity: UInt64?
        public var sponsor: PaymasterQuote?
        public var epochRoot: Data?
        public var exit: Exit?
        public var orderContext, capability, lotSalt, routerData: Data?

        public init(keys: [Key: Data], blockhash: Data, scratchLamports: UInt64) {
            self.keys = keys
            self.blockhash = blockhash
            self.scratchLamports = scratchLamports
        }

        func key(_ key: Key) throws -> Data {
            guard let address = keys[key], address.count == 32 else {
                throw TransportError.invalid("Missing or invalid \(key.rawValue) key")
            }
            return address
        }

        public mutating func applyMarketContext(statement: Data, context: Data) throws {
            let s = try SpliffStatement.decode(statement)
            if s.action == SpliffConstants.actCrossMiniProp {
                guard context.count == 272 else { throw TransportError.invalid("Invalid crossed order context") }
                let c = Data(context)
                orderContext = c
                keys[.order] = c.subdata(in: 0..<32)
                keys[.venue] = c.subdata(in: 112..<144)
                keys[.newState] = c.subdata(in: 176..<208)
                initialize = false
                return
            }
            guard (11...15).contains(s.action),
                context.count == (s.action == 11 ? 96 : s.action == 15 ? 160 : 208)
            else {
                throw TransportError.invalid("Invalid market context")
            }
            let c = Data(context)
            keys[.venue] = c.subdata(in: 0..<32)
            initialize = c[32..<64].allSatisfy { $0 == 0 }
            keys[.newState] = c.subdata(in: 64..<96)
            if s.action == 15 {
                propConfig = c.subdata(in: 96..<152)
            } else if s.action != 11 {
                keys[.lease] = c.subdata(in: 96..<128)
                keys[.beneficiary] = c.subdata(in: 160..<192)
                nextMaturity = SmashiesCrypto.readLE64(c, at: 200)
            }
        }
    }

    public struct Account: Sendable {
        public let key: Data
        public let signer, write: Bool
        public init(_ key: Data, signer: Bool = false, write: Bool = false) {
            self.key = key
            self.signer = signer
            self.write = write
        }
        var rank: Int { (signer ? 0 : 2) + (write ? 0 : 1) }
    }

    public struct Packet: Sendable {
        public let message: Data
        public let signers: [Data]
        public var bytes: Data { message + Data(count: 64 * signers.count) }
        public func signed(_ signatures: [Data]) throws -> Data {
            guard signatures.count == signers.count,
                signatures.allSatisfy({ $0.count == 64 && $0.contains { $0 != 0 } })
            else {
                throw TransportError.invalid("Missing transaction signature")
            }
            return signatures.reduce(message, +)
        }

        func refreshed(_ hash: Data) throws -> Packet {
            guard hash.count == 32 else { throw TransportError.invalid("Invalid blockhash") }
            var fresh = message
            fresh.replaceSubrange(8..<40, with: hash)
            return Packet(message: fresh, signers: signers)
        }
    }

    private static let system = Account(SmashiesCrypto.zero32)
    private static let le = SmashiesCrypto.le32
    private static let word = SmashiesCrypto.le64

    public static func packet(program: Data, blockhash: Data, accounts: [Account], data: Data) throws -> Packet {
        guard accounts.count <= 16, accounts.first?.rank == 0, blockhash.count == 32,
            data.count <= 4096
        else { throw TransportError.invalid("Invalid packet header") }
        let sorted = (accounts + [Account(program)]).sorted { $0.rank < $1.rank }
        let keys = sorted.map(\.key)
        let signers = sorted.filter(\.signer).map(\.key)
        guard keys.allSatisfy({ $0.count == 32 }), Set(keys).count == keys.count, signers.count <= 12 else {
            throw TransportError.invalid("Duplicate or invalid account")
        }
        let indices = accounts.map { UInt8(keys.firstIndex(of: $0.key)!) }
        let ro = sorted.filter { $0.rank == 1 }.count
        let unsigned = sorted.filter { $0.rank == 3 }.count
        var msg = Data([129, UInt8(signers.count), UInt8(ro), UInt8(unsigned)])
        msg += le(12) + blockhash + Data([1, UInt8(keys.count)])
        for k in keys { msg.append(k) }
        msg += le(1_400_000) + le(67_108_864)
        msg += Data([
            UInt8(keys.count - 1), UInt8(indices.count), UInt8(truncatingIfNeeded: data.count),
            UInt8(data.count >> 8),
        ])
        msg += Data(indices) + data
        guard msg.count + signers.count * 64 <= 4096 else {
            throw TransportError.invalid("Packet exceeds 4,096 bytes")
        }
        return Packet(message: msg, signers: signers)
    }

    private static func tx(_ r: Route, _ rest: [Account], _ data: Data) throws -> Packet {
        try packet(
            program: r.key(.program), blockhash: r.blockhash,
            accounts: [Account(r.key(.payer), signer: true, write: true)] + rest, data: data)
    }

    public static func rolloverTree(_ r: Route, epochPDA: Data) throws -> Packet {
        try tx(r, [Account(r.key(.vault), write: true), Account(epochPDA, write: true), system], Data([26]))
    }

    public static func sealMatcher(_ r: Route) throws -> Packet {
        try tx(r, [Account(r.key(.smsh), write: true)], Data([3, 1]))
    }

    public static func abort(_ r: Route, started: Bool) throws -> Packet {
        var accounts = [Account(try r.key(.scratch), write: true)]
        if started { accounts.append(Account(try r.key(.receipt), write: true)) }
        return try tx(r, accounts, Data([4]))
    }

    public static func packetPlan(statement: Data, proof: Data, route r: Route) throws -> [Packet] {
        try SpliffVerifier.verifyOrThrow(statement: statement, proof: proof)
        let s = try SpliffStatement.decode(statement)
        guard r.scratchLamports > 0 else { throw TransportError.invalid("Missing scratch rent") }
        let payer = Account(try r.key(.payer), signer: true, write: true)
        let scratch = Account(try r.key(.scratch), write: true)
        let fresh = Account(scratch.key, signer: true, write: true)
        let receipt = Account(try r.key(.receipt), write: true)
        let smsh = Account(try r.key(.smsh))
        let create = try le(0) + word(r.scratchLamports) + word(UInt64(SpliffConstants.scratchLen)) + r.key(.program)
        var plan = [
            try packet(program: system.key, blockhash: r.blockhash, accounts: [payer, fresh], data: create)
        ]
        for offset in stride(from: 0, to: proof.count, by: 3700) {
            var data = Data([2, 3]) + le(UInt32(offset)) + le(UInt32(proof.count))
            data.append(proof.dropFirst(offset).prefix(3700))
            plan.append(try tx(r, [offset == 0 ? fresh : scratch, system], data))
        }
        plan.append(try tx(r, [scratch], Data([3])))
        var first = [scratch, smsh, Account(receipt.key, signer: r.preallocatedReceipt, write: true)]
        let custom = [SpliffConstants.actPropAmm, SpliffConstants.actCrossMiniProp].contains(s.action) && s.terms != system.key
        if custom {
            first.append(Account(try r.key(.venue)))
        }
        if !r.preallocatedReceipt { first.append(system) }
        plan.append(try tx(r, first, Data([5]) + statement))
        let step = try tx(r, [scratch, smsh, receipt], Data([5]))
        let rows = custom ? SpliffConstants.customStage1Rows : SpliffConstants.stage1Rows
        plan += Array(repeating: step, count: SpliffConstants.spliffM / rows)
        plan += Array(repeating: try tx(r, [scratch, Account(r.key(.vk)), receipt], Data([6])), count: 4)
        plan.append(try settlement(statement: statement, route: r))
        return plan
    }

    public static func settlement(statement: Data, route r: Route) throws -> Packet {
        let s = try SpliffStatement.decode(statement)
        let a = s.action
        func rw(_ k: Key, _ signer: Bool = false) throws -> Account {
            Account(try r.key(k), signer: signer, write: true)
        }
        func ro(_ k: Key) throws -> Account { Account(try r.key(k)) }
        func successor() throws -> Data {
            let key = try r.key(.newState)
            guard key != system.key else { throw TransportError.invalid("Missing successor") }
            return key
        }
        var accounts = try [rw(.vault), rw(.receipt)]
        if let exit = r.exit {
            guard a == 15, s.branch == 0, s.asset == SpliffConstants.assetPropLP, !r.initialize else {
                throw TransportError.invalid("Exit requires a PropVault redemption")
            }
            accounts.append(try rw(.scratch))
            let payload: Data
            switch exit {
            case .request:
                accounts += try [ro(.venue), ro(.feed), rw(.ticket), system]
                payload = try Data([SpliffConstants.ixRequestExit]) + successor()
            case .force(let age):
                accounts += try [rw(.nf0), rw(.nf1), system, rw(.venue), ro(.ticket)]
                payload = try Data([SpliffConstants.ixForceExit]) + successor() + word(age)
            }
            if let epoch = r.epochRoot { accounts.append(Account(epoch)) }
            return try tx(r, accounts, payload)
        }
        if a == 1 || a == 3 {
            accounts += try [rw(.wallet), rw(.reserve), ro(.mint), ro(.authority), ro(.token)]
        }
        accounts += try [rw(.scratch), rw(.nf0), rw(.nf1), system]
        var payload = Data([6 + a])
        if let q = r.sponsor {
            guard a == 3, s.amountOut == q.gross, try r.key(.wallet) == q.recipient,
                try SmashiesCrypto.sha256(r.key(.program), r.key(.vault), q.context) == s.domain
            else {
                throw TransportError.invalid("Withdrawal does not bind this fee and recipient")
            }
            accounts.append(Account(q.relayerToken, write: true))
            payload += word(q.fee)
        }
        if (4...7).contains(a) {
            accounts.append(try rw(.order, a == 4))
            if a == 5 || a == 7 { accounts.append(try ro(.feed)) }
            if let raw = r.orderContext {
                let ctx = Data(raw)
                guard ctx.prefix(32) == (try r.key(.order)),
                      try SmashiesCrypto.sha256(r.key(.program), r.key(.vault), ctx) == s.domain else {
                    throw TransportError.invalid("Order context mismatch")
                }
                switch (a, ctx.count) {
                case (4, 128):
                    for i in [32, 64, 96] where ctx[i..<(i + 32)].allSatisfy({ $0 == 0 }) {
                        throw TransportError.invalid("Missing refund binding")
                    }
                    payload += ctx.dropFirst(32)
                case (6, 112):
                    guard let cap = r.capability, cap.count == 32, cap.contains(where: { $0 != 0 }),
                          try SmashiesCrypto.sha256Tagged(SpliffConstants.tagCancelPk, cap, r.key(.order)) == ctx.suffix(32)
                    else { throw TransportError.invalid("Cancellation capability mismatch") }
                    payload = Data([SpliffConstants.ixDelegatedCancel]) + cap
                case (5, 184):
                    guard r.epochRoot == nil, let salt = r.lotSalt, salt.count == 32,
                          let data = r.routerData, !data.isEmpty, ctx[144..<152] == Data("SPLFDEX1".utf8) else {
                        throw TransportError.invalid("Invalid router payload")
                    }
                    let sold = ctx.subdata(in: 152..<160)
                    let bought = ctx.subdata(in: 160..<168)
                    let lot = SmashiesCrypto.sha256Tagged(SpliffConstants.tagCrossLot,
                        s.asset == 0 ? sold : bought, s.asset == 0 ? bought : sold, salt)
                    guard lot == ctx[112..<144] else { throw TransportError.invalid("Lot mismatch") }
                    accounts += try [rw(.sellReserve), rw(.buyReserve), ro(.authority), ro(.token),
                                     rw(.sellDestination), rw(.buyInventory), Account(ctx.subdata(in: 80..<112))]
                    payload = Data([SpliffConstants.ixFillExternalDex]) + ctx.suffix(40) + salt + data
                default: throw TransportError.invalid("Unexpected order extension")
                }
            } else if a == 5 {
                guard !r.initialize else { throw TransportError.invalid("Fill requires a funded pool") }
                accounts.append(try rw(.venue))
                payload += try successor()
            }
            if a == 7 {
                accounts += try [
                    rw(.payer2, true), rw(.receipt2), rw(.scratch2), rw(.nf20), rw(.nf21), rw(.order2),
                ]
                payload += try r.key(.lot)
            }
        }
        if (8...10).contains(a) {
            accounts.append(try rw(.venue, r.initialize))
            if a == 10 { accounts.append(try ro(.feed)) }
            payload += try r.key(.newState)
            if a == 9 && r.initialize {
                guard let strike = r.strike, let maturity = r.maturity else {
                    throw TransportError.invalid("Missing partition terms")
                }
                payload += word(strike) + word(maturity)
            }
        }
        if a == SpliffConstants.actCrossMiniProp {
            guard !r.initialize else { throw TransportError.invalid("Crossing requires a funded PropVault") }
            if let raw = r.orderContext {
                let ctx = Data(raw)
                guard ctx.count == 272, ctx.prefix(32) == (try r.key(.order)),
                      ctx[112..<144] == (try r.key(.venue)), ctx[176..<208] == (try successor()),
                      try SmashiesCrypto.sha256(r.key(.program), r.key(.vault), ctx) == s.domain
                else { throw TransportError.invalid("Crossed order context mismatch") }
            }
            accounts += try [rw(.order), ro(.feed), rw(.venue)]
            payload = try Data([SpliffConstants.ixCrossMiniProp]) + successor()
        } else if a >= 11 {
            guard !r.initialize || (s.asset == 0 && s.branch == 0 && (a == 11 || a == 15)) else {
                throw TransportError.invalid("Invalid market initialization")
            }
            accounts += try [rw(.venue, r.initialize), ro(.feed)]
            payload += try successor()
            if a == 15 && r.initialize {
                guard s.terms == system.key, let config = r.propConfig, config.count == 56,
                    SmashiesCrypto.readLE64(config, at: 0) < 10000, SmashiesCrypto.readLE64(config, at: 8) < 10000,
                    SmashiesCrypto.readLE64(config, at: 16) <= 10000
                else {
                    throw TransportError.invalid("Invalid market configuration")
                }
                payload += config
            } else if (12...14).contains(a) {
                accounts.append(try rw(.lease, a == 12))
                let renew = a == 12 || s.branch == 1
                let (next, overflow) = s.slot.addingReportingOverflow(SpliffConstants.perpLeaseSlots)
                guard let maturity = r.nextMaturity, renew ? !overflow && maturity == next : maturity == 0 else {
                    throw TransportError.invalid("Invalid lease successor")
                }
                if a == 12 { payload += try r.key(.beneficiary) }
                payload += word(maturity)
            }
        }
        if s.priceE6 > 0 && [2, 3, 4, 6, 8, 9].contains(a) { accounts.append(try ro(.feed)) }
        if let epoch = r.epochRoot { accounts.append(Account(epoch)) }
        return try tx(r, accounts, payload)
    }
}
