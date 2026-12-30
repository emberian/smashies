// SPDX-License-Identifier: AGPL-3.0-only
import SmashiesCore
import SwiftUI

@available(iOS 18, macOS 15, *)
struct DarkVenuesTradeView: View {
    private enum Mode: String, CaseIterable {
        case swap = "Dark Swap"
        case orders = "Orders"
        case outcomes = "YES / NO"
    }
    @State private var mode = Mode.swap

    var body: some View {
        Text("Trade").font(.largeTitle.bold())
        Picker("Venue", selection: $mode) {
            ForEach(Mode.allCases, id: \.self) { Text($0.rawValue).tag($0) }
        }.pickerStyle(.segmented)
        switch mode {
        case .swap: SwapForm()
        case .orders: OrdersDesk()
        case .outcomes: OutcomeDesk()
        }
        PerpLaunch()
    }
}

@available(iOS 18, macOS 15, *)
struct SpotRoutes {
    let pool, prop: UInt64?
    var best: Bool { (prop ?? 0) > (pool ?? 0) }
    subscript(_ useProp: Bool) -> UInt64? { useProp ? prop : pool }

    @MainActor init(store: SmashiesWalletStore, asset: DragonAsset, amount: UInt64) {
        pool = try? store.swapQuote(sellAsset: asset, sellAmount: amount, usePropVault: false)
        prop = try? store.swapQuote(sellAsset: asset, sellAmount: amount, usePropVault: true)
    }
}

@available(iOS 18, macOS 15, *)
struct SwapForm: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    @State private var draft: FundingDraft
    @State private var override: Bool?
    private let fromShelf: Bool

    init(bank: DragonNote? = nil) {
        _draft = State(initialValue: FundingDraft(asset: bank?.asset ?? .mintA, preferred: bank?.id))
        fromShelf = bank != nil
    }

    var body: some View {
        let asset = draft.asset
        let units = draft.units(store)
        let routes = SpotRoutes(store: store, asset: asset, amount: units)
        let prop = override ?? routes.best
        let reserveA = prop ? store.propReserveA : store.ammReserveA
        let reserveB = prop ? store.propReserveB : store.ammReserveB
        MineralCard(accent: asset.glaze) {
            AmountEntry(title: "You sell", draft: $draft, fromShelf: fromShelf)
            Divider()
            Button { override = nil } label: {
                Label("Best Dark Route (Auto)", systemImage: override == nil ? "checkmark.circle.fill" : "circle")
            }.buttonStyle(.plain).font(.subheadline.bold()).foregroundStyle(override == nil ? asset.glaze : Obsidian.dim)
            HStack(spacing: 8) {
                route(false, routes, prop)
                route(true, routes, prop)
            }
            Reading("You receive", routes[prop].map { asset.opposite.amount($0) } ?? "—", color: asset.opposite.glaze)
            if units > 0 && routes[prop] == nil { Text("No quote. Try a different size or route.").detailStyle() }
            SmashButton(title: "Hold to Smash & Swap", color: asset.glaze, hold: true) {
                try await store.swapAmount(sellAsset: asset, sellAmount: units, usePropVault: prop,
                                           preferredNoteId: draft.preferred)
            }.disabled(routes[prop] == nil)
        }
        MineralCard {
            Text("Pool reserves").font(.headline)
            Reading("wSOL", TokenAmount.format(reserveA, decimals: 9), color: Obsidian.lime)
            Reading("USDC", TokenAmount.format(reserveB), color: Obsidian.mint)
            if reserveA > 0 {
                Reading(
                    "Reserve ratio", String(format: "%.4f USDC / SOL", Double(reserveB) * 1000 / Double(reserveA)))
            }
        }
    }
    private func route(_ prop: Bool, _ quotes: SpotRoutes, _ selected: Bool) -> some View {
        let tint = draft.asset.opposite.glaze
        return Button { override = prop } label: {
            VStack(alignment: .leading, spacing: 5) {
                Text(prop ? "PropVault" : "Shielded AMM").font(.subheadline.bold())
                Text(quotes[prop].map { draft.asset.opposite.amount($0) } ?? "—")
                    .font(.caption.monospacedDigit()).lineLimit(1).minimumScaleFactor(0.65)
                Text(quotes[prop] != nil && quotes.best == prop ? "BEST" : (prop ? "Vault" : "Pool"))
                    .font(.caption2.bold()).foregroundStyle(quotes.best == prop ? tint : Obsidian.dim)
            }
            .frame(maxWidth: .infinity, alignment: .leading).padding(10)
            .background(selected == prop ? tint.opacity(0.08) : Obsidian.void, in: .rect(cornerRadius: 13))
            .overlay(RoundedRectangle(cornerRadius: 13).stroke(selected == prop ? tint : Obsidian.edge))
        }.buttonStyle(.plain).accessibilityAddTraits(selected == prop ? .isSelected : [])
    }

}

@available(iOS 18, macOS 15, *)
private struct OrdersDesk: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    @State private var draft = FundingDraft()
    @State private var kind = MiniOrderKind.limit
    @State private var minimum = ""
    @State private var low = "150"
    @State private var high = "180"
    @State private var otherLow = "185"
    @State private var otherHigh = "195"
    @State private var slices = 4
    @State private var interval = "30"
    @State private var ttl = "900"
    @State private var seal = false

    var body: some View {
        let units = draft.units(store)
        MineralCard(accent: Obsidian.gold) {
            Text("MiniSmashie orders").font(.title3.bold())
            Picker("Order type", selection: $kind) {
                ForEach(MiniOrderKind.allCases, id: \.rawValue) { Text($0.title).tag($0) }
            }.pickerStyle(.segmented)
            AmountEntry(title: "Lock for this order", draft: $draft)
            Group {
                Field(title: "Minimum per fill · \(draft.asset.opposite.symbol)", text: $minimum)
                    .onChange(of: draft.asset) { _, _ in minimum = "" }
                Text("Price bands · USDC per wSOL").font(.subheadline.bold())
                HStack {
                    Field(title: "Lower", text: $low)
                    Field(title: "Upper", text: $high)
                }
                if kind == .oco {
                    HStack {
                        Field(title: "Alternate lower", text: $otherLow)
                        Field(title: "Alternate upper", text: $otherHigh)
                    }
                }
                if kind == .twapDca {
                    Stepper("\(slices) equal slices", value: $slices, in: 2...32)
                    if units % UInt64(slices) != 0 {
                        Text("Choose a slice count that divides the amount exactly.").foregroundStyle(Obsidian.coral)
                    } else {
                        Reading("Per slice", store.masked(draft.asset.amount(units / UInt64(slices))))
                    }
                    Field(title: "Interval · Slots", text: $interval)
                }
                Field(title: "Expires after · Slots", text: $ttl)
                Toggle("Seal for attested TEE keeper", isOn: $seal).tint(Obsidian.gold)
                Text("SEV-SNP / Nitro / TDX · Sealing requires a verified keeper. No private opening is sent here.")
                    .detailStyle()
                create(units)
            }
        }
        let active = store.orders.filter { !$0.isCancelledOrFilled }
        Text("Active orders · \(active.count)").font(.title3.bold())
        ForEach(active) { order in
            MineralCard(accent: Obsidian.gold) {
                HStack {
                    DragonBankView(glaze: Obsidian.gold, animated: false, stage: false).frame(
                        width: 102, height: 76)
                    VStack(alignment: .leading) {
                        Text(order.kind.title).tagStyle(Obsidian.gold)
                        Text(store.masked(order.sellAsset.amount(order.lockedAmount))).font(.headline.monospaced())
                    }
                }
                Reading("Min per fill", store.masked(order.sellAsset.opposite.amount(order.minOutAmount)))
                Reading(
                    "Band", "\(TokenAmount.format(order.lowerPriceE6)) – \(TokenAmount.format(order.upperPriceE6))")
                Reading("Expires at slot", String(order.expirySlot))
                Text("Policy · \(order.policyCommitHex.prefix(22))…").font(.caption.monospaced())
                SmashButton(title: "Cross with PropVault", color: Obsidian.gold) {
                    try await store.crossMiniOrderWithProp(orderId: order.id)
                }
                SmashButton(title: "Smash to Cancel", color: Obsidian.coral) {
                    try await store.cancelMiniOrder(orderId: order.id)
                }
            }
        }
    }

    @ViewBuilder private func create(_ units: UInt64) -> some View {
        let minOut = TokenAmount.parse(minimum, decimals: draft.asset.opposite.decimals) ?? 0
        let lower = TokenAmount.parse(low) ?? 0
        let upper = TokenAmount.parse(high) ?? 0
        let altLower = kind == .oco ? TokenAmount.parse(otherLow) ?? 0 : 0
        let altUpper = kind == .oco ? TokenAmount.parse(otherHigh) ?? 0 : 0
        let duration = UInt64(ttl) ?? 0
        let spacing = kind == .twapDca ? UInt64(interval) ?? 0 : 30
        let invalidSlices = kind == .twapDca && (spacing == 0 || units % UInt64(slices) != 0)
        let invalidBands = lower == 0 || upper < lower || (kind == .oco && (altLower == 0 || altUpper < altLower))
        if invalidBands { Text("Use positive, ascending bounds for each price band.").detailStyle() }
        SmashButton(title: "Forge Resting Order", color: Obsidian.gold, hold: true) {
            try await store.createMiniOrder(
                sellAsset: draft.asset, sellAmount: units, preferredNoteId: draft.preferred, kind: kind, minOutAmount: minOut,
                lowerPriceE6: lower, upperPriceE6: upper, altLowerPriceE6: altLower, altUpperPriceE6: altUpper,
                slices: slices, intervalSlots: spacing, ttlSlots: duration, sealForTeeKeeper: seal)
        }.disabled(units == 0 || minOut == 0 || duration == 0 || invalidBands || invalidSlices)
    }
}

@available(iOS 18, macOS 15, *)
private struct OutcomeDesk: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    @State private var draft = FundingDraft(asset: .mintB)
    @State private var winner = DragonAsset.outcomeYes

    var body: some View {
        let unresolved = store.binaryMarketWinner == 0
        let winning = DragonAsset(rawValue: store.binaryMarketWinner) ?? winner
        let asset = unresolved ? winner : winning
        if unresolved {
            MineralCard(accent: Obsidian.gold) {
                HStack {
                    DragonBankView(glaze: Obsidian.gold, animated: false).frame(height: 90)
                    DragonBankView(glaze: Obsidian.coral, animated: false).frame(height: 90)
                }
                Text("1 USDC → 1 YES + 1 NO").font(.headline.monospaced())
                AmountEntry(title: "Mint pairs", draft: $draft, fixedAsset: true)
                let units = draft.units(store)
                SmashButton(title: "Mint YES + NO", color: Obsidian.gold) {
                    try await store.mintOutcomePair(preferredNoteId: draft.preferred, amount: units)
                }.disabled(units == 0)
            }
        }
        MineralCard {
            Text(unresolved ? "Resolve the sandbox market" : "Winner · \(asset.symbol)").font(.headline)
            if unresolved {
                Picker("Winning side", selection: $winner) {
                    Text("YES wins").tag(DragonAsset.outcomeYes)
                    Text("NO wins").tag(DragonAsset.outcomeNo)
                }.pickerStyle(.segmented)
                Text("The first redemption sets the winning side for this market.").detailStyle()
            }
            let notes = store.spendableNotes(for: asset)
            if notes.isEmpty { Text("No \(asset.symbol) shares to redeem.").detailStyle() }
            ForEach(notes) { note in
                SmashButton(
                    title: "Redeem \(store.masked(note.formattedAmount)) · #\(note.leafIndex)",
                    color: note.glaze, source: note
                ) {
                    try await store.resolveAndRedeemOutcome(outcomeNoteId: note.id, yesWins: asset == .outcomeYes)
                }
            }
        }
    }
}
