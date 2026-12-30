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
    }
}

@available(iOS 18, macOS 15, *)
struct SwapForm: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    @State var selection: UUID?
    @State private var amount = ""
    @State private var prop = false

    var body: some View {
        let banks = store.liquidBanks
        let reserveA = prop ? store.propReserveA : store.ammReserveA
        let reserveB = prop ? store.propReserveB : store.ammReserveB
        MineralCard(accent: Obsidian.mint) {
            Label("Dark Swap", systemImage: "arrow.left.arrow.right").font(.title3.bold())
            Picker("Pricing", selection: $prop) {
                Text("AMM pool").tag(false)
                Text("PropVault").tag(true)
            }.pickerStyle(.segmented)
            if prop {
                Text("Hidden curve · Sandbox safeguards").detailStyle()
                HStack {
                    Text("Fairness bound").tagStyle(Obsidian.mint)
                    Text("Drawdown limit").tagStyle(Obsidian.gold)
                }
            } else {
                Text("Constant product · Shielded liquidity").detailStyle()
            }
            BankPicker(notes: banks, selection: $selection)
            if let note = banks.first(where: { $0.id == selection }) ?? banks.first {
                let units = note.units(amount) ?? 0
                BankAmount(title: "Sell", note: note, text: $amount)
                let output =
                    units > 0
                    ? try? store.swapQuote(
                        sellAsset: note.asset, sellAmount: units,
                        usePropVault: prop) : nil
                HStack {
                    DragonBankView(glaze: note.asset.opposite.glaze, animated: false, stage: false)
                        .frame(width: 84, height: 63)
                    VStack(alignment: .leading, spacing: 5) {
                        Text("You receive").detailStyle()
                        Text(output.map { note.asset.opposite.amount($0) } ?? "— \(note.asset.opposite.symbol)")
                            .font(.headline.monospaced()).foregroundStyle(note.asset.opposite.glaze)
                            .minimumScaleFactor(0.7).lineLimit(1)
                    }
                }
                if units > 0 && (output ?? 0) == 0 {
                    Text("No quote for this amount. Try a different size or pool.").detailStyle()
                }
                SmashButton(title: "Smash to Swap", color: note.glaze, source: note) {
                    try await store.smashAmmSwap(noteId: note.id, sellAmount: units, usePropVault: prop)
                }.disabled((output ?? 0) == 0)
            }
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
}

@available(iOS 18, macOS 15, *)
private struct OrdersDesk: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    @State private var selection: UUID?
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
        let notes = store.liquidBanks
        MineralCard(accent: Obsidian.gold) {
            Text("MiniSmashie orders").font(.title3.bold())
            Picker("Order type", selection: $kind) {
                ForEach(MiniOrderKind.allCases, id: \.rawValue) { Text($0.title).tag($0) }
            }.pickerStyle(.segmented)
            BankPicker(notes: notes, selection: $selection)
            if let note = notes.first(where: { $0.id == selection }) ?? notes.first {
                Text("The entire bank stays locked until filled or cancelled.").detailStyle()
                Field(title: "Minimum per fill · \(note.asset.opposite.symbol)", text: $minimum)
                    .onChange(of: note.id) { _, _ in minimum = "" }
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
                    if note.rawValue % UInt64(slices) != 0 {
                        Text("Choose a slice count that divides the bank exactly.").foregroundStyle(Obsidian.coral)
                    } else {
                        Reading("Per slice", store.masked(note.asset.amount(note.rawValue / UInt64(slices))))
                    }
                    Field(title: "Interval · Slots", text: $interval)
                }
                Field(title: "Expires after · Slots", text: $ttl)
                Toggle("Seal for attested TEE keeper", isOn: $seal).tint(Obsidian.gold)
                Text("SEV-SNP / Nitro / TDX · Sealing requires a verified keeper. No private opening is sent here.")
                    .detailStyle()
                create(note)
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
                SmashButton(title: "Cross vs PropVault · 16", color: Obsidian.gold) {
                    try await store.crossMiniOrderWithProp(orderId: order.id)
                }
                SmashButton(title: "Smash to Cancel", color: Obsidian.coral) {
                    try await store.cancelMiniOrder(orderId: order.id)
                }
            }
        }
    }

    @ViewBuilder private func create(_ note: DragonNote) -> some View {
        let minOut = TokenAmount.parse(minimum, decimals: note.asset.opposite.decimals) ?? 0
        let lower = TokenAmount.parse(low) ?? 0
        let upper = TokenAmount.parse(high) ?? 0
        let altLower = kind == .oco ? TokenAmount.parse(otherLow) ?? 0 : 0
        let altUpper = kind == .oco ? TokenAmount.parse(otherHigh) ?? 0 : 0
        let duration = UInt64(ttl) ?? 0
        let spacing = kind == .twapDca ? UInt64(interval) ?? 0 : 30
        let invalidSlices = kind == .twapDca && (spacing == 0 || note.rawValue % UInt64(slices) != 0)
        let invalidBands = lower == 0 || upper < lower || (kind == .oco && (altLower == 0 || altUpper < altLower))
        if invalidBands { Text("Use positive, ascending bounds for each price band.").detailStyle() }
        SmashButton(title: "Forge Resting Order", color: Obsidian.gold, source: note) {
            try await store.createMiniOrder(
                noteId: note.id, kind: kind, minOutAmount: minOut,
                lowerPriceE6: lower, upperPriceE6: upper, altLowerPriceE6: altLower, altUpperPriceE6: altUpper,
                slices: slices, intervalSlots: spacing, ttlSlots: duration, sealForTeeKeeper: seal)
        }.disabled(minOut == 0 || duration == 0 || invalidBands || invalidSlices)
    }
}

@available(iOS 18, macOS 15, *)
private struct OutcomeDesk: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    @State private var selection: UUID?
    @State private var amount = ""
    @State private var winner = DragonAsset.outcomeYes

    var body: some View {
        let unresolved = store.binaryMarketWinner == 0
        let winning = DragonAsset(rawValue: store.binaryMarketWinner) ?? winner
        let asset = unresolved ? winner : winning
        if unresolved {
            let notes = store.spendableNotes(for: .mintB)
            MineralCard(accent: Obsidian.gold) {
                HStack {
                    DragonBankView(glaze: Obsidian.gold, animated: false).frame(height: 90)
                    DragonBankView(glaze: Obsidian.coral, animated: false).frame(height: 90)
                }
                Text("1 USDC → 1 YES + 1 NO").font(.headline.monospaced())
                BankPicker(notes: notes, selection: $selection)
                if let note = notes.first(where: { $0.id == selection }) ?? notes.first {
                    BankAmount(title: "Mint pairs", note: note, text: $amount)
                    let units = note.units(amount) ?? 0
                    SmashButton(title: "Mint YES + NO", color: Obsidian.gold, source: note) {
                        try await store.mintOutcomePair(usdcNoteId: note.id, amount: units)
                    }.disabled(units == 0)
                }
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
