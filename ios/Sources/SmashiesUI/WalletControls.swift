// SPDX-License-Identifier: AGPL-3.0-only
import SmashiesCore
import SwiftUI

@available(iOS 18, macOS 15, *)
extension DragonAsset {
    var glaze: Color {
        switch self {
        case .mintA: Obsidian.lime
        case .mintB: Obsidian.mint
        case .outcomeYes, .ammLP, .propLP: Obsidian.gold
        case .outcomeNo, .perpLP: Obsidian.coral
        case .perpPos: Obsidian.red
        }
    }

    var opposite: Self { self == .mintA ? .mintB : .mintA }

    func amount(_ units: UInt64) -> String {
        TokenAmount.format(units, decimals: decimals) + " " + symbol
    }
}

@available(iOS 18, macOS 15, *)
extension DragonNote {
    var glaze: Color { isCollaredAgent ? Obsidian.violet : asset.glaze }
}

@available(iOS 18, macOS 15, *)
extension SmashiesWalletStore {
    var liquidBanks: [DragonNote] { spendableNotes(for: .mintA) + spendableNotes(for: .mintB) }

    func restingOrder(_ note: DragonNote) -> RestingOrderRecord? {
        orders.first { !$0.isCancelledOrFilled && $0.noteId == note.id }
    }

    func glaze(for note: DragonNote) -> Color {
        restingOrder(note) == nil ? note.glaze : Obsidian.gold
    }

    func masked(_ value: String) -> String { hideBalances ? "••••••" : value }
}

@available(iOS 18, macOS 15, *)
struct FundingDraft {
    var asset = DragonAsset.mintA
    var preferred: UUID?
    var text = ""

    @MainActor func units(_ store: SmashiesWalletStore) -> UInt64 {
        let value = TokenAmount.parse(text, decimals: asset.decimals) ?? 0
        return value <= store.availableBalance(for: asset) ? value : 0
    }

    static func fraction(_ balance: UInt64, quarters: Int) -> UInt64 {
        UInt64(UInt128(balance) * UInt128(quarters) / 4)
    }
}

@available(iOS 18, macOS 15, *)
struct AmountEntry: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    let title: String
    @Binding var draft: FundingDraft
    var fixedAsset = false
    var fromShelf = false

    var body: some View {
        let asset = draft.asset
        let available = store.availableBalance(for: asset)
        let value = draft.units(store)
        if !fixedAsset {
            Picker("Asset", selection: $draft.asset) {
                ForEach([DragonAsset.mintA, .mintB]) { Text($0.symbol).tag($0) }
            }.pickerStyle(.segmented)
            .onChange(of: asset) { draft = FundingDraft(asset: asset) }
        }
        VStack(alignment: .leading, spacing: 5) {
            Text(title).detailStyle()
            HStack {
                TextField("0.00", text: $draft.text)
                    .textFieldStyle(.plain).font(.system(size: 38, weight: .semibold, design: .rounded))
                    .monospacedDigit().minimumScaleFactor(0.55).accessibilityLabel(title + " " + asset.symbol)
                    #if os(iOS)
                    .keyboardType(.decimalPad)
                    #endif
                Text(asset.symbol).font(.headline).foregroundStyle(asset.glaze)
            }
            Text("Available: " + store.masked(asset.format(available))).detailStyle()
        }
        HStack(spacing: 7) {
            ForEach(1...4, id: \.self) { q in
                Button(q == 4 ? "MAX" : "\(q * 25)%") {
                    draft.text = TokenAmount.format(FundingDraft.fraction(available, quarters: q), decimals: asset.decimals)
                }
                .font(.subheadline.bold().monospacedDigit())
                .buttonStyle(QuarterChip(tint: asset.glaze))
                .disabled(available == 0 || store.hideBalances)
            }
        }
        if let notes = try? store.selectNotes(for: asset, amount: value, preferredNoteId: draft.preferred) {
            let change = notes.reduce(0) { $0 + $1.rawValue } - value
            let names = notes.map { "Bank #\($0.leafIndex) (\(store.masked($0.formattedAmount)))" }
            let prefix = notes.first?.id == draft.preferred ? "Using " : "Auto-selecting "
            let suffix = change == 0 ? " · Exact amount" : " → " + store.masked(asset.format(change)) + " change bank"
            Text(prefix + names.joined(separator: " + ") + suffix).detailStyle()
        } else if !draft.text.isEmpty {
            Text("Enter an available amount with up to \(asset.decimals) decimal places.")
                .font(.caption).foregroundStyle(Obsidian.coral)
        }
        if fromShelf {
            bankChoice
        } else {
            DisclosureGroup("Choose specific bank") { bankChoice }.font(.subheadline)
        }
    }

    private var bankChoice: some View {
        Picker("Prefer", selection: $draft.preferred) {
            Text("Automatic").tag(UUID?.none)
            ForEach(store.spendableNotes(for: draft.asset)) { bank in
                Text("Bank #\(bank.leafIndex) · " + store.masked(bank.formattedAmount)).tag(Optional(bank.id))
            }
        }.pickerStyle(.menu)
    }
}

private struct QuarterChip: ButtonStyle {
    let tint: Color

    func makeBody(configuration: Configuration) -> some View {
        configuration.label
            .foregroundStyle(tint).frame(maxWidth: .infinity, minHeight: 40)
            .background(tint.opacity(configuration.isPressed ? 0.25 : 0.09), in: Capsule())
            .contentShape(Capsule())
    }
}

@available(iOS 18, macOS 15, *)
struct MarkControl: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    var body: some View {
        let price = Binding(
            get: { Double(store.markPriceE6) / 1e6 },
            set: { store.markPriceE6 = UInt64(($0 * 1e6).rounded()) })
        HStack(alignment: .firstTextBaseline) {
            Text("SOL-PERP").font(.headline)
            Spacer()
            Text(String(format: "$%.2f", price.wrappedValue))
                .font(.title2.monospaced().bold()).contentTransition(.numericText())
        }
        Slider(value: price, in: 135...195, step: 0.1) {
            Text("Sandbox mark price")
        } minimumValueLabel: {
            Text("$135")
        } maximumValueLabel: {
            Text("$195")
        }
        .font(.caption.monospaced())
    }
}

extension SmashedShardRecord {
    var title: String {
        switch actionCode {
        case SpliffConstants.actShieldDeposit: "Bank forged"
        case SpliffConstants.actShieldTransfer: "Private transfer"
        case SpliffConstants.actShieldWithdraw: "Unshield"
        case SpliffConstants.actCreateOrder: "Order locked"
        case SpliffConstants.actCancelOrder: "Order cancelled"
        case SpliffConstants.actCrossMiniProp: "Order crossed"
        case SpliffConstants.actAmmSwap: "Dark swap"
        case SpliffConstants.actPropAmm: "PropVault swap"
        case SpliffConstants.actPartitionMint: "Outcome pair minted"
        case SpliffConstants.actPartitionRedeem: "Shares redeemed"
        case SpliffConstants.actPerpLP: "Perp liquidity"
        case SpliffConstants.actPerpOpen: "Position opened"
        case SpliffConstants.actPerpSettle: "Position settled"
        case SpliffConstants.actPerpExpire: "Expired position settled"
        default: actionName
        }
    }
}
