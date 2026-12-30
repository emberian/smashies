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
    var exactAmount: String { TokenAmount.format(rawValue, decimals: asset.decimals) }
    func units(_ input: String) -> UInt64? {
        guard let n = TokenAmount.parse(input, decimals: asset.decimals),
            n > 0, n <= rawValue
        else { return nil }
        return n
    }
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
struct BankPicker: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    let notes: [DragonNote]
    @Binding var selection: UUID?

    var body: some View {
        if let note = notes.first(where: { $0.id == selection }) ?? notes.first {
            Menu {
                ForEach(notes) { item in
                    Button("#\(item.leafIndex) · \(store.masked(item.exactAmount)) \(item.asset.symbol)") {
                        selection = item.id
                    }
                }
            } label: {
                HStack(spacing: 8) {
                    DragonBankView(glaze: note.glaze, animated: false, stage: false)
                        .frame(width: 68, height: 50)
                    VStack(alignment: .leading, spacing: 3) {
                        Text("\(note.asset.symbol)  /  #\(note.leafIndex)").font(.caption.monospaced())
                            .foregroundStyle(note.glaze)
                        Text(store.masked(note.formattedAmount)).font(.headline.monospacedDigit())
                            .foregroundStyle(.white).minimumScaleFactor(0.65).lineLimit(1)
                    }
                    Spacer()
                    Image(systemName: "chevron.up.chevron.down").foregroundStyle(Obsidian.dim)
                }.padding(10).background(Obsidian.void, in: .rect(cornerRadius: 14))
            }
            .menuStyle(.button).buttonStyle(.plain)
        } else {
            Label("No eligible banks. Forge a bank in Vault to continue.", systemImage: "plus.diamond")
                .detailStyle()
        }
    }
}

@available(iOS 18, macOS 15, *)
struct BankAmount: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    var title: String
    let note: DragonNote
    @Binding var text: String

    var body: some View {
        Field(
            title: "\(title) · \(note.asset.symbol)", text: $text,
            maxText: store.hideBalances ? nil : note.exactAmount)
            .onChange(of: note.id) { _, _ in text = "" }
        if !text.isEmpty && note.units(text) == nil {
            Text("Enter an available amount with up to \(note.asset.decimals) decimal places.")
                .font(.caption).foregroundStyle(Obsidian.coral)
        }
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
