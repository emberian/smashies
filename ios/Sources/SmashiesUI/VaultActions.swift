// SPDX-License-Identifier: AGPL-3.0-only
import SmashiesCore
import SwiftUI

@available(iOS 18, macOS 15, *)
struct DepositForm: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    @State private var asset = DragonAsset.mintA
    @State private var amount = ""

    var body: some View {
        let units = TokenAmount.parse(amount, decimals: asset.decimals) ?? 0
        Text("Forge bank").font(.title.bold())
        MineralCard(accent: asset.glaze) {
            DragonBankView(glaze: asset.glaze).frame(height: 180)
            Picker("Deposit asset", selection: $asset) {
                Text("wSOL").tag(DragonAsset.mintA)
                Text("USDC").tag(DragonAsset.mintB)
            }.pickerStyle(.segmented)
            Field(title: "Deposit · \(asset.symbol)", text: $amount)
            if !amount.isEmpty && units == 0 {
                Text("Use a positive amount with up to \(asset.decimals) decimal places.").detailStyle()
            }
            SmashButton(title: "Forge \(asset.symbol) Bank", color: asset.glaze, icon: "plus.diamond.fill") {
                try await store.forgeDeposit(asset: asset, rawAmount: units)
            }.disabled(units == 0)
            Text("Sandbox deposit · Creates a local shielded note.").detailStyle()
        }
    }
}

@available(iOS 18, macOS 15, *)
struct SpendForm: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    @State private var draft: FundingDraft
    @State private var direct: Bool
    @State private var destination: String
    @State private var sponsored = true
    @State private var memo = ""
    private let withdrawal: Bool
    private let fromShelf: Bool

    init(bank: DragonNote?, address: SmashdropPayload? = nil, withdrawal: Bool = false) {
        _draft = State(initialValue: FundingDraft(asset: bank?.asset ?? .mintA, preferred: bank?.id))
        _direct = State(initialValue: address != nil)
        _destination = State(initialValue: address.map { SmashdropCodec.encodeURL($0).absoluteString } ?? "")
        self.withdrawal = withdrawal
        fromShelf = bank != nil
    }

    var body: some View {
        Text(withdrawal ? "Unshield" : "Send").font(.title.bold())
        MineralCard(accent: draft.asset.glaze) {
            AmountEntry(title: withdrawal ? "Withdraw" : "Send", draft: $draft, fromShelf: fromShelf)
            let units = draft.units(store)
            if withdrawal { unshield(units) } else { send(units) }
        }
    }

    @ViewBuilder private func send(_ units: UInt64) -> some View {
        let address = direct ? try? decodeDrop(destination) : nil
        let valid = if case .stealthAddress = address { true } else { !direct }
        Picker("Delivery", selection: $direct) {
            Text("Cash Drop").tag(false)
            Text("Direct Stealth Link").tag(true)
        }.pickerStyle(.segmented)
        if direct {
            Field(title: "Recipient stealth link", text: $destination, numeric: false, hint: "smashies://drop?data=…")
            if !valid && !destination.isEmpty { Text("Paste a valid stealth address.").detailStyle() }
        } else {
            Label("Shareable Cash Drop · iMessage / AirDrop", systemImage: "gift.fill").font(.subheadline.bold())
            Text("Anyone with this link can open the drop and read the memo. Share it privately.").detailStyle()
        }
        Field(title: "Memo · \(memo.utf8.count)/\(SpliffConstants.inboxMemoBytes) bytes",
              text: $memo, numeric: false, hint: "Optional message")
        SmashButton(title: direct ? "Hold to Smash & Send" : "Hold to Smash · Create Drop",
                    color: draft.asset.glaze, hold: true) {
            try await store.sendAmount(asset: draft.asset, rawAmount: units, recipientAddress: address,
                                       memoText: memo, preferredNoteId: draft.preferred)
        }.disabled(!valid || units == 0 || memo.utf8.count > SpliffConstants.inboxMemoBytes)
    }

    @ViewBuilder private func unshield(_ units: UInt64) -> some View {
        let token = destination.trimmingCharacters(in: .whitespacesAndNewlines)
        let valid = token.utf8.count <= 44 && (try? Base58.decode(token))?.count == 32
        let quote =
            valid && units > 0 ? try? store.paymasterQuote(withdrawAmount: units, recipientTokenBase58: token) : nil
        Field(title: "Destination Solana token account", text: $destination, numeric: false, hint: "Base58 address")
        if !valid && !token.isEmpty { Text("Enter a 32-byte token account in base58.").detailStyle() }
        Toggle("0-SOL sponsored relayer", isOn: $sponsored)
        if sponsored {
            Reading("Relayer fee", quote.map { draft.asset.amount($0.fee) } ?? "—")
        }
        let net = sponsored ? quote?.net : units
        Reading("Recipient gets", net.map { draft.asset.amount($0) } ?? "—", color: Obsidian.mint)
        SmashButton(title: "Smash & Unshield", color: draft.asset.glaze, hold: true) {
            try await store.unshieldAmount(
                asset: draft.asset, rawAmount: units,
                recipientTokenBase58: token, sponsoredPaymaster: sponsored, preferredNoteId: draft.preferred)
        }.disabled(!valid || units == 0 || (net ?? 0) == 0)
        Text("Sandbox quote · The proof uses this account and fee.").detailStyle()
    }
}
