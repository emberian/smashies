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
    @State var selection: UUID?
    var withdrawal = false
    @State private var amount = ""
    @State private var destination = ""
    @State private var sponsored = true
    @State private var memo = ""

    init(selection: UUID?, address: SmashdropPayload? = nil, withdrawal: Bool = false) {
        _selection = State(initialValue: selection)
        _destination = State(initialValue: address.map { SmashdropCodec.queryURL($0).absoluteString } ?? "")
        self.withdrawal = withdrawal
    }

    var body: some View {
        let notes = store.liquidBanks
        Text(withdrawal ? "Unshield" : "Smash & Send").font(.title.bold())
        MineralCard {
            BankPicker(notes: notes, selection: $selection)
            if let note = notes.first(where: { $0.id == selection }) ?? notes.first {
                BankAmount(title: withdrawal ? "Withdraw" : "Send", note: note, text: $amount)
                let units = note.units(amount) ?? 0
                if withdrawal { unshield(note, units) } else { send(note, units) }
            }
        }
    }

    @ViewBuilder private func send(_ note: DragonNote, _ units: UInt64) -> some View {
        let address = try? decodeDrop(destination)
        let valid = if case .stealthAddress = address { true } else { destination.isEmpty }
        Field(
            title: "Recipient stealth link · Optional", text: $destination, numeric: false, hint: "smashies://drop…"
        )
        if !valid {
            Text("Paste a valid stealth address link.").foregroundStyle(Obsidian.coral)
        } else if destination.isEmpty {
            Text("An empty address creates a drop for this wallet. Only the recipient can open the delivery.")
                .detailStyle()
        }
        Field(
            title: "Encrypted memo · \(memo.utf8.count)/\(SpliffConstants.inboxMemoBytes) bytes",
            text: $memo, numeric: false, hint: "Optional message")
        SmashButton(title: "Hold or Tap to Smash", color: note.glaze, source: note, hold: true) {
            try await store.smashAndSend(
                noteId: note.id, sendAmount: units, recipientAddress: address, memoText: memo)
        }.disabled(!valid || units == 0 || memo.utf8.count > SpliffConstants.inboxMemoBytes)
    }

    @ViewBuilder private func unshield(_ note: DragonNote, _ units: UInt64) -> some View {
        let token = destination.trimmingCharacters(in: .whitespacesAndNewlines)
        let valid = token.utf8.count <= 44 && (try? Base58.decode(token))?.count == 32
        let quote =
            valid && units > 0 ? try? store.paymasterQuote(withdrawAmount: units, recipientTokenBase58: token) : nil
        Field(title: "Destination Solana token account", text: $destination, numeric: false, hint: "Base58 address")
        if !valid && !token.isEmpty { Text("Enter a 32-byte token account in base58.").detailStyle() }
        Toggle("0-SOL sponsored relayer", isOn: $sponsored)
        if sponsored {
            Reading("Relayer fee", quote.map { note.asset.amount($0.fee) } ?? "—")
        }
        let net = sponsored ? quote?.net : units
        Reading("Recipient gets", net.map { note.asset.amount($0) } ?? "—", color: Obsidian.mint)
        SmashButton(title: "Smash & Unshield", color: note.glaze, source: note) {
            try await store.smashAndUnshield(
                noteId: note.id, withdrawAmount: units,
                recipientTokenBase58: token, sponsoredPaymaster: sponsored)
        }.disabled(!valid || units == 0 || (net ?? 0) == 0)
        Text("Sandbox quote · The proof uses this account and fee.").detailStyle()
    }
}
