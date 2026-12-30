// SPDX-License-Identifier: AGPL-3.0-only
// Shielded Vault, `.smashdrop` NFC/iMessage/AirDrop sender, and iMessage compact card view.

#if canImport(SwiftUI)
import CryptoKit
import SmashiesCore
import UniformTypeIdentifiers
import SwiftUI

@available(iOS 17.4, macOS 14.0, *)
public struct SmashdropMessageCardView: View {
    public let payload: SmashdropPayload
    public let binarySize: Int
    public let ndefSize: Int
    public let urlLength: Int
    public let integrityTagHex: String

    public init(payload: SmashdropPayload) {
        self.payload = payload
        let bin = SmashdropCodec.encodeBinary(payload)
        self.binarySize = bin.count
        self.ndefSize = SmashdropCodec.encodeNDEFMessage(payload).count
        self.urlLength = SmashdropCodec.encodeURL(payload).absoluteString.count
        self.integrityTagHex = SmashiesCrypto.hexEncode(bin.suffix(8))
    }

    public var body: some View {
        VStack(alignment: .leading, spacing: 8) {
            HStack {
                Label(payload.displayTitle, systemImage: iconName)
                    .font(.subheadline.weight(.semibold))
                Spacer()
                Text(".smashdrop")
                    .font(.caption2.monospaced())
                    .padding(.horizontal, 6)
                    .padding(.vertical, 2)
                    .tagStyle(Obsidian.lime)
            }

            switch payload {
            case .cashDrop:
                Text("Keep this link private. Anyone who has it can open the drop.").detailStyle()
            case .stealthDelivery:
                Text("Only the holder of the receiving address can open this delivery.").detailStyle()
            case .stealthAddress:
                Text("Share this address to receive a private delivery.").detailStyle()
            case .agentCovenant, .miniSmashiePolicy:
                Text("Share the Spending Rule for this bank.").detailStyle()
            }
        }
        .padding(12)
        .background(
            RoundedRectangle(cornerRadius: 14, style: .continuous)
                .fill(Obsidian.lime.opacity(0.08))
        )
        .overlay(
            RoundedRectangle(cornerRadius: 14, style: .continuous)
                .strokeBorder(Obsidian.lime.opacity(0.25), lineWidth: 1)
        )
    }

    private var iconName: String {
        switch payload {
        case .stealthAddress: return "person.badge.key.fill"
        case .cashDrop: return "gift.fill"
        case .stealthDelivery: return "envelope.badge.shield.half.filled"
        case .agentCovenant: return "lock.shield.fill"
        case .miniSmashiePolicy: return "doc.badge.gearshape.fill"
        }
    }
}

@available(iOS 17.4, macOS 14.0, *)
public struct DropClaimView: View {
    let payload: SmashdropPayload
    let vault: SecureEnclaveVault
    let sendReply: ((SmashdropPayload) -> Void)?
    @State private var context = ""
    @State private var status = ""
    @State private var busy = false
    @State private var reply: URL?

    public init(
        payload: SmashdropPayload, vault: SecureEnclaveVault, sendReply: ((SmashdropPayload) -> Void)? = nil
    ) {
        self.sendReply = sendReply
        self.payload = payload
        self.vault = vault
    }

    public var body: some View {
        VStack(alignment: .leading, spacing: 12) {
            SmashdropMessageCardView(payload: payload)
            switch payload {
            case .cashDrop:
                Text("Open this Cash Drop in the Smashies wallet. Anyone with the link can open it.")
            case .stealthDelivery(_, let memo):
                if memo != nil {
                    TextField("Inbox context (128 bytes, hex)", text: $context, axis: .vertical)
                        .inputStyle()
                        .autocorrectionDisabled()
                }
                Button("Claim encrypted delivery") {
                    let aad = SmashiesCrypto.hexDecode(context)
                    let deviceVault = vault
                    let drop = payload
                    busy = true
                    Task {
                        defer { busy = false }
                        do {
                            status = try await Task.detached {
                                let identity = try DropIdentity.load(using: deviceVault)
                                let claim = try identity.claim(drop, context: aad)
                                let memo = claim.memo.map { " Memo " + String(decoding: $0, as: UTF8.self) } ?? ""
                                return "Delivery opened and saved on this device." + memo
                            }.value
                        } catch { status = error.localizedDescription }
                    }
                }
                .disabled(busy)
                .buttonStyle(GlazeButton())
                Text(
                    "Use the app or Messages extension that created the address. Claiming opens a delivery locally. It does not settle a payment."
                )
            case .stealthAddress(let address):
                Button("Create encrypted reply") {
                    let secret = SymmetricKey(size: .bits256).withUnsafeBytes { Data($0) }
                    let ciphertext = DiversifiedStealth.seal(address: address, secret32: secret)
                    let drop = SmashdropPayload.stealthDelivery(ciphertext: ciphertext, inboxMemo48: nil)
                    if let sendReply { sendReply(drop) } else { reply = SmashdropCodec.queryURL(drop) }
                }
                if let reply { ShareLink("Share encrypted delivery", item: reply) }
            case .agentCovenant(let spec, _):
                Text(
                    spec.isWithdrawalDisabled
                        ? "Withdrawals disabled by this rule." : "This rule allows withdrawals.")
                Text("Spend limit \(spec.maxSpendValue) · Slots \(spec.minSlot)–\(spec.maxSlot)")
            case .miniSmashiePolicy(_, let commitment):
                Text("Policy commitment").fontWeight(.semibold)
                Text(SmashiesCrypto.hexEncode(commitment)).textSelection(.enabled)
            }
            if busy { ProgressView() }
            if !status.isEmpty { Text(status).fontWeight(.medium) }
        }
        .font(.caption)
    }
}

private struct DropFile: Transferable {
    let payload: SmashdropPayload

    static var transferRepresentation: some TransferRepresentation {
        DataRepresentation(exportedContentType: UTType(exportedAs: "town.lunar.smashies.drop", conformingTo: .data))
        {
            SmashdropCodec.encodeBinary($0.payload)
        }
        .suggestedFileName("Bank.smashdrop")
    }
}

@available(iOS 17.4, macOS 14, *)
struct ShareDrop: View {
    let payload: SmashdropPayload
    @State private var copied = false
    var body: some View {
        SmashdropMessageCardView(payload: payload)
        HStack {
            ShareLink(item: SmashdropCodec.queryURL(payload)) {
                Label("Share link", systemImage: "square.and.arrow.up")
            }
            ShareLink(item: DropFile(payload: payload), preview: SharePreview(payload.displayTitle)) {
                Label("Send file", systemImage: "doc")
            }
        }.buttonStyle(GlazeButton(filled: false))
        Button(copied ? "Copied" : "Copy link", systemImage: copied ? "checkmark" : "doc.on.doc") {
            let link = SmashdropCodec.encodeURL(payload).absoluteString
            #if os(iOS)
            UIPasteboard.general.setItems([["public.utf8-plain-text": link]],
                options: [.localOnly: true, .expirationDate: Date().addingTimeInterval(300)])
            #elseif os(macOS)
            NSPasteboard.general.clearContents()
            NSPasteboard.general.setString(link, forType: .string)
            #endif
            copied = true
        }.buttonStyle(GlazeButton(filled: false))
        .onChange(of: payload) { copied = false }
    }
}

func decodeDrop(_ text: String) throws -> SmashdropPayload {
    guard let link = URL(string: text.trimmingCharacters(in: .whitespacesAndNewlines)) else {
        throw SmashdropError.invalidURL
    }
    return try SmashdropCodec.decodeMessageURL(link)
}

@available(iOS 18, macOS 15, *)
struct ReceiveDrop: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    @EnvironmentObject private var flow: WalletFlow
    let url: URL?
    @State private var address: SmashdropPayload?
    @State private var input = ""
    @State private var context = ""
    @State private var payload: SmashdropPayload?
    @State private var error = ""
    @State private var status = ""
    @State private var busy = false

    var body: some View {
        Text("Crack a drop").font(.title.bold())
        MineralCard(accent: Obsidian.violet) {
            Field(title: "Paste a .smashdrop link", text: $input, numeric: false, hint: "smashies://drop?data=…")
                .onChange(of: input) { _, text in
                    payload = nil
                    error = ""
                    status = ""
                    context = ""
                    if !text.isEmpty {
                        do { payload = try decodeDrop(text) } catch { self.error = error.localizedDescription }
                    }
                }
            if let payload {
                switch payload {
                case .stealthDelivery, .cashDrop:
                    SmashdropMessageCardView(payload: payload)
                    if case let .cashDrop(asset, amount, _, _) = payload {
                        Reading("Offered", store.masked(asset.format(amount)))
                        Text("Credit requires a matching bank in this sandbox.").detailStyle()
                    }
                    if case .stealthDelivery(_, .some) = payload {
                        Field(title: "Inbox context · Optional hex override", text: $context, numeric: false)
                    }
                    Button(busy ? "Opening…" : "Tap to Crack Open") {
                        busy = true
                        Task {
                            defer { busy = false }
                            do { status = try await store.claimDrop(payload, contextHex: context) } catch {
                                self.error = error.localizedDescription
                            }
                        }
                        error = ""
                    }.buttonStyle(GlazeButton(color: Obsidian.violet)).disabled(busy || !status.isEmpty)
                case .stealthAddress:
                    SmashdropMessageCardView(payload: payload)
                    Button("Send to this address") { flow.drawer = .send(nil, payload) }.buttonStyle(GlazeButton())
                case .agentCovenant, .miniSmashiePolicy:
                    DropClaimView(payload: payload, vault: store.enclave)
                }
            }
            if !status.isEmpty { Text(store.hideBalances ? "Delivery opened" : status).textSelection(.enabled) }
            if !error.isEmpty { Text(error).foregroundStyle(Obsidian.coral) }
            if case .cashDrop = payload {
                Text("This sandbox checks its own ledger before crediting a drop.").detailStyle()
            } else {
                Text("Open direct deliveries where you created the address. Messages uses a separate identity.")
                    .detailStyle()
            }
        }.interactiveDismissDisabled(busy)
        MineralCard {
            Label("Receive privately", systemImage: "person.badge.key.fill").font(.headline)
            Button("Create fresh stealth address") {
                do { address = try store.createStealthAddress() } catch { self.error = error.localizedDescription }
            }.buttonStyle(GlazeButton(filled: false))
            if let address { ShareDrop(payload: address) }
        }
        .onAppear {
            guard let url else { return }
            do { payload = try SmashdropCodec.importDrop(url) } catch { self.error = error.localizedDescription }
        }
    }
}

@available(iOS 17.4, macOS 14, *)
struct LegacyVault: View {
    let vault: SecureEnclaveVault
    @State private var address: SmashdropPayload?
    @State private var payload: SmashdropPayload?
    @State private var input = ""
    @State private var error = ""
    @State private var settings = false
    @State private var rpc = ""
    @State private var relay = ""

    var body: some View {
        NavigationStack {
            Desk {
                Text("Smashies Vault").font(.title.bold())
                DragonBankView().frame(height: 174)
                Text("Receive and open drops here. Wallet proofs and trading require iOS 18 or macOS 15.")
                    .detailStyle()
                MineralCard {
                    Field(title: "Paste a .smashdrop link", text: $input, numeric: false)
                    Button("Read link") {
                        do {
                            payload = try decodeDrop(input)
                            error = ""
                        } catch {
                            payload = nil
                            self.error = error.localizedDescription
                        }
                    }.buttonStyle(GlazeButton())
                    if let payload {
                        DropClaimView(payload: payload, vault: vault).id(SmashdropCodec.encodeBinary(payload))
                    }
                    if !error.isEmpty { Text(error).foregroundStyle(Obsidian.coral) }
                }
                MineralCard {
                    Button("Create fresh stealth address") {
                        Task {
                            do {
                                let local = vault
                                address = try await Task.detached { try DropIdentity.load(using: local).address() }
                                    .value
                                error = ""
                            } catch { self.error = error.localizedDescription }
                        }
                    }.buttonStyle(GlazeButton(filled: false))
                    if let address { ShareDrop(payload: address) }
                }
            }
            .toolbar { Button("Network", systemImage: "gearshape") { settings = true } }
            .sheet(isPresented: $settings) { TransportSettingsView(rpc: $rpc, relay: $relay) }
        }
        .onOpenURL { url in
            settings = false
            do {
                payload = try SmashdropCodec.importDrop(url)
                error = ""
            } catch {
                payload = nil
                self.error = error.localizedDescription
            }
        }
        .preferredColorScheme(.dark).tint(Obsidian.lime)
    }
}
#endif
