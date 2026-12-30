// SPDX-License-Identifier: AGPL-3.0-only
// Shielded Vault, `.smashdrop` NFC/iMessage/AirDrop sender, and iMessage compact card view.

#if canImport(SwiftUI)
import CryptoKit
import SmashiesCore
import SmashiesMetal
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
                    .background(.thinMaterial, in: Capsule())
            }

            HStack(spacing: 12) {
                metricPill("BIN", "\(binarySize) B")
                metricPill("NDEF", "\(ndefSize) B")
                metricPill("URL", "\(urlLength) ch")
            }

            HStack {
                Image(systemName: "checkmark.shield.fill")
                    .foregroundStyle(.green)
                Text("SHA-256 tag: \(integrityTagHex)")
                    .font(.caption2.monospaced())
                    .foregroundStyle(.secondary)
                Spacer()
                Text("Non-Custodial")
                    .font(.caption2.weight(.medium))
                    .foregroundStyle(.secondary)
            }
        }
        .padding(12)
        .background(
            RoundedRectangle(cornerRadius: 14, style: .continuous)
                .fill(Color.accentColor.opacity(0.08))
        )
        .overlay(
            RoundedRectangle(cornerRadius: 14, style: .continuous)
                .strokeBorder(Color.accentColor.opacity(0.25), lineWidth: 1)
        )
    }

    private var iconName: String {
        switch payload {
        case .stealthAddress: return "person.badge.key.fill"
        case .stealthDelivery: return "envelope.badge.shield.half.filled"
        case .agentCovenant: return "lock.shield.fill"
        case .miniSmashiePolicy: return "doc.badge.gearshape.fill"
        }
    }

    private func metricPill(_ label: String, _ value: String) -> some View {
        HStack(spacing: 4) {
            Text(label)
                .font(.caption2.weight(.bold))
                .foregroundStyle(.secondary)
            Text(value)
                .font(.caption2.monospaced())
        }
        .padding(.horizontal, 6)
        .padding(.vertical, 3)
        .background(.background.opacity(0.75), in: RoundedRectangle(cornerRadius: 6))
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
            case .stealthDelivery(_, let memo):
                if memo != nil {
                    TextField("Inbox context (128 bytes, hex)", text: $context, axis: .vertical)
                        .textFieldStyle(.roundedBorder)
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
                .buttonStyle(.borderedProminent)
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

@available(iOS 17.4, macOS 14, *)
public struct ShieldedVaultView: View {
    private let vault: SecureEnclaveVault
    private let engine: SmashiesMetalEngine
    @State private var activeDrop: SmashdropPayload?
    @State private var incoming: SmashdropPayload?
    @State private var settings = false
    @State private var importing = false
    @State private var rpc = ""
    @State private var relay = ""
    @State private var pasted = ""
    @State private var error = ""
    @State private var addressError = ""
    @State private var generating = false

    public init(vault: SecureEnclaveVault, engine: SmashiesMetalEngine = SmashiesMetalEngine()) {
        self.vault = vault
        self.engine = engine
    }

    public var body: some View {
        NavigationStack {
            List {
                Section("Shielded transfer") {
                    Text("Depth \(SpliffConstants.treeDepth) (4.29B notes)")
                    Text(
                        String(
                            format: "%.3f SOL refundable scratch",
                            Double(SpliffConstants.scratchRentEstimate) / 1_000_000_000.0)
                    ).foregroundStyle(.secondary)
                    if #available(iOS 18, macOS 15, *) {
                        TransferProofPanel(engine: engine, relay: relay)
                    } else {
                        Text("Native proving requires iOS 18 or macOS 15.")
                    }
                }
                Section("Receive a drop") {
                    Button("Import or claim .smashdrop", systemImage: "square.and.arrow.down") {
                        incoming = nil
                        pasted = ""
                        error = ""
                        importing = true
                    }
                    Button("Create a fresh stealth address", systemImage: "person.badge.key") {
                        generating = true
                        addressError = ""
                        let local = vault
                        Task {
                            defer { generating = false }
                            do {
                                activeDrop = try await Task.detached {
                                    try DropIdentity.load(using: local).address()
                                }.value
                            } catch { addressError = error.localizedDescription }
                        }
                    }
                    .disabled(generating)
                    if let drop = activeDrop {
                        SmashdropMessageCardView(payload: drop)
                        ShareLink("Share address", item: SmashdropCodec.queryURL(drop))
                    }
                    if !addressError.isEmpty { Text(addressError).foregroundStyle(.red) }
                    Text(
                        vault.backend.kind == .hardwareSecureEnclave
                            ? "Device-only Keychain · Biometric seed wrapping"
                            : "Software key wrapping · No hardware isolation"
                    )
                    .font(.caption).foregroundStyle(.secondary)
                }
                Section("Network") {
                    Button("RPC and relay settings", systemImage: "network") { settings = true }
                    Text(
                        "The proof checks a research transcript. Public verification alone cannot authorize spending."
                    )
                    .font(.caption).foregroundStyle(.secondary)
                }
            }
            .navigationTitle("Shielded Vault")
            .sheet(isPresented: $settings) { TransportSettingsView(rpc: $rpc, relay: $relay) }
            .sheet(isPresented: $importing) {
                NavigationStack {
                    Form {
                        TextField("smashies://drop?data=…", text: $pasted, axis: .vertical)
                            .lineLimit(2...4)
                            .autocorrectionDisabled()
                            .onChange(of: pasted) { _, _ in
                                incoming = nil
                                error = ""
                            }
                        Button("Read link") {
                            do {
                                guard
                                    let link = URL(string: pasted.trimmingCharacters(in: .whitespacesAndNewlines))
                                else { throw SmashdropError.invalidURL }
                                incoming = try SmashdropCodec.decodeURL(link)
                            } catch { self.error = error.localizedDescription }
                        }
                        if let incoming { DropClaimView(payload: incoming, vault: vault) }
                        if !error.isEmpty { Text(error).foregroundStyle(.red) }
                    }
                    .navigationTitle("Import drop")
                    .toolbar { Button("Done") { importing = false } }
                }
            }
        }
    }
}
#endif
