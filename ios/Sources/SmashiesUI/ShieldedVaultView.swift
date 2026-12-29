// SPDX-License-Identifier: AGPL-3.0-only
// Shielded Vault, `.smashdrop` NFC/iMessage/AirDrop sender, and iMessage compact card view.

#if canImport(SwiftUI)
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
                Text(".smashdrop v1")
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
public struct ShieldedVaultView: View {
    private let vault: SecureEnclaveVault
    @State private var sealedBox: SealedSeedBox?
    @State private var vaultId: Data = SmashiesCrypto.sha256(Data("smashies-ios-vault-demo".utf8))
    @State private var diversifierCounter: UInt32 = 1
    @State private var activeDrop: SmashdropPayload?
    @State private var transportChannel: String = "iMessage"
    @State private var statusLine: String = "Sealed under P-256 ECIES Secure Enclave"

    public init(vault: SecureEnclaveVault) {
        self.vault = vault
    }

    public var body: some View {
        NavigationStack {
            List {
                Section("Secure Enclave Root Custody") {
                    HStack {
                        Image(systemName: "lock.iphone")
                            .foregroundStyle(.blue)
                        VStack(alignment: .leading, spacing: 2) {
                            Text(vault.backend.kind == .hardwareSecureEnclave
                                 ? "Apple Secure Enclave (BiometryCurrentSet)"
                                 : "Software P-256 ECIES Enclave (Simulator)")
                                .font(.subheadline.weight(.medium))
                            Text(statusLine)
                                .font(.caption)
                                .foregroundStyle(.secondary)
                        }
                    }

                    Button("Generate Fresh Diversified Stealth Drop") {
                        generateStealthDrop()
                    }
                    .buttonStyle(.borderedProminent)
                }

                Section("Transport Channel") {
                    Picker("Channel", selection: $transportChannel) {
                        Text("iMessage").tag("iMessage")
                        Text("AirDrop").tag("AirDrop")
                        Text("NFC NDEF").tag("NFC NDEF")
                    }
                    .pickerStyle(.segmented)

                    if let drop = activeDrop {
                        SmashdropMessageCardView(payload: drop)
                            .listRowInsets(EdgeInsets(top: 8, leading: 8, bottom: 8, trailing: 8))
                    } else {
                        Text("Tap above to generate a 2,096-byte address or 3,088-byte post-quantum stealth delivery.")
                            .font(.caption)
                            .foregroundStyle(.secondary)
                    }
                }
            }
            .navigationTitle("Shielded Vault")
            .onAppear {
                if sealedBox == nil {
                    initializeDemoSeed()
                }
            }
        }
    }

    private func initializeDemoSeed() {
        let seed = SmashiesCrypto.sha256(Data("smashies-local-demo-seed".utf8))
        if let box = try? vault.sealMasterSeed(seed, vaultId32: vaultId) {
            sealedBox = box
            statusLine = "Seed wrapped (\(box.encode().count) B ECIES box); plaintext zeroized"
        }
    }

    private func generateStealthDrop() {
        guard let box = sealedBox,
              let vk = try? vault.deriveViewingKey(from: box, vaultId32: vaultId) else {
            return
        }
        diversifierCounter &+= 1
        var d = Data(repeating: 0, count: 16)
        let le = SmashiesCrypto.le32(diversifierCounter)
        for i in 0..<4 { d[i] = le[i] }
        let addr = DiversifiedStealth.address(sk: vk, diversifier16: d)
        let secret = SmashiesCrypto.sha256(Data("drop-\(diversifierCounter)".utf8))
        let ct = DiversifiedStealth.seal(address: addr, secret32: secret)
        activeDrop = .stealthDelivery(ciphertext: ct, inboxMemo48: nil)
        statusLine = "Sealed 3,088-B delivery for \(transportChannel) (diversifier #\(diversifierCounter))"
    }
}
#endif
