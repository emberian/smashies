// SPDX-License-Identifier: AGPL-3.0-only
// Compact Messages delivery handler. Keep the prover and wallet in the containing app.

import CryptoKit
import Messages
import SmashiesCore
import SmashiesUI
import SwiftUI
import UIKit

@MainActor
private struct DropExtensionCompactView: View {
    let vault: SecureEnclaveVault
    let incomingPayload: SmashdropPayload?
    let statusMessage: String
    @State private var footprint = MemoryMetrics.currentFootprint()
    let onReply: (SmashdropPayload) -> Void
    let onSendGrant: () -> Void
    let onSendAddress: () -> Void

    var body: some View {
        ScrollView {
            VStack(alignment: .leading, spacing: 12) {
                HStack {
                    BankMark().frame(width: 30, height: 30)
                    Text("Smashies Drop")
                        .font(.headline)
                    Spacer()
                    if let footprint {
                        Text(String(format: "%.1f / 48 MiB", Double(footprint) / 1_048_576))
                            .font(.caption2.monospaced())
                            .foregroundStyle(
                                footprint < SpliffConstants.iosExtensionJetsamBytes ? Obsidian.lime : .orange)
                    }
                }

                if let payload = incomingPayload {
                    DropClaimView(payload: payload, vault: vault, sendReply: onReply)
                        .id(SmashdropCodec.encodeBinary(payload))
                }

                HStack(spacing: 10) {
                    Button("Send address") {
                        onSendAddress()
                    }
                    .buttonStyle(.borderedProminent)
                    .foregroundStyle(Obsidian.void)
                    .font(.caption.weight(.semibold))

                    Button("Send COV1 grant") {
                        onSendGrant()
                    }
                    .buttonStyle(.bordered)
                    .tint(Obsidian.violet)
                    .font(.caption.weight(.semibold))
                }

                Text(statusMessage)
                    .font(.caption2)
                    .foregroundStyle(.secondary)
            }
            .padding(14)
        }
        .task {
            while !Task.isCancelled {
                footprint = MemoryMetrics.currentFootprint()
                try? await Task.sleep(for: .seconds(2))
            }
        }
        .background(Obsidian.void.ignoresSafeArea())
        .tint(Obsidian.lime)
        .preferredColorScheme(.dark)
    }
}

@MainActor
public final class SmashiesDropExtensionViewController: MSMessagesAppViewController {
    private let vault = SecureEnclaveVault.makeDefault(preferHardwareEnclave: true)
    private var hostingController: UIHostingController<DropExtensionCompactView>?
    private var currentPayload: SmashdropPayload?
    private var statusText: String = "Open replies here with the address you created in Messages."

    public override func viewDidLoad() {
        super.viewDidLoad()
        overrideUserInterfaceStyle = .dark
        view.backgroundColor = UIColor(Obsidian.void)
        installHostingView()
    }

    public override func willBecomeActive(with conversation: MSConversation) {
        super.willBecomeActive(with: conversation)
        inspectSelectedMessage(in: conversation)
        refreshView()
    }

    public override func didSelect(_ message: MSMessage, conversation: MSConversation) {
        super.didSelect(message, conversation: conversation)
        decodeMessageURL(message.url)
        refreshView()
    }

    private func inspectSelectedMessage(in conversation: MSConversation) {
        decodeMessageURL(conversation.selectedMessage?.url)
    }

    private func decodeMessageURL(_ url: URL?) {
        currentPayload = nil
        statusText = "Open replies here with the address you created in Messages."
        guard let url else { return }
        do {
            let decoded = try SmashdropCodec.decodeMessageURL(url)
            currentPayload = decoded
            statusText = "Checked the delivery frame."
        } catch {
            currentPayload = nil
            statusText = "Rejected invalid payload: \(error.localizedDescription)"
        }
    }

    private func installHostingView() {
        let host = UIHostingController(rootView: makeRootView())
        addChild(host)
        host.view.translatesAutoresizingMaskIntoConstraints = false
        view.addSubview(host.view)
        NSLayoutConstraint.activate([
            host.view.leadingAnchor.constraint(equalTo: view.leadingAnchor),
            host.view.trailingAnchor.constraint(equalTo: view.trailingAnchor),
            host.view.topAnchor.constraint(equalTo: view.topAnchor),
            host.view.bottomAnchor.constraint(equalTo: view.bottomAnchor),
        ])
        host.didMove(toParent: self)
        hostingController = host
    }

    private func refreshView() {
        hostingController?.rootView = makeRootView()
    }

    private func makeRootView() -> DropExtensionCompactView {
        DropExtensionCompactView(
            vault: vault, incomingPayload: currentPayload,
            statusMessage: statusText,
            onReply: { [weak self] drop in
                self?.insertPayload(drop, caption: "Encrypted delivery", subcaption: "Open in Smashies Drop")
            },
            onSendGrant: { [weak self] in self?.insertAgentGrantMessage() },
            onSendAddress: { [weak self] in self?.insertStealthAddressMessage() }
        )
    }

    private func insertStealthAddressMessage() {
        do {
            let payload = try DropIdentity.load(using: vault).address()
            insertPayload(payload, caption: "Post-Quantum Stealth Address", subcaption: "2,096 B · Non-Custodial")
        } catch {
            statusText = "Error: \(error.localizedDescription)"
            refreshView()
        }
    }

    private func insertAgentGrantMessage() {
        do {
            let identity = try DropIdentity.load(using: vault)
            let grant = try identity.vault.mintAgentCovenant(
                from: identity.box,
                vaultId32: DropIdentity.id,
                agentIndex: 1,
                maxSpendValue: 2_500_000,
                minSlot: 400_000_000,
                maxSlot: 400_005_000,
                requestedActionMask: Covenant.defaultAgentActionMask,
                maxConfBps: 50,
                regimeLut: Data(repeating: 0xff, count: 32),
                covSalt: SymmetricKey(size: .bits256).withUnsafeBytes { Data($0) }
            )
            let payload = SmashdropPayload.agentCovenant(spec: grant.spec, boundOwnerPk: grant.boundOwnerPk)
            insertPayload(payload, caption: "Offline COV1 Agent Grant", subcaption: "ACT_SHIELD_WITHDRAW Disabled")
        } catch {
            statusText = "Error: \(error.localizedDescription)"
            refreshView()
        }
    }

    private func insertPayload(_ payload: SmashdropPayload, caption: String, subcaption: String) {
        currentPayload = payload
        let url = SmashdropCodec.messageURL(payload)
        let layout = MSMessageTemplateLayout()
        layout.caption = caption
        layout.subcaption = subcaption
        let message = MSMessage()
        message.layout = layout
        message.url = url
        activeConversation?.insert(message) { [weak self] err in
            Task { @MainActor in
                if let err {
                    self?.statusText = "Insert failed: \(err.localizedDescription)"
                } else {
                    self?.statusText = "Inserted \(payload.displayTitle) (\(url.absoluteString.count) chars)."
                }
                self?.refreshView()
            }
        }
    }
}
