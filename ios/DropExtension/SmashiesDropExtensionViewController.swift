// SPDX-License-Identifier: AGPL-3.0-only
// Compact iMessage `.smashdrop` payload extension (`town.lunar.smashies.drop`) engineered
// to stay well within the iOS 48 MiB App Extension Jetsam physical footprint ceiling.

import CryptoKit
import Messages
import SmashiesCore
import SmashiesMetal
import SmashiesUI
import SwiftUI
import UIKit

@MainActor
private struct DropExtensionCompactView: View {
    let vault: SecureEnclaveVault
    let engine: SmashiesMetalEngine
    let incomingPayload: SmashdropPayload?
    let statusMessage: String
    let memory: MemorySnapshot
    let onReply: (SmashdropPayload) -> Void
    let onSendGrant: () -> Void
    let onSendAddress: () -> Void

    var body: some View {
        ScrollView {
            VStack(alignment: .leading, spacing: 12) {
                HStack {
                    Label("Smashies Drop", systemImage: "lock.shield.fill")
                        .font(.headline)
                    Spacer()
                    Text(String(format: "%.1f / 48 MiB", memory.physFootprintMiB))
                        .font(.caption2.monospaced())
                        .foregroundStyle(memory.withinExtensionJetsamBudget ? .green : .orange)
                }

                if let payload = incomingPayload {
                    DropClaimView(payload: payload, vault: vault, sendReply: onReply)
                        .id(SmashdropCodec.encodeBinary(payload))
                }

                HStack(spacing: 10) {
                    Button("Send Stealth Address") {
                        onSendAddress()
                    }
                    .buttonStyle(.borderedProminent)
                    .font(.caption.weight(.semibold))

                    Button("Send COV1 Grant") {
                        onSendGrant()
                    }
                    .buttonStyle(.bordered)
                    .font(.caption.weight(.semibold))
                }

                if #available(iOS 18, *) {
                    TransferProofPanel(engine: engine)
                }
                Text(statusMessage)
                    .font(.caption2)
                    .foregroundStyle(.secondary)
            }
            .padding(14)
        }
    }
}

@MainActor
public final class SmashiesDropExtensionViewController: MSMessagesAppViewController {
    private let engine = SmashiesMetalEngine(preferGPU: true)
    private let vault = SecureEnclaveVault.makeDefault(preferHardwareEnclave: true)
    private var hostingController: UIHostingController<DropExtensionCompactView>?
    private var currentPayload: SmashdropPayload?
    private var statusText: String = "Non-custodial .smashdrop compact handler ready."

    public override func viewDidLoad() {
        super.viewDidLoad()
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

    public override func willResignActive(with conversation: MSConversation) {
        super.willResignActive(with: conversation)
        engine.purgeCachedBuffers()
    }

    public override func didReceiveMemoryWarning() {
        super.didReceiveMemoryWarning()
        engine.purgeCachedBuffers()
    }

    private func inspectSelectedMessage(in conversation: MSConversation) {
        decodeMessageURL(conversation.selectedMessage?.url)
    }

    private func decodeMessageURL(_ url: URL?) {
        currentPayload = nil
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
            vault: vault, engine: engine, incomingPayload: currentPayload,
            statusMessage: statusText,
            memory: MemoryMetrics.sample(),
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
                self?.engine.purgeCachedBuffers()
                self?.refreshView()
            }
        }
    }
}
