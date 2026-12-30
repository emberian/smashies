// SPDX-License-Identifier: AGPL-3.0-only
import Foundation
import SmashiesCore
import SmashiesMetal
import SwiftUI

@available(iOS 18, macOS 15, *)
public struct TransferProofPanel: View {
    private let engine: SmashiesMetalEngine
    private let relay: String
    @State private var running = false
    @State private var report: Report?
    @State private var status = ""

    public init(engine: SmashiesMetalEngine, relay: String = "") {
        self.engine = engine
        self.relay = relay
    }

    private struct Report: Sendable {
        let transcript: SmashiesProver.Transcript
        let count, maximum: Int
        let quote: PaymasterQuote

        static func run(_ engine: SmashiesMetalEngine) throws -> Report {
            typealias Builder = SolanaV1TransactionBuilder
            let input = try SmashiesProver.Fixture.transfer.inputs()
            let tx = try SmashiesProver(engine: engine).measured(
                statement: input.statement, witness: input.witness)
            var keys: [Builder.Key: Data] = [:]
            for k in Builder.Key.allCases { keys[k] = SmashiesCrypto.sha256(Data(k.rawValue.utf8)) }
            keys[.program] = input.witness.subdata(in: 0..<32)
            keys[.vault] = input.witness.subdata(in: 32..<64)
            let route = Builder.Route(
                keys: keys, blockhash: SmashiesCrypto.zero32, scratchLamports: SpliffConstants.scratchRentEstimate)
            let packets = try Builder.packetPlan(statement: tx.statement, proof: tx.proof, route: route)
            let quote = try PaymasterQuote(
                recipient: SmashiesCrypto.sha256(Data("recipient".utf8)),
                relayerToken: SmashiesCrypto.sha256(Data("relayer".utf8)), gross: 1000, fee: 15)
            return Report(
                transcript: tx, count: packets.count, maximum: packets.map { $0.bytes.count }.max() ?? 0,
                quote: quote)
        }
    }

    public var body: some View {
        VStack(alignment: .leading, spacing: 10) {
            Button {
                running = true
                report = nil
                status = "Building and verifying a fresh proof…"
                let device = engine
                Task {
                    defer { running = false }
                    do {
                        report = try await Task.detached(priority: .userInitiated) {
                            try Report.run(device)
                        }.value
                        status = "Verified locally. No funds moved."
                    } catch { status = error.localizedDescription }
                }
            } label: {
                Label("Prove 40,520-B Shielded Transfer on Metal", systemImage: "lock.shield")
                    .multilineTextAlignment(.leading)
            }
            .buttonStyle(GlazeButton())
            .disabled(running)
            if running { ProgressView() }
            Text("Public transfer example · Fresh randomness · Unsigned packet preview")
                .foregroundStyle(.secondary)
            if let r = report {
                let t = r.transcript
                LabeledContent(t.usedGPU ? "Metal + Swift" : "Swift CPU", value: "\(t.proof.count.formatted()) B")
                LabeledContent("Prove / verify", value: String(format: "%.2f / %.2f ms", t.proveMs, t.verifyMs))
                LabeledContent("Packets", value: "\(r.count) · max \(r.maximum.formatted()) B ≤ 4,096 B")
                Text("SHA-256").fontWeight(.semibold)
                Text(t.digest).font(.caption.monospaced()).textSelection(.enabled)
                Divider()
                Text("0-SOL sponsored withdrawal · Example").fontWeight(.semibold)
                Text("\(r.quote.gross) token units − \(r.quote.fee) relayer fee = \(r.quote.net) to recipient")
                if !relay.isEmpty {
                    Button("Send public proof to relay") {
                        running = true
                        Task {
                            defer { running = false }
                            do {
                                guard let url = URL(string: relay) else {
                                    throw TransportError.invalid("Invalid relay URL")
                                }
                                let client = try SolanaRpcClient(endpoint: url, relay: url)
                                let id = try await client.submitRelay(statement: t.statement, proof: t.proof)
                                status = "Relay accepted the example. Receipt " + id
                            } catch { status = error.localizedDescription }
                        }
                    }
                    .buttonStyle(.bordered)
                    .disabled(running)
                    Text(relay).lineLimit(2)
                }
            }
            if !status.isEmpty { Text(status).textSelection(.enabled) }
        }
        .font(.caption)
    }
}

@available(iOS 17.4, macOS 14, *)
struct TransportSettingsView: View {
    @Binding private var savedRPC: String
    @Binding private var savedRelay: String
    @State private var rpc: String
    @State private var relay: String

    init(rpc: Binding<String>, relay: Binding<String>) {
        _savedRPC = rpc
        _savedRelay = relay
        _rpc = State(initialValue: rpc.wrappedValue)
        _relay = State(initialValue: relay.wrappedValue)
    }
    @Environment(\.dismiss) private var dismiss
    @State private var status = ""
    @State private var wallet = DepositWallet.phantom
    @State private var encryptionKey = ""
    @State private var callback = ""

    var body: some View {
        NavigationStack {
            Desk {
                MineralCard {
                    Text("Network endpoints").font(.headline)
                    Field(title: "Solana RPC URL", text: $rpc, numeric: false, hint: "Offline")
                    Field(title: "Relay / keeper URL", text: $relay, numeric: false, hint: "Local proofs only")
                    Text(
                        "Use HTTPS or loopback. Saving a relay publishes public statements and proofs after future wallet actions. The relay sees connection metadata. Clear this field to keep proofs local."
                    )
                    .font(.caption).foregroundStyle(.secondary)
                    Button("Check latest blockhash") {
                        Task {
                            do {
                                guard let url = URL(string: rpc) else {
                                    throw TransportError.invalid("Invalid RPC URL")
                                }
                                let client = try SolanaRpcClient(endpoint: url)
                                status = try await Base58.encode(client.getLatestBlockhash())
                            } catch { status = error.localizedDescription }
                        }
                    }
                    if !status.isEmpty { Text(status).font(.caption).textSelection(.enabled) }
                }
                MineralCard {
                    Text("Deposit wallet").font(.headline)
                    Picker("Provider", selection: $wallet) {
                        Text("Phantom").tag(DepositWallet.phantom)
                        Text("Solflare").tag(DepositWallet.solflare)
                    }
                    Field(title: "Adapter HTTPS callback", text: $callback, numeric: false)
                    Field(title: "Adapter public key in base58", text: $encryptionKey, numeric: false)
                    if let endpoint = URL(string: callback), endpoint.scheme == "https",
                        encryptionKey.utf8.count <= 44, let key = try? Base58.decode(encryptionKey),
                        let link = try? wallet.connect(app: endpoint, redirect: endpoint, encryptionKey: key)
                    {
                        Link("Connect on devnet", destination: link)
                    }
                    Text(
                        "Use your wallet adapter’s callback and encryption public key. The adapter handles the encrypted session and signing."
                    )
                    .font(.caption).foregroundStyle(.secondary)
                }
            }
            .autocorrectionDisabled()
            #if os(iOS)
            .textInputAutocapitalization(.never)
            #endif
            .navigationTitle("RPC and relay")
            .toolbar {
                ToolbarItem(placement: .cancellationAction) {
                    Button("Cancel") { dismiss() }
                }
                ToolbarItem(placement: .confirmationAction) {
                    Button("Save") {
                        do {
                            for text in [rpc, relay] where !text.isEmpty {
                                guard let url = URL(string: text) else {
                                    throw TransportError.invalid("Invalid URL")
                                }
                                try SolanaRpcClient.validate(url)
                            }
                            savedRPC = rpc
                            savedRelay = relay
                            dismiss()
                        } catch { status = error.localizedDescription }
                    }
                }
            }
        }
    }
}
