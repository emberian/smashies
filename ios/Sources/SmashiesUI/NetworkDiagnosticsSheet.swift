// SPDX-License-Identifier: AGPL-3.0-only
import SmashiesCore
import SwiftUI

@available(iOS 18, macOS 15, *)
struct NetworkDiagnosticsSheet: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    @EnvironmentObject private var browser: BrowserSession
    @State private var transport = false
    @State private var resetting = false
    @State private var slot = ""
    @State private var confidence = ""

    var body: some View {
        Text("Network & diagnostics").font(.title.bold())
        MineralCard {
            Label("RPC, relay & keeper", systemImage: "network").font(.headline)
            Reading("RPC", store.rpcEndpoint.isEmpty ? "Offline" : store.rpcEndpoint)
            Reading("Keeper", store.relayEndpoint.isEmpty ? "Local only" : store.relayEndpoint)
            if !store.relayEndpoint.isEmpty {
                Text("Wallet actions publish public proofs to this relay.").tagStyle(Obsidian.gold)
            }
            Button("Settings · Phantom / Solflare") { transport = true }.buttonStyle(GlazeButton(filled: false))
            PirPins()
            Text(
                store.enclave.backend.kind == .hardwareSecureEnclave
                    ? "Secure Enclave · Biometric seed wrapping"
                    : "Software key wrapping · No hardware isolation"
            ).detailStyle()
        }
        .sheet(isPresented: $transport) {
            TransportSettingsView(rpc: $store.rpcEndpoint, relay: $store.relayEndpoint)
        }
        MineralCard {
            Text("Sandbox controls").font(.headline)
            Text("Pyth price simulation").tagStyle(Obsidian.gold)
            MarkControl()
            Field(title: "Current slot · \(store.currentSlot)", text: $slot, hint: String(store.currentSlot))
            Field(title: "Oracle confidence · USD", text: $confidence, hint: TokenAmount.format(store.confE6))
            let nextSlot = slot.isEmpty ? store.currentSlot : UInt64(slot) ?? 0
            let nextConfidence = confidence.isEmpty ? store.confE6 : TokenAmount.parse(confidence) ?? .max
            Button("Apply slot & confidence") {
                store.currentSlot = nextSlot
                store.confE6 = nextConfidence
                slot = ""
                confidence = ""
            }.buttonStyle(GlazeButton(filled: false))
                .disabled(nextSlot == 0 || nextSlot > UInt64.max - 10000 || nextConfidence >= store.markPriceE6)
            Button("Reset & Re-Seed Dragon Banks") { resetting = true }
                .buttonStyle(GlazeButton(color: Obsidian.red, filled: false))
                .confirmationDialog(
                    "Replace local banks, orders, positions and history with the initial sandbox?",
                    isPresented: $resetting, titleVisibility: .visible
                ) {
                    Button("Reset sandbox", role: .destructive) {
                        browser.reset()
                        store.resetSandboxVault()
                        slot = ""
                        confidence = ""
                    }
                }
        }.disabled(store.busyMessage != nil)
        MetalBenchmarkView(engine: store.engine)
        MineralCard {
            DisclosureGroup("Transfer proof example") {
                TransferProofPanel(engine: store.engine, relay: store.relayEndpoint)
            }
            Text("The public verifier checks a research transcript. It cannot authorize spending on its own.")
                .detailStyle()
        }
    }
}

@available(iOS 18, macOS 15, *)
private struct PirPins: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    @State private var program = ""
    @State private var vault = ""
    @State private var epoch = ""
    @State private var message = ""

    var body: some View {
        DisclosureGroup("Blind sync account pins") {
            VStack(alignment: .leading, spacing: 10) {
                Text(
                    "Use independently trusted accounts. With both endpoints set, sync uses the network. Otherwise it checks the local tree."
                ).detailStyle()
                Field(title: "Program · Base58", text: $program, numeric: false)
                Field(title: "Vault · Base58", text: $vault, numeric: false)
                Field(title: "Epoch", text: $epoch)
                Button("Save account pins") {
                    do {
                        guard program.utf8.count <= 44, vault.utf8.count <= 44, let index = UInt64(epoch)
                        else {
                            throw TransportError.invalid("Enter two account addresses and a whole epoch number.")
                        }
                        try store.pinPirSource(
                            program: Base58.decode(program), vault: Base58.decode(vault), epoch: index)
                        message = "Saved for network sync."
                    } catch { message = error.localizedDescription }
                }.buttonStyle(GlazeButton(filled: false))
                if !message.isEmpty { Text(message).detailStyle() }
            }
        }
    }
}
