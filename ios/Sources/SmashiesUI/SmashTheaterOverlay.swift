// SPDX-License-Identifier: AGPL-3.0-only
import SmashiesCore
import SmashiesMetal
import SwiftUI

#if canImport(UIKit)
import UIKit
#endif

@available(iOS 18, macOS 15, *)
@MainActor
final class WalletFlow: ObservableObject {
    enum Drawer {
        case inspect(DragonNote)
        case deposit
        case send(UUID?, SmashdropPayload?)
        case withdraw(UUID?)
        case receive(URL?)
        case swap(UUID)
        case perps, position, diagnostics, theater, browserApproval
        case grant(BrowserOrigin)
    }

    struct Performance {
        let color: Color
        let collar: Bool
        let title: String
        var phase = BankPhase.charging
        var outcome: SmashOutcome?
        var payload: SmashdropPayload?
        var refusal: String?
        var finished = false
    }

    @Published var drawer: Drawer?
    @Published private(set) var show: Performance?
    private var incoming: URL?

    init(showPerps: Bool = false) {
        if showPerps { drawer = .perps }
    }

    func receive(_ url: URL) {
        if show != nil { incoming = url } else { drawer = .receive(url) }
    }

    func finish() {
        let retry = show?.refusal != nil
        show = nil
        if let incoming {
            self.incoming = nil
            drawer = .receive(incoming)
        } else if case .browserApproval = drawer {
            drawer = nil
        } else if case .theater = drawer {
            drawer = nil
        } else if !retry {
            drawer = nil
        }
    }

    func perform(
        _ title: String, color: Color, collar: Bool = false,
        operation: @escaping @MainActor () async throws -> SmashOutcome
    ) {
        guard show == nil else { return }
        if drawer == nil { drawer = .theater }
        show = Performance(color: color, collar: collar, title: title)
        Task {
            // Let the sheet draw before the first proof stage begins.
            try? await Task.sleep(for: .milliseconds(240))
            do {
                let output = try await operation()
                show?.outcome = output
                show?.payload = output.dropPayload
                if let bank = output.forgedNotes.first(where: \.isCollaredAgent), let spec = bank.covenant {
                    show?.payload = .agentCovenant(spec: spec, boundOwnerPk: bank.ownerPk)
                }
                show?.phase = .smashing(.now)
                #if canImport(UIKit)
                UIImpactFeedbackGenerator(style: .heavy).impactOccurred()
                #endif
                try? await Task.sleep(for: .milliseconds(570))
                #if canImport(UIKit)
                UINotificationFeedbackGenerator().notificationOccurred(.success)
                #endif
                show?.finished = true
            } catch {
                show?.phase = .rejected(.now)
                if case ProverError.invalid("covenant") = error {
                    show?.refusal = "The Spending Rule does not allow this transaction."
                } else {
                    show?.refusal = error.localizedDescription
                }
                #if canImport(UIKit)
                UINotificationFeedbackGenerator().notificationOccurred(.error)
                #endif
            }
        }
    }
}

@available(iOS 18, macOS 15, *)
struct SmashButton: View {
    @EnvironmentObject private var flow: WalletFlow
    @EnvironmentObject private var store: SmashiesWalletStore
    let title: String
    var color = Obsidian.lime
    var source: DragonNote?
    var icon = "bolt.fill"
    var hold = false
    let operation: @MainActor () async throws -> SmashOutcome

    var body: some View {
        if !store.relayEndpoint.isEmpty {
            Label("Public proof will be sent to your relay", systemImage: "network").detailStyle()
        }
        Button(action: run) { Label(title, systemImage: icon) }
            .buttonStyle(GlazeButton(color: color))
            .simultaneousGesture(
                LongPressGesture(minimumDuration: 0.6).onEnded { _ in
                    if hold { run() }
                }, including: hold ? .all : .subviews
            )
            .disabled(flow.show != nil || store.busyMessage != nil)
    }

    private func run() {
        flow.perform(
            title, color: source?.glaze ?? color, collar: source?.isCollaredAgent ?? false,
            operation: operation)
    }
}

@available(iOS 18, macOS 15, *)
struct SmashTheaterOverlay: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    @EnvironmentObject private var flow: WalletFlow
    @Environment(\.accessibilityReduceMotion) private var reduceMotion
    var show: WalletFlow.Performance

    var body: some View {
        Desk {
            VStack(spacing: 14) {
                Text("SMASHIES   /   SANDBOX").tagStyle(show.refusal == nil ? Obsidian.lime : Obsidian.red)
                ZStack {
                    DiamondGrid().mask(
                        LinearGradient(
                            colors: [.clear, .white, .clear],
                            startPoint: .top, endPoint: .bottom))
                    DragonBankView(
                        glaze: show.color, collared: show.collar, phase: show.phase,
                        animated: true)
                    if show.finished, let result = show.outcome {
                        let note =
                            result.forgedNotes.first { $0.commitmentHex == result.shard.mintedCommitmentsHex.first }
                            ?? result.forgedNotes.first
                        let order = result.shard.actionCode == SpliffConstants.actCreateOrder
                        if order || note != nil {
                            DragonBankView(
                                glaze: order ? Obsidian.gold : note?.glaze ?? show.color,
                                collared: note?.isCollaredAgent ?? false, stage: false
                            )
                            .transition(reduceMotion ? .opacity : .offset(y: 90).combined(with: .opacity))
                        } else {
                            Image(systemName: "checkmark.seal.fill")
                                .font(.system(size: 68)).foregroundStyle(Obsidian.gold)
                        }
                    }
                }
                .frame(height: show.finished && show.payload != nil ? 130 : 252)
                .animation(.spring(duration: 0.65), value: show.finished)
                if let error = show.refusal {
                    Label(show.collar ? "Collar refused" : "Action stopped", systemImage: "lock.fill")
                        .font(.title2.bold()).foregroundStyle(Obsidian.red)
                    Text(error).multilineTextAlignment(.center).textSelection(.enabled)
                    Button("Go back") { flow.finish() }.buttonStyle(GlazeButton(color: Obsidian.coral))
                } else if let result = show.outcome {
                    receipt(result)
                } else {
                    Text(show.title).font(.title2.bold())
                    ProgressView().tint(Obsidian.lime)
                    let message = store.busyMessage ?? "Preparing the proof…"
                    Text(message.hasPrefix("Proving ") ? "Proving and verifying locally…" : message).detailStyle()
                }
            }.frame(maxWidth: .infinity).padding(.top, 16)
        }
        .task(id: show.phase) {
            #if canImport(UIKit)
            guard show.phase == .charging, !reduceMotion else { return }
            for i in 0..<9 {
                do { try await Task.sleep(for: .milliseconds(135 - 10 * i)) } catch { return }
                UIImpactFeedbackGenerator(style: i < 2 ? .light : .rigid)
                    .impactOccurred(intensity: 0.3 + 0.08 * CGFloat(i))
            }
            #endif
        }
    }

    private func receiptTitle(_ result: SmashOutcome) -> String {
        if case .agentCovenant = show.payload { return "Agent bank sealed" }
        if result.dropPayload != nil { return "Drop forged" }
        if result.shard.actionCode == SpliffConstants.actPerpSettle,
            result.forgedNotes.contains(where: { $0.asset == .perpPos })
        {
            return "Maturity refreshed"
        }
        return result.shard.title
    }

    @ViewBuilder
    private func receipt(_ result: SmashOutcome) -> some View {
        let shard = result.shard
        Text(receiptTitle(result)).font(.title2.bold()).multilineTextAlignment(.center)
        Text("Verified · \(shard.usedGPU ? "Metal" : "CPU") · \(Int(shard.proveMs.rounded())) ms").tagStyle()
        if show.finished {
            if result.dropPayload != nil {
                Reading("In this drop", store.masked(shard.asset.amount(shard.rawValue)), color: shard.asset.glaze)
            }
            if let payload = show.payload {
                ShareDrop(payload: payload)
                if case .cashDrop = payload {
                    Button("Crack on this device") {
                        flow.receive(SmashdropCodec.queryURL(payload))
                        flow.finish()
                    }
                }
            }
            ForEach(result.forgedNotes) { note in
                let label = result.dropPayload == nil ? "Bank" : "Change"
                Reading(
                    "\(label) #\(note.leafIndex)", store.masked(note.formattedAmount), color: store.glaze(for: note)
                )
            }
            if let receipt = result.relayReceiptId {
                Reading("Relay receipt", receipt)
            }
            if let error = store.lastError { Text(error).foregroundStyle(Obsidian.coral) }
            Text("Local research proof · No on-chain settlement").detailStyle()
            Button("Done") { flow.finish() }.buttonStyle(GlazeButton())
        }
    }
}
