// SPDX-License-Identifier: AGPL-3.0-only
// Private Perp Health & Blind EpochPIR Live Activity view (Dynamic Island & Lock Screen model).

#if canImport(SwiftUI)
import SmashiesCore
import SmashiesMetal
import SwiftUI

@available(iOS 17.4, macOS 14.0, *)
public struct PerpLiveActivityView: View {
    private let engine: SmashiesMetalEngine
    @State private var markPriceE6: Double = 164_200_000
    @State private var currentSlot: UInt64 = 400_000_022
    @State private var state: PerpLiveActivityState

    private let samplePosition = PerpPositionSnapshot(
        longSize: 300_000,
        shortSize: 0,
        cash: 10_000_000,
        gainCap: 15_000_000,
        entryLongE6: 164_200_000,
        entryShortE6: 164_200_000,
        maturitySlot: 400_000_060
    )

    public init(engine: SmashiesMetalEngine) {
        self.engine = engine
        let eval = PerpHealthCalculator.evaluate(
            position: PerpPositionSnapshot(
                longSize: 300_000,
                shortSize: 0,
                cash: 10_000_000,
                gainCap: 15_000_000,
                entryLongE6: 164_200_000,
                entryShortE6: 164_200_000,
                maturitySlot: 400_000_060
            ),
            markPriceE6: 164_200_000
        )
        _state = State(initialValue: PerpLiveActivityState(
            marketLabel: "SOL-PERP (5x Long)",
            currentSlot: 400_000_022,
            maturitySlot: 400_000_060,
            markPriceE6: 164_200_000,
            evaluation: eval,
            pirSyncState: .idle,
            pirRotationsUsed: 0,
            pinnedRootPrefixHex: "pending",
            lastSyncLatencyMs: 0
        ))
    }

    public var body: some View {
        NavigationStack {
            List {
                Section("Live Activity Preview (Lock Screen / Dynamic Island)") {
                    VStack(alignment: .leading, spacing: 10) {
                        HStack {
                            Label(state.marketLabel, systemImage: "chart.line.uptrend.xyaxis")
                                .font(.headline)
                            Spacer()
                            Text("\(state.slotsRemaining) slots left")
                                .font(.caption.monospacedDigit().weight(.semibold))
                                .foregroundStyle(state.needsHeartbeatSoon ? .orange : .green)
                        }

                        ProgressView(value: state.evaluation.healthFraction)
                            .tint(state.evaluation.maintenanceSatisfied ? .green : .red)

                        HStack {
                            VStack(alignment: .leading) {
                                Text("Equity")
                                    .font(.caption2)
                                    .foregroundStyle(.secondary)
                                Text("\(state.evaluation.equity)")
                                    .font(.subheadline.monospacedDigit().weight(.semibold))
                            }
                            Spacer()
                            VStack(alignment: .center) {
                                Text("Margin")
                                    .font(.caption2)
                                    .foregroundStyle(.secondary)
                                Text("\(state.evaluation.marginRatioBps) bps")
                                    .font(.subheadline.monospacedDigit().weight(.semibold))
                            }
                            Spacer()
                            VStack(alignment: .trailing) {
                                Text("vPIR Status")
                                    .font(.caption2)
                                    .foregroundStyle(.secondary)
                                Text(syncLabel)
                                    .font(.caption.weight(.semibold))
                                    .foregroundStyle(state.pirSyncState == .verifiedMerkleRoot ? .green : .blue)
                            }
                        }

                        Text("Pinned Root: \(state.pinnedRootPrefixHex) · Rotations: \(state.pirRotationsUsed)/256 · \(String(format: "%.2f", state.lastSyncLatencyMs)) ms")
                            .font(.caption2.monospaced())
                            .foregroundStyle(.secondary)
                    }
                    .padding(.vertical, 6)
                }

                Section("Simulate Mark Price & Blind EpochPIR Sync") {
                    VStack(alignment: .leading) {
                        Text(String(format: "Mark Price: $%.2f", markPriceE6 / 1_000_000.0))
                            .font(.subheadline.monospacedDigit())
                        Slider(value: $markPriceE6, in: 135_000_000...195_000_000, step: 500_000)
                            .onChange(of: markPriceE6) { _, newValue in
                                recomputeEvaluation(markE6: UInt64(newValue))
                            }
                    }

                    Button("Run Blind EpochPIR + 16-Level vPIR Sync") {
                        runBlindPirSync()
                    }
                    .buttonStyle(.borderedProminent)
                }
            }
            .navigationTitle("Perp & Blind Sync")
        }
    }

    private var syncLabel: String {
        switch state.pirSyncState {
        case .idle: return "Idle"
        case .syncingBlindPIR: return "Syncing…"
        case .verifiedMerkleRoot: return "vPIR Verified"
        case .tamperRejected: return "Tamper Rejected"
        }
    }

    private func recomputeEvaluation(markE6: UInt64) {
        let eval = PerpHealthCalculator.evaluate(position: samplePosition, markPriceE6: markE6)
        state = PerpLiveActivityState(
            marketLabel: state.marketLabel,
            currentSlot: currentSlot,
            maturitySlot: samplePosition.maturitySlot,
            markPriceE6: markE6,
            evaluation: eval,
            pirSyncState: state.pirSyncState,
            pirRotationsUsed: state.pirRotationsUsed,
            pinnedRootPrefixHex: state.pinnedRootPrefixHex,
            lastSyncLatencyMs: state.lastSyncLatencyMs
        )
    }

    private func runBlindPirSync() {
        let (root, shards) = EpochPir.fixture()
        let seed = SmashiesCrypto.sha256(Data("live-activity-pir-\(state.pirRotationsUsed)".utf8))
        let start = CFAbsoluteTimeGetCurrent()
        let outcome = try? EpochPir.syncDatabase(
            seed: seed,
            expectedRoot: root,
            shards: shards,
            index: 173,
            engine: engine
        )
        let elapsedMs = (CFAbsoluteTimeGetCurrent() - start) * 1_000.0
        let eval = PerpHealthCalculator.evaluate(position: samplePosition, markPriceE6: UInt64(markPriceE6))
        state = PerpLiveActivityState(
            marketLabel: state.marketLabel,
            currentSlot: currentSlot,
            maturitySlot: samplePosition.maturitySlot,
            markPriceE6: UInt64(markPriceE6),
            evaluation: eval,
            pirSyncState: outcome != nil ? .verifiedMerkleRoot : .tamperRejected,
            pirRotationsUsed: min(256, state.pirRotationsUsed + 1),
            pinnedRootPrefixHex: String(SmashiesCrypto.hexEncode(root).prefix(16)),
            lastSyncLatencyMs: elapsedMs
        )
    }
}
#endif
