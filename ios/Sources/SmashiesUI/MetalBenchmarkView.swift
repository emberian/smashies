// SPDX-License-Identifier: AGPL-3.0-only
// On-device Apple Silicon Metal GPU benchmark screen with live mach_task_basic_info RSS readout.

#if canImport(SwiftUI)
import SmashiesCore
import SmashiesMetal
import SwiftUI

@available(iOS 17.4, macOS 14.0, *)
public struct MetalBenchmarkView: View {
    private let engine: SmashiesMetalEngine
    @State private var stealthMs: Double?
    @State private var blockCommitMs: Double?
    @State private var epochPirMs: Double?
    @State private var memory: MemorySnapshot = MemoryMetrics.sample()
    @State private var isRunning: Bool = false
    @State private var statusText: String = "Ready"

    public init(engine: SmashiesMetalEngine) {
        self.engine = engine
    }

    public var body: some View {
        NavigationStack {
            List {
                Section("Metal Compute Device") {
                    LabeledContent("GPU", value: engine.summary.deviceName)
                    LabeledContent("Metal Active", value: engine.summary.isMetalActive ? "Yes (MSL 3.0 uint64)" : "CPU Fallback")
                    LabeledContent("Max Threads / TG", value: "\(engine.summary.maxThreadsPerThreadgroup)")
                }

                Section("Live Memory Footprint (48 MiB Extension Jetsam Budget)") {
                    LabeledContent("Resident Size", value: String(format: "%.2f MiB", memory.residentMiB))
                    LabeledContent("Phys Footprint", value: String(format: "%.2f MiB", memory.physFootprintMiB))
                    ProgressView(
                        value: min(1.0, memory.physFootprintMiB / 48.0)
                    )
                    .tint(memory.withinExtensionJetsamBudget ? .green : .orange)
                }

                Section("Kernels") {
                    if let ms = stealthMs {
                        LabeledContent("pls_stealth_scan_batch (2,048)", value: String(format: "%.2f ms", ms))
                    }
                    if let ms = blockCommitMs {
                        LabeledContent("pls_block_commit_batch (16 blk)", value: String(format: "%.2f ms", ms))
                    }
                    if let ms = epochPirMs {
                        LabeledContent("pls_epoch_pir_batch (704×256)", value: String(format: "%.2f ms", ms))
                    }

                    Button(isRunning ? "Running…" : "Run On-Device Metal Benchmark") {
                        runBenchmarks()
                    }
                    .disabled(isRunning)
                    .buttonStyle(.borderedProminent)

                    Text(statusText)
                        .font(.caption)
                        .foregroundStyle(.secondary)
                }
            }
            .navigationTitle("Metal GPU Bench")
        }
    }

    private func runBenchmarks() {
        isRunning = true
        statusText = "Executing Metal kernels…"
        let localEngine = engine

        Task.detached(priority: .userInitiated) {
            // 1. Stealth scan (2,048 ciphertexts = ~6.3 MiB, safe inside mobile RAM)
            let count = 2_048
            let seed = SmashiesCrypto.sha256(Data("ui-bench-seed".utf8))
            let sk = DiversifiedStealth.masterKey(seed32: seed)
            let addr = DiversifiedStealth.address(sk: sk, diversifier16: Data(repeating: 7, count: 16))
            let sampleCt = DiversifiedStealth.seal(address: addr, secret32: seed).bytes
            var packed = Data(capacity: count * 3_088)
            for _ in 0..<count { packed.append(sampleCt) }

            let t0 = CFAbsoluteTimeGetCurrent()
            _ = try? DiversifiedStealth.scanBatch(sk: sk, packedCiphertexts: packed, count: count, engine: localEngine)
            let sMs = (CFAbsoluteTimeGetCurrent() - t0) * 1_000.0

            // 2. 16-block batched blockCommit
            let payload = [Int32](repeating: 3, count: 128 * 256)
            let blocks = (0..<16).map { i in
                PLSArithmetic.prepareBlock(values: payload, seed: SmashiesCrypto.le32(UInt32(i)))
            }
            let t1 = CFAbsoluteTimeGetCurrent()
            _ = try? localEngine.blockCommitBatch(blocks)
            let bMs = (CFAbsoluteTimeGetCurrent() - t1) * 1_000.0

            // 3. 704x256 EpochPIR batch
            let (root, shards) = EpochPir.fixture()
            let t2 = CFAbsoluteTimeGetCurrent()
            _ = try? EpochPir.syncDatabase(seed: seed, expectedRoot: root, shards: shards, index: 173, engine: localEngine)
            let pMs = (CFAbsoluteTimeGetCurrent() - t2) * 1_000.0

            let mem = MemoryMetrics.sample()
            await MainActor.run {
                stealthMs = sMs
                blockCommitMs = bMs
                epochPirMs = pMs
                memory = mem
                isRunning = false
                statusText = "Completed on \(localEngine.summary.deviceName)"
            }
        }
    }
}
#endif
