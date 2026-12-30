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
    @State private var proofTiming: String?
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
                    LabeledContent(
                        "Metal Active",
                        value: engine.summary.isMetalActive ? "Yes (MSL 3.0 uint64)" : "CPU Fallback")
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
                        LabeledContent("pls_epoch_pir_batch (1568×256)", value: String(format: "%.2f ms", ms))
                    }

                    LabeledContent("40,520-B proof · prove / verify", value: proofTiming ?? "—")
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

        proofTiming = nil
        Task {
            defer { isRunning = false }
            do {
                let (scan, commit, pir, timing) = try await Task.detached(priority: .userInitiated) {
                    try Self.benchmark(localEngine)
                }.value
                stealthMs = scan
                blockCommitMs = commit
                epochPirMs = pir
                proofTiming = timing
                memory = MemoryMetrics.sample()
                guard let bytes = MemoryMetrics.currentFootprint() else {
                    statusText = "Physical footprint unavailable."
                    return
                }
                let within = bytes > 0 && bytes < SpliffConstants.iosExtensionJetsamBytes
                let label = within ? "Within 48 MiB" : "Outside 48 MiB"
                statusText = String(format: "%@ after verification · %.2f MiB", label, Double(bytes) / 1_048_576)
            } catch { statusText = error.localizedDescription }
        }
    }

    nonisolated private static func benchmark(_ engine: SmashiesMetalEngine) throws -> (
        Double, Double, Double, String
    ) {
        let seed = SmashiesCrypto.sha256(Data("ui-bench-seed".utf8))
        func measure(_ work: () throws -> Void) rethrows -> Double {
            let start = DispatchTime.now().uptimeNanoseconds
            try work()
            return Double(DispatchTime.now().uptimeNanoseconds - start) / 1e6
        }
        let scan = try autoreleasepool {
            let sk = DiversifiedStealth.masterKey(seed32: seed)
            let addr = DiversifiedStealth.address(sk: sk, diversifier16: Data(repeating: 7, count: 16))
            let ct = DiversifiedStealth.seal(address: addr, secret32: seed).bytes
            var packed = Data(capacity: 2048 * ct.count)
            for _ in 0..<2048 { packed.append(ct) }
            return try measure {
                _ = try DiversifiedStealth.scanBatch(
                    sk: sk, packedCiphertexts: packed, count: 2048, engine: engine)
            }
        }
        let commit = try autoreleasepool {
            let payload = [Int32](repeating: 3, count: 128 * 256)
            let blocks = (0..<16).map {
                PLSArithmetic.prepareBlock(values: payload, seed: SmashiesCrypto.le32(UInt32($0)))
            }
            return try measure { _ = try engine.blockCommitBatch(blocks) }
        }
        let pir = try autoreleasepool {
            let (root, shards) = EpochPir.fixture()
            return try measure {
                guard
                    try EpochPir.syncDatabase(
                        seed: seed, expectedRoot: root, shards: shards, index: 173, engine: engine) != nil
                else { throw TransportError.invalid("Shard verification failed") }
            }
        }
        guard #available(iOS 18, macOS 15, *) else {
            throw TransportError.invalid("Native proving requires iOS 18 or macOS 15.")
        }
        let input = try SmashiesProver.Fixture.transfer.inputs()
        let t = try autoreleasepool {
            try SmashiesProver(engine: engine).measured(statement: input.statement, witness: input.witness)
        }
        return (scan, commit, pir, String(format: "%.2f / %.2f ms", t.proveMs, t.verifyMs))
    }
}
#endif
