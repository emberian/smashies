// SPDX-License-Identifier: AGPL-3.0-only
import SmashiesCore
import SmashiesMetal
import SwiftUI

@available(iOS 17.4, macOS 14, *)
public struct MetalBenchmarkView: View {
    private let engine: SmashiesMetalEngine
    @State private var timings: [String: String] = [:]
    @State private var footprint = MemoryMetrics.currentFootprint()
    @State private var running = false
    @State private var status = ""

    public init(engine: SmashiesMetalEngine) {
        self.engine = engine
    }

    private static let stages = [
        "Stealth scan · 2,048", "NTT + commit · 16", "PIR products", "PIR batch", "Arithmetic",
        "EpochPIR sync", "Proof · Prove", "Proof · Verify",
    ]

    public var body: some View {
        MineralCard(accent: Obsidian.lime) {
            Label("Metal benchmark", systemImage: "cpu").font(.title3.bold())
            Reading("Device", engine.summary.deviceName)
            Reading("Backend", engine.summary.isMetalActive ? "Metal" : "CPU")
            Reading("Max threads", String(engine.summary.maxThreadsPerThreadgroup))
            Divider()
            Text("48 MiB extension budget").font(.headline)
            if let footprint {
                let limit = SpliffConstants.iosExtensionJetsamBytes
                Reading("Physical footprint", String(format: "%.2f MiB", Double(footprint) / 1_048_576))
                ProgressView(value: min(1, Double(footprint) / Double(limit)))
                    .tint(footprint < limit ? Obsidian.mint : Obsidian.coral)
            } else {
                Text("Physical footprint unavailable.").detailStyle()
            }
            Text("Current process only. Open Messages for the extension’s own reading.").detailStyle()
            Divider()
            Text("Wall time / GPU time where available").detailStyle()
            ForEach(Self.stages, id: \.self) { stage in
                Reading(stage, timings[stage] ?? "—")
            }
            Button(running ? "Running…" : "Run On-Device Benchmark") { runBenchmarks() }
                .disabled(running).buttonStyle(GlazeButton())
            if !status.isEmpty { Text(status).detailStyle() }
        }
        .preferredColorScheme(.dark)
        .task {
            while !Task.isCancelled {
                footprint = MemoryMetrics.currentFootprint()
                try? await Task.sleep(for: .seconds(2))
            }
        }
    }

    private func runBenchmarks() {
        running = true
        timings.removeAll()
        status = "Measuring local operations…"
        let device = engine
        Task {
            defer { running = false }
            do {
                let values = try await Task.detached(priority: .userInitiated) {
                    try Self.benchmark(device)
                }.value
                timings = Dictionary(uniqueKeysWithValues: zip(Self.stages, values))
                footprint = MemoryMetrics.currentFootprint()
                status = "Measured with public inputs. Runtime varies by device and load."
            } catch { status = error.localizedDescription }
        }
    }

    nonisolated private static func benchmark(_ engine: SmashiesMetalEngine) throws -> [String] {
        let seed = SmashiesCrypto.sha256(Data("ui-bench-seed".utf8))
        func measure(_ work: () throws -> Double?) rethrows -> String {
            let start = DispatchTime.now().uptimeNanoseconds
            let kernel = try work()
            let elapsed = Double(DispatchTime.now().uptimeNanoseconds - start) / 1e6
            if let kernel { return String(format: "%.2f / %.2f ms", elapsed, kernel) }
            return String(format: "%.2f ms", elapsed)
        }
        let scan = try autoreleasepool {
            let sk = DiversifiedStealth.masterKey(seed32: seed)
            let addr = DiversifiedStealth.address(sk: sk, diversifier16: Data(repeating: 7, count: 16))
            let ct = DiversifiedStealth.seal(address: addr, secret32: seed).bytes
            var packed = Data(capacity: 2048 * ct.count)
            for _ in 0..<2048 { packed.append(ct) }
            return try measure {
                let run = try engine.scanStealthBatch(
                    secret512: sk.flatSecret512, packedCiphertexts: packed, count: 2048)
                return run.usedGPU ? run.gpuKernelMs : nil
            }
        }
        let commit = try autoreleasepool {
            let payload = [Int32](repeating: 3, count: 128 * 256)
            let blocks = (0..<16).map {
                PLSArithmetic.prepareBlock(values: payload, seed: SmashiesCrypto.le32(UInt32($0)))
            }
            return try measure {
                let run = try engine.blockCommitBatch(blocks)
                return run.usedGPU ? run.gpuKernelMs : nil
            }
        }
        let rows = [Int32](repeating: 2, count: 128 * 256)
        let vector = [Int32](repeating: 3, count: 256)
        let products = try measure {
            _ = try engine.epochPirInnerProducts(rows: rows, vector: vector)
            return nil
        }
        let batch = try measure {
            let run = try engine.epochPirBatch(
                dbRows: rows, uMatrix: rows, vAtRot: Array(repeating: 0, count: 128),
                query: vector, zWeights: vector)
            return run.usedGPU ? run.gpuKernelMs : nil
        }
        let arithmetic = try measure {
            _ = try engine.runArithmeticCheck(triples: Array(repeating: (3, 7, 4), count: 1024))
            return nil
        }
        let pir = try autoreleasepool {
            let (root, shards) = EpochPir.fixture()
            return try measure {
                guard
                    try EpochPir.syncDatabase(
                        seed: seed, expectedRoot: root, shards: shards,
                        index: 173, engine: engine) != nil
                else { throw TransportError.invalid("Shard verification failed") }
                return nil
            }
        }
        var results = [scan, commit, products, batch, arithmetic, pir]
        if #available(iOS 18, macOS 15, *) {
            let input = try SmashiesProver.Fixture.transfer.inputs()
            let run = try SmashiesProver(engine: engine).measured(
                statement: input.statement, witness: input.witness)
            results += [String(format: "%.2f ms", run.proveMs), String(format: "%.2f ms", run.verifyMs)]
        }
        return results
    }
}
