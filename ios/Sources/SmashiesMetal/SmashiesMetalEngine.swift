// SPDX-License-Identifier: AGPL-3.0-only
// Apple Silicon Metal compute host wrapper with bit-identical CPU fallback.

import Foundation
#if canImport(Metal)
import Metal
#endif

public enum SmashiesMetalError: Error, LocalizedError, Sendable {
    case shaderResourceNotFound
    case shaderCompilationFailed(String)
    case missingKernel(String)
    case bufferAllocationFailed
    case commandEncodingFailed
    case commandBufferFailed(String)
    case invalidDimensions(String)

    public var errorDescription: String? {
        switch self {
        case .shaderResourceNotFound:
            return "SmashiesPLS.metal shader resource not found in bundle"
        case .shaderCompilationFailed(let msg):
            return "Metal shader compilation failed: \(msg)"
        case .missingKernel(let name):
            return "Metal kernel function missing: \(name)"
        case .bufferAllocationFailed:
            return "Metal buffer allocation failed"
        case .commandEncodingFailed:
            return "Metal compute command encoder creation failed"
        case .commandBufferFailed(let msg):
            return "Metal command execution failed: \(msg)"
        case .invalidDimensions(let msg):
            return "Invalid compute dimensions: \(msg)"
        }
    }
}

public struct MetalDeviceSummary: Sendable {
    public let isMetalActive: Bool
    public let deviceName: String
    public let maxThreadsPerThreadgroup: Int
    public let recommendedMaxWorkingSetBytes: UInt64
}

public struct EpochPirBatchResult: Sendable {
    public let decodedWords: [UInt32]
    public let onlineProducts: [UInt32]
    public let hintProducts: [UInt32]
    public let usedGPU: Bool
    public let gpuKernelMs: Double
}

public struct BlockCommitBatchResult: Sendable {
    public let roots: [[UInt32]]
    public let usedGPU: Bool
    public let gpuKernelMs: Double
}

public struct StealthScanBatchResult: Sendable {
    public let candidateMessages: [Data] // 32 bytes per ciphertext
    public let usedGPU: Bool
    public let gpuKernelMs: Double
}

/// Thread-safe Apple Metal compute engine for `P_LS` lattice kernels.
/// Automatically falls back to bit-identical ARM64/Swift arithmetic when no `MTLDevice` exists.
public final class SmashiesMetalEngine: @unchecked Sendable {
    private let lock = NSLock()
    public let summary: MetalDeviceSummary

    #if canImport(Metal)
    private let device: MTLDevice?
    private let commandQueue: MTLCommandQueue?
    private let transformPipeline: MTLComputePipelineState?
    private let blockCommitPipeline: MTLComputePipelineState?
    private let foldPipeline: MTLComputePipelineState?
    private let packRootsPipeline: MTLComputePipelineState?
    private let stealthScanPipeline: MTLComputePipelineState?
    private let epochInnerPipeline: MTLComputePipelineState?
    private let epochBatchPipeline: MTLComputePipelineState?
    private let arithmeticCheckPipeline: MTLComputePipelineState?

    private var cachedBlockKeyBuffer: MTLBuffer?
    private var cachedTablesBuffer: MTLBuffer?
    #endif

    public init(preferGPU: Bool = true) {
        #if canImport(Metal)
        if preferGPU, let dev = MTLCreateSystemDefaultDevice(), let queue = dev.makeCommandQueue() {
            do {
                let library = try SmashiesMetalEngine.loadLibrary(device: dev)
                func makePipe(_ name: String) throws -> MTLComputePipelineState {
                    guard let fn = library.makeFunction(name: name) else {
                        throw SmashiesMetalError.missingKernel(name)
                    }
                    return try dev.makeComputePipelineState(function: fn)
                }

                let pTransform = try makePipe("pls_ntt_transform_batch")
                let pBlockCommit = try makePipe("pls_block_commit_batch")
                let pFold = try makePipe("pls_fold_rows")
                let pPackRoots = try makePipe("pls_pack_roots")
                let pStealthScan = try makePipe("pls_stealth_scan_batch")
                let pEpochInner = try makePipe("pls_epoch_pir_inner")
                let pEpochBatch = try makePipe("pls_epoch_pir_batch")
                let pArithCheck = try makePipe("pls_arithmetic_check")

                self.device = dev
                self.commandQueue = queue
                self.transformPipeline = pTransform
                self.blockCommitPipeline = pBlockCommit
                self.foldPipeline = pFold
                self.packRootsPipeline = pPackRoots
                self.stealthScanPipeline = pStealthScan
                self.epochInnerPipeline = pEpochInner
                self.epochBatchPipeline = pEpochBatch
                self.arithmeticCheckPipeline = pArithCheck
                self.summary = MetalDeviceSummary(
                    isMetalActive: true,
                    deviceName: dev.name,
                    maxThreadsPerThreadgroup: dev.maxThreadsPerThreadgroup.width,
                    recommendedMaxWorkingSetBytes: dev.recommendedMaxWorkingSetSize
                )
                return
            } catch {
                // Fall back to CPU reference implementation on environments without shader compilation.
            }
        }
        self.device = nil
        self.commandQueue = nil
        self.transformPipeline = nil
        self.blockCommitPipeline = nil
        self.foldPipeline = nil
        self.packRootsPipeline = nil
        self.stealthScanPipeline = nil
        self.epochInnerPipeline = nil
        self.epochBatchPipeline = nil
        self.arithmeticCheckPipeline = nil
        #endif

        self.summary = MetalDeviceSummary(
            isMetalActive: false,
            deviceName: "CPU Reference Fallback",
            maxThreadsPerThreadgroup: 1,
            recommendedMaxWorkingSetBytes: 0
        )
    }

    #if canImport(Metal)
    private static func loadLibrary(device: MTLDevice) throws -> MTLLibrary {
        // 1. Prefer precompiled AOT `.metallib` when bundled in an App Store archive.
        if let metallibURL = Bundle.module.url(forResource: "default", withExtension: "metallib"),
           let lib = try? device.makeLibrary(URL: metallibURL) {
            return lib
        }
        // 2. Otherwise compile the bundled `SmashiesPLS.metal` source directly on-device.
        let sourceURL = Bundle.module.url(forResource: "SmashiesPLS", withExtension: "metal", subdirectory: "Shaders")
            ?? Bundle.module.url(forResource: "SmashiesPLS", withExtension: "metal")
        guard let url = sourceURL else {
            throw SmashiesMetalError.shaderResourceNotFound
        }
        let source = try String(contentsOf: url, encoding: .utf8)
        let options = MTLCompileOptions()
        options.languageVersion = .version3_0
        do {
            return try device.makeLibrary(source: source, options: options)
        } catch {
            throw SmashiesMetalError.shaderCompilationFailed(error.localizedDescription)
        }
    }

    private func ensureStaticBuffers() throws -> (keyBuf: MTLBuffer, tablesBuf: MTLBuffer) {
        lock.lock()
        defer { lock.unlock() }
        guard let dev = device else {
            throw SmashiesMetalError.bufferAllocationFailed
        }
        if let k = cachedBlockKeyBuffer, let t = cachedTablesBuffer {
            return (k, t)
        }
        let keyWords = PLSArithmetic.blockKey
        let tableWords = PLSArithmetic.forwardTables24
        guard let kBuf = keyWords.withUnsafeBytes({
            dev.makeBuffer(bytes: $0.baseAddress!, length: $0.count, options: .storageModeShared)
        }),
              let tBuf = tableWords.withUnsafeBytes({
                  dev.makeBuffer(bytes: $0.baseAddress!, length: $0.count, options: .storageModeShared)
              }) else {
            throw SmashiesMetalError.bufferAllocationFailed
        }
        cachedBlockKeyBuffer = kBuf
        cachedTablesBuffer = tBuf
        return (kBuf, tBuf)
    }

    /// Releases cached static GPU buffers (useful for keeping low-memory extensions lean).
    public func purgeCachedBuffers() {
        lock.lock()
        defer { lock.unlock() }
        cachedBlockKeyBuffer = nil
        cachedTablesBuffer = nil
    }
    #else
    public func purgeCachedBuffers() {}
    #endif

    // MARK: - Signed & Canonical Residue Range Validation

    /// Validates that every signed `Int32` lies strictly inside `(-P_LS, P_LS)` before calling
    /// Metal `pls_from_i32` (which adds `P_LS` once for negative inputs).
    private static func validateSignedPLS(_ values: [Int32], label: String) throws {
        let pSigned = Int32(PLSArithmetic.pLS)
        let negPSigned = -pSigned
        for x in values {
            if x <= negPSigned || x >= pSigned {
                throw SmashiesMetalError.invalidDimensions("\(label) contains out-of-range signed coefficient \(x)")
            }
        }
    }

    private static func validateUnsignedPLS(_ values: [UInt32], label: String) throws {
        let p = PLSArithmetic.pLS
        for x in values where x >= p {
            throw SmashiesMetalError.invalidDimensions("\(label) contains noncanonical residue \(x)")
        }
    }

    // MARK: - 1. Batched blockCommit (`pls_ntt_transform_batch` + `pls_block_commit_batch`)

    public func blockCommitBatch(_ blocks: [PLSArithmetic.PreparedBlock]) throws -> BlockCommitBatchResult {
        guard !blocks.isEmpty else {
            return BlockCommitBatchResult(roots: [], usedGPU: false, gpuKernelMs: 0)
        }
        for (idx, block) in blocks.enumerated() {
            try Self.validateSignedPLS(block.data, label: "block[\(idx)].data")
        }
        let count = blocks.count
        let blockStride = PLSArithmetic.blockRings * PLSArithmetic.ringDeg // 65,536

        #if canImport(Metal)
        if let dev = device,
           let queue = commandQueue,
           let transformPipe = transformPipeline,
           let commitPipe = blockCommitPipeline {
            let (keyBuf, tablesBuf) = try ensureStaticBuffers()

            let srcCount = count * blockStride
            let expCount = srcCount * 2
            let dstCount = count * PLSArithmetic.nsis

            guard let srcBuf = dev.makeBuffer(length: srcCount * MemoryLayout<Int32>.stride, options: .storageModeShared),
                  let expBuf = dev.makeBuffer(length: expCount * MemoryLayout<UInt32>.stride, options: .storageModePrivate),
                  let dstBuf = dev.makeBuffer(length: dstCount * MemoryLayout<UInt32>.stride, options: .storageModeShared),
                  let gapBuf = dev.makeBuffer(length: count * MemoryLayout<SIMD2<UInt32>>.stride, options: .storageModeShared) else {
                throw SmashiesMetalError.bufferAllocationFailed
            }

            let srcPtr = srcBuf.contents().bindMemory(to: Int32.self, capacity: srcCount)
            let gapPtr = gapBuf.contents().bindMemory(to: SIMD2<UInt32>.self, capacity: count)
            for (idx, block) in blocks.enumerated() {
                block.data.withUnsafeBufferPointer { bp in
                    srcPtr.advanced(by: idx * blockStride).update(from: bp.baseAddress!, count: blockStride)
                }
                gapPtr[idx] = SIMD2<UInt32>(UInt32(block.beginRing), UInt32(block.endRing))
            }

            guard let cmd = queue.makeCommandBuffer(),
                  let enc = cmd.makeComputeCommandEncoder() else {
                throw SmashiesMetalError.commandEncodingFailed
            }

            // Pass 1: Batched 8-slot partial NTT + cyclic slot window expansion.
            enc.setComputePipelineState(transformPipe)
            enc.setBuffer(srcBuf, offset: 0, index: 0)
            enc.setBuffer(tablesBuf, offset: 0, index: 1)
            enc.setBuffer(expBuf, offset: 0, index: 2)
            enc.setBuffer(gapBuf, offset: 0, index: 3)
            let transformGrid = MTLSize(width: PLSArithmetic.blockRings * PLSArithmetic.slotDeg, height: count, depth: 1)
            let transformTG = MTLSize(width: min(64, transformPipe.maxTotalThreadsPerThreadgroup), height: 1, depth: 1)
            enc.dispatchThreads(transformGrid, threadsPerThreadgroup: transformTG)

            // Pass 2: Batched SPLIFF_KAPPA = 7, 1,792-coord Module-SIS blockCommit.
            enc.setComputePipelineState(commitPipe)
            enc.setBuffer(expBuf, offset: 0, index: 0)
            enc.setBuffer(keyBuf, offset: 0, index: 1)
            enc.setBuffer(dstBuf, offset: 0, index: 2)
            enc.setBuffer(gapBuf, offset: 0, index: 3)
            let commitGrid = MTLSize(width: PLSArithmetic.nsis, height: count, depth: 1)
            let commitTG = MTLSize(width: min(64, commitPipe.maxTotalThreadsPerThreadgroup), height: 1, depth: 1)
            enc.dispatchThreads(commitGrid, threadsPerThreadgroup: commitTG)

            enc.endEncoding()
            cmd.commit()
            cmd.waitUntilCompleted()
            if let err = cmd.error {
                throw SmashiesMetalError.commandBufferFailed(err.localizedDescription)
            }

            // Zeroize source witness buffer immediately after GPU execution.
            memset(srcBuf.contents(), 0, srcBuf.length)
            let gpuMs = max(0, (cmd.gpuEndTime - cmd.gpuStartTime) * 1_000.0)

            let outPtr = dstBuf.contents().bindMemory(to: UInt32.self, capacity: dstCount)
            var roots = [[UInt32]]()
            roots.reserveCapacity(count)
            for idx in 0..<count {
                let start = idx * PLSArithmetic.nsis
                let buf = UnsafeBufferPointer(start: outPtr.advanced(by: start), count: PLSArithmetic.nsis)
                roots.append(Array(buf))
            }
            return BlockCommitBatchResult(roots: roots, usedGPU: true, gpuKernelMs: gpuMs)
        }
        #endif

        // Bit-identical CPU fallback.
        let roots = blocks.map { PLSArithmetic.blockCommitCPU($0) }
        return BlockCommitBatchResult(roots: roots, usedGPU: false, gpuKernelMs: 0)
    }

    // MARK: - 2. Batched DiversifiedStealth trial decryption (`pls_stealth_scan_batch`)

    /// Scans `count` packed 3,088-byte ciphertexts against a rank-2 viewing secret (`s0[256] || s1[256]`).
    /// Accepts a contiguous buffer of `count * 3088` bytes (all 768 ring words per ciphertext canonical `< P_LS`).
    public func scanStealthBatch(
        secret512: [Int32],
        packedCiphertexts: Data,
        count: Int
    ) throws -> StealthScanBatchResult {
        guard secret512.count == 512 else {
            throw SmashiesMetalError.invalidDimensions("Expected 512 secret coordinates")
        }
        try Self.validateSignedPLS(secret512, label: "secret512")
        guard count >= 0 && packedCiphertexts.count == count * 3_088 else {
            throw SmashiesMetalError.invalidDimensions("Expected count * 3088 ciphertext bytes")
        }
        if count == 0 {
            return StealthScanBatchResult(candidateMessages: [], usedGPU: false, gpuKernelMs: 0)
        }

        #if canImport(Metal)
        if let dev = device,
           let queue = commandQueue,
           let scanPipe = stealthScanPipeline {
            var zeroFlag: UInt32 = 0
            guard let cipherBuf = packedCiphertexts.withUnsafeBytes({
                dev.makeBuffer(bytes: $0.baseAddress!, length: $0.count, options: .storageModeShared)
            }),
                  let secretBuf = secret512.withUnsafeBytes({
                      dev.makeBuffer(bytes: $0.baseAddress!, length: $0.count, options: .storageModeShared)
                  }),
                  let outBuf = dev.makeBuffer(length: count * 32, options: .storageModeShared),
                  let flagBuf = dev.makeBuffer(bytes: &zeroFlag, length: MemoryLayout<UInt32>.stride, options: .storageModeShared) else {
                throw SmashiesMetalError.bufferAllocationFailed
            }

            guard let cmd = queue.makeCommandBuffer(),
                  let enc = cmd.makeComputeCommandEncoder() else {
                memset(secretBuf.contents(), 0, secretBuf.length)
                throw SmashiesMetalError.commandEncodingFailed
            }

            enc.setComputePipelineState(scanPipe)
            enc.setBuffer(cipherBuf, offset: 0, index: 0)
            enc.setBuffer(secretBuf, offset: 0, index: 1)
            enc.setBuffer(outBuf, offset: 0, index: 2)
            enc.setBuffer(flagBuf, offset: 0, index: 3)
            let groups = MTLSize(width: count, height: 1, depth: 1)
            let tgSize = MTLSize(width: 256, height: 1, depth: 1)
            enc.dispatchThreadgroups(groups, threadsPerThreadgroup: tgSize)
            enc.endEncoding()
            cmd.commit()
            cmd.waitUntilCompleted()

            // Zeroize viewing secret buffer immediately.
            memset(secretBuf.contents(), 0, secretBuf.length)

            if let err = cmd.error {
                throw SmashiesMetalError.commandBufferFailed(err.localizedDescription)
            }
            let invalid = flagBuf.contents().load(as: UInt32.self)
            guard invalid == 0 else {
                memset(outBuf.contents(), 0, outBuf.length)
                throw SmashiesMetalError.invalidDimensions("Noncanonical ring word in ciphertext batch")
            }

            let gpuMs = max(0, (cmd.gpuEndTime - cmd.gpuStartTime) * 1_000.0)
            let outRaw = outBuf.contents()
            var messages = [Data]()
            messages.reserveCapacity(count)
            for i in 0..<count {
                messages.append(Data(bytes: outRaw.advanced(by: i * 32), count: 32))
            }
            memset(outRaw, 0, outBuf.length)
            return StealthScanBatchResult(candidateMessages: messages, usedGPU: true, gpuKernelMs: gpuMs)
        }
        #endif

        // Validate canonical residues on CPU fallback.
        let canonicalOK = packedCiphertexts.withUnsafeBytes { raw -> Bool in
            let words = raw.bindMemory(to: UInt32.self)
            for i in 0..<count {
                let base = i * 772
                for j in 0..<768 {
                    if UInt32(littleEndian: words[base + j]) >= PLSArithmetic.pLS {
                        return false
                    }
                }
            }
            return true
        }
        guard canonicalOK else {
            throw SmashiesMetalError.invalidDimensions("Noncanonical ring word in ciphertext batch")
        }

        // Bit-identical CPU fallback using partial NTT.
        let s0Hat = PLSArithmetic.ntt(Array(secret512[0..<256]))
        let s1Hat = PLSArithmetic.ntt(Array(secret512[256..<512]))
        let edge = PLSArithmetic.pLS >> 2
        let upper = PLSArithmetic.pLS - edge
        var messages = [Data]()
        messages.reserveCapacity(count)

        packedCiphertexts.withUnsafeBytes { raw in
            let words = raw.bindMemory(to: UInt32.self)
            var u0 = [UInt32](repeating: 0, count: 256)
            var u1 = [UInt32](repeating: 0, count: 256)
            for idx in 0..<count {
                let base = idx * 772
                for k in 0..<256 {
                    u0[k] = UInt32(littleEndian: words[base + k])
                    u1[k] = UInt32(littleEndian: words[base + 256 + k])
                }
                let p0 = PLSArithmetic.ringProduct(s0Hat, PLSArithmetic.ntt(u0))
                let p1 = PLSArithmetic.ringProduct(s1Hat, PLSArithmetic.ntt(u1))
                var sumHat = [UInt32](repeating: 0, count: 256)
                for k in 0..<256 {
                    sumHat[k] = PLSArithmetic.add(p0[k], p1[k])
                }
                let phase = PLSArithmetic.ntt(sumHat, inverse: true)
                var msg = [UInt8](repeating: 0, count: 32)
                for k in 0..<256 {
                    let vk = UInt32(littleEndian: words[base + 512 + k])
                    let diff = PLSArithmetic.sub(vk, phase[k])
                    if diff > edge && diff < upper {
                        msg[k >> 3] |= UInt8(1 << (k & 7))
                    }
                }
                messages.append(Data(msg))
            }
        }
        return StealthScanBatchResult(candidateMessages: messages, usedGPU: false, gpuKernelMs: 0)
    }

    // On Apple targets each UInt128 occupies four consecutive little-endian
    // words. Keep the mask and the entire public schedule on both backends.
    @available(iOS 18, macOS 15, *)
    func fold(rows: [UInt128], weights: [Int32], scheduled: Int) throws -> ([Int16], Bool) {
        guard rows.count == C.spliffM, (0...C.spliffK).contains(scheduled),
              weights.count == C.spliffK * C.spliffTau,
              weights.allSatisfy({ $0.magnitude <= C.alphaMax }) else {
            throw SmashiesMetalError.invalidDimensions("fold inputs")
        }
        let count = rows.count * C.spliffTau
        #if canImport(Metal)
        if let dev = device, let queue = commandQueue, let pipe = foldPipeline {
            guard let src = rows.withUnsafeBytes({
                dev.makeBuffer(bytes: $0.baseAddress!, length: $0.count, options: .storageModeShared)
            }), let alpha = weights.withUnsafeBytes({
                dev.makeBuffer(bytes: $0.baseAddress!, length: $0.count, options: .storageModeShared)
            }), let dst = dev.makeBuffer(length: count * MemoryLayout<Int16>.stride, options: .storageModeShared) else {
                throw SmashiesMetalError.bufferAllocationFailed
            }
            defer {
                memset(src.contents(), 0, src.length)
                memset(dst.contents(), 0, dst.length)
            }
            guard let cmd = queue.makeCommandBuffer(), let enc = cmd.makeComputeCommandEncoder() else {
                throw SmashiesMetalError.commandEncodingFailed
            }
            var columns = UInt32(scheduled)
            enc.setComputePipelineState(pipe)
            enc.setBuffer(src, offset: 0, index: 0)
            enc.setBuffer(alpha, offset: 0, index: 1)
            enc.setBuffer(dst, offset: 0, index: 2)
            enc.setBytes(&columns, length: MemoryLayout<UInt32>.size, index: 3)
            enc.dispatchThreads(MTLSize(width: rows.count, height: 1, depth: 1),
                                threadsPerThreadgroup: MTLSize(width: pipe.threadExecutionWidth, height: 1, depth: 1))
            enc.endEncoding()
            cmd.commit()
            cmd.waitUntilCompleted()
            if let error = cmd.error { throw SmashiesMetalError.commandBufferFailed(error.localizedDescription) }
            let ptr = dst.contents().bindMemory(to: Int16.self, capacity: count)
            return (Array(UnsafeBufferPointer(start: ptr, count: count)), true)
        }
        #endif
        var z = [Int16](repeating: 0, count: count)
        for (row, bits) in rows.enumerated() {
            for col in 0..<scheduled {
                let mask = -Int16((bits >> col) & 1)
                for i in 0..<C.spliffTau {
                    z[row * C.spliffTau + i] &+= Int16(weights[C.spliffTau * col + i]) & mask
                }
            }
        }
        return (z, false)
    }

    // MARK: - 3. EpochPIR inner products & fused 1568 x 256 batch

    public func epochPirInnerProducts(rows: [Int32], vector: [Int32]) throws -> ([UInt32], Bool) {
        guard vector.count == 256 && rows.count > 0 && rows.count % 256 == 0 else {
            throw SmashiesMetalError.invalidDimensions("Expected rowCount * 256 matrix and 256-entry vector")
        }
        try Self.validateSignedPLS(rows, label: "epochPirInnerProducts.rows")
        try Self.validateSignedPLS(vector, label: "epochPirInnerProducts.vector")
        let rowCount = rows.count / 256

        #if canImport(Metal)
        if let dev = device,
           let queue = commandQueue,
           let pipe = epochInnerPipeline {
            var countU32 = UInt32(rowCount)
            guard let rowBuf = rows.withUnsafeBytes({
                dev.makeBuffer(bytes: $0.baseAddress!, length: $0.count, options: .storageModeShared)
            }),
                  let vecBuf = vector.withUnsafeBytes({
                      dev.makeBuffer(bytes: $0.baseAddress!, length: $0.count, options: .storageModeShared)
                  }),
                  let dstBuf = dev.makeBuffer(length: rowCount * MemoryLayout<UInt32>.stride, options: .storageModeShared) else {
                throw SmashiesMetalError.bufferAllocationFailed
            }

            guard let cmd = queue.makeCommandBuffer(),
                  let enc = cmd.makeComputeCommandEncoder() else {
                throw SmashiesMetalError.commandEncodingFailed
            }
            enc.setComputePipelineState(pipe)
            enc.setBuffer(rowBuf, offset: 0, index: 0)
            enc.setBuffer(vecBuf, offset: 0, index: 1)
            enc.setBuffer(dstBuf, offset: 0, index: 2)
            enc.setBytes(&countU32, length: MemoryLayout<UInt32>.stride, index: 3)
            let grid = MTLSize(width: rowCount, height: 1, depth: 1)
            let tg = MTLSize(width: min(64, min(rowCount, pipe.maxTotalThreadsPerThreadgroup)), height: 1, depth: 1)
            enc.dispatchThreads(grid, threadsPerThreadgroup: tg)
            enc.endEncoding()
            cmd.commit()
            cmd.waitUntilCompleted()
            if let err = cmd.error {
                throw SmashiesMetalError.commandBufferFailed(err.localizedDescription)
            }
            let ptr = dstBuf.contents().bindMemory(to: UInt32.self, capacity: rowCount)
            return (Array(UnsafeBufferPointer(start: ptr, count: rowCount)), true)
        }
        #endif

        return (PLSArithmetic.epochInnerCPU(rows: rows, vector: vector), false)
    }

    public func epochPirBatch(
        dbRows: [Int32],
        uMatrix: [Int32],
        vAtRot: [UInt32],
        query: [Int32],
        zWeights: [Int32],
        onBuffersLive: () -> Void = {}
    ) throws -> EpochPirBatchResult {
        guard query.count == 256, zWeights.count == 256 else {
            throw SmashiesMetalError.invalidDimensions("Expected 256-entry query and zWeights")
        }
        let rowCount = vAtRot.count
        guard rowCount > 0, dbRows.count == rowCount * 256, uMatrix.count == rowCount * 256 else {
            throw SmashiesMetalError.invalidDimensions("Mismatched EpochPIR matrix dimensions")
        }
        try Self.validateSignedPLS(dbRows, label: "epochPirBatch.dbRows")
        try Self.validateSignedPLS(uMatrix, label: "epochPirBatch.uMatrix")
        try Self.validateUnsignedPLS(vAtRot, label: "epochPirBatch.vAtRot")
        try Self.validateSignedPLS(query, label: "epochPirBatch.query")
        try Self.validateSignedPLS(zWeights, label: "epochPirBatch.zWeights")

        #if canImport(Metal)
        if let dev = device,
           let queue = commandQueue,
           let pipe = epochBatchPipeline {
            var countU32 = UInt32(rowCount)
            guard let dbBuf = dbRows.withUnsafeBytes({
                dev.makeBuffer(bytes: $0.baseAddress!, length: $0.count, options: .storageModeShared)
            }),
                  let uBuf = uMatrix.withUnsafeBytes({
                      dev.makeBuffer(bytes: $0.baseAddress!, length: $0.count, options: .storageModeShared)
                  }),
                  let vBuf = vAtRot.withUnsafeBytes({
                      dev.makeBuffer(bytes: $0.baseAddress!, length: $0.count, options: .storageModeShared)
                  }),
                  let qBuf = query.withUnsafeBytes({
                      dev.makeBuffer(bytes: $0.baseAddress!, length: $0.count, options: .storageModeShared)
                  }),
                  let zBuf = zWeights.withUnsafeBytes({
                      dev.makeBuffer(bytes: $0.baseAddress!, length: $0.count, options: .storageModeShared)
                  }),
                  let decBuf = dev.makeBuffer(length: rowCount * MemoryLayout<UInt32>.stride, options: .storageModeShared),
                  let onBuf = dev.makeBuffer(length: rowCount * MemoryLayout<UInt32>.stride, options: .storageModeShared),
                  let hintBuf = dev.makeBuffer(length: rowCount * MemoryLayout<UInt32>.stride, options: .storageModeShared) else {
                throw SmashiesMetalError.bufferAllocationFailed
            }

            guard let cmd = queue.makeCommandBuffer(),
                  let enc = cmd.makeComputeCommandEncoder() else {
                memset(zBuf.contents(), 0, zBuf.length)
                throw SmashiesMetalError.commandEncodingFailed
            }
            enc.setComputePipelineState(pipe)
            enc.setBuffer(dbBuf, offset: 0, index: 0)
            enc.setBuffer(uBuf, offset: 0, index: 1)
            enc.setBuffer(vBuf, offset: 0, index: 2)
            enc.setBuffer(qBuf, offset: 0, index: 3)
            enc.setBuffer(zBuf, offset: 0, index: 4)
            enc.setBuffer(decBuf, offset: 0, index: 5)
            enc.setBuffer(onBuf, offset: 0, index: 6)
            enc.setBuffer(hintBuf, offset: 0, index: 7)
            enc.setBytes(&countU32, length: MemoryLayout<UInt32>.stride, index: 8)
            let grid = MTLSize(width: rowCount, height: 1, depth: 1)
            let tg = MTLSize(width: min(64, min(rowCount, pipe.maxTotalThreadsPerThreadgroup)), height: 1, depth: 1)
            enc.dispatchThreads(grid, threadsPerThreadgroup: tg)
            enc.endEncoding()
            cmd.commit()
            cmd.waitUntilCompleted()
            // Sample before erasing the query and releasing any dispatch buffers.
            withExtendedLifetime((dbBuf, uBuf, vBuf, qBuf, zBuf, decBuf, onBuf, hintBuf)) {
                onBuffersLive()
            }

            memset(zBuf.contents(), 0, zBuf.length)

            if let err = cmd.error {
                throw SmashiesMetalError.commandBufferFailed(err.localizedDescription)
            }

            let gpuMs = max(0, (cmd.gpuEndTime - cmd.gpuStartTime) * 1_000.0)
            let decPtr = decBuf.contents().bindMemory(to: UInt32.self, capacity: rowCount)
            let onPtr = onBuf.contents().bindMemory(to: UInt32.self, capacity: rowCount)
            let hintPtr = hintBuf.contents().bindMemory(to: UInt32.self, capacity: rowCount)
            return EpochPirBatchResult(
                decodedWords: Array(UnsafeBufferPointer(start: decPtr, count: rowCount)),
                onlineProducts: Array(UnsafeBufferPointer(start: onPtr, count: rowCount)),
                hintProducts: Array(UnsafeBufferPointer(start: hintPtr, count: rowCount)),
                usedGPU: true,
                gpuKernelMs: gpuMs
            )
        }
        #endif

        // Bit-identical CPU fallback.
        let online = PLSArithmetic.epochInnerCPU(rows: dbRows, vector: query)
        let hint = PLSArithmetic.epochInnerCPU(rows: uMatrix, vector: zWeights)
        var decoded = [UInt32](repeating: 0, count: rowCount)
        for j in 0..<rowCount {
            let phase = PLSArithmetic.add(PLSArithmetic.sub(online[j], vAtRot[j]), hint[j])
            let shifted = UInt32((UInt64(phase) &+ UInt64(PLSArithmetic.pirRadius)) % PLSArithmetic.pLS64)
            decoded[j] = shifted / PLSArithmetic.pirDelta
        }
        withExtendedLifetime((dbRows, uMatrix, vAtRot, query, zWeights)) {
            onBuffersLive()
        }
        return EpochPirBatchResult(
            decodedWords: decoded,
            onlineProducts: online,
            hintProducts: hint,
            usedGPU: false,
            gpuKernelMs: 0
        )
    }

    // MARK: - 4. Direct lazy-4 arithmetic verification kernel

    public func runArithmeticCheck(triples: [(UInt32, UInt32, UInt32)]) throws -> ([(UInt32, UInt32)], Bool) {
        guard !triples.isEmpty else { return ([], false) }
        let count = triples.count

        #if canImport(Metal)
        if let dev = device,
           let queue = commandQueue,
           let pipe = arithmeticCheckPipeline {
            var flat = [UInt32]()
            flat.reserveCapacity(count * 3)
            for (a, b, r) in triples {
                flat.append(a)
                flat.append(b)
                flat.append(r)
            }
            var countU32 = UInt32(count)
            guard let inBuf = flat.withUnsafeBytes({
                dev.makeBuffer(bytes: $0.baseAddress!, length: $0.count, options: .storageModeShared)
            }),
                  let outBuf = dev.makeBuffer(length: count * 2 * MemoryLayout<UInt32>.stride, options: .storageModeShared) else {
                throw SmashiesMetalError.bufferAllocationFailed
            }
            guard let cmd = queue.makeCommandBuffer(),
                  let enc = cmd.makeComputeCommandEncoder() else {
                throw SmashiesMetalError.commandEncodingFailed
            }
            enc.setComputePipelineState(pipe)
            enc.setBuffer(inBuf, offset: 0, index: 0)
            enc.setBuffer(outBuf, offset: 0, index: 1)
            enc.setBytes(&countU32, length: MemoryLayout<UInt32>.stride, index: 2)
            let grid = MTLSize(width: count, height: 1, depth: 1)
            let tg = MTLSize(width: min(64, min(count, pipe.maxTotalThreadsPerThreadgroup)), height: 1, depth: 1)
            enc.dispatchThreads(grid, threadsPerThreadgroup: tg)
            enc.endEncoding()
            cmd.commit()
            cmd.waitUntilCompleted()
            if let err = cmd.error {
                throw SmashiesMetalError.commandBufferFailed(err.localizedDescription)
            }
            let ptr = outBuf.contents().bindMemory(to: UInt32.self, capacity: count * 2)
            var results = [(UInt32, UInt32)]()
            results.reserveCapacity(count)
            for i in 0..<count {
                results.append((ptr[i * 2], ptr[i * 2 + 1]))
            }
            return (results, true)
        }
        #endif

        let cpu = triples.map { (a, b, reps) -> (UInt32, UInt32) in
            let prod = PLSArithmetic.mul(a, b)
            let sum = UInt32((UInt64(prod) &* UInt64(reps)) % PLSArithmetic.pLS64)
            return (prod, sum)
        }
        return (cpu, false)
    }
}
