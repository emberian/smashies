// SPDX-License-Identifier: AGPL-3.0-only
import Foundation
import XCTest

extension XCTestCase {
    /// Darwin reports the footprint of the entire process. On the macOS
    /// command line, run each extension workload in its own XCTest process
    /// so previous desktop benchmarks cannot contribute retained buffers.
    func measureInFreshProcess(_ function: String = #function) throws -> Bool {
        #if os(macOS)
        let runner = URL(fileURLWithPath: CommandLine.arguments[0])
        let method = function.prefix { $0 != "(" }
        let test = "\(String(reflecting: type(of: self)))/\(method)"
        let env = ProcessInfo.processInfo.environment
        guard runner.lastPathComponent == "xctest", env["SMASHIES_FOOTPRINT_CHILD"] == nil,
            !CommandLine.arguments.contains(test) else {
            return false
        }
        let process = Process()
        process.environment = env.merging(["SMASHIES_FOOTPRINT_CHILD": test]) { _, value in value }
        process.executableURL = runner
        process.arguments = ["-XCTest", test, Bundle(for: type(of: self)).bundlePath]
        let output = Pipe()
        process.standardOutput = output
        process.standardError = output
        try process.run()
        let log = String(decoding: output.fileHandleForReading.readDataToEndOfFile(), as: UTF8.self)
        process.waitUntilExit()
        XCTAssertEqual(process.terminationStatus, 0, log)
        let readings = log.split(separator: "\n").filter { $0.hasPrefix("[METRIC]") }
        XCTAssertFalse(readings.isEmpty, "Missing footprint measurement for \(test)\n\(log)")
        for reading in readings { print(reading) }
        return true
        #else
        return false
        #endif
    }
}
