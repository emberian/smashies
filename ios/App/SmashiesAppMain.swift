// SPDX-License-Identifier: AGPL-3.0-only
import SmashiesCore
import SmashiesMetal
import SmashiesUI
import SwiftUI

@main
struct SmashiesHostApp: App {
    private let engine = SmashiesMetalEngine(preferGPU: true)
    private let vault = SecureEnclaveVault.makeDefault(preferHardwareEnclave: true)

    var body: some Scene {
        WindowGroup {
            // The root routes links and files into the same vault as pasted drops.
            SmashiesRootView(engine: engine, vault: vault)
        }
    }
}
