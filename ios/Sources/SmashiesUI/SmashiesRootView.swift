// SPDX-License-Identifier: AGPL-3.0-only
// Unified 4-tab SwiftUI root shell for the native iOS prototype.

#if canImport(SwiftUI)
import SmashiesCore
import SmashiesMetal
import SwiftUI

@available(iOS 17.4, macOS 14.0, *)
public struct SmashiesRootView: View {
    private let engine: SmashiesMetalEngine
    private let vault: SecureEnclaveVault

    public init(
        engine: SmashiesMetalEngine = SmashiesMetalEngine(),
        vault: SecureEnclaveVault = SecureEnclaveVault.makeDefault()
    ) {
        self.engine = engine
        self.vault = vault
    }

    public var body: some View {
        TabView {
            ShieldedVaultView(vault: vault, engine: engine)
                .tabItem {
                    Label("Vault", systemImage: "shield.lefthalf.filled")
                }

            AgentCovenantCarverView(vault: vault)
                .tabItem {
                    Label("Agents", systemImage: "lock.shield")
                }

            PerpLiveActivityView(engine: engine)
                .tabItem {
                    Label("Perps", systemImage: "chart.line.uptrend.xyaxis")
                }

            MetalBenchmarkView(engine: engine)
                .tabItem {
                    Label("Metal", systemImage: "cpu")
                }
        }
    }
}
#endif
