// SPDX-License-Identifier: AGPL-3.0-only
// SwiftUI iOS 17.4+ host application mounting SmashiesRootView and handling `smashies://drop/v1/` URLs.

import SmashiesCore
import SmashiesMetal
import SmashiesUI
import SwiftUI

@main
struct SmashiesHostApp: App {
    private let engine = SmashiesMetalEngine(preferGPU: true)
    private let vault = SecureEnclaveVault.makeDefault(preferHardwareEnclave: true)

    @State private var incomingDrop: SmashdropPayload?
    @State private var incomingError: String?

    var body: some Scene {
        WindowGroup {
            SmashiesRootView(engine: engine, vault: vault)
                .onOpenURL { url in
                    do {
                        incomingDrop = try SmashdropCodec.decodeURL(url)
                        incomingError = nil
                    } catch {
                        incomingDrop = nil
                        incomingError = error.localizedDescription
                    }
                }
                .sheet(
                    isPresented: Binding(
                        get: { incomingDrop != nil || incomingError != nil },
                        set: { shown in
                            if !shown {
                                incomingDrop = nil
                                incomingError = nil
                            }
                        }
                    )
                ) {
                    NavigationStack {
                        VStack(alignment: .leading, spacing: 16) {
                            if let drop = incomingDrop {
                                SmashdropMessageCardView(payload: drop)
                                Text("Verified .smashdrop integrity tag locally on-device.")
                                    .font(.caption)
                                    .foregroundStyle(.secondary)
                            } else if let err = incomingError {
                                Label(err, systemImage: "exclamationmark.triangle.fill")
                                    .foregroundStyle(.red)
                            }
                            Spacer()
                        }
                        .padding()
                        .navigationTitle("Incoming Drop")
                        .toolbar {
                            ToolbarItem(placement: .confirmationAction) {
                                Button("Done") {
                                    incomingDrop = nil
                                    incomingError = nil
                                }
                            }
                        }
                    }
                    .presentationDetents([.medium])
                }
        }
    }
}
