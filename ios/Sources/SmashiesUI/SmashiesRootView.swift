// SPDX-License-Identifier: AGPL-3.0-only
import SmashiesCore
import SmashiesMetal
import SwiftUI

@available(iOS 17.4, macOS 14, *)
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
        Group {
            if #available(iOS 18, macOS 15, *) {
                WalletShell(engine: engine, vault: vault)
            } else {
                LegacyVault(vault: vault)
            }
        }
        .tint(Obsidian.lime).preferredColorScheme(.dark)
        #if os(macOS)
        .frame(minWidth: 390, minHeight: 580)
        #endif
    }
}

@available(iOS 18, macOS 15, *)
struct WalletShell: View {
    enum Tab { case vault, trade, browser, agents }
    @StateObject private var store: SmashiesWalletStore
    @StateObject private var flow: WalletFlow
    @StateObject private var browser = BrowserSession()
    @Environment(\.scenePhase) private var scenePhase
    @State private var selected: Tab

    init(engine: SmashiesMetalEngine, vault: SecureEnclaveVault, tab: Tab = .vault, showPerps: Bool = false) {
        _store = StateObject(wrappedValue: SmashiesWalletStore(engine: engine, enclave: vault))
        _selected = State(initialValue: tab)
        _flow = StateObject(wrappedValue: WalletFlow(showPerps: showPerps))
    }

    var body: some View {
        TabView(selection: $selected) {
            page { BankVault() }
                .tabItem { Label("Vault", systemImage: "shield.lefthalf.filled") }.tag(Tab.vault)
            page { DarkVenuesTradeView() }
                .tabItem { Label("Trade", systemImage: "arrow.left.arrow.right") }.tag(Tab.trade)
            #if canImport(WebKit)
            DAppBrowserView()
                .tabItem { Label("Browser", systemImage: "globe") }.tag(Tab.browser)
            #endif
            page { AgentCarver() }
                .tabItem { Label("Activity", systemImage: "clock.arrow.circlepath") }.tag(Tab.agents)
        }
        .disabled(flow.show != nil)
        .sheet(isPresented: Binding(get: { flow.drawer != nil }, set: { if !$0 { flow.finish() } })) {
            ZStack {
                NavigationStack {
                    Desk { drawer }
                        .toolbar {
                            ToolbarItem(placement: .confirmationAction) {
                                Button("Close") { flow.finish() }
                            }
                        }
                        #if os(iOS)
                    .navigationBarTitleDisplayMode(.inline)
                        #endif
                }
                .disabled(flow.show != nil)
                .accessibilityHidden(flow.show != nil)
                if let show = flow.show { SmashTheaterOverlay(show: show) }
            }
            .presentationBackground(Obsidian.void)
            .interactiveDismissDisabled(flow.show != nil || store.busyMessage != nil)
            #if os(macOS)
            .frame(minWidth: 400, minHeight: 590)
            #endif
        }
        .onChange(of: selected == .browser && scenePhase == .active, initial: true) { _, active in
            browser.visible = active
            if !active { browser.cancel() }
        }
        .onOpenURL { browser.cancel(); flow.receive($0) }
        .environmentObject(browser)
        .environmentObject(flow).environmentObject(store)
        .tint(Obsidian.lime).preferredColorScheme(.dark)
    }

    private func page<Content: View>(@ViewBuilder _ content: @escaping () -> Content) -> some View {
        NavigationStack {
            Desk(content: content)
                .toolbar {
                    ToolbarItem(placement: .navigation) {
                        BankMark().frame(width: 34, height: 34)
                    }
                    ToolbarItem(placement: .principal) {
                        HStack(spacing: 8) {
                            Text("Smashies").font(.title3.bold()).tracking(-0.7)
                            Text(store.relayEndpoint.isEmpty ? "SANDBOX" : "SANDBOX · RELAY").tagStyle(
                                Obsidian.gold)
                        }
                    }
                    ToolbarItem(placement: .primaryAction) {
                        Button("Network and diagnostics", systemImage: "gearshape") {
                            flow.drawer = .diagnostics
                        }.labelStyle(.iconOnly).foregroundStyle(.white)
                    }
                }
                #if os(iOS)
            .navigationBarTitleDisplayMode(.inline)
            .toolbarBackground(Obsidian.void, for: .navigationBar, .tabBar)
            .toolbarBackground(.visible, for: .navigationBar, .tabBar)
                #endif
        }
    }

    @ViewBuilder private var drawer: some View {
        switch flow.drawer {
        case .inspect(let note): BankInspector(note: note)
        case .deposit: DepositForm()
        case .send(let id, let address): SpendForm(bank: store.notes.first { $0.id == id }, address: address)
        case .withdraw(let id): SpendForm(bank: store.notes.first { $0.id == id }, withdrawal: true)
        case .receive(let url): ReceiveDrop(url: url).id(url)
        case .swap(let id): SwapForm(bank: store.notes.first { $0.id == id })
        case .browserApproval: BrowserApproval()
        case .grant(let site): GrantForm(site: site)
        case .perps: PerpDesk()
        case .position: OpenPerpForm()
        case .diagnostics: NetworkDiagnosticsSheet()
        case .theater, nil: EmptyView()
        }
    }
}

public struct BankMark: View {
    public init() {}
    public var body: some View {
        Canvas { context, size in
            context.scaleBy(x: size.width / 40, y: size.height / 40)
            func face(_ points: [(Int, Int)], _ color: Color) {
                var shape = Path()
                shape.addLines(points.map { CGPoint(x: $0.0, y: $0.1) })
                shape.closeSubpath()
                context.fill(shape, with: .color(color))
            }
            face(
                [
                    (2, 15), (7, 10), (12, 10), (12, 5), (19, 9), (28, 9), (34, 15), (34, 18), (39, 18), (39, 28),
                    (33, 28), (29, 32), (29, 36), (23, 36), (23, 32), (13, 32), (13, 36), (7, 36), (7, 30), (2, 25),
                ], Obsidian.lime)
            face([(23, 9), (16, 20), (22, 20), (17, 32), (29, 17), (23, 17), (29, 9)], Obsidian.void)
            face([(29, 20), (32, 20), (32, 23), (29, 23)], Obsidian.void)
        }.accessibilityHidden(true)
    }
}
