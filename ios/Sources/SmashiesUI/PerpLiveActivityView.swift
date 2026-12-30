// SPDX-License-Identifier: AGPL-3.0-only
import SmashiesCore
import SmashiesMetal
import SwiftUI

@available(iOS 17.4, macOS 14, *)
public struct PerpLiveActivityView: View {
    let engine: SmashiesMetalEngine
    public init(engine: SmashiesMetalEngine) { self.engine = engine }

    public var body: some View {
        if #available(iOS 18, macOS 15, *) {
            WalletShell(engine: engine, vault: .makeDefault(), tab: .trade, showPerps: true)
        } else {
            LegacyVault(vault: .makeDefault())
        }
    }
}

@available(iOS 18, macOS 15, *)
struct PerpDesk: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    @EnvironmentObject private var flow: WalletFlow
    @State private var syncing = false
    @State private var syncStatus = ""

    var body: some View {
        Text("Perps").font(.largeTitle.bold())
        MineralCard(accent: Obsidian.red) {
            MarkControl()
            Text("No public liquidation heatmap").tagStyle(Obsidian.mint)
            Text("Bounded reserve · Zero bad-debt target").tagStyle(Obsidian.gold)
            Button("Open Long / Short", systemImage: "plus") { flow.drawer = .position }
                .buttonStyle(GlazeButton())
        }
        preview
        ForEach(store.perpPositions) { position in
            PositionCard(position: position)
        }
        PerpPool()
        MineralCard {
            Label("Private sync", systemImage: "arrow.triangle.2.circlepath").font(.headline)
            Reading("Rotations", "\(store.pirRotations) / \(SpliffConstants.epochPirRecordCount)")
            Reading("Last sync", String(format: "%.2f ms", store.lastPirLatencyMs))
            Button(syncing ? "Syncing…" : "Blind EpochPIR + 16-Level vPIR Sync") {
                syncing = true
                syncStatus = ""
                Task {
                    defer { syncing = false }
                    do {
                        try await store.runBlindEpochPirSync()
                        syncStatus =
                            store.rpcEndpoint.isEmpty || store.relayEndpoint.isEmpty
                            ? "Local sync verified." : "Network shard verified."
                    } catch { syncStatus = error.localizedDescription }
                }
            }
            .buttonStyle(GlazeButton(filled: false)).disabled(syncing || store.busyMessage != nil)
            if !syncStatus.isEmpty { Text(syncStatus).detailStyle() }
        }
    }

    private var preview: some View {
        let position = store.perpPositions.min { $0.maturitySlot < $1.maturitySlot }
        return MineralCard {
            Text("Dynamic Island · Lock Screen preview").detailStyle()
            HStack(spacing: 9) {
                Image(systemName: "bolt.fill").foregroundStyle(Obsidian.lime)
                Text("SOL-PERP").bold()
                Spacer()
                if let position {
                    let remaining = position.maturitySlot - min(position.maturitySlot, store.currentSlot)
                    Text("\(remaining) slots").foregroundStyle(remaining < 12 ? Obsidian.coral : Obsidian.mint)
                } else {
                    Text("No positions").foregroundStyle(Obsidian.dim)
                }
            }.font(.subheadline.monospaced()).padding(15).background(.black, in: Capsule())
            if let position {
                let evaluation = position.evaluation(markPriceE6: store.markPriceE6)
                Reading("Next maturity", String(position.maturitySlot))
                ProgressView(value: evaluation.healthFraction)
                    .tint(evaluation.maintenanceSatisfied ? Obsidian.mint : Obsidian.red)
            }
        }
    }
}

@available(iOS 18, macOS 15, *)
private struct PositionCard: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    let position: PerpPositionRecord

    var body: some View {
        let health = position.evaluation(markPriceE6: store.markPriceE6)
        let side = position.isLong ? Obsidian.mint : Obsidian.red
        let pnl = (health.pnl < 0 ? "−" : "+") + DragonAsset.mintB.amount(health.pnl.magnitude)
        let expired = store.currentSlot > position.maturitySlot
        MineralCard(accent: side) {
            HStack {
                DragonBankView(glaze: Obsidian.red, animated: false).frame(width: 108, height: 82)
                VStack(alignment: .leading, spacing: 6) {
                    Text(position.isLong ? "LONG" : "SHORT").tagStyle(side)
                    Text(store.masked(pnl)).font(.headline.monospaced()).foregroundStyle(
                        health.pnl < 0 ? Obsidian.red : Obsidian.mint)
                    Text("PnL · Entry $\(TokenAmount.format(position.entryPriceE6))").detailStyle()
                }
            }
            Reading("Equity", store.masked(DragonAsset.mintB.amount(health.equity)))
            Reading("Maintenance", "\(SpliffConstants.perpMmBps) bps")
            Reading("Margin ratio", store.masked("\(health.marginRatioBps) bps"))
            ProgressView(value: health.healthFraction)
                .tint(health.maintenanceSatisfied ? Obsidian.mint : Obsidian.red)
            Text(health.maintenanceSatisfied ? "Above maintenance" : "Below maintenance")
                .tagStyle(health.maintenanceSatisfied ? Obsidian.mint : Obsidian.red)
            Reading(expired ? "Expired" : "Maturity", "Slot \(position.maturitySlot)")
            SmashButton(
                title: "Prove Solvency Heartbeat", color: Obsidian.mint,
                source: store.notes.first { $0.id == position.noteId }, icon: "heart.fill"
            ) {
                try await store.heartbeatPerpPosition(positionId: position.id)
            }.disabled(expired)
            Text(
                "Refresh maturity to the current slot + \(SpliffConstants.perpLeaseSlots). Leverage stays private."
            ).detailStyle()
            SmashButton(title: "Smash & Settle to Cash", color: Obsidian.red) {
                try await store.closePerpPosition(positionId: position.id)
            }
        }
    }
}

@available(iOS 18, macOS 15, *)
struct OpenPerpForm: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    @State private var draft = FundingDraft(asset: .mintB)
    @State private var isLong = true
    @State private var leverage = 3.0
    @State private var gain = ""

    var body: some View {
        let tint = isLong ? Obsidian.mint : Obsidian.red
        Text("Open SOL-PERP").font(.title.bold())
        MineralCard(accent: tint) {
            HStack {
                Button("LONG") { isLong = true }.buttonStyle(GlazeButton(color: Obsidian.mint, filled: isLong))
                Button("SHORT") { isLong = false }.buttonStyle(GlazeButton(color: Obsidian.red, filled: !isLong))
            }
            Group {
                AmountEntry(title: "Collateral", draft: $draft, fixedAsset: true)
                Reading("Leverage", String(format: "%.1f×", leverage), color: tint)
                Slider(value: $leverage, in: 1.5...15, step: 0.5) { Text("Leverage") }.tint(tint)
                let units = draft.units(store)
                let free = store.perpLpTotal - min(store.perpLpTotal, store.perpReservedCap)
                let cap = gain.isEmpty ? min(units, free) : TokenAmount.parse(gain) ?? 0
                Field(title: "Max gain · USDC", text: $gain, hint: "Match collateral")
                Reading("Bounded gain", DragonAsset.mintB.amount(cap), color: Obsidian.gold)
                Reading("Available reserve", DragonAsset.mintB.amount(free))
                SmashButton(title: "Smash Collateral into Perp Bank", color: tint) {
                    try await store.openPerpPosition(
                        preferredNoteId: draft.preferred, isLong: isLong, collateral: units,
                        leverageX: leverage, maxGainCap: cap)
                }.disabled(units == 0 || cap == 0 || cap > free)
            }
        }
    }
}

@available(iOS 18, macOS 15, *)
private struct PerpPool: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    @State private var draft = FundingDraft(asset: .mintB)

    var body: some View {
        MineralCard(accent: Obsidian.gold) {
            Text("Perp LP pool").font(.title3.bold())
            Reading("Total", DragonAsset.mintB.amount(store.perpLpTotal))
            Reading("Reserved cap", DragonAsset.mintB.amount(store.perpReservedCap))
            Group {
                AmountEntry(title: "Liquidity", draft: $draft, fixedAsset: true)
                let units = draft.units(store)
                SmashButton(title: "Provide USDC Liquidity", color: Obsidian.gold) {
                    try await store.providePerpLP(preferredNoteId: draft.preferred, amount: units)
                }.disabled(units == 0)
            }
        }
    }
}

@available(iOS 18, macOS 15, *)
struct PerpLaunch: View {
    @EnvironmentObject private var flow: WalletFlow
    var body: some View {
        Button { flow.drawer = .perps } label: {
            HStack {
                Label("Open Perps Sandbox Desk", systemImage: "chart.line.uptrend.xyaxis")
                Spacer()
                Image(systemName: "chevron.right")
            }.font(.subheadline.weight(.semibold)).padding(13)
                .foregroundStyle(Obsidian.mint).background(Obsidian.mint.opacity(0.08), in: .rect(cornerRadius: 13))
        }.buttonStyle(.plain)
    }
}
