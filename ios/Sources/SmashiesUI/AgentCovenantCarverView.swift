// SPDX-License-Identifier: AGPL-3.0-only
import SmashiesCore
import SmashiesMetal
import SwiftUI

@available(iOS 17.4, macOS 14, *)
public struct AgentCovenantCarverView: View {
    let vault: SecureEnclaveVault
    public init(vault: SecureEnclaveVault) { self.vault = vault }

    public var body: some View {
        if #available(iOS 18, macOS 15, *) {
            WalletShell(engine: SmashiesMetalEngine(), vault: vault, tab: .agents)
        } else {
            LegacyVault(vault: vault)
        }
    }
}

private struct Permission: Identifiable {
    let id: UInt8
    let title: String
    var bit: UInt32 { 1 << id }
    static let actions = [
        Permission(id: SpliffConstants.actFillOrder, title: "Fill order"),
        Permission(id: SpliffConstants.actAmmSwap, title: "AMM swap"),
        Permission(id: SpliffConstants.actPerpSettle, title: "Perp settle"),
        Permission(id: SpliffConstants.actPropAmm, title: "PropVault"),
        Permission(id: SpliffConstants.actCrossMiniProp, title: "Cross Mini ↔ Prop"),
    ]
}

@available(iOS 18, macOS 15, *)
struct AgentCarver: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    @State private var draft = FundingDraft(asset: .mintB)
    @State private var recursive = false
    @State private var limit = ""
    @State private var window = "1200"
    @State private var confidence = 50.0
    @State private var mask = Covenant.defaultAgentActionMask

    var body: some View {
        Text("Activity").font(.largeTitle.bold())
        let activeOrders = store.orders.filter { !$0.isCancelledOrFilled }
        if !activeOrders.isEmpty {
            MineralCard(accent: Obsidian.gold) {
                HStack {
                    Label("Resting Dark Orders", systemImage: "hourglass").font(.title3.bold())
                    Spacer()
                    Text("\(activeOrders.count)").tagStyle(Obsidian.gold)
                }
                ForEach(activeOrders) { order in
                    HStack {
                        Text("\(order.kind.title) · \(order.sellAsset.symbol)").font(.subheadline.weight(.semibold))
                        Spacer()
                        Text(store.masked(order.sellAsset.amount(order.lockedAmount))).font(.subheadline.monospaced())
                    }
                }
            }
        }
        if !store.smashedShards.isEmpty {
            MineralCard(accent: Obsidian.lime) {
                HStack {
                    Label("Smashed Proofs", systemImage: "bolt.fill").font(.title3.bold())
                    Spacer()
                    Text("\(store.smashedShards.count)").tagStyle(Obsidian.lime)
                }
                ForEach(store.smashedShards.prefix(5)) { shard in
                    VStack(alignment: .leading, spacing: 3) {
                        HStack {
                            Text(shard.actionName).font(.subheadline.weight(.semibold))
                            Spacer()
                            Text(String(format: "%.1f ms", shard.proveMs)).font(.caption.monospaced()).foregroundStyle(Obsidian.lime)
                        }
                        Text("nf \(shard.burnedNullifierHex.prefix(16))… · \(shard.packetCount) pkts")
                            .detailStyle()
                    }
                }
            }
        }
        GrantPanel()
        ForEach(store.notes.filter(\.isCollaredAgent)) { note in
            CollaredActions(note: note)
        }
        MineralCard(accent: Obsidian.violet) {
            HStack {
                Text("Spend-Limited Bank").font(.title2.bold())
                Spacer()
                Text("Spending Rule").tagStyle(Obsidian.violet)
            }
            DragonBankView(collared: true).frame(height: 176)
            AmountEntry(title: "Carve", draft: $draft)
            Group {
                Toggle("Recursive Allowance", isOn: $recursive)
                if recursive { Text("Each swap keeps change collared. The cap applies per swap.").detailStyle() }
                Field(title: "Spend cap · \(draft.asset.symbol)", text: $limit, hint: "Match carved amount")
                Field(title: "Valid for · Slots", text: $window)
                Reading("Max oracle confidence", "\(Int(confidence)) bps")
                Slider(value: $confidence, in: 1...500, step: 1) { Text("Max oracle confidence") }
                Divider()
                Text("Allowed venues").font(.headline)
                ForEach(Permission.actions) { action in
                    Toggle(
                        action.title,
                        isOn: Binding(
                            get: { mask & action.bit != 0 },
                            set: { mask = $0 ? mask | action.bit : mask & ~action.bit }))
                }
                Label("Withdrawals locked", systemImage: "lock.fill").tagStyle(Obsidian.red)
                let units = draft.units(store)
                let cap = limit.isEmpty ? units : TokenAmount.parse(limit, decimals: draft.asset.decimals) ?? 0
                let slots = UInt64(window) ?? 0
                if !recursive && cap < units { Text("The cap must cover the full carved bank.").detailStyle() }
                SmashButton(
                    title: "Forge Spend-Limited Bank", color: Obsidian.violet,
                    icon: "lock.fill"
                ) {
                    let (result, _) = try await store.collarAgentBank(
                        asset: draft.asset, preferredNoteId: draft.preferred, carveAmount: units,
                        maxSpendCap: cap, windowSlots: slots, maxConfBps: UInt32(confidence),
                        actionMask: mask | (recursive ? Covenant.recursiveChangeFlag : 0))
                    return result
                }.disabled(mask == 0 || slots == 0 || units == 0 || cap == 0 || (!recursive && cap < units))
            }
        }.tint(Obsidian.violet)
    }
}

@available(iOS 18, macOS 15, *)
struct CollaredActions: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    let note: DragonNote

    var body: some View {
        if let spec = note.covenant {
            MineralCard(accent: Obsidian.violet) {
                HStack {
                    DragonBankView(collared: true, animated: false, stage: false).frame(width: 110, height: 88)
                    VStack(alignment: .leading) {
                        Text("Collared Bank · #\(note.leafIndex)").tagStyle(Obsidian.violet)
                        Text(store.masked(note.formattedAmount)).font(.headline.monospaced())
                    }
                }
                if spec.recursiveChange { Text("Recursive Allowance").tagStyle(Obsidian.violet) }
                Reading("Max spend", store.masked(note.asset.amount(spec.maxSpendValue)))
                Reading("Slots", "\(spec.minSlot) – \(spec.maxSlot)")
                Reading("Confidence", "\(spec.maxConfBps) bps")
                Text(
                    Permission.actions.filter { spec.allowedActionMask & $0.bit != 0 }.map(\.title)
                        .joined(separator: " · ")
                ).detailStyle()
                if spec.isWithdrawalDisabled {
                    Label("Withdrawals locked", systemImage: "lock.fill").tagStyle(Obsidian.red)
                }
                SmashButton(title: "Execute Allowed Dark Swap", color: Obsidian.violet, source: note) {
                    try await store.executeWithCollaredBank(noteId: note.id, attemptIllegalWithdraw: false)
                }
                SmashButton(
                    title: "Attempt Forbidden Withdrawal", color: Obsidian.red, source: note,
                    icon: "lock.fill"
                ) {
                    try await store.executeWithCollaredBank(noteId: note.id, attemptIllegalWithdraw: true)
                }
                DisclosureGroup("Share capability") {
                    ShareDrop(payload: .agentCovenant(spec: spec, boundOwnerPk: note.ownerPk))
                }
            }
        }
    }
}

@available(iOS 18, macOS 15, *)
private struct GrantPanel: View {
    @EnvironmentObject private var browser: BrowserSession
    @EnvironmentObject private var flow: WalletFlow
    var body: some View {
        MineralCard(accent: Obsidian.violet) {
            Label("Browser Session Allowance", systemImage: "bolt.shield.fill").font(.title2.bold())
            if let grant = browser.grant {
                GrantStatus(grant: grant)
                Button("Revoke allowance", role: .destructive) { browser.revoke() }
            } else {
                Text("Set a spending limit for one site. The allowance ends when it expires or the wallet closes.")
                    .detailStyle()
            }
            let site = browser.origin ?? .studio
            Button("Set Session Allowance") { flow.drawer = .grant(site) }
                .buttonStyle(GlazeButton(color: Obsidian.violet))
            Text(site.id).detailStyle()
            if site != .studio {
                Button("Use offline Studio") { flow.drawer = .grant(.studio) }
            }
            ForEach(browser.connections.sorted { $0.id < $1.id }) { connected in
                HStack {
                    Text(connected.id).font(.caption.monospaced())
                    Spacer()
                    Button("Disconnect") { browser.disconnect(connected) }
                }
            }
        }
    }
}

@available(iOS 18, macOS 15, *)
private struct GrantStatus: View {
    let grant: SessionGrant
    var body: some View {
        Text(grant.origin.id).font(.subheadline.monospaced()).fixedSize(horizontal: false, vertical: true)
        TimelineView(.periodic(from: .now, by: 1)) { tick in
            if grant.active(for: grant.origin, now: tick.date) {
                Reading("Remaining", "$" + TokenAmount.format(grant.remaining), color: Obsidian.violet)
                Text(grant.expires, style: .timer).font(.caption.monospacedDigit())
            } else {
                Text(grant.remaining == 0 ? "Cap reached" : "Grant expired").detailStyle()
            }
        }
        Text(grant.allowsTransfers ? "Trading and direct transfers" : "Trading only").detailStyle()
    }
}

@available(iOS 18, macOS 15, *)
struct GrantForm: View {
    @EnvironmentObject private var browser: BrowserSession
    @EnvironmentObject private var flow: WalletFlow
    @EnvironmentObject private var store: SmashiesWalletStore
    let site: BrowserOrigin
    @State private var custom = false
    @State private var limit = "100"
    @State private var minutes = 30
    @State private var transfers = false

    var body: some View {
        Text("Bind Agent Session Grant").font(.title.bold())
        MineralCard(accent: Obsidian.violet) {
            Label(site.id, systemImage: "globe").font(.headline).fixedSize(horizontal: false, vertical: true)
            if let grant = browser.grant {
                GrantStatus(grant: grant)
                Button("Revoke grant", role: .destructive) { browser.revoke() }
                Text("Choosing a preset replaces the existing grant.").detailStyle()
            }
            Text("This site can swap, lock orders and open sandbox positions without asking again. Each spend counts toward the total at the current sandbox price, including collateral.")
                .font(.subheadline)
            Label("Withdrawals locked", systemImage: "lock.fill").tagStyle(Obsidian.mint)
            if !store.relayEndpoint.isEmpty { Text("Public proofs will go to your configured relay.").detailStyle() }
            Toggle("Also allow direct transfers", isOn: $transfers).tint(Obsidian.violet)
            if transfers { Text("The site chooses recipients up to the cap.").foregroundStyle(Obsidian.gold) }
            Button("Fast Trading Session · $250 cap · 1 hr") { bind(250_000_000, 60) }
                .buttonStyle(GlazeButton(color: Obsidian.violet))
            Button("Micro-Bot · $50 cap · 1 hr") { bind(50_000_000, 60) }
                .buttonStyle(GlazeButton(color: Obsidian.violet, filled: false))
            DisclosureGroup("Custom Rule", isExpanded: $custom) {
                Field(title: "Total cap · USD", text: $limit)
                Stepper("\(minutes) minutes", value: $minutes, in: 5...240, step: 5)
                let cap = TokenAmount.parse(limit) ?? 0
                Button("Bind custom grant") { bind(cap, minutes) }
                    .buttonStyle(GlazeButton(color: Obsidian.violet)).disabled(cap == 0)
            }
            if browser.connections.contains(site) {
                Button("Disconnect site") { browser.disconnect(site); flow.finish() }
            } else {
                Text("Connect in the browser to activate wallet access.").detailStyle()
            }
        }
    }

    private func bind(_ cap: UInt64, _ minutes: Int) {
        browser.bind(site, cap: cap, duration: TimeInterval(minutes * 60), transfers: transfers)
        flow.finish()
    }
}
