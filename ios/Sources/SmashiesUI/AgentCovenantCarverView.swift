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
    @State private var selection: UUID?
    @State private var amount = ""
    @State private var limit = ""
    @State private var window = "1200"
    @State private var confidence = 50.0
    @State private var mask = Covenant.defaultAgentActionMask

    var body: some View {
        Text("Agents").font(.largeTitle.bold())
        ForEach(store.notes.filter(\.isCollaredAgent)) { note in
            CollaredActions(note: note)
        }
        MineralCard(accent: Obsidian.violet) {
            HStack {
                Text("Carve a bank").font(.title2.bold())
                Spacer()
                Text("COV1").tagStyle(Obsidian.violet)
            }
            DragonBankView(collared: true).frame(height: 176)
            let banks = store.liquidBanks
            BankPicker(notes: banks, selection: $selection)
            if let note = banks.first(where: { $0.id == selection }) ?? banks.first {
                BankAmount(title: "Carve", note: note, text: $amount)
                Field(title: "Spend cap · \(note.asset.symbol)", text: $limit, hint: "Match carved amount")
                Field(title: "Valid for · Slots", text: $window)
                Reading("Max oracle confidence", "\(Int(confidence)) bps")
                Slider(value: $confidence, in: 1...500, step: 1) { Text("Max oracle confidence") }
                Divider()
                Text("Allowed venues").font(.headline)
                ForEach(Permission.actions) { action in
                    Toggle(
                        "\(action.title) · \(action.id)",
                        isOn: Binding(
                            get: { mask & action.bit != 0 },
                            set: { mask = $0 ? mask | action.bit : mask & ~action.bit }))
                }
                Label("ACT_SHIELD_WITHDRAW · Locked", systemImage: "lock.fill").tagStyle(Obsidian.red)
                let units = note.units(amount) ?? 0
                let cap = limit.isEmpty ? units : TokenAmount.parse(limit, decimals: note.asset.decimals) ?? 0
                let slots = UInt64(window) ?? 0
                if cap < units { Text("The cap must cover the full carved bank.").detailStyle() }
                SmashButton(
                    title: "Forge Collared Agent Bank", color: Obsidian.violet, source: note,
                    icon: "lock.fill"
                ) {
                    let (result, _) = try await store.collarAgentBank(
                        noteId: note.id, carveAmount: units,
                        maxSpendCap: cap, windowSlots: slots, maxConfBps: UInt32(confidence),
                        actionMask: mask & ~Covenant.withdrawActionBit)
                    return result
                }.disabled(mask == 0 || slots == 0 || units == 0 || cap < units)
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
                        Text("COV1 · #\(note.leafIndex)").tagStyle(Obsidian.violet)
                        Text(store.masked(note.formattedAmount)).font(.headline.monospaced())
                    }
                }
                Reading("Max spend", store.masked(note.asset.amount(spec.maxSpendValue)))
                Reading("Slots", "\(spec.minSlot) – \(spec.maxSlot)")
                Reading("Confidence", "\(spec.maxConfBps) bps")
                Text(
                    Permission.actions.filter { spec.allowedActionMask & $0.bit != 0 }.map(\.title)
                        .joined(separator: " · ")
                ).detailStyle()
                if spec.isWithdrawalDisabled {
                    Label("Withdrawal slot sealed", systemImage: "lock.fill").tagStyle(Obsidian.red)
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
