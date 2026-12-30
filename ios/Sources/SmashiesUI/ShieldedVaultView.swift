// SPDX-License-Identifier: AGPL-3.0-only
import SmashiesCore
import SmashiesMetal
import SwiftUI

@available(iOS 17.4, macOS 14, *)
public struct ShieldedVaultView: View {
    private let vault: SecureEnclaveVault
    private let engine: SmashiesMetalEngine

    public init(vault: SecureEnclaveVault, engine: SmashiesMetalEngine = SmashiesMetalEngine()) {
        self.vault = vault
        self.engine = engine
    }

    public var body: some View { SmashiesRootView(engine: engine, vault: vault) }
}

@available(iOS 18, macOS 15, *)
struct BankVault: View {
    @EnvironmentObject private var store: SmashiesWalletStore
    @EnvironmentObject private var flow: WalletFlow
    @State private var featured: UUID?
    @State private var expanded = false

    private var total: String {
        let sol = Decimal(store.balance(for: .mintA)) / 1_000_000_000
        let usdc = Decimal(store.balance(for: .mintB)) / 1_000_000
        let projected = sol * Decimal(store.markPriceE6) / 1_000_000 + usdc
        return projected.formatted(.currency(code: "USD").precision(.fractionLength(2)))
    }

    var body: some View {
        if store.merkleAnchorHex.isEmpty, let error = store.lastError {
            MineralCard(accent: Obsidian.coral) {
                Label("Vault unavailable", systemImage: "lock.fill").foregroundStyle(Obsidian.coral)
                Text(error).detailStyle()
            }
        }
        hero
        HStack(alignment: .top, spacing: 8) {
            action("Forge Bank", "plus", Obsidian.lime, .deposit)
            action("Send", "bolt.fill", Obsidian.gold, .send(nil, nil))
            action("Unshield", "arrow.up.right", Obsidian.mint, .withdraw(nil))
            action("Crack Drop", "envelope.open.fill", Obsidian.violet, .receive(nil))
        }
        let drops = store.pendingCashDrops
        if !drops.isEmpty {
            DisclosureGroup("Pending Cash Drops · \(drops.count)") {
                ForEach(drops, id: \.index) { item in
                    if case let .cashDrop(asset, amount, _, _) = item.payload {
                        MineralCard(accent: asset.glaze) {
                            Reading("Drop #\(item.index)", store.masked(asset.format(amount)))
                            ShareDrop(payload: item.payload)
                        }
                    }
                }
            }
        }
        HStack {
            Text("Dragon banks").font(.title3.bold())
            Text("\(store.notes.count)").tagStyle()
            Spacer()
            Text("Tap for X-ray").detailStyle()
        }
        if store.notes.isEmpty {
            MineralCard {
                Text("Your shelf is empty").font(.headline)
                Button("Forge your first bank") { flow.drawer = .deposit }.buttonStyle(GlazeButton())
            }
        }
        LazyVGrid(columns: [GridItem(.adaptive(minimum: 146), spacing: 12)], spacing: 12) {
            ForEach(store.notes) { note in
                Button {
                    featured = note.id
                    flow.drawer = .inspect(note)
                } label: {
                    VStack(alignment: .leading, spacing: 5) {
                        HStack {
                            Text(
                                store.restingOrder(note) != nil
                                    ? "ORDER" : note.isCollaredAgent ? "Collared" : note.asset.symbol
                            ).tagStyle(store.glaze(for: note))
                            Spacer()
                            Text("#\(note.leafIndex)").font(.caption.monospaced()).foregroundStyle(Obsidian.dim)
                        }
                        DragonBankView(
                            glaze: store.glaze(for: note), collared: note.isCollaredAgent,
                            animated: false, stage: false
                        )
                        .frame(height: 94)
                        Text(store.masked(note.formattedAmount))
                            .font(.subheadline.monospaced().bold()).lineLimit(1).minimumScaleFactor(0.55)
                        Text(note.isCollaredAgent ? "Agent Grant" : note.asset.dragonTitle)
                            .font(.caption2.monospaced()).foregroundStyle(Obsidian.dim)
                    }
                    .padding(12)
                    .background(
                        RadialGradient(
                            colors: [store.glaze(for: note).opacity(0.14), .clear],
                            center: .center, startRadius: 0, endRadius: 105)
                    )
                    .background(Obsidian.card, in: .rect(cornerRadius: 16))
                    .overlay(RoundedRectangle(cornerRadius: 16).strokeBorder(Obsidian.edge))
                }.buttonStyle(.plain)
            }
        }
        MineralCard {
            DisclosureGroup(isExpanded: $expanded) {
                if store.smashedShards.isEmpty { Text("Your proof receipts will appear here.").detailStyle() }
                ForEach(store.smashedShards) { shard in
                    Divider()
                    ShardReceipt(shard: shard)
                }
            } label: {
                Label("Activity · \(store.smashedShards.count)", systemImage: "bolt.horizontal.fill")
                    .font(.headline)
            }
        }
        Text("Sandbox · No funds move on chain.")
            .detailStyle()
    }

    private var hero: some View {
        let bank = store.notes.first { $0.id == featured } ?? store.notes.first
        let accent = bank.map { store.glaze(for: $0) } ?? Obsidian.lime
        return MineralCard(accent: accent) {
            HStack {
                Text("Shielded value · wSOL + USDC").font(.subheadline.weight(.medium)).foregroundStyle(
                    Obsidian.dim)
                Spacer()
                Button(
                    store.hideBalances ? "Show balances" : "Hide balances",
                    systemImage: store.hideBalances ? "eye.slash" : "eye"
                ) {
                    store.hideBalances.toggle()
                }
                .labelStyle(.iconOnly).frame(width: 44, height: 44).foregroundStyle(.white).padding(.vertical, -9)
            }
            Text(store.masked(total))
                .font(.system(size: 40, weight: .semibold, design: .monospaced)).tracking(-2)
                .lineLimit(1).minimumScaleFactor(0.52)
                .contentTransition(.numericText())
            HStack(spacing: 10) {
                ForEach([DragonAsset.mintA, .mintB]) { asset in
                    Text(store.hideBalances ? "••• \(asset.symbol)" : store.formattedBalance(for: asset))
                        .tagStyle(asset.glaze).lineLimit(1).minimumScaleFactor(0.65)
                }
            }
            Button {
                if let bank { flow.drawer = .inspect(bank) } else { flow.drawer = .deposit }
            } label: {
                ZStack(alignment: .bottomLeading) {
                    DiamondGrid().mask(
                        RadialGradient(
                            colors: [.white, .clear], center: .center,
                            startRadius: 40, endRadius: 210))
                    DragonBankView(glaze: accent, collared: bank?.isCollaredAgent ?? false)
                    if let bank {
                        Text("#\(bank.leafIndex) · \(bank.asset.symbol)").font(.caption2.monospaced())
                            .foregroundStyle(accent)
                    }
                }.frame(height: 214).contentShape(Rectangle())
            }.buttonStyle(.plain).accessibilityLabel(bank == nil ? "Forge a bank" : "Inspect featured bank")
        }
    }

    private func action(_ title: String, _ icon: String, _ color: Color, _ drawer: WalletFlow.Drawer) -> some View {
        Button {
            flow.drawer = drawer
        } label: {
            VStack(spacing: 8) {
                Image(systemName: icon).font(.title3.bold()).foregroundStyle(color)
                    .frame(width: 51, height: 48)
                    .background(color.opacity(0.12), in: .rect(cornerRadius: 16))
                    .overlay(RoundedRectangle(cornerRadius: 16).strokeBorder(color.opacity(0.25)))
                Text(title).font(.caption.weight(.semibold)).lineLimit(2).multilineTextAlignment(.center)
            }
            .frame(maxWidth: .infinity)
            .contentShape(Rectangle())
        }.buttonStyle(.plain)
    }
}

@available(iOS 18, macOS 15, *)
struct BankInspector: View {
    @EnvironmentObject private var flow: WalletFlow
    @EnvironmentObject private var store: SmashiesWalletStore
    let note: DragonNote
    @State private var xray = false

    var body: some View {
        MineralCard(accent: store.glaze(for: note)) {
            Toggle("X-ray · Bank #\(note.leafIndex)", isOn: $xray).tint(store.glaze(for: note))
            DragonBankView(glaze: store.glaze(for: note), collared: note.isCollaredAgent, xray: xray).frame(
                height: 210)
            Text(note.asset.dragonTitle).font(.headline)
            Text(store.masked(note.formattedAmount)).font(.title2.monospaced().bold()).foregroundStyle(
                store.glaze(for: note))
            if xray {
                HexReading(label: "Commitment", hex: note.commitmentHex)
                HexReading(label: "Nullifier", hex: note.nullifierHex)
            }
        }
        if let order = store.restingOrder(note) {
            MineralCard(accent: Obsidian.gold) {
                Label("Locked · " + order.kind.title, systemImage: "lock.fill").font(.headline)
                Reading("Min per fill", store.masked(order.sellAsset.opposite.amount(order.minOutAmount)))
                Text("Cross or cancel this bank in Trade → Orders.").detailStyle()
            }
        } else if note.isCollaredAgent {
            CollaredActions(note: note)
        } else if store.liquidBanks.contains(where: { $0.id == note.id }) {
            Button("Smash & Send") { flow.drawer = .send(note.id, nil) }.buttonStyle(GlazeButton())
            HStack {
                Button("Swap") { flow.drawer = .swap(note.id) }
                Button("Unshield") { flow.drawer = .withdraw(note.id) }
            }.buttonStyle(GlazeButton(filled: false))
        } else {
            Text("Open the perps desk or redeem winning shares in Trade.").detailStyle()
        }
    }
}

@available(iOS 18, macOS 15, *)
private struct ShardReceipt: View {
    let shard: SmashedShardRecord
    var body: some View {
        VStack(alignment: .leading, spacing: 7) {
            HStack {
                Image(systemName: "bolt.slash.fill").foregroundStyle(shard.asset.glaze)
                Text(shard.title).font(.subheadline.bold())
                Spacer()
                Text(shard.timestamp, style: .time).foregroundStyle(Obsidian.dim)
            }
            if shard.actionCode != SpliffConstants.actShieldDeposit && !shard.burnedNullifierHex.isEmpty {
                HexReading(label: "Spent bank", hex: shard.burnedNullifierHex).foregroundStyle(Obsidian.coral)
                if let other = shard.secondBurnedNullifierHex {
                    HexReading(label: "Second bank", hex: other).foregroundStyle(Obsidian.coral)
                }
            }
            HexReading(label: "Proof SHA-256", hex: shard.proofDigestHex)
            Text(
                "\(shard.usedGPU ? "Metal" : "CPU") · \(shard.packetCount) packets · max \(shard.maxPacketBytes) B")
            Text(String(format: "Prove %.1f ms · Verify %.1f ms", shard.proveMs, shard.verifyMs))
                .foregroundStyle(Obsidian.lime)
        }.font(.caption.monospaced()).textSelection(.enabled).padding(.vertical, 5)
    }
}
