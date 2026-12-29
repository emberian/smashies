// SPDX-License-Identifier: AGPL-3.0-only
// MiniSmashie & COV1 Offline Agent Carver UI with explicit visual lock enforcing
// that `ACT_SHIELD_WITHDRAW` (action 3) is permanently disabled on delegated agents.

#if canImport(SwiftUI)
import SmashiesCore
import SwiftUI

@available(iOS 17.4, macOS 14.0, *)
public struct AgentCovenantCarverView: View {
    private let vault: SecureEnclaveVault
    @State private var maxSpendAtoms: Double = 5_000_000
    @State private var windowSlots: Double = 1_200
    @State private var maxConfBps: Double = 50
    @State private var allowFillOrder: Bool = true
    @State private var allowAmmSwap: Bool = true
    @State private var allowPerpSettle: Bool = true
    @State private var allowPropAmm: Bool = false

    @State private var mintedGrant: DelegatedAgentGrant?
    @State private var errorMessage: String?

    public init(vault: SecureEnclaveVault) {
        self.vault = vault
    }

    private var requestedMask: UInt32 {
        var mask: UInt32 = 0
        if allowFillOrder { mask |= (1 << UInt32(SpliffConstants.actFillOrder)) }
        if allowAmmSwap { mask |= (1 << UInt32(SpliffConstants.actAmmSwap)) }
        if allowPerpSettle { mask |= (1 << UInt32(SpliffConstants.actPerpSettle)) }
        if allowPropAmm { mask |= (1 << UInt32(SpliffConstants.actPropAmm)) }
        return mask
    }

    public var body: some View {
        NavigationStack {
            Form {
                Section("Hard Custody Guardrail") {
                    HStack(spacing: 12) {
                        Image(systemName: "lock.slash.fill")
                            .font(.title2)
                            .foregroundStyle(.red)
                        VStack(alignment: .leading, spacing: 3) {
                            Text("ACT_SHIELD_WITHDRAW Permanently Disabled")
                                .font(.subheadline.weight(.semibold))
                            Text("Bit 3 is hard-stripped by OfflineAgentMinter and verified against Covenant.Spec (TAG_COVENANT = 0x24, TAG_COV_SPEC = 0x25). Root withdrawal authority never leaves Secure Enclave.")
                                .font(.caption)
                                .foregroundStyle(.secondary)
                        }
                    }
                    .padding(.vertical, 4)

                    Toggle(isOn: .constant(false)) {
                        Label("ACT_SHIELD_WITHDRAW (Action 3)", systemImage: "lock.fill")
                    }
                    .disabled(true)
                }

                Section("Delegated Action Mask") {
                    Toggle("Fill Order (Action 5)", isOn: $allowFillOrder)
                    Toggle("AMM Swap (Action 8)", isOn: $allowAmmSwap)
                    Toggle("Perp Heartbeat / Settle (Action 13)", isOn: $allowPerpSettle)
                    Toggle("PropVault Trade (Action 15)", isOn: $allowPropAmm)
                }

                Section("Spend Cap & Oracle Bounds") {
                    VStack(alignment: .leading) {
                        Text("Max Spend Cap: \(Int(maxSpendAtoms)) atoms")
                            .font(.subheadline.monospacedDigit())
                        Slider(value: $maxSpendAtoms, in: 100_000...50_000_000, step: 100_000)
                    }
                    VStack(alignment: .leading) {
                        Text("Slot Window: +\(Int(windowSlots)) slots")
                            .font(.subheadline.monospacedDigit())
                        Slider(value: $windowSlots, in: 60...10_000, step: 60)
                    }
                    VStack(alignment: .leading) {
                        Text("Max Oracle Confidence: \(Int(maxConfBps)) bps")
                            .font(.subheadline.monospacedDigit())
                        Slider(value: $maxConfBps, in: 5...500, step: 5)
                    }
                }

                Section("Mint Offline COV1 Grant") {
                    Button("Carve Withdrawal-Disabled COV1 Grant") {
                        mintGrant()
                    }
                    .buttonStyle(.borderedProminent)

                    if let err = errorMessage {
                        Text(err)
                            .font(.caption)
                            .foregroundStyle(.red)
                    }

                    if let grant = mintedGrant {
                        VStack(alignment: .leading, spacing: 6) {
                            HStack {
                                Image(systemName: "checkmark.seal.fill")
                                    .foregroundStyle(.green)
                                Text("Withdrawal Blocked: \(grant.isWithdrawalBlocked ? "TRUE" : "FALSE")")
                                    .font(.caption.weight(.bold))
                            }
                            Text("Spec Commit (0x25): \(SmashiesCrypto.hexEncode(grant.specCommitment).prefix(24))…")
                                .font(.caption2.monospaced())
                            Text("Owner PK (0x24):    \(SmashiesCrypto.hexEncode(grant.boundOwnerPk).prefix(24))…")
                                .font(.caption2.monospaced())
                            Text("COV1 Suffix: \(grant.cov1Suffix.count) bytes")
                                .font(.caption2.monospaced())
                                .foregroundStyle(.secondary)
                        }
                        SmashdropMessageCardView(
                            payload: .agentCovenant(spec: grant.spec, boundOwnerPk: grant.boundOwnerPk)
                        )
                    }
                }
            }
            .navigationTitle("Agent Carver")
        }
    }

    private func mintGrant() {
        errorMessage = nil
        do {
            let vaultId = SmashiesCrypto.sha256(Data("smashies-ios-vault-demo".utf8))
            let seed = SmashiesCrypto.sha256(Data("smashies-local-demo-seed".utf8))
            let box = try vault.sealMasterSeed(seed, vaultId32: vaultId)
            let lut = Data(repeating: 0xff, count: 32)
            let salt = SmashiesCrypto.sha256(Data("agent-covenant-salt-\(Int(maxSpendAtoms))".utf8))
            let baseSlot: UInt64 = 400_000_000
            let grant = try vault.mintAgentCovenant(
                from: box,
                vaultId32: vaultId,
                agentIndex: 1,
                maxSpendValue: UInt64(maxSpendAtoms),
                minSlot: baseSlot,
                maxSlot: baseSlot + UInt64(windowSlots),
                requestedActionMask: requestedMask,
                maxConfBps: UInt32(maxConfBps),
                regimeLut: lut,
                covSalt: salt
            )
            mintedGrant = grant
        } catch {
            errorMessage = error.localizedDescription
        }
    }
}
#endif
