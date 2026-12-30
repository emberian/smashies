<!-- SPDX-License-Identifier: AGPL-3.0-only -->
# Smashies iOS — App Store Review & Compliance Notes

> **Scope & Research Notice:** Smashies iOS is an open-source (`GNU AGPL-3.0-only`) non-custodial research wallet, stealth delivery codec (`.smashdrop`), Spending Rule builder, and `SPLF` transcript prover and verifier. It does not custody user funds, operate an exchange, or unlock paid features via tokens. The `SPLF` verifier checks the public transcript; full end-to-end private relation soundness remains an open research scope documented in the main repository audit ledger.

---

## 1. Wallet and sandbox review

The iOS 18 wallet demonstrates local balances, orders, positions and proof generation. App Review determines classification. The four primary tabs are Vault, Trade, Browser and Agents.

- **Local seed protection.** On a supported device the app requests an Apple Secure Enclave P-256 key with `.biometryCurrentSet`, `.privateKeyUsage` and `kSecAttrAccessibleWhenUnlockedThisDeviceOnly`. P-256 serves only to wrap the local 32-byte post-quantum master seed. The on-chain protocol, guest, SPLF proofs, stealth delivery and PIR wire use zero elliptic curves. The enclave protects the wrapping key. The wallet handles the unsealed seed in process memory during local derivations.
- **Simulator and test behavior.** The Simulator and the extension memory test use software P-256. `SecureEnclaveVault.makeDefault` also falls back to software if hardware key creation fails or hardware is disabled. This path provides no hardware isolation or biometric guarantee.
- **No Exchange / No Fiat Custody / No Order Matching Service:** The app constructs local cryptographic objects (2,096-byte `DiversifiedStealth` addresses, 3,088-byte sealed `.smashdrop` deliveries, 1,568-byte authenticated `EpochPIR` records, 96-byte `Covenant.Spec` delegations, and local perpetuals health simulations). The app does not accept deposits, operate a matching engine, custody counterparties' assets, or transmit fiat currency.
- **Spending Rules** isolate an offline Agent Grant in a Collared Bank. Withdrawals are disabled. Browser grants are separate, temporary permissions enforced by the native app.
- **Review without a network account or real funds**
  1. In **Vault**, open **Send**, enter 18 wSOL, and check the two selected banks and 7 wSOL change. Make a Cash Drop and open the share card. Anyone holding the ticket can open it. Credit depends on a matching commitment in the local ledger.
  2. In **Trade**, compare the two swap quotes. **Open Perps Sandbox Desk** shows simulated positions and a local price control. The same desk is available from Browser.
  3. In **Browser**, connect to the built-in Studio. Review or cancel a swap. The native prompt identifies the site and amounts. External pages are optional.
  4. In **Agents**, bind a Micro-Bot grant to Studio. A small swap now runs without another approval until the cap or time limit is reached. Try the withdrawal check and revoke the grant. A user can also disconnect a site.
  5. Network settings are optional. A configured relay receives public proof material, including proofs generated through Browser. The wallet builds unsigned transaction packets. Local receipts do not establish on-chain settlement.


---

## 2. Guideline 3.1.1 — Zero In-App Purchase Bypass / Zero Token Gating

- **100% Free & Open Source (`GNU AGPL-3.0-only`):** Local proving, verification and delivery checks work offline. Network calls and external wallet connections require connectivity. No subscription or token purchase is required.
- **No Token-Gated Functionality:** No UI screen, Metal kernel, stealth codec, or verifier feature is gated behind NFT ownership, token balances, or external web checkout flows.
- **No External Purchase Steering:** The binary contains zero external checkout links, promotional purchase buttons, or third-party billing SDKs.

---

## 3. Native code and browser content

- **Embedded browser** uses system WebKit for built-in Studio and user-selected web pages. Studio is bundled in the app. Remote pages can run JavaScript in WebKit. The wallet accepts a limited set of requests from connected main frames. Studio can validate a selected venue file and show its fingerprint. It does not install the file or execute it as native code.
- **Precompiled Metal Shader Pipeline (`.metallib`):** All 8 GPU compute kernels live statically in `Sources/SmashiesMetal/Shaders/SmashiesPLS.metal` (MSL 3.0+, standard `uint64_t` integer arithmetic, zero runtime code generation).
  - `SmashiesMetalEngine.loadLibrary` first loads a precompiled signed `default.metallib` from `Bundle.module` when built inside an App Store Xcode Archive (`xcrun -sdk iphoneos metal` -> `xcrun -sdk iphoneos metallib`).
  - For Swift Package Manager CLI tests where `default.metallib` is not pre-built, it compiles the static bundled `.metal` file via Apple's system `MTLDevice.makeLibrary(source:options:)`, and falls back to bit-identical Swift CPU arithmetic whenever Metal is unavailable.
  - For App Store release archives, precompile `SmashiesPLS.metal` into `default.metallib` during the Xcode build phase so the shipped `.ipa` performs zero on-device MSL text compilation.

---

## 4. Extension memory measurements

The project uses **48 MiB** as its extension test budget. Device memory pressure and system termination thresholds vary.

`SmashiesCoreMetalTests.testExtensionJetsamFootprintUnder48MiB` exercises a software seed wrap and unseal, a URL and NDEF delivery round trip, a withdrawal-disabled grant and a 1,568 × 256 EpochPIR retrieval with a sixteen-level Merkle check. The test reads Mach `task_vm_info.phys_footprint` in bytes, without substituting resident size. The live sample records the highest reading across 128-row batches, including the last short batch. On Metal it runs after the command completes and before the secret weights are erased. The final sample follows `purgeCachedBuffers()`.

| macOS release XCTest | Before | Live buffers | Post-purge |
|---|---:|---:|---:|
| Earlier isolated CPU fallback | 5,784,224 B | 8,782,592 B | 8,782,592 B |
| Earlier full suite, CPU fallback | 31,261,560 B | 31,310,712 B | 31,310,712 B |
| Metal, 1,568-byte shard | 32,244,600 B | 32,998,264 B | 32,670,584 B |

The release tests used the software enclave backend on macOS. The Metal run used an M2 Max. The earlier CPU runs used smaller records. CPU execution allocates no cached GPU buffers. These point samples cannot establish peak use, hardware enclave behavior or an iOS extension’s termination threshold. For a hardware measurement, run `SMASHIES_REQUIRE_METAL=1 swift test -c release --filter testExtensionJetsamFootprintUnder48MiB` on a Metal-capable Mac and record the `backend=metal` result.

### Extension Memory Engineering Guardrails
- **Chunked Stealth Scanning:** Full 16,384-announcement batches occupy `50.59 MiB` and belong strictly in the foreground container app (with its own measured memory budget). Inside an iMessage Extension or App Clip, cap `scanStealthBatch` calls to `<= 1,024` announcements (`3.16 MiB`) per Metal submission.
- **Lazy Static Key Buffers:** `SmashiesMetalEngine` allocates the `1.835 MiB` `A_blk` Metal buffer lazily only when `blockCommitBatch` is invoked, and exposes `purgeCachedBuffers()` for immediate cleanup in `didReceiveMemoryWarning()` and `viewDidDisappear(_:)`.
- **Compact `.smashdrop` Payloads:**
  - Offline Agent Grant — `148` B binary, `180` B NFC NDEF. Share links use `smashies://drop?data=<base64url>`.
  - `MiniSmashie` order policy — `237` B binary (`269` B NFC NDEF).
  - `DiversifiedStealth` address — `2,116` B binary (`2,151` B NFC NDEF).
  - `DiversifiedStealth` sealed delivery (+ optional 48-B `InboxMemo`): `3,108` B (`3,156` B with memo) binary — well within NFC Type 4/5 tag capacity and AirDrop / iMessage attachment budgets.

---

## 5. Export Compliance (`ITSAppUsesNonExemptEncryption`) & BIS EAR `§742.15(b)` Checklist

Smashies uses both standard Apple OS cryptography (`CryptoKit` AES-GCM-256, P-256 ECIES, ChaCha20-Poly1305, SHA-256) **and** custom post-quantum lattice cryptography implemented directly in Swift and MSL (`DiversifiedStealth` Module-LWE encryption over `Z_{P_LS}[X]/(X^256+1)` and `EpochPIR` homomorphic single-server retrieval). Because the custom lattice encryption provides data confidentiality beyond standard OS transport/authentication exemptions:

### Pre-Submission Checklist

- [ ] **Info.plist Key (`project.yml`):** Both `SmashiesApp` (`town.lunar.smashies`) and `SmashiesDropExtension` (`town.lunar.smashies.drop`) generate `ITSAppUsesNonExemptEncryption = false` under the publicly available open-source encryption exemption (`15 CFR §742.15(b)`) — ensure the one-time BIS/NSA public-source notification email below is sent and archived **before** submitting to App Store Connect (or flip `ITSAppUsesNonExemptEncryption` to `true` in `project.yml` if any non-public proprietary encryption is added).
- [ ] **EAR `§742.15(b)` Publicly Available Open-Source Notification (5D002 / TSU):**
  - Because the complete source code is publicly available under `GNU AGPL-3.0-only`, submit the mandatory one-time public-source URL notification email to:
    - BIS: `crypt@bis.doc.gov`
    - NSA ENC Request Coordinator: `enc@nsa.gov`
  - Include the public repository URL, package name, and explicit statement that the software is publicly available open-source encryption software under `15 CFR §742.15(b)`.
  - Retain the timestamped submission confirmation before setting App Store Connect export compliance documentation (and update the notification only if the public repository URL changes).
- [ ] **App Store Connect Encryption Questionnaire:** Upload the retained BIS/NSA `§742.15(b)` notification confirmation (or CCATS / self-classification report if any proprietary extensions are later added).
- [ ] **France Distribution (ANSSI):** If distributing on the French App Store, complete the French cryptography import/supply declaration (or exclude France in App Store Connect territories until ANSSI clearance is recorded).
- [ ] **Entitlements Audit (`*.entitlements`):**
  - Include only required entitlements: Keychain Access Groups (for Secure Enclave key persistence), Near Field Communication Tag Reading (`com.apple.developer.nfc.readersession.formats` = `NDEF`) when shipping NFC `.smashdrop` tap support, and App Groups (only if sharing non-secret sync metadata between the container app and iMessage/Widget extensions — never share plaintext seeds across App Groups).
- [ ] **Privacy Manifest (`PrivacyInfo.xcprivacy`):** Declare `NSPrivacyTracking = false`, zero tracking domains, zero third-party analytics SDKs, and declare required-reason API usage only where invoked by the shipping container app.
