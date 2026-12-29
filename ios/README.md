<!-- SPDX-License-Identifier: AGPL-3.0-only -->
# Smashies Native iOS & Apple Silicon Prototype

Native Swift 6 + Apple Silicon Metal (`MSL 3.0+`) implementation of the Smashies post-quantum lattice primitives, `SPLF v2` transcript verifier, blind `EpochPIR + vPIR` sync, withdrawal-disabled `COV1` offline agent covenants, `.smashdrop` NFC/iMessage/AirDrop codec, Secure Enclave vault, and SwiftUI iOS 17.4+ interface.

The package mirrors the protocol values it uses from the Lean ABI, opening, layout and keeper definitions. The keeper binding tag is `0x3C`. P-256 is confined to local seed wrapping. Simulator and test software wrapping provides no Secure Enclave protection. See the [review notes](AppStore/APP_STORE_REVIEW_NOTES.md) for the hardware boundary.

## Package Architecture

```text
ios/
├── Package.swift                             # Swift 6 package (iOS 17+, macOS 14+)
├── project.yml                               # XcodeGen spec (town.lunar.smashies + Drop Extension)
├── App/
│   └── SmashiesAppMain.swift                 # SwiftUI iOS 17.4+ host app mounting SmashiesRootView
├── DropExtension/
│   └── SmashiesDropExtensionViewController.swift # iMessage .smashdrop extension (town.lunar.smashies.drop)
├── fastlane/
│   ├── Appfile                               # Lunar Town LLC bundle ID + env team IDs (no PII)
│   └── Fastfile                              # Headless CLI pipeline (generate, sim_build, testflight, release)
├── Sources/
│   ├── SmashiesMetal/
│   │   ├── Shaders/SmashiesPLS.metal         # MSL 3.0 uint64 division-free P_LS kernels
│   │   ├── PLSArithmetic.swift               # Bit-identical CPU reference (NTT, matVec, blockCommit)
│   │   └── SmashiesMetalEngine.swift         # MTLDevice / MTLComputePipelineState host + CPU fallback
│   ├── SmashiesCore/
│   │   ├── SpliffConstants.swift             # Single-source constants & domain tags from SpliffAbi.lean
│   │   ├── CryptoPrimitives.swift            # SHA-256, exact Mersenne-61 Fp3, 4-ary Merkle tree
│   │   ├── DiversifiedStealth.swift          # 2,096-B address, 3,088-B ciphertext, FO re-encryption
│   │   ├── EpochPir.swift                    # 704-B shard vPIR + 256-record EpochPIR + Tachyon gaps
│   │   ├── Covenant.swift                    # TAG_COVENANT/TAG_COV_SPEC, OfflineAgentMinter, MiniSmashie
│   │   ├── InboxMemo.swift                   # RFC 8439 ChaCha20-Poly1305 48-B memo (Inbox.lean)
│   │   ├── SmashdropCodec.swift              # .smashdrop binary, smashies://drop/v1/ URL, NFC NDEF
│   │   ├── SpliffVerifier.swift              # 32,928-B SPLF v2 verifier + Metal blockCommit wrapper
│   │   ├── SecureEnclaveVault.swift          # SecureEnclave.P256 ECIES seed wrapper + Simulator fallback
│   │   ├── PerpHealthModel.swift             # Exact Perps.lean payoff + Live Activity state model
│   │   └── MemoryMetrics.swift               # Darwin Mach resident_size & phys_footprint sampler
│   └── SmashiesUI/
│       ├── ShieldedVaultView.swift           # Shielded Vault + iMessage .smashdrop compact card
│       ├── AgentCovenantCarverView.swift     # MiniSmashie & COV1 Carver (ACT_SHIELD_WITHDRAW locked OFF)
│       ├── PerpLiveActivityView.swift        # Private Perp Health & Blind EpochPIR Live Activity view
│       ├── MetalBenchmarkView.swift          # On-device Metal GPU benchmark + 48 MiB Jetsam gauge
│       └── SmashiesRootView.swift            # 4-tab SwiftUI root view
├── Tests/SmashiesTests/
│   └── SmashiesCoreMetalTests.swift          # Live Lean CLI interop, GPU/CPU parity, benchmarks, RSS
└── AppStore/
    └── APP_STORE_REVIEW_NOTES.md             # Guidelines 3.1.5(a)(i), 3.1.1, 2.5.2, Jetsam, EAR §742.15(b)
```

## Native Apple Metal (`MSL 3.0+`) Kernels

Unlike baseline WebGPU WGSL (which lacks native 64-bit integers and must emulate 62-bit products across 32-bit limbs), Apple Metal Shading Language supports `uint64_t` natively. Because `P_LS = 2^31 - 399` satisfies `(P_LS - 1) + 4 * (P_LS - 1)^2 < 2^64` (proven in `SpliffAbi.ls_parameters`), four canonical products accumulate directly in `uint64_t`, followed by an exact division-free two-fold reduction using `2^31 ≡ 399 (mod P_LS)` and `2^62 ≡ 159,201 (mod P_LS)`:

1. `pls_ntt_transform_batch` — 8-slot `P_LS` partial NTT + cyclic slot window expansion; skips only caller-specified public padding rings `[beginRing, endRing)` while preserving all 6 blinding rings `[250, 256)`.
2. `pls_block_commit_batch` — `SPLIFF_KAPPA = 7`, `1,792`-coordinate Module-SIS `blockCommit` (`A_blk` × transformed block) with lazy-4 `uint64_t` MACs.
3. `pls_pack_roots` — Repacks child roots into 8 balanced radix-15 signed digits per word for parent commitment layers.
4. `pls_stealth_scan_batch` — Rank-2 `Ring256` (`X^256 = -1`) trial decryption in threadgroup memory (`256` threads/ciphertext) with on-GPU atomic canonicality verification (`< P_LS`).
5. `pls_epoch_pir_inner` & `pls_epoch_pir_batch` — `704 × 256` negacyclic Toeplitz inner-product evaluation and fused byte decoding.
6. `pls_arithmetic_check` — Direct GPU unit-test kernel for `P_LS - 1` boundary lazy-4 reduction.

## Build & Verify

### 1. Run Full Swift Release Suite + Live Apple Silicon Metal Benchmarks

```sh
cd ios
swift test -c release
```

On a host with no Metal device, the suite checks the CPU path and skips the GPU benchmark. Set `SMASHIES_REQUIRE_METAL=1` to require hardware. The extension workload reports the selected backend and physical footprint before, during and after the batch. To run it in isolation:

```sh
cd ios
swift test -c release --filter testExtensionJetsamFootprintUnder48MiB
```

### 2. Generate Xcode Project (`XcodeGen`) & Headless iOS App / Extension Build

`project.yml` generates `Smashies.xcodeproj` (ignored by git) linking the local Swift Package into `SmashiesApp` (`town.lunar.smashies`) with the embedded iMessage extension `SmashiesDropExtension` (`town.lunar.smashies.drop`):

```sh
cd ios
xcodegen generate
xcodebuild -project Smashies.xcodeproj -scheme SmashiesApp \
  -sdk iphonesimulator \
  -destination 'platform=iOS Simulator,name=iPhone 15 Pro,OS=17.5' \
  CODE_SIGNING_ALLOWED=NO build
```

You can also build the Swift Package targets directly:

```sh
cd ios
xcodebuild -scheme SmashiesCore -sdk iphonesimulator \
  -destination 'platform=iOS Simulator,name=iPhone 15 Pro,OS=17.5' build
xcodebuild -scheme SmashiesUI -sdk iphonesimulator \
  -destination 'platform=iOS Simulator,name=iPhone 15 Pro,OS=17.5' build
xcodebuild -scheme Smashies-Package -sdk iphoneos \
  -destination 'generic/platform=iOS' CODE_SIGNING_ALLOWED=NO build
```

### 3. Headless Fastlane TestFlight & App Store Pipeline (Lunar Town LLC)

`fastlane/Fastfile` uses App Store Connect API keys (`app_store_connect_api_key`) for non-interactive CLI uploads with zero 2FA prompts and zero secrets committed to git:

```sh
export DEVELOPMENT_TEAM="<APPLE_TEAM_ID>"
export ASC_KEY_ID="<KEY_ID>"
export ASC_ISSUER_ID="<ISSUER_UUID>"
export ASC_KEY_FILEPATH="$HOME/.appstoreconnect/AuthKey_${ASC_KEY_ID}.p8"

cd ios
fastlane ios sim_build     # Generate project + unsigned iOS Simulator build
fastlane ios testflight    # Generate project + signed Release IPA + TestFlight upload
fastlane ios release       # Generate project + signed Release IPA + App Store upload
```

### 3. Precompile `.metallib` for App Store Release Archives (AOT, Guideline 2.5.2)

When archiving an iOS app with the Xcode Metal Toolchain installed, precompile `SmashiesPLS.metal` into `default.metallib` inside the resource bundle so zero MSL compilation occurs at runtime:

```sh
xcrun -sdk iphoneos metal -std=metal3.0 -O2 -c \
  Sources/SmashiesMetal/Shaders/SmashiesPLS.metal -o SmashiesPLS.air
xcrun -sdk iphoneos metallib SmashiesPLS.air -o default.metallib
```

`SmashiesMetalEngine` automatically loads `default.metallib` from `Bundle.module` first when present.

## Measured Performance (Apple M2 Max, 38-Core GPU, Swift 6 Release)

All GPU kernels are verified **100% bit-for-bit identical** to the Swift CPU reference and cross-checked against `lean/.lake/build/bin/smashies-cli`:

| Benchmark / Verification | Metal GPU Kernel | Metal Wall (incl. copy/zeroize) | Swift CPU Release | Speedup (Wall / Kernel) |
|---|---:|---:|---:|---:|
| `16,384` `DiversifiedStealth` trial decrypts (`pls_stealth_scan_batch`) | **7.22 ms** | **20.86 ms** | 374.83 ms | **18.0× / 51.9×** |
| `64`-block batched `P_LS` `blockCommit` (`128` data + `6` blinder rings) | **5.45 ms** | **13.32 ms** | 817.09 ms | **61.3× / 149.9×** |
| `704 × 256` `EpochPIR` fused batch (`pls_epoch_pir_batch`) | **0.07 ms** | **0.82 ms** | 0.73 ms | GPU-fused parity |
| `SPLF v2` Limit fixture verify (`32,928` B, SHA-256 `5ea318a8…cee1ae`) | — | — | **4.25 ms** | Lean/JS bit-exact |

The [extension measurements](AppStore/APP_STORE_REVIEW_NOTES.md#4-extension-memory-measurements) separate the CPU and Metal paths, live buffer use and post-purge footprint.

## License

`GNU AGPL-3.0-only` — see `../LICENSE`.
