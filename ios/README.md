<!-- SPDX-License-Identifier: AGPL-3.0-only -->
# Smashies Native iOS & Apple Silicon Prototype

Native Swift 6 + Apple Silicon Metal (`MSL 3.0+`) implementation of the Smashies post-quantum lattice primitives, 15-action `SPLF` prover and verifier, blind `EpochPIR + vPIR` sync, offline Agent Grants with withdrawals disabled, `.smashdrop` NFC/iMessage/AirDrop codec, Secure Enclave vault, and SwiftUI iOS 17.4+ interface.

The package mirrors the protocol values it uses from the Lean ABI, opening, layout and keeper definitions. The keeper binding tag is `0x3C`. P-256 is confined to local seed wrapping. Simulator and test software wrapping provides no Secure Enclave protection. See the [review notes](AppStore/APP_STORE_REVIEW_NOTES.md) for the hardware boundary.

## Using the sandbox

iOS 17.4 supports receiving and opening addressed drops. The full wallet and native proving use Swift 6 wide integers on iOS 18 or macOS 15 and later.

- **Vault** starts with 25 wSOL and 2,500 USDC. Enter an amount to spend. The wallet uses an eligible preferred bank, the smallest covering bank, or a pair with the least change. It combines larger sets and prepares exact collateral before the final action. It saves the local change only after every proof succeeds.
- **Send** creates a shareable Cash Drop by default. This is a bearer ticket. Anyone with the file or link can open it and read its memo. Share it privately. A separate wallet can save the ticket, but only a matching unspent commitment in the same sandbox can credit the amount. Use **Direct Stealth Link** to restrict opening to one recipient.
- **Trade** compares both dark swap routes. Orders lock only the entered amount. Open the perps sandbox from Trade or Browser.
- **Browser** opens `smashies://studio` offline. Use the address field for HTTPS, loopback HTTP on 127.0.0.1 or a search. Searches go to DuckDuckGo. Studio can open a local perp position, lock a private limit order, swap, transfer to a stealth address and check a .smsh program. The auction demo places an order without running a matching service. The program check validates structure and computes a fingerprint. It does not execute the submitted program.
- **Agents** can bind an expiring spending cap to Studio or the current browser site. Trading presets exclude direct transfers unless explicitly enabled. A browser grant authorizes the wallet locally and is separate from a Collared Bank. A recursive Spending Rule on a Collared Bank limits each spend and keeps change collared. Browser grants count cumulative spending, including posted collateral, at the sandbox mark. Withdrawing through Browser is always disabled.

## Browser API

Call `await window.smashies.connect()` from the main page and accept the native prompt. Connections last for the wallet session and are scoped to scheme, host and port. Disconnect from Agents to remove a site's access and its grant. Token values are decimal strings in whole asset units. Use strings for exact input. The wallet also accepts ordinary numeric amounts.

```js
const wallet = window.smashies
await wallet.connect()
const {wSOL, USDC} = await wallet.getBalances()
const {dropUrl} = await wallet.createStealthAddress()
const receipt = await wallet.requestTransaction({kind: 'swap', asset: 'USDC', amount: '5'})
```

| Action | Additional fields |
| --- | --- |
| `swap` | Optional `usePropVault` and `minOut`. Omit the route for the higher available quote. |
| `transfer` | `recipientAddress` as a stealth address link and optional `memoText`. Returns an encrypted delivery link. |
| `perpOpen` | USDC collateral, optional `side` of long or short, `leverage` and `maxGain`. |
| `miniOrder` | Minimum received `minOut` and optional `lowerPrice` and `upperPrice` in USDC per wSOL. |

The final action returns its proof digest, measured prove and verify times, byte and packet counts, backend flag and approval mode. Additional preparation proofs have separate receipts in Vault. The wallet uses Metal where available and reports CPU fallback. All settlement here is local. No site receives note secrets.

## Prove and verify

```swift
import SmashiesMetal

let example = try SmashiesProver.Fixture.transfer.inputs()
let prover = SmashiesProver(engine: SmashiesMetalEngine(preferGPU: true))
let run = try prover.measured(statement: example.statement, witness: example.witness)
print(run.digest, run.proveMs, run.verifyMs, run.usedGPU)
```

Pass the 288-byte statement and canonical private witness to `prove(statement:witness:)` for arbitrary actions. A typed overload accepts `SpliffStatement` and `Witness`. The prover checks the private inputs, routed SHA and arithmetic values, projection, Gram sumcheck, adjoint, ring opening and public verification before returning. The research verifier only checks the public transcript and the ring projection. Full private-relation soundness remains open. Do not use success as spend authorization.

`SmashiesMetal` owns the shared protocol code, bundled parameters and CPU fallback. `SmashiesCore` preserves its previous public type names and supplies transport, key custody, stealth and PIR. `SmashiesUI` supplies both app and extension views. Each row uses one `UInt128` for 128 columns. A depth-16 path has 48 siblings. Both proof and statement start with `SPLF\x00`. Matrix labels start with `Smashies/SPLIFF/`. Priced covenant slots remain scheduled even when unused. The prover transposes one 64-row tile at a time and reads each triplet directly from the packed words. It submits up to three blocks at a time with all blinders. Local EpochPIR recovery processes at most 128 rows per submission, keeping the same rotation for all 1,568 bytes. No constant-time claim is made for the runtime, witness checks, sampler, rejection loop or GPU execution.

Use `proveWithSeed` only for public compatibility tests. The Lean seed is SHA-256 of the UTF-8 bytes of `public test vector` followed by the encoded statement. From `ios/`, `node Tools/bundle-prover.mjs --tests` regenerates the bundled parameters and the public test vectors using the prebuilt Lean CLI and local web code. Normal builds require neither. The vector suite checks the Lean proof hashes and the concatenated JavaScript packet hashes for 25 baseline and three optional order examples. From `ios/`, run `SMASHIES_LEAN_VECTORS="$PWD/.build" swift test -c release` after bundling to compare all 28 proofs byte for byte.

## Network and delivery

For a private keeper opening, create a `TeeQuoteVerifier` and send its `nonce`. Decode the [quote bundle](../docs/guide/TEE_ATTESTATION.md) as `TeeQuoteVerifier.Bundle` and call `delegateMinismash` with the trusted RPC, program, account, endpoint, image and TCB policy. It returns encrypted file bytes. This API never sends the opening to the RPC.

- Set a session RPC URL and optional keeper base URL in **Vault → RPC and relay settings**. The client accepts HTTPS and loopback HTTP at `127.0.0.1`. **Check latest blockhash** reads the configured RPC. When a relay is configured, verified public proofs are sent after the local change is saved. Direct HTTP reveals connection metadata to the keeper. The client has no built-in OHTTP gateway or keys.
- The Solana packet planner validates a proof and builds 27 unsigned packets. Supply real account addresses and a bank quote for 42,664 bytes of refundable scratch (about 0.2978 SOL). See the [optional route fields](../docs/guide/WIRE_SPEC.md#optional-order-and-exit-instructions) for delegated cancellation, external fills and redemption tickets. `SolanaRpcClient.submit` refreshes blockhashes, hands each exact message and ordered signer list to the caller’s signer, then waits for confirmation. The callback reports confirmed steps. After an interruption, inspect the on-chain scratch and receipt state before resuming. The receiving RPC and validator must support the signed packet format.
- A sponsored withdrawal binds the recipient token account, relayer token account and little-endian fee in the 72-byte context before proving. The quote in the app is illustrative. Wallet links use the adapter’s callback and encryption public key. The adapter owns session encryption and transaction signing.
- `submitRelay` sends only version, statement and proof and checks the returned digest. Keeper acceptance is a publication receipt. `SolanaRpcClient.fetchShard` uses a separate finalized RPC and a pinned program, vault and optional account. It caches one public hint from `/pir/epoch`, sends a fresh query to `/pir/query` and checks the full 1,568-byte record at `first + index` locally. Set `gapShard` for an active gap window or `stateless` for a note page without a hint. See [wire costs](../docs/guide/MARKETS_AND_PRIVATE_SYNC.md#epochpir-and-local-verification).
- Open a binary `.smashdrop` file or paste `smashies://drop?data=<base64url>`. Messages cards use [Apple’s supported data URL format](https://developer.apple.com/documentation/messages/msmessage/url). Direct deliveries validate recipient re-encryption and any memo. The app reconstructs the memo context for its own deliveries. A successful claim opens local data and conveys no evidence of chain settlement. The app and Messages extension have separate device-only Keychain identities. Open replies in the same target that generated the receiving address.

## Native Apple Metal (`MSL 3.0+`) Kernels

Unlike baseline WebGPU WGSL (which lacks native 64-bit integers and must emulate 62-bit products across 32-bit limbs), Apple Metal Shading Language supports `uint64_t` natively. Because `P_LS = 2^31 - 399` satisfies `(P_LS - 1) + 4 * (P_LS - 1)^2 < 2^64` (proven in `SpliffAbi.ls_parameters`), four canonical products accumulate directly in `uint64_t`, followed by an exact division-free two-fold reduction using `2^31 ≡ 399 (mod P_LS)` and `2^62 ≡ 159,201 (mod P_LS)`:

1. `pls_ntt_transform_batch` — 8-slot `P_LS` partial NTT + cyclic slot window expansion; skips only caller-specified public padding rings `[beginRing, endRing)` while preserving all 6 blinding rings `[250, 256)`.
2. `pls_block_commit_batch` — `SPLIFF_KAPPA = 7`, `1,792`-coordinate Module-SIS `blockCommit` (`A_blk` × transformed block) with lazy-4 `uint64_t` MACs.
3. `pls_pack_roots` — Repacks child roots into 8 balanced radix-15 signed digits per word for parent commitment layers.
4. `pls_stealth_scan_batch` — Rank-2 `Ring256` (`X^256 = -1`) trial decryption in threadgroup memory (`256` threads/ciphertext) with on-GPU atomic canonicality verification (`< P_LS`).
5. `pls_epoch_pir_inner` & `pls_epoch_pir_batch` — `1,568 × 256` negacyclic Toeplitz inner-product evaluation and fused byte decoding.
6. `pls_arithmetic_check` — Direct GPU unit-test kernel for `P_LS - 1` boundary lazy-4 reduction.
7. `pls_fold_rows` — Fold four 32-bit words per row into 14 signed sums using the public schedule.

## Build & Verify

### 1. Run Full Swift Release Suite + Live Apple Silicon Metal Benchmarks

```sh
(cd lean && lake build smashies-cli smashc)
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

### 4. Precompile `.metallib` for App Store Release Archives (AOT, Guideline 2.5.2)

When archiving an iOS app with the Xcode Metal Toolchain installed, precompile `SmashiesPLS.metal` into `default.metallib` inside the resource bundle so zero MSL compilation occurs at runtime:

```sh
xcrun -sdk iphoneos metal -std=metal3.0 -O2 -c \
  Sources/SmashiesMetal/Shaders/SmashiesPLS.metal -o SmashiesPLS.air
xcrun -sdk iphoneos metallib SmashiesPLS.air -o default.metallib
```

`SmashiesMetalEngine` automatically loads `default.metallib` from `Bundle.module` first when present.

## Measured Performance (Apple M2 Max, 38-Core GPU, Swift 6 Release)

The release tests sampled the following operations on macOS. The transfer proof took 189.99 ms with 1.38 ms for verification in one run. Runtime varies with rejection sampling and load.

| Operation | GPU kernel (ms) | Metal wall (ms) | Swift CPU (ms) |
|---|---:|---:|---:|
| 16,384 stealth candidates | 10.89 | 16.46 | 277.07 |
| 64 block commitments | 5.91 | 10.87 | 568.53 |
| 1,568 × 256 EpochPIR | 0.07 | 0.97 | 1.20 |

Fresh release test processes sampled 32.72 MiB after proving and 9.52 MiB with retrieval buffers live. The combined suite previously measured 45.88 and 30.24 MiB respectively. These macOS snapshots cannot establish peak usage on an iOS device.

The [extension measurements](AppStore/APP_STORE_REVIEW_NOTES.md#4-extension-memory-measurements) separate the CPU and Metal paths, live buffer use and post-purge footprint.

## License

`GNU AGPL-3.0-only` — see `../LICENSE`.
