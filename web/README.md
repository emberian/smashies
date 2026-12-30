# Smashies in the browser

[Wallet guide](../docs/guide/README.md) · [Wire format](../docs/guide/WIRE_SPEC.md) · [Keepers](../docs/guide/KEEPER_AND_VENUES.md) · [Proof boundaries](../docs/guide/AUDIT_AND_PROOFS.md)

This static GNU AGPL-3.0-only client runs the ZK-SPLIFF research prover and verifier in a module worker. On browsers reporting at least four logical cores, the [prover](src/smashies-prover.js) tries up to eight additional workers and can fall back to a single worker. The vault and order preview use synthetic state. The separate wallet flow can request signatures and submit transactions to Devnet or a local validator. A verified transcript alone cannot authorize a private spend. Use test data only.

## Start locally

From the repository root serve only the static directory.

```sh
python3 -m http.server 8080 --bind 127.0.0.1 --directory web
```

Open <http://127.0.0.1:8080/>. Use a secure context such as localhost or HTTPS for WebCrypto and service workers. The initial load registers [the service worker](sw.js) to cache the local assets for offline use. No CDN, build step or application server is required.

## Try a private fill

At startup the worker reproduces the [public Lean Limit fixture](../lean/Smashies/Tools/SpliffTests.lean). It checks the proof digest and verifies the transcript before accepting work. The Studio displays setup time separately. All user proofs use fresh randomness.

1. Open **Shielded vault**. The [sample wallet](ui/vault.js) tracks note openings, spent identifiers and a 4-ary tree. Inspect an inclusion path or split a local note. The tab starts afresh on reload.
2. Choose **New order**. The studio previews selling A for B. One unspent A note must cover the lock. Enter price bounds in decimal units, confidence and slippage in basis points, and expiry in slots. Use the sample observation for an offline run. A read-only Pyth and Clock snapshot is optional.
3. Pick Limit, OCO or DCA. Set the allowed [regime cells](../docs/guide/KEEPER_AND_VENUES.md#evaluate-an-order) separately for each OCO branch. For DCA, choose a slice that divides the lock and an interval in slots. The preview starts at generation zero.
4. Choose **Prove & verify fill**. The client constructs a private escrow on a copy of the vault. The worker proves a 288-byte statement with fresh randomness, then verifies the 40,520-byte `SPLF` transcript. The preview leaves the original note unspent. It quotes a simulated AMM, commits to both reserve states and leaves the live tab’s pool unchanged. A changed quote can fail your slippage or minimum-output check. Compare **Verify again** with **Test 1-byte edit**.
5. Export the proof and try **Check a relay**. The same file can be checked from the repository root with `./lean/.lake/build/bin/smashies-cli verify-proof-relay proof.smashrelay`.

The optional snapshot reads one configured SOL/USD receiver account and Clock through the selected RPC. Check the RPC and account identity independently. A snapshot cannot establish what will be live at settlement.

## Explore the additional desks

Use the [market and wallet laboratory](../docs/guide/MARKETS_AND_PRIVATE_SYNC.md) for the exact arithmetic and trust assumptions. In **Perps**, open a long, short or hedged note. Change the mark, prove a branch-1 heartbeat, then close or advance past maturity to exercise expiry. The note, lease and market live on a local fork. `perp.smashrelay` contains the last statement and proof. `perp-v1-packets.json` uses sample accounts and unsigned templates.

In **Venues**, compare same-slot impact numerators, change the mark age and drawdown floor, and validate a `.smsh` before exporting a public configuration. This quote display simulates a fill. The separate Node tests reproduce the Lean mint, fill and redemption transcripts. In **Privacy**, build a note covenant, exercise a synthetic transfer, seal and recover a test message and retrieve a note or gap digest. Use a sample root, import a packed epoch with its independent root, or choose **Keeper** and configure a separate finalized RPC. Enter the program and vault addresses, the epoch, and the first leaf of a 256-record page. The private index is relative to this page. Supply a sealed account for history or a shard account and window for active gaps. See the [wire and setup costs](../docs/guide/MARKETS_AND_PRIVATE_SYNC.md#epochpir-and-local-verification). A corrupted result aborts without a retry. The tab's viewing key disappears on reload.

## Choose what leaves the device

| Download | Contents and handling |
|---|---|
| `proof.smashrelay` | Version, statement and proof. No witness or policy opening field. Public observation, branch, commitments and timing remain visible. |
| `private.minismash` | Encrypted policy, salt, opening and commitment for one attested keeper. Follow [Verify enclave quote](../docs/guide/TEE_ATTESTATION.md) before downloading. |
| `local-v1-packets.json` | Base64 unsigned [v1 templates](src/solana-tx.js) with sample routing, a sample blockhash and empty signature slots. A fill uses 27 templates including one 42,664-byte scratch creation, eleven uploads, seal, Stage 1 start and eight continuations, four Stage 2 calls and funded settlement. The scratch estimate is 0.2978 SOL. Never broadcast the sample file. |
| `smashies.vault.json` | Encrypted wallet backup containing local secrets and notes. Keep this separate from relay and delegation files. The export does not preserve the order form or an outstanding worker job. |

**Optional settlement.** The [wire reference](../docs/guide/WIRE_SPEC.md#optional-order-and-exit-instructions) specifies the domain and account order. Pass `orderContext` with the extended create, delegated cancel or external fill route. For cancellation also pass `capability`. For the external fill pass `sellReserve`, `buyReserve`, `sellDestination`, `buyInventory`, `lotSalt` and `routerData`. For a verified LP burn, use `ticket` with `exit: 'request'`, then construct a separate `settlement` with `exit: 'force'` and the original `age` after the grace period.

**Packet routing.** Supply `scratchLamports` from the target bank for a real rent calculation. The scratch address must be a fresh signer on creation and the first write. A pool fill needs `venue` and `newState` from the proof’s bound context. The download contains public routes and commitments only. Repeated continuation templates need distinct recent blockhashes before signing.

**Timing hygiene.** The static client uses the public compression schedule to skip padding. It transposes the 128-column trace into words, subtracts two popcounts per Bin1 word and folds scheduled columns with masks. A priced spend reserves three columns for each unused covenant slot. The commitment, Gram, projection and fold bounds are independent of private covenant presence, note amounts and price thresholds. Witness decoding, SHA message construction and local checks can still vary. The proof uses fixed-width packed fields. These properties do not establish constant-time execution by a JavaScript engine.

**Vault backup** uses a passphrase of at least 12 characters, PBKDF2-HMAC-SHA-256 with 600,000 iterations and a 16-byte salt, then AES-256-GCM with a 12-byte IV. The associated data is `smashies.vault.splf.1`. Test restoration before relying on an export.

**Venues** simulates a constant-product swap and local issue or recombination of YES/NO pairs for A. Pair recombination here consumes both sides. The guest’s [post-resolution redemption](../docs/guide/WIRE_SPEC.md#settlement-payloads-and-account-order) consumes the winning side and releases A.

**Verify ELF** compares a local Lean image with a ProgramData RPC account or a saved base64 account response. The client checks the upgradeable-loader owner and variant, skips 45 metadata bytes and permits only zero padding after the image. Independently verify the program mapping, cluster, slot and authority using the [reproduction procedure](../docs/guide/WIRE_SPEC.md#reproduce-and-compare).

## Local acceleration

Studio and Privacy show the compute tier available to the page. Open **Privacy → Local performance** to scan 16,384 synthetic announcements. The benchmark times trial decoding, including transfers and diversifier unmasking. With WebGPU it compares every candidate against the CPU. It also verifies three sealed deliveries by re-encryption and times a separate authenticated EpochPIR retrieval. The benchmark uses fresh test keys and synthetic data. A trial candidate alone cannot establish delivery.

The [WebGPU module](src/webgpu.js) uses baseline 32-bit WGSL. Each device retains the public 458,752-word block key and forward transform tables. The worker pool and `proveSpliffAsync` submit three witness layers and their final block together, packing intermediate roots on the device. A second submission commits three metadata blocks and their parent. A third folds four 32-bit words per row into 14 signed values. A fourth commits the folded inputs through 29, 7, 2 and 1 blocks. Only the public padding interval is skipped. All six blinding rings remain active. The single-worker startup path uses the synchronous CPU prover.

`gpuBlockCommitBatch` accepts 1–66 jobs with `{values,seed}` or prepared `{data,beginRing,endRing}` blocks. The latter interval is half-open and measured in rings. `gpuScanStealthBatch` accepts a viewing key or its two secret polynomials and an array of 3,088-byte announcements. It returns ordered `{m,d}` candidates. Use `stealthOpen` for acceptance. `gpuEpochPirQuery(epoch,index,root)` shares the synchronous client's rotation budget and path checks. Its online and hint products each cover 1,568 rows of 256 coefficients.

If the adapter is missing, compilation fails or the device is lost, work continues on the CPU. The page and worker probe independently. GPU operations temporarily expose witness digits or secret coefficients to the local graphics stack. Temporary buffers are destroyed after use. Browser scheduling, transfers, drivers and memory reuse prevent guarantees of constant timing or physical erasure.

### Wasm SIMD

The checked-in [module](wasm/turbo-module.js) uses WebAssembly SIMD in a private worker memory with no host imports. The CSP permits Wasm compilation. The client falls back to JS if the engine, byte order or parameters are unsuitable. Rebuild offline with clang and wasm-ld on PATH using `node web/wasm/build-turbo.mjs`, optionally setting `CLANG` to the compiler path. [Source](wasm/turbo.c) and [build script](wasm/build-turbo.mjs) ship alongside the static app. The deployment needs no compiler. Test fallback with `node web/test/verify_fallback.mjs` in a dedicated process.

The nonce stream and payload order are identical across paths. The Limit vector must remain 40,520 bytes with SHA-256 `32ea7081a978e3e5765c19503ba46913c48cc1c35ffb7452a54d95c0dbc10246`. The worker reports key setup, proving and verification separately. Report engine, worker count and sample spread. CPU load, scheduling, rejection sampling and JIT behavior affect elapsed times. A Node measurement cannot establish a browser latency bound.

## Developer checks

From the repository root, with Lean, Node, Rust, Playwright and Chromium provisioned locally, run the following.

```sh
./.github/scripts/check-lean.sh
node --test web/test/verify_node.mjs
node web/test/verify_webgpu.mjs
node web/test/verify_webgpu.mjs --browser
node web/test/verify_playwright.mjs
SMASHIES_JS_PROVER=1 cargo test --locked --release -p smashies-tests -- --nocapture
```

The Node compute check runs the CPU fallback and compares a model of the WGSL arithmetic with BigInt. The `--browser` check requires a live adapter, compiles the complete shaders and checks actual GPU submissions in Chromium. It serves the modules through Playwright request interception. The full Studio test uses RPC fixtures and a loopback server. Set `SMASHIES_REQUIRE_WEBGPU=1` to require a live adapter there too.

After generating the Swift test vectors, set `SMASHIES_LEAN_VECTORS` to the absolute path of `ios/.build` to compare browser proofs with all 28 CLI files. `PLAYWRIGHT_PATH` selects an installed package outside Node’s module search path. `PLAYWRIGHT_BROWSERS_PATH` selects its browser cache and `SCREENSHOT_DIR` sets the output directory.

Regenerate [constants.js](src/constants.js) from `lean/` with `lake exe smashies-web-params > ../web/src/constants.js`. Keep the codec in [spliff-wire.js](src/spliff-wire.js), the [worker](src/spliff-worker.js) and the [prover](src/smashies-prover.js) in sync with the Lean definitions.
