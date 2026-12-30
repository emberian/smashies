# Smashies engineering and proof rules

1. **License and security target.** Keep [GNU AGPL-3.0-only](LICENSE). Target `common128` (at least 128 bits of post-quantum security). Keep elliptic curves out of the protocol, guest, proofs, stealth and PIR wires. Never introduce a trusted ceremony or a `(t, N)` decryption committee. The [Swift/Metal package](ios/README.md) uses OS Secure Enclave P-256 only for local biometric wrapping of the 32-byte master seed. The software fallback provides no hardware isolation. The target needs a composed argument before anyone can claim it.
2. **Single source.** Use Lean `v4.37.1` and declared Lake targets. [Smashies.Spliff.SpliffAbi](lean/Smashies/Spliff/SpliffAbi.lean) defines the ZK-SPLIFF constants. Follow executable definitions when comments disagree. [Lake](lean/lakefile.lean) depends directly on `PositiveConeGram` from [emberian/spliff](https://github.com/emberian/spliff.git), subdirectory `lean`. Preserve the [pin](lean/lake-manifest.json) and use the preloaded dependency offline. Never run `lake update` in this workspace.
3. **Lean guest.** From `lean/`, `lake exe smashies-emit` emits the sBPFv3 ELF `target/deploy/smashies.so` and harness offsets `target/deploy/abi.rs` relative to the repository root. Keep Rust out of the guest. The Rust workspace contains the external Agave 4.3.2 LiteSVM harness [smashies-tests](crates/smashies-tests/src/lib.rs) and the off-chain [smashies-keeper](crates/smashies-keeper/README.md). Never hand-edit generated files. Use native `sol_sha256`, frames below 4,096 bytes, cumulative transaction heap allocation below 32,768 bytes and signed SIMD-0296 v1 packets of at most 4,096 bytes. Measure verification stages separately.
4. **Proof hygiene.** Forbid `sorry`, custom axioms, `native_decide`, `Lean.ofReduceBool`, `Lean.ofReduceNat` and vacuous `P → P` theorems. Every theorem change must pass `lake build && ./.lake/build/bin/smashies-audit` from `lean/`. Use the matching `lean-audit` kit for `--compiled --kernel` and `--mutate`. Review survivors, omitted modules, premises and dependency closures. See the [audit procedure](docs/guide/AUDIT_AND_PROOFS.md#reproduce-the-evidence).
5. **seL4 standard of evidence.** Keep [Mechanized], [Tested], [Derived], [Assumed] and [Open] distinct. Name the exact declaration, assumptions, executable and test scope. A conditional accounting theorem, an arithmetic certificate or a parsed ELF alone cannot establish deployed refinement. Document missing links and identify any research-only settlement paths explicitly.
6. **Browser.** Keep [web/](web/README.md) static and zero-CDN. From `lean/` regenerate constants with `lake exe smashies-web-params > ../web/src/constants.js`. Keep simulations separate from native verification. Compare all 25 deterministic fixtures across Lean and JavaScript, including the 14 original cases, eight perps and three PropVault cases. Rebuild the optional browser SIMD module from [turbo.c](web/wasm/turbo.c) using `node web/wasm/build-turbo.mjs` after kernel changes. Preserve the SPLF proof format, the `.smashrelay` envelope and the Solana SIMD-0296 v1 transaction format. Keep 128-column bitwise work independent of note values and order thresholds. Reserve all priced covenant slots for commitment, Gram, projection and fold work. Elide only publicly scheduled padding. Use fixed-width packing. Report runtime timing limitations explicitly.
7. **Integration gates.** Run from the repository root with dependencies available locally.

```sh
./.github/scripts/check-lean.sh
./lean/.lake/build/bin/smashies-cli self-test
cargo test --locked -p smashies-keeper
cargo test --locked --release -p smashies-tests -- --nocapture
SMASHIES_JS_PROVER=1 cargo test --locked --release -p smashies-tests -- --nocapture
node --test web/test/verify_node.mjs
node web/test/verify_webgpu.mjs
node web/test/verify_playwright.mjs
# On macOS with the Lean CLI built
(cd ios && swift test -c release)
```
