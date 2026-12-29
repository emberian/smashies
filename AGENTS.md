# Smashies engineering and proof rules

1. **License and security target.** Keep [GNU AGPL-3.0-only](LICENSE). Target `common128` (at least 128 bits of post-quantum security). Never introduce elliptic-curve assumptions (including BN254, BLS12-381 or decaf377), a trusted ceremony or a `(t, N)` decryption committee. The target needs a composed argument before anyone can claim it.
2. **Single source.** Use Lean `v4.37.1` and declared Lake targets. [Smashies.SpliffAbi](lean/Smashies/SpliffAbi.lean) defines the ZK-SPLIFF constants. Follow executable definitions when comments disagree. [Lake](lean/lakefile.lean) depends directly on `PositiveConeGram` from [emberian/spliff](https://github.com/emberian/spliff.git), subdirectory `lean`. Preserve the [pin](lean/lake-manifest.json) and use the preloaded dependency offline. Never run `lake update` in this workspace.
3. **Lean guest.** From `lean/`, `lake exe smashies-emit` emits the sBPFv3 ELF `target/deploy/smashies.so` and harness offsets `target/deploy/abi.rs` relative to the repository root. Keep Rust out of the guest. The only Rust crate is the external Agave 4.3.2 LiteSVM harness in [crates/smashies-tests](crates/smashies-tests). Never hand-edit generated files. Use native `sol_sha256`, frames below 4,096 bytes, cumulative transaction heap allocation below 32,768 bytes and signed SIMD-0296 v1 packets of at most 4,096 bytes. Measure verification stages separately.
4. **Proof hygiene.** Forbid `sorry`, custom axioms, `native_decide`, `Lean.ofReduceBool`, `Lean.ofReduceNat` and vacuous `P → P` theorems. Every theorem change must pass `lake build && ./.lake/build/bin/smashies-audit` from `lean/`. Use the matching `lean-audit` kit for `--compiled --kernel` and `--mutate`. Review survivors, omitted modules, premises and dependency closures. See the [audit procedure](docs/guide/AUDIT_AND_PROOFS.md#reproduce-the-evidence).
5. **seL4 standard of evidence.** Keep [Mechanized], [Tested], [Derived], [Assumed] and [Open] distinct. Name the exact declaration, assumptions, executable and test scope. A conditional accounting theorem, an arithmetic certificate or a parsed ELF alone cannot establish deployed refinement. Document missing links and identify any research-only settlement paths explicitly.
6. **Browser.** Keep [web/](web/) static and zero-CDN. From `lean/` regenerate constants with `lake exe smashies-web-params > ../web/constants.js`. Keep simulations separate from native verification. Compare all 14 deterministic fixtures across Lean and JavaScript. Preserve SPLF v2 and the independently versioned v1 relay and transaction formats. Keep 64-column bit-plane work independent of note values and order thresholds. Elide only publicly scheduled padding. Use fixed-width packing. Report runtime timing limitations explicitly.
7. **Integration gates.** Run from the repository root with dependencies available locally.

```sh
./.github/scripts/check-lean.sh
./lean/.lake/build/bin/smashies-cli self-test
cargo test --locked --release -p smashies-tests -- --nocapture
SMASHIES_JS_PROVER=1 cargo test --locked --release -p smashies-tests -- --nocapture
node --test web/verify_node.mjs
node web/verify_playwright.mjs
```
