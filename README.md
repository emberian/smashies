# Smashies

Smashies is a Solana research project for shielded cash, private orders and trading venues. A wallet keeps the openings to its notes. An order, called a **MiniSmashie**, commits a bounded spend and its destination. A keeper can submit a qualifying fill without receiving the maker’s wallet signing key.

[Wallet guide](docs/guide/README.md) · [Markets and private sync](docs/guide/MARKETS_AND_PRIVATE_SYNC.md) · [Keeper and venue manual](docs/guide/KEEPER_AND_VENUES.md) · [Wire format](docs/guide/WIRE_SPEC.md) · [Proof ledger](docs/guide/AUDIT_AND_PROOFS.md) · [Architecture](ARCHITECTURE.md) · [Paper (LaTeX)](docs/paper/smashies.tex)

**Use test assets only.** The protocol below describes the intended settlement contract. The complete link from a private witness to an accepted on-chain transaction remains **[Open]**. In particular, a well-formed proof and a valid terminal opening alone cannot authorize a spend. Action 5 can update a funded AMM commitment or settle against measured external reserve changes. The public checker still cannot establish every private reserve calculation. End-to-end zero knowledge, the `common128` security target and refinement of the deployed machine remain unestablished.

## What a valid action requires

| Action | Required relation |
|---|---|
| Deposit, transfer or withdraw | Conserve integer amounts by asset, including LP shares. Position notes must follow the lease path. Match external flows to actual SPL reserve changes. A private transfer has zero external delta. |
| Carve, fill or cancel | Bind the current escrow, generation, beneficiary, spend limit and cancellation authority. Check the full Limit, one-cancels-the-other (OCO) or scheduled dollar-cost averaging (DCA) predicate. |
| Cross or trade at a venue | Agree on one confidential lot at a live Pyth price, respect pool reserves or account for mutually exclusive outcome claims. |
| Perpetuals, actions 11–14 | Reserve the full bounded claim for both legs. Pay one shielded A note on close or expiry, or extend a solvent lease with a branch-1 heartbeat. |
| PropVault, action 15 | Commit to salted inventory and flow, check a direction-specific quote, enforce public risk limits and account for LP supply. |

The [browser laboratory](web/README.md) supports eight asset codes and 15 actions. Try a cross-margin lease, split a trade against a cumulative quote, pin a matcher or authorize a test transfer with a secret covenant. The Privacy tab includes local examples and [keeper-backed EpochPIR](docs/guide/MARKETS_AND_PRIVATE_SYNC.md#epochpir-and-local-verification) for notes and active gap digests. Settlement still uses spent PDAs.

Only commitments `cm` enter the note tree. Sixteen levels of four-way SHA-256 nodes hold 4,294,967,296 notes per tree. A 30-bit epoch counter gives 2⁶² positions over the vault lifetime, about 4.61 × 10¹⁸ including dummies. A rolling window retains 64 roots. Permanent spent-address records keyed by `nf` prevent reuse even after a root ages out. The pair-append cost model gives 2,915 CU using sixteen `sol_sha256` calls, below 3,500 CU **[Derived]**. The model covers the append alone.

The order design compares full 64-bit Pyth prices in millionths against `lo_e6` and `hi_e6`, checks confidence and slippage, and combines those tests with a 16 × 16 `SecretLut2D` regime. Zero-Rug means the successful transition must respect the committed spend and payee. Execution, inclusion, secrecy from a delegated prover and recovery of lost openings are separate concerns.

## ZK-SPLIFF

Short-Integer Positive-Cone Lattice Folding uses the [PositiveConeGram](https://github.com/emberian/spliff.git) Lean dependency. [Smashies.Spliff.SpliffAbi](lean/Smashies/Spliff/SpliffAbi.lean) fixes 128 columns of 32,768 bits each. The producer commits to the witness and mask bank before the Bin1 projection. It folds 128 columns to 14 and runs 15 masked quadratic rounds over `Fp3` above `2^61 − 1`. A third commitment precedes 12 outer rounds over 4,096 rows. The rank-seven terminal commitment uses eight degree-32 slots over `P_LS = 2^31 − 399`. One weight-23 challenge binds a 4,096-coordinate opening.

The [SPLF proof](docs/guide/WIRE_SPEC.md#proof-frame) is 40,520 bytes (39.57 KiB). Both the proof and the 288-byte statement start with `SPLF\x00`. Matrices derive from `Smashies/SPLIFF/`. The [browser](web/README.md) builds 27 unsigned Solana v1 templates for a funded Limit fill. They cover one refundable 42,664-byte scratch allocation (0.2978 SOL at the model rate), eleven proof uploads, sealing, both verification stages and settlement. Reusable parameter pages are separate. The proof format and transaction version are independent. The [measurement ledger](docs/guide/AUDIT_AND_PROOFS.md#guest-measurements) lists signed transaction sizes and compute units by stage.

The [positive-cone theorem](lean/Smashies/Spliff/ConeSemantics.lean) covers all 32,768 rows, including 27,648 rows of SHA-256 compression. The [library bridge](lean/Smashies/Spliff/SpliffCoreBridge.lean) uses SpliffCore at `f8e349c`. The [three master theorems](lean/Smashies/System/MasterSystemTheorems.lean) cover checked histories, progress and modeled privacy under the [listed premises](docs/guide/AUDIT_AND_PROOFS.md#three-master-system-theorems).

[Settlement options](docs/guide/WIRE_SPEC.md#optional-order-and-exit-instructions) include an external router CPI with reserve checks, refund-locked delegated cancellation and a PropVault redemption ticket with a 150-slot grace period. Vaults record both mint decimals, including wSOL 9 and USDC 6. Priced settlement allows up to 20 slots of staging while the live price and confidence still match.

## Running a keeper

Users need SOL for fees and account funding. For local proving, watch the public Pyth stream and relay only a qualifying `.smashrelay`. Sharing a `.minismash` gives the recipient private information. A maker-owned or attested remote prover is an optional design with additional trust assumptions. See [blind keepers](docs/guide/KEEPER_AND_VENUES.md#blind-keepers) and [dark crossing](docs/guide/KEEPER_AND_VENUES.md#dark-midpoint-crossing).

### Park-to-rent keeper leases

Base cash, venues and local proving require zero `$DREGG`. The optional [keeper lease](docs/guide/KEEPER_AND_VENUES.md#park-to-rent-keeper-leases) uses only the six-decimal classic SPL mint `XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump`. An operator bonds at least 1,000 tokens in the `SPLFKPR1` registry. The [keeper, browser and native client](docs/guide/TEE_ATTESTATION.md) verify a fresh enclave quote and the stealth address off chain before encrypting an opening. Registration records the commitments alone.

A user parks refundable principal and can fund a separate bounty for progress on one order or perpetual lease. Only the owner can close, including after the operator retires. **[Tested]** In [LiteSVM](crates/smashies-tests/src/dregg.rs), parking 500 with a 20 bounty pool paid 10 for the first DCA slice. Cancellation earned zero. Closing returned 510 to the owner.

## Build and check

Use Lean 4.37.1, the pinned Lake dependency, Rust and Cargo, Node, Playwright and Chromium. From the repository root run the following gates.

```sh
set -eu
./.github/scripts/check-lean.sh
shasum -a 256 target/deploy/smashies.so
cargo test --locked -p smashies-keeper
cargo test --locked --release -p smashies-tests -- --nocapture
SMASHIES_JS_PROVER=1 cargo test --locked --release -p smashies-tests -- --nocapture
node --test web/test/verify_node.mjs
node web/test/verify_fallback.mjs
node web/test/verify_webgpu.mjs
node web/test/verify_playwright.mjs
# On macOS
(cd ios && swift test -c release)
```

Try the [CLI rehearsal](docs/guide/KEEPER_AND_VENUES.md#local-cli-rehearsal), inspect the [static browser](web/README.md) or [compare ELF bytes](docs/guide/WIRE_SPEC.md#reproduce-and-compare). No Mainnet deployment is asserted. Rebuild the paper by running `pdflatex -halt-on-error smashies.tex` twice from `docs/paper/`.

[GNU AGPL-3.0-only](LICENSE)
