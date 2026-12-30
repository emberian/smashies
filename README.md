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
| MiniSmashie against PropVault, action 16 | Bind the current order and registered matcher, satisfy both sets of terms and advance the order and venue in one settlement. |

The guest supports eight asset codes and 16 actions. The [browser laboratory](web/README.md) lets you explore the private predicates. Try a cross-margin lease, split a trade against a cumulative quote, pin a matcher or authorize a test transfer with a secret covenant. The Privacy tab includes local examples and [keeper-backed EpochPIR](docs/guide/MARKETS_AND_PRIVATE_SYNC.md#epochpir-and-local-verification) for notes and active gap digests. The browser and Swift clients check the decoded record against an independently obtained root. With a cached hint, the keeper sends 1,960 bytes of 10-bit residues plus a five-byte tag.

Only commitments `cm` enter the note tree. Sixteen levels of four-way SHA-256 nodes hold 4,294,967,296 notes per tree. A 30-bit epoch counter gives 2⁶² positions over the vault lifetime, about 4.61 × 10¹⁸ including dummies. A rolling window retains 64 roots. Each vault fixes its [replay protection](docs/guide/WIRE_SPEC.md#sharded-nullifier-settlement) at byte 386. Mode 0 creates permanent `SPLFSPNT` records. Mode 1 splits active and all-time gaps in 120-byte `SPLFTCH1` shards selected by the first nullifier byte. Once funded, a shard adds zero permanent rent per spend. Both modes retain burns across rollover.

The pair-append cost model gives 2,915 CU using sixteen `sol_sha256` calls, below 3,500 CU **[Derived]**. The model covers the append alone.

The order design compares full 64-bit Pyth prices in millionths against `lo_e6` and `hi_e6`, checks confidence and slippage, and combines those tests with a 16 × 16 `SecretLut2D` regime. Zero-Rug means the successful transition must respect the committed spend and payee. Execution, inclusion, secrecy from a delegated prover and recovery of lost openings are separate concerns.

## ZK-SPLIFF

Short-Integer Positive-Cone Lattice Folding uses the [PositiveConeGram](https://github.com/emberian/spliff.git) Lean dependency. [Smashies.Spliff.SpliffAbi](lean/Smashies/Spliff/SpliffAbi.lean) fixes 128 columns of 32,768 bits each. The producer commits to the witness and mask bank before the Bin1 projection. It folds 128 columns to 14 and runs 15 masked quadratic rounds over `Fp3` above `2^61 − 1`. The third root `u3` binds the folded data before a 12-round outer sumcheck over 4,096 rows. [Authenticating those evaluations against all three roots](docs/guide/AUDIT_AND_PROOFS.md#local-results) remains open. The rank-seven terminal commitment uses eight degree-32 slots over `P_LS = 2^31 − 399`. One weight-23 challenge binds a 4,096-coordinate opening.

The [SPLF proof](docs/guide/WIRE_SPEC.md#proof-frame) is 40,520 bytes (39.57 KiB). Both the proof and the 288-byte statement start with `SPLF\x00`. Matrices derive from `Smashies/SPLIFF/`. The [browser](web/README.md) builds 27 unsigned Solana v1 templates for a funded Limit fill. They cover one refundable 42,664-byte scratch allocation (0.2978 SOL at the model rate), eleven proof uploads, sealing, both verification stages and settlement. With signature slots the plan totals 48,495 bytes. The largest packet uses 4,023 of 4,096 bytes. Reusable parameter pages are separate. The proof format and transaction version are independent. The [measurement ledger](docs/guide/AUDIT_AND_PROOFS.md#guest-measurements) lists signed transaction sizes and compute units by stage.

The [positive-cone theorem](lean/Smashies/Spliff/ConeSemantics.lean) covers all 32,768 rows, including 27,648 rows of SHA-256 compression. The [library bridge](lean/Smashies/Spliff/SpliffCoreBridge.lean) uses SpliffCore at `f8e349c`. The [three master theorems](lean/Smashies/System/MasterSystemTheorems.lean) cover checked histories, progress and modeled privacy under the [listed premises](docs/guide/AUDIT_AND_PROOFS.md#three-master-system-theorems).

[Settlement options](docs/guide/WIRE_SPEC.md#optional-order-and-exit-instructions) include an external router CPI with reserve checks, refund-locked delegated cancellation and a PropVault redemption ticket with a 150-slot grace period. [Opcode 33](docs/guide/WIRE_SPEC.md#minismashie-to-propvault) fills directly against a PropVault for equal-decimal pairs. [Opcode 34](docs/guide/WIRE_SPEC.md#public-perpetual-markets) registers a 128-byte perpetual market whose six public aggregates and zero salt let a trader reconstruct the market without operator assistance. Position openings stay private. Vaults record both mint decimals, including wSOL 9 and USDC 6. Priced settlement allows up to 20 slots of staging while the live price and confidence still match.

## Running a keeper

Users need SOL for fees and account funding. For local proving, watch the public Pyth stream and relay only a qualifying `.smashrelay`. Sharing a `.minismash` gives the recipient private information. For remote proving, a maker can use a personal host or verify an SEV-SNP, Nitro or TDX v4 quote before encrypting an opening. Delegation depends on the measured program and hardware. See [blind keepers](docs/guide/KEEPER_AND_VENUES.md#blind-keepers) and [dark crossing](docs/guide/KEEPER_AND_VENUES.md#dark-midpoint-crossing).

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

Try the [CLI rehearsal](docs/guide/KEEPER_AND_VENUES.md#local-cli-rehearsal), inspect the [static browser](web/README.md) or [compare ELF bytes](docs/guide/WIRE_SPEC.md#reproduce-and-compare). The local `smashies.so` is 783,056 bytes with SHA-256 `027b191ccca0ba10382c00179e6386b738e4f1a10574e8f22efa3a7fa2b842a8`. The [Limit fixture](docs/guide/WIRE_SPEC.md#reproduce-and-compare) has proof SHA-256 `32ea7081a978e3e5765c19503ba46913c48cc1c35ffb7452a54d95c0dbc10246`. These identify the local build and test vector. No Mainnet deployment is asserted.

Build the [paper](docs/paper/smashies.tex) from the repository root. Keep the PDF and auxiliary files in the ignored output directory.

```sh
set -eu
mkdir -p target/paper
for pass in 1 2
do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$PWD/target/paper" docs/paper/smashies.tex
done
```

[GNU AGPL-3.0-only](LICENSE)
