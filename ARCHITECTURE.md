# Smashies architecture

[Wallet](docs/guide/README.md) · [Wire specification](docs/guide/WIRE_SPEC.md) · [Keepers](docs/guide/KEEPER_AND_VENUES.md) · [Audit](docs/guide/AUDIT_AND_PROOFS.md) · [Technical paper](docs/paper/smashies.pdf)

## The settlement contract

A vault identifies two external SPL mints and their reserves. Wallets retain openings for A, B, YES, NO, AMM-LP, PERP-POS, PERP-LP and PROP-LP notes. A successful step should consume the current private state, preserve every asset’s accounting equation over ℤ and commit to its successors. No protocol token or decryption committee participates.

```text
wallet openings + inclusion paths + private order + current observation
                  │
                  ▼
       relation and public statement (288 bytes)
                  │
                  ▼
       SPLF research transcript ────────► proof-only relay
                  │
                  ▼
       staged bytes → VerifyStage1 → VerifyStage2
                  │
           [research checks]
                  │
                  ▼
       required settlement checks → spent PDAs + new commitments
```

**Research use only.** The checker enforces a challenge hash over the recovered mask commitment and all 256 coefficients of a ring projection. The proof that the same masked evaluations, committed columns and public inputs implement the complete cash or order relation remains **[Open]**. Even a status-2 receipt is evidence for the research checks only.

**Funding a fill.** [Witness.fundedFill](lean/Smashies/Spliff/SpliffWitness.lean) opens the two previous reserves, credits the sold asset and debits the received asset. It checks positive balances, 64-bit range and a nondecreasing product. [Mini.privateOrder](lean/Smashies/Guest/Mini.lean) requires the registered, initialized pool, binds both commitments in the execution domain and writes the new digest during settlement. The reserve opening stays private. Proving this arithmetic follows from public acceptance remains **[Open]**. A paired cross uses two matched receipts. The [external fill](docs/guide/WIRE_SPEC.md#optional-order-and-exit-instructions) binds the router and unequal decimal scales, then measures both reserve deltas around the CPI.

## State and invariants

| State | Invariant the implementation must establish |
|---|---|
| Shielded note | `cm = SHA256(0x20 ‖ D ‖ asset ‖ valueLE64 ‖ ownerPk ‖ salt)`. Spend authority, a valid opening, the exact asset and an authenticated path must coincide. |
| Frontier | Sixteen 4-ary levels, 4,294,967,296 leaves, even cursor, four 32-byte slots per level and 64 historical roots. An aligned pair changes one ancestor at each level. |
| Nullifier | Bind each real input to a stable `nf`. The canonical `["spent", vault, nf]` PDA must be unique, permanent and committed in the same turn. |
| MiniSmashie | Bind policy, escrow, generation and beneficiary. Cancel, fill and both OCO branches compete for one live generation. A partial DCA fill reduces escrow and advances eligibility. |
| Venues | Opposite claims must name the same `C_lot` and oracle observation. Pool and outcome actions require authorized transitions of the committed venue state. |
| Backing | Total outstanding claims on each external mint must stay within its protected SPL reserve. Internal outcome claims are contingent and LP units represent reserve shares. |

A pair append uses sixteen 129-byte parent hashes. The cost expression in [SpliffAbi](lean/Smashies/Spliff/SpliffAbi.lean) is `531 + 16 × (85 + floor(129/2)) = 2,915 < 3,500` CU using native `sol_sha256`. **[Derived]** This estimates only the append. Measure the complete instruction separately.

## Markets and private clients

The [market guide](docs/guide/MARKETS_AND_PRIVATE_SYNC.md) follows the data across the wallet, private predicate and guest. [PerpWire](lean/Smashies/Protocol/PerpWire.lean) and [PerpGuest](lean/Smashies/Guest/PerpGuest.lean) separate the salted state opening from a public lease. The guest records a beneficiary, position commitment, maturity and status. An accepted host opening reserves collateral plus the gain ceiling. Rollover keeps that sum, cash settlement releases it. The [PropVault](lean/Smashies/Protocol/PropAmm.lean) holds public risk parameters and a commitment to private reserves, flow, peak and curve. The venue can pin a custom cone. A [covenant](lean/Smashies/Protocol/Covenant.lean) binds one note owner to a private permission rule. Both levels require independent checks of what a public receipt actually proves.

The private book has six buckets per external mint. The modeled total adds notes, order escrow, AMM, partition collateral, perps and PropVault cash. [ProgramProofs](lean/Smashies/System/ProgramProofs.lean) `perp_settlement_backed` and `prop_post_conserves` assume the relevant funding and accounting premises. Do not double count a pool and its LP claims.

The [delivery and retrieval code](web/src/private-sync.js) processes a diversified ring ciphertext and retrieves a record with its sixteen-level path. It checks the selected location against a local reference root. The [Tachyon](lean/Smashies/Protocol/TachyonNullifiers.lean) index materializes historical gaps separately from hot burns. The browser packages sample gap digests into a distinct retrieval tree. Neither that root nor the four-field index replaces guest replay protection.

## From predicate to proof

1. **Relation.** Check membership, spend authority, nullifiers, replay protection, external deltas and integer conservation by asset. Compare the full unsigned 64-bit price in millionths with `lo_e6` and `hi_e6`. Conjoin Limit, OCO or DCA logic with confidence, slippage, expiry, payee and the 16 × 16 [SecretLut2D](lean/Smashies/Spliff/SpliffCircuit.lean) regime.
2. **Positive Cone.** [PositiveConeGram](https://github.com/emberian/spliff.git) formalizes integer Boolean constraints. The budget is `K = 128` columns by `M = 32,768` rows, 27,648 SHA rows plus 5,120 arithmetic rows in each column. The [template theorem](lean/Smashies/Spliff/ConeSemantics.lean) links a Boolean column to SHA-256 compression, multiplication, lookup and addition. Application routing has additional premises.
3. **Gram fold.** Project with 256 Bin1 rows and fold 128 columns to 14 with coefficients in [−127,127]. Tie the diagonal to the linear sum (V6), the folded quadratic form to the Gram matrix (V7) and the public ports to their claimed values (V8). The design masks a 15-round degree-two sumcheck with Libra over `Fp3 = F_p[X]/(X³ − 5)`, `p = 2^61 − 1`.
4. **Opening.** Use `P_LS = 2,147,483,249` in `F_q[X]/(X^256 + 1)`. Three radix-2 layers produce eight slots modulo `X^32 − ZETA16^(2s+1)`. Each of seven output rings has 256 coefficients, encoded in balanced radix 15 between commitment layers. The [terminal opening](lean/Smashies/Spliff/SpliffOpening.lean) uses one leaf, one weight-23 ternary challenge and a Level-9 integer CDT. The verifier checks both response norms and reconstructs `T` and the full ring projection for the challenge hash.
5. **Authorization.** A fresh keypair signs one 42,664-byte scratch allocation and the first of eleven uploads. After seal, Stage 1 checks the statement and rounds, then traverses the sealed cone in reverse. Stage 2 resumes the terminal calculation over multiple transactions. Only a complete receipt can proceed to settlement, which rechecks current state and consumes it. See [transaction sizes](docs/guide/WIRE_SPEC.md#transaction-size).

**Timing rule.** The [browser trace](web/src/spliff-cone.js) keeps 128 columns in four 32-bit words per row. Its BitShuffle transpose produces contiguous words per column. On priced actions each unused covenant slot reserves three zero columns. This fixes the ring skips and linear algebra bounds for a given public layout. Only real SHA columns contribute an affine unit, selected with a 128-step mask. Message construction and local routing still follow the private witness. Each remaining note value and order threshold uses the same bit loops even if all its bits are zero. Bin1 computes two AND/popcounts and subtracts. The fold uses masks with fixed addresses. [Packing](web/src/smashies-prover.js) uses 31 or 22 bits at fixed positions. No LZ4 or Golomb–Rice compression is applied to witness-dependent data. JavaScript JIT behavior, BigInt, sampling, rejection and application validation preclude a blanket constant-time guarantee.

**Browser acceleration.** [The WebAssembly kernel](web/wasm/turbo.c) takes four unsigned products at a time and splits at bit 31. Since `4(q−1)² < 2⁶⁴` and `2³¹ ≡ 399 mod q`, a bounded accumulator can fold the high limbs once per output coefficient. A block with 128 payload rings omits transforms and slot products on rings 128–249. A full block uses those very same indices. All six blinding rings stay live. The static client retains a scalar JS path and a startup proof digest check. Neither path runs in the Lean guest.

## Trust and implementation boundaries

Lean 4.37.1 is the source for [parameters](lean/Smashies/Spliff/SpliffAbi.lean), [instructions](lean/Smashies/Guest/Program.lean), [assembly and decoding](lean/Smashies/Vm/SbpfDecode.lean) and [emission](lean/Smashies/Tools/Emit.lean). The external [LiteSVM harness](crates/smashies-tests) consumes emitted bytes and offsets. The [static browser](web/README.md) uses [generated constants](lean/Smashies/Tools/WebParams.lean). Separate simulation output, transcript tests and on-chain acceptance.

[ProgramProofs](lean/Smashies/System/ProgramProofs.lean) and [CheckTurn](lean/Smashies/System/CheckTurn.lean) reason about histories with explicit posting, census, write and host premises. The imported strict profile is separate from the Smashies application instance. Lean proves the latter fails the strict predicate. Neither a profile certificate nor a successful ELF parse proves those premises. The [audit ledger](docs/guide/AUDIT_AND_PROOFS.md) gives exact theorem names, residual obligations and reproduction steps.
