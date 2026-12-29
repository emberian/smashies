# Audit and proof boundaries

[Overview](../../README.md) · [Wallet](README.md) · [Wire](WIRE_SPEC.md) · [Keeper](KEEPER_AND_VENUES.md) · [Paper](../paper/smashies.pdf)

**Research software.** A status-2 receipt says the guest’s research checks succeeded. A theorem that all such receipts certify the complete private action is **[Open]**. Never infer custody safety, a live deployment or a composed `common128` guarantee from this guide.

## Read the labels literally

| Label | Evidence required |
|---|---|
| **[Mechanized]** | An exact kernel-checked proposition, including its premises and quantifiers |
| **[Tested]** | An identified executable, input and observation. A negative test covers that input |
| **[Derived]** | An argument or calculation whose assumptions can be checked separately |
| **[Assumed]** | A security or runtime premise taken as external to the result |
| **[Open]** | A missing construction, correspondence, measurement or proof |

The seL4 standard here means tracking each refinement claim back to the executable and its environment. The desired chain is `committed successful machine turn → guest checks → true statement and private witness → authorized accounting transition → history invariant`. The implications have different evidence. In particular, showing that a producer checks a witness does not show that every accepting verifier input came from that producer.

## Imported results

The [Lake dependency](../../lean/lakefile.lean) is [PositiveConeGram at e86440e7](https://github.com/emberian/spliff/tree/e86440e7a2f39af1ff92fcd15daa7b6b587eff46/lean/PositiveConeGram). Read declarations under `lean/.lake/packages/PositiveConeGram/lean/PositiveConeGram/` in a provisioned checkout. The prefix in this table is `PositiveConeGram.`.

| Declaration | Exact scope |
|---|---|
| **[Mechanized]** `TopLevel.compileDag_sat_iff` | Given `WfDag` and `DistinctInputs`, existence of integer wires making all compiled affine rows binary is equivalent to existence of a Boolean environment satisfying that DAG. No statement about the particular emitted cone follows without a correspondence proof. |
| **[Mechanized]** `SchwartzZippel.int8_sym_tau17_k64_lt_2neg128` | `romPerQueryGramError 64 255 17 < Frac.twoNeg 128`. Per-query Gram error expression for the 255-element alphabet. |
| **[Mechanized]** `TopLevel.closed_affine_gram_soundness` | With a well-formed DAG, affine rewind family, bounded reference openings, accepted anchor and arithmetic hypotheses, the disjunction includes commitment collisions, bad projection or Gram events, or satisfying openings for all columns. It requires positive `theta`. |
| **[Mechanized]** `Extraction.AcceptGram` | A defined predicate covering projection norms, symmetry, folded norms, commitment and projection maps, the linear tie V6 and quadratic tie V7. Its definition alone proves no public-port check V8. |
| **[Mechanized]** `SecurityReduction.CertifiedStrictProfile` | A decidable **predicate** on `GramParams`. The imported `SecurityReduction.profileB4_strict_certified` covers its own B4 records. See the v2 distinction below. |

**[Open]** No declaration named `per_column_public_io_gram_soundness_or_msis` appears in the pinned Lean library. Do not attribute a per-column public-I/O theorem to this revision. In particular `closed_affine_gram_soundness` has different premises and a different conclusion. The application must bind the Boolean DAG, its public inputs, cross-column routes, commitments and verifier transcript.

### Which parameter set is certified?

[SpliffAbi](../../lean/Smashies/SpliffAbi.lean) defines `smashiesGramParams` by overriding `profileB4_strict_M20_K64`. Compare the actual records before instantiating a result.

| Quantity | Imported B4 strict K64 | Smashies v2 |
|---|---:|---:|
| Modulus | 2,147,483,137 × 2,147,478,017 | 2,147,483,249 |
| M | 1,048,576 | 32,768 |
| Rank × degree | 7 × 256 | 7 × 256 |
| Fold width | 17 | 14 |
| Projection rows | 256 | 256 |
| `beta0`, `bProj` | 1,024 and 36,864 | 182 and 6,552 |
| `theta` | 0 | 0 |

**[Mechanized]** `Smashies.SpliffAbi.fold_error` proves both `romPerQueryGramError 64 255 14 < Frac.twoNeg 105` and **`¬ CertifiedStrictProfile smashiesGramParams`**. The exact integer inequalities in `fold_interval` put the negative base-two logarithm of that error strictly between 105.87 and 105.88 (about 105.9). The imported width-17 result cannot be applied to width 14. `spliff_abi_arithmetic_sound` checks a separate set of arithmetic facts including the row partition, a P61 no-wrap bound, digit coverage, 66-bit sums, 128-bit products, response differences and the numeric append-cost inequality. `challenge_space` proves the signed challenge set has more than `2^131` elements. Cardinality alone says nothing about uniformity or the complete protocol.

### Ring arithmetic and security claims

**[Mechanized]** `Smashies.SpliffAbi.ls_parameters` checks `P_LS = 2^31 − 399`, its residue 17 modulo 32, `P_LS^32 ≡ 1` and `P_LS^16 ≢ 1` modulo 512, and `2^8 × 8^4 < P_LS`. It also checks the lazy reduction bound `(P_LS − 1) + 4 × (P_LS − 1)^2 < 2^64` and coverage of centered residues by eight base-15 digits in [−7,7]. The output dimension is 1,792.

**[Derived]** The former BabyBear modulus admitted a fully split transform because 512 divides its predecessor. In v2, the partial transform gives eight irreducible factors `X^32 − ζ_s`. For distinct ternary challenges the difference has infinity norm at most 2. The small-element criterion applies since `2 < P_LS^(1/8)/√8 ≈ 5.1874`. Thus every such nonzero difference is a unit. This uses [Lyubashevsky and Seiler, EUROCRYPT 2018, Theorem 1.1 and Corollary 1.2](https://crypto.ethz.ch/publications/files/LyuSei17.pdf#page=5). The external theorem itself is outside the local Lean proof.

**[Mechanized]** The integer comparisons in `Smashies.SpliffAbi.post_forking_accounting` check a supplied scaling only. The inputs remain assumptions.

**[Assumed]** A calculator based on the Chen–GSA model or a Chailloux–Loyer sieving estimate uses heuristics. A rational root-Hermite comparison, even when proved exactly, would only certify that comparison. A classical Bellare–Neven forking argument would require a reduction for this transcript, query accounting and explicit loss. It would still need separate justification for a quantum random oracle.

**[Open]** No composed bit count follows from these entries. The ledger must account for each projection, Gram and sumcheck event, commitment binding and hiding, rejection sampling, hash preimage and collision requirements, multi-user queries and composition over the actual state machine. The project target remains `common128`.

## Local results

The following rows are **[Mechanized]** with the stated premises. Names are relative to `Smashies.`. File names and Lean namespaces can differ. In particular `SpliffCircuit.lean` declares `Smashies.Spliff.*`, and `SbpfDecode.lean` declares `Smashies.Sbpf.*`.

| File and names | What follows |
|---|---|
| [SpliffField](../../lean/Smashies/SpliffField.lean) · `Spliff.pls_prime`, `pls_generator_surj` | Coprimality for every positive canonical residue and coverage by powers of 3. |
| [SpliffField](../../lean/Smashies/SpliffField.lean) · `Spliff.Fp3.cubic_relation`, `euler_residue`, `mul_comm`, `add_assoc`, `mul_assoc`, `mul_add`, `inv_mul_cancel` | The cubic generator identity, a specific exponentiation result, multiplication commutativity, associativity, distributivity and inverse cancellation under the norm gcd hypothesis. |
| Same file · `Spliff.root_period`, `digits_bounded`, `recombine_base15` | The eighth and sixteenth powers of `ZETA16`, digit bounds and integer recombination when `−15^n < 2x < 15^n`. |
| Same file · `Spliff.reverse3_order`, `butterflies_get`, `ntt_forward`, `intt_normalized` | The block permutation, a butterfly output at an index below 256, the three forward layers and the normalized inverse layers on a 256-element input. These equalities describe the implementation. A general polynomial multiplication theorem would require additional work. |
| Same file · `Spliff.cdt_variance`, `checkRespBounds_iff` | Nominal Level-9 variance 27,894,275,200. The Boolean response check enforces both absolute and squared-norm limits. Length is a separate wire check. |
| [SpliffCone](../../lean/Smashies/SpliffCone.lean) · `Spliff.Cone.carry_sound` | For a sum from 0 through 7 with the two required defects summing to zero, recover low carry, high carry and parity. |
| [SpliffCircuit](../../lean/Smashies/SpliffCircuit.lean) · `Spliff.Tree.append_pair_correct`, `Spliff.Note.dummy_zero_only` | Successful pure append authenticates both fresh siblings through the returned path. A note passing the dummy guard as a dummy has value zero. These results do not identify all prior leaves or prove assembly equivalence. |
| Same file · `Spliff.Amounts.add66_no_wrap`, `mul64x64_no_wrap`, `compare64_iff`, `asset_conservation_sound` | Three bounded terms survive 66-bit reduction, a product survives 128-bit reduction, the comparison implements natural order and a successful `balanced` check gives equality of `total` for each of the five asset indices. |
| Same file · `Spliff.Policy.limit_band_iff`, `oco_disjunction_iff`, `dca_remaining_exact` | Inclusive interval, branch-specific disjunction, positive slice and strictly decreasing exact remainder. |
| Same file · `Spliff.Policy.confidence_bps_iff`, `slippage_e6_iff` | Confidence is bounded by the floor of the basis-point allowance. Slippage implies the rounded-up output floor and conversely, under the defined integer formula. |
| Same file · `Spliff.Policy.regime_2dlut_sound`, `regime_2dlut_complete` and [SecretLut2D](../../lean/Smashies/SecretLut2D.lean) | Under binary selector, index, fetch and selection equations the output equals the in-bounds cell. The specialized completeness result gives the selected bit and row-selection equality for a Boolean table. |
| [SpliffProofs](../../lean/Smashies/SpliffProofs.lean) · `Spliff.Cone.diagonal_iff`, `Spliff.Cone.select_sound` | On the evaluator’s result, equality of the sum and squared norm is equivalent to every entry being binary. With binary inputs and zero combined defect the two-way selector returns the designated bit. |
| Same file · `Spliff.Spend.membership_of_positive`, `Spliff.witness_authenticates`, `Spliff.transfer_balances` | A positive valid spend has a bounded index, matching key and authenticating path. Successful `checkWitness` gives the domain, positive-input paths, nullifiers and output commitments. For transfers it gives per-asset equality. |
| Same file · `Spliff.verify_requires_checks` | Successful `verifySpliff` implies a decoded statement, successful sumcheck and a true leaf check. This conclusion contains no witness. |
| Same file · `Spliff.accepted_opening` | From acceptance by the Lean verifier derive the wire size, canonical roots, transformed challenge length, both integer response bounds and seed equality after `recoverT` and `recoverD4`. |
| [Opening](../../lean/Smashies/SpliffOpening.lean) and [pages](../../lean/Smashies/SpliffPages.lean) · `Spliff.Wire.wire_bounds`, `SpliffPages.page_bounds` | Selected offset equalities, frame and response bounds, mapped sizes and workspace inequalities. |
| Opening · `Spliff.packed_vector`, `transform_pair`, `product_offsets`, `matVec_padded_pair` | Fixed bit-extraction examples, an ordered two-ring transform, eight slot offsets for two 256-element operands and the two-column case with the first column skipped. |
| Opening · `Spliff.canonicalRoots_iff`, `decodeZ_get`, `recoverT_get`, `recoverD4_get` | A quantifier over the three packed roots and the coordinate formulas for in-range indices. A caller must check the frame length separately. |
| [Verifier](../../lean/Smashies/SpliffVerifierAsm.lean) · `SpliffVerifierAsm.crank_bounds` | Eight Stage 1 continuations cover the row count. Four Stage 2 parts cover seven rank rows. The declaration checks selected workspace and accumulator inequalities. It gives no CU bound. |
| [State](../../lean/Smashies/State.lean) · `State.mini_smashie_zero_rug_sound` | From `ValidMiniSmashFill` obtain spend bound, beneficiary, minimum output, trigger, deadline and non-freshness after insertion. A true trigger is already a premise of the model. |
| Same file · `State.root_arithmetic_scope`, `State.fill_arithmetic_scope` | The modeled root check’s success is unchanged by replacing the next policy root and nonce. The modeled fill check’s success is unchanged by replacing the policy root and output mint. These results identify which fields require other checks. |

## From machine bytes to the book

1. **[Mechanized]** [SbpfDecode](../../lean/Smashies/SbpfDecode.lean) contains `Sbpf.decode_encode_roundtrip` for representable instructions, `raw_slot_roundtrip` for packed slots and `assemble_checked_sound`. Successful checked assembly identifies ELF bytes, static code checks, entry slot zero, padded read-only data and the exact decoded slot array.
2. **[Mechanized]** [World](../../lean/Smashies/World.lean) defines the loader and `Life`. `World.agaveInputBuffer_of_serialize` connects a successful serialization to its input predicate. `World.Turn.frame` uses the runtime commit premises to bound changed keys and preserve the lamport sum. [ProgramProofs](../../lean/Smashies/ProgramProofs.lean) gives `walk_non_dup_distinct` and `stm_eval_sound` for the account walk. Given a valid input buffer and successful [walk evaluation](../../lean/Smashies/WalkEval.lean) of `walkAccountsStm`, the latter gives account shapes and the instruction pointer, length and program ID pointer in the input-relative heap model. It does not cover every compiled handler.
3. **[Mechanized]** `ProgramProofs.ShieldedBook.total` adds notes, escrow, AMM and partition. The visible `readBook` is the aggregate liability of one vault and side. `census_value` and `census_book` show independence of the complete enumeration. For prior liability and reserve `x,r` and subsequent `y,s`, `Posting` requires `x+s=y+r` or `x=y ∧ r≤s`. `Posting.backed` carries `x≤r` to `y≤s`. `shielded_backing` requires a **post-state opening equality** between the new private total and the public liability. No public snapshot can reconstruct that opening by itself.
4. **[Mechanized]** Under `Posts` and `Life` with `protectedToken`, `ProgramProofs.life_per_mint_solvency` yields a census and coverage for each external mint. Under `WritesOnly`, `nullifier_spent_irreversible` and `nullifier_once` give persistence and at most one burn per key. `Foreign` restricts external changes, including nondecrease of protected reserves. The history fixes the executable and PDA derivation.
5. **[Mechanized]** [CheckTurn](../../lean/Smashies/CheckTurn.lean) gives `CheckTurn.certify_iff`, `certified_backing` and `writable_sound`. `checked_refines` derives `Posts ∧ WritesOnly` from `Checked`. Each recorded pair needs a common complete census, the write check and a posting check **for every asset**. `checked_elf_life` combines successful checked assembly with `Life` and `Checked` to conclude backing for every complete final census, spent persistence and pairwise uniqueness of burns. `checked_program_life` specializes the result to a successful `Program.build`. `checked_elf_life_example` supplies a concrete one-instruction exit program with padded read-only bytes and a checked turn on an empty world. The production program has its own premises.
6. **[Open]** Derive those premises for every successful deployed turn, including external token changes, alias handling, instruction lowering, memory bounds, syscall behavior, rollback and loader semantics. The executable `smashies-emit check-turn FILE` checks supplied snapshots for one vault and a supplied authority. Omitted keys, provenance, complete history and correct authority derivation remain obligations of the supplier.

### Venue and custody lemmas

**[Mechanized]** `ProgramProofs.cross_of_check` derives the modeled crossing condition from a successful `checkCross?`. `checkCross_complete` proves success on a modeled cross and `checkCross_rejects_same_side` excludes equal sides. `ProgramProofs.cow_cross_zero_rug_conservation` assumes `Cross` for two legs, including opposite sides, complementary payments, floors and delivery. It derives the crossed floors, recipient identities and total conservation. `partition_predecessor` describes the possible last steps and `partition_split_redeem_conservation` is an induction over `PartitionLife`, with one backed winning supply after resolution. `dca_rollover_conservation` assumes a positive partial slice and a strictly later wrapped slot. `amm_swap_product` proves the floor-rounded product inequality in naturals. `measured_transfer_balanced` assumes both monotonicity and the two measured differences. `scratch_close_lamport_balanced` concerns the modeled refund with its key and amount conditions. None of these results extracts private amounts from a receipt.

### Funded settlement

**[Mechanized]** `Smashies.Spliff.fill_debit` assumes a successful `checkWitness` and action 5. It gives both reserve hashes, the nondecreasing product and direction-specific credit and debit equalities. [Mini.privateOrder](../../lean/Smashies/Mini.lean) checks the initialized, registered writable pool, order and live observation, binds old and new commitments and writes the successor. No private balance is sent to the guest. **[Open]** Derive that witness from an accepted receipt, then link its balances to the complete history. An unchanged public liability alone cannot supply the private opening needed by `shielded_backing`.

## The remaining cryptographic boundary

- **[Tested]** [SpliffWitness](../../lean/Smashies/SpliffWitness.lean) defines the local witness predicate, [SpliffTrace](../../lean/Smashies/SpliffTrace.lean) builds columns and [SpliffGram](../../lean/Smashies/SpliffGram.lean) computes commitments, projections and routes. `fixture-spliff` accepts the empty root `E7` as a sentinel for the computed anchor and rejects a different supplied root unless it matches the generated one. A standalone fixture cannot establish that its root appears in any live vault.
- **[Derived]** The terminal seed binds 1,792 recovered commitment words and four recovered slot constants. [The transcript](WIRE_SPEC.md#transcript) identifies the exact operands. The pair-append estimate uses `531 + 7 × (85 + floor(129/2)) = 1574` CU. This is a model for one operation.
- **[Assumed]** Appropriate SHA-256 and Fiat–Shamir behavior, Module-SIS binding, hiding under the stated blinding design, independent randomness, correct Pyth authentication, trustworthy host contracts and custody controls. The numerical parameter record cannot prove these assumptions.
- **[Open]** Authenticate every folded witness stripe and every public port. Relate the compact transcript to V1–V8 and the exact order, cash and venue predicates. Establish the joint Libra and Gaussian simulation, sampler distance, rejection and restart behavior, side-channel properties, concrete quantum compilation and composition across calls. Prove that historical roots, stored escrows, beneficiary delivery, lot agreement, venue state and nullifiers correspond to those witnesses. Verify the installed program, permissions and cluster behavior independently.

## Reproduce the evidence

Use the pinned Lean 4.37.1 checkout and its cached dependency. From the repository root run the main gates.

```sh
set -eu
(cd lean && lake build && ./.lake/build/bin/smashies-audit)
./.github/scripts/check-lean.sh
./lean/.lake/build/bin/smashies-cli self-test
cargo test --locked --release -p smashies-tests -- --nocapture
SMASHIES_JS_PROVER=1 cargo test --locked --release -p smashies-tests -- --nocapture
node --test web/verify_node.mjs
node web/verify_playwright.mjs
```

[Smashies.Audit](../../lean/Smashies/Audit.lean) checks required theorem names, dependency closures, forbidden references and identity-shaped statements. Allowed standard axioms are `propext`, `Classical.choice` and `Quot.sound`. The gate cannot decide whether every hypothesis is satisfiable or describes the right system. Use [the ELF procedure](WIRE_SPEC.md#reproduce-and-compare) to check reproducibility.

### Guest measurements

[The external harness](../../crates/smashies-tests/src/lib.rs) meters signed Agave 4.3.2 LiteSVM transactions. Distinguish Stage 1 start, its eight separate continuations and the four Stage 2 calls. The 1.4 million CU budget applies per transaction. The [browser plan](WIRE_SPEC.md#transaction-size) reserves signature space, but never signs. Peak measurements do not establish worst-case bounds or live inclusion.

**[Tested]** Both prover modes passed all five tests on the 368,120-byte guest with SHA-256 `e7f056d75b9eaf673cb5fecb786953b934c0b548d0e7b4d208fa07f73e5ab3ff`. Each run logged 4,776 successful transactions and 22 expected refusals. These ranges cover selected **successful** transactions with `SMASHIES_JS_PROVER=1`, including different signer arrangements.

| Operation | Samples | Signed bytes | CU per transaction |
|---|---:|---:|---:|
| Scratch creation | 40 | 332 | 150 |
| Proof upload | 360 | 3,587–4,055 | 73,651–81,847 |
| Stage 1 start | 36 | 604–700 | 253,752–260,793 |
| Stage 1 continuation | 288 | 283–379 | 1,074,249–1,241,485 |
| Stage 2 part | 139 | 283–379 | 1,237,916–1,270,181 |
| Funded fill | 4 | 513 | 16,481–25,509 |
| Paired cross | 1 | 742 | 28,951 |

Counts include tests that stop before settlement. The browser’s single-uploader Limit plan peaks at 4,023 bytes. Recheck sizes after choosing real signers and addresses. Keep the `MEASURE` lines with the prover mode and guest digest.

### Independent lean-audit-kit run

Use a prebuilt `lean-audit-kit` with the same compiler, matching IR and private artifacts. Set `LEAN_AUDIT` to its absolute binary path if it is outside the default sibling checkout. The following commands use `lake env` to expose both the project and dependency libraries. Run from the repository root.

```sh
set -eu
mkdir -p target/audit
cd lean
audit="${LEAN_AUDIT:-../../lean-audit-kit/.lake/build/bin/lean-audit}"
test -x "$audit"
lake build
lake env "$audit" --compiled --kernel --json ../target/audit/kernel.json \
  Smashies.SpliffAbi Smashies.SpliffCircuit Smashies.SpliffField \
  Smashies.SpliffCone Smashies.SpliffOpening Smashies.SpliffPages Smashies.SpliffProofs \
  Smashies.SpliffVerifierAsm Smashies.ProgramProofs Smashies.SbpfDecode Smashies.CheckTurn
lake env "$audit" --mutate --json ../target/audit/mutate.json \
  Smashies.SpliffAbi Smashies.SpliffCircuit
lake env "$audit" --mutate --json ../target/audit/mutate-wire.json \
  Smashies.SpliffField Smashies.SpliffOpening Smashies.SpliffPages \
  Smashies.SpliffVerifierAsm Smashies.SpliffProofs
```

**[Tested]** The eleven-module v2 snapshot with `intt_normalized` and `recoverD4_get` replayed 481 theorem entries and inspected 2,515 compiled bodies. It reported 0 P0, 16 P1, 222 P2 and no analysis errors. The axiom union was `propext`, `Classical.choice` and `Quot.sound`. The compiled graph flagged three list rescans, two through `Amounts.total` and one through `readBook`. The selected roots omit, among others, the CLI, witness and trace builders, guest dispatch, custody and venue handlers.

**[Open]** P1 findings include allocation, recursion and sharing. The tool detected no specification use of the four sets of cone ports or the note salt. At P2 it found no caller that discharged the hypotheses of `accepted_opening`, `fill_debit` or `checked_program_life` without further premises. Check those premises against the intended deployment. An absent caller does not imply a false theorem.

**[Tested]** The two-module mutation check tested 54 variants. Kernel replay killed 45, generated witnesses refuted six, three were inconclusive and zero survived. In a separate five-module run **before** the added coordinate and layout lemmas, 6 of 200 variants were killed, 16 were inconclusive and 178 survived. They included changes to slot indexing, decoding, canonical roots and the recovery equations. An implication that simply exposes a called check can continue to hold when the called function changes. Such survivors identify gaps in the propositions tested. They do not by themselves establish a runtime defect.

An earlier run had seven survivors involving `SPLIFF_Z_MAX`, `Amounts.total` and `Note.dummyOK`. The new `fold_bound`, `Amounts.total_cons` and `Note.dummy_iff` lemmas check the sum of selected fold coefficients, each asset contribution and both settings of the dummy flag. The repeated-append finding in `SpliffPages.emptyRoots` cleared after preallocating the buffer. Inspect errors, selected modules, theorem premises, axioms and inconclusive cases in the JSON. Keep the reports with the tested revision, feature set, packet measurements, executable digests and logs.
