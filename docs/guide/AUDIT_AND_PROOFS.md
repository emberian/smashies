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
| Same file · `Spliff.Amounts.add66_no_wrap`, `mul64x64_no_wrap`, `compare64_iff`, `asset_conservation_sound` | Three bounded terms survive 66-bit reduction, a product survives 128-bit reduction, the comparison implements natural order and a successful `balanced` check gives equality of `total` for each of the eight asset indices. |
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
3. **[Mechanized]** `ProgramProofs.ShieldedBook.total` adds notes, escrow, AMM, partition, perps and PropVault cash. The visible `readBook` is the aggregate liability of one vault and side. `census_value` and `census_book` show independence of the complete enumeration. For prior liability and reserve `x,r` and subsequent `y,s`, `Posting` requires `x+s=y+r` or `x=y ∧ r≤s`. `Posting.backed` carries `x≤r` to `y≤s`. `shielded_backing` requires a **post-state opening equality** between the new private total and the public liability. No public snapshot can reconstruct that opening by itself.
4. **[Mechanized]** Under `Posts` and `Life` with `protectedToken`, `ProgramProofs.life_per_mint_solvency` yields a census and coverage for each external mint. Under `WritesOnly`, `nullifier_spent_irreversible` and `nullifier_once` give persistence and at most one burn per key. `Foreign` restricts external changes, including nondecrease of protected reserves. The history fixes the executable and PDA derivation.
5. **[Mechanized]** [CheckTurn](../../lean/Smashies/CheckTurn.lean) gives `CheckTurn.certify_iff`, `certified_backing` and `writable_sound`. `checked_refines` derives `Posts ∧ WritesOnly` from `Checked`. Each recorded pair needs a common complete census, the write check and a posting check **for every asset**. `checked_elf_life` combines successful checked assembly with `Life` and `Checked` to conclude backing for every complete final census, spent persistence and pairwise uniqueness of burns. `checked_program_life` specializes the result to a successful `Program.build`. `checked_elf_life_example` supplies a concrete one-instruction exit program with padded read-only bytes and a checked turn on an empty world. The production program has its own premises.
6. **[Open]** Derive those premises for every successful deployed turn, including external token changes, alias handling, instruction lowering, memory bounds, syscall behavior, rollback and loader semantics. The executable `smashies-emit check-turn FILE` checks supplied snapshots for one vault and a supplied authority. Omitted keys, provenance, complete history and correct authority derivation remain obligations of the supplier.

### Venue and custody lemmas

**[Mechanized]** `ProgramProofs.cross_of_check` derives the modeled crossing condition from a successful `checkCross?`. `checkCross_complete` proves success on a modeled cross and `checkCross_rejects_same_side` excludes equal sides. `ProgramProofs.cow_cross_zero_rug_conservation` assumes `Cross` for two legs, including opposite sides, complementary payments, floors and delivery. It derives the crossed floors, recipient identities and total conservation. `partition_predecessor` describes the possible last steps and `partition_split_redeem_conservation` is an induction over `PartitionLife`, with one backed winning supply after resolution. `dca_rollover_conservation` assumes a positive partial slice and a strictly later wrapped slot. `amm_swap_product` proves the floor-rounded product inequality in naturals. `measured_transfer_balanced` assumes both monotonicity and the two measured differences. `scratch_close_lamport_balanced` concerns the modeled refund with its key and amount conditions. None of these results extracts private amounts from a receipt.

### Funded settlement

**[Mechanized]** `Smashies.Spliff.fill_debit` assumes a successful `checkWitness` and action 5. It gives both reserve hashes, the nondecreasing product and direction-specific credit and debit equalities. [Mini.privateOrder](../../lean/Smashies/Mini.lean) checks the initialized, registered writable pool, order and live observation, binds old and new commitments and writes the successor. No private balance is sent to the guest. **[Open]** Derive that witness from an accepted receipt, then link its balances to the complete history. An unchanged public liability alone cannot supply the private opening needed by `shielded_backing`.

### Markets, covenants and retrieval

| Source and declaration | Evidence and limit |
|---|---|
| [PerpProofs](../../lean/Smashies/PerpProofs.lean) · `Smashies.Perp.witness_open`, `witness_cash_payout`, `witness_rollover` | **[Mechanized]** Decompose successful `checkWitness` with dispatch premises. [Perps](../../lean/Smashies/Perps.lean) proves the clamp, maintenance and expiry arithmetic. Public verification still needs a witness-extraction argument. |
| [PropAmm](../../lean/Smashies/PropAmm.lean) · `split_order_exact_impact_invariance`, `no_toxic_drain_sound`, `rebase_preserves_peak` | **[Mechanized]** The exact directional impact telescopes before rounding. The mark bounds require successful risk checks. Supply changes need the stated rebasing premises. |
| [PropProofs](../../lean/Smashies/PropProofs.lean) · `Smashies.Spliff.prop_fill_witness`, `prop_mint_witness`, `prop_burn_witness`, `witness_covenants` | **[Mechanized]** Conditional on successful host checking and applicable action, branch and asset hypotheses. An accepted proof file or a custom cone digest supplies none of these hypotheses by itself. |
| [ProgramProofs](../../lean/Smashies/ProgramProofs.lean) · `perp_settlement_backed`, `prop_post_conserves` | **[Mechanized]** Bounded posted debits preserve the modeled book. **[Open]** Prove those debits and the private opening correspondence along every accepted guest execution. |
| [EpochPir](../../lean/Smashies/EpochPir.lean) · `decrypt_response`, `vpir_merkle_sound_or_located_collision` | **[Mechanized]** The byte decoder needs a strict error margin. Shard integrity requires an honest tree with the supplied root and gives an equality or a located collision. |
| [TachyonNullifiers](../../lean/Smashies/TachyonNullifiers.lean) · `nonmembership_sound_or_located_collision`, `union_path` | **[Mechanized]** An authenticated gap in an honest tree excludes the key or exposes a collision. **[Open]** The current guest uses spent PDAs. |
| [DiversifiedStealth](../../lean/Smashies/DiversifiedStealth.lean) · `Smashies.Stealth.roundtrip`, `fo_reencrypt_rejects_tampered_ciphertext` | **[Mechanized]** Honest model recovery and rejection of inconsistent re-encryption. **[Open]** Concrete security, unlinkability and implementation timing. |

Read the [market and sync examples](MARKETS_AND_PRIVATE_SYNC.md) for precise units, observation rules and availability assumptions. The client CLI and JS use separate implementations. The Node tests compare the address, ciphertext and recovered payload and check a selected Lean epoch entry. The browser demo uses local transport.

## Open financial systems

[FinancialCoalgebra](../../lean/Smashies/FinancialCoalgebra.lean) uses the namespace `Smashies.Coalgebra`. An environment can choose observations and actions at every step. **[Mechanized]** `always_unfold_iff` characterizes the greatest invariant, `always_infinite_stream` covers each time on any infinite run, and `always_pullback_of_refines` transports safety through a simulation preserving observations and outputs. These results quantify over accepted steps. They do not guarantee that a particular transaction will land.

| [Mechanized] result | Scope |
|---|---|
| `perp_book_always_solvent` | Distinct active IDs, exact equality of total collateral plus gain caps to the reservation, and coverage by gross cash. Heartbeats update the basis in place. |
| `perp_simultaneous_crash_spike_mass_payout_solvent`, `perp_concurrent_closes_commute` | Each lease can have its own adverse mark for the aggregate bound. For commutation, both leases must be live under the same admitted mark. Both orders have the same payments by ID and the same remaining book. |
| `prop_vault_always_per_share_drawdown_safe` | Before and after observations at positive supply stay in the benchmark list until full exit. For each pair `(N,S)` and fill ending at `(N',S')`, the invariant gives `(10000-dd) N S' ≤ 10000 N' S`. The model records post-fill peaks immediately. The executable `PropState.next` records the pre-fill mark on trades. **[Open]** Refinement of the stronger history rule. |
| `prop_multi_split_payment_dominance` | Same direction, fixed price, confidence, curve, age and unit value. Each piece starts after the earlier quantities. An initially heavy side remains heavy. Exact impact numerators telescope before rounding. |
| `witness_all_actions_balance_book` | From `checkWitness`, all 15 actions respect tagged spends and order delivery. For either mint, `Covers` prevents bucket underflow and `postBook` gives the exact external delta. A cross includes the opposing escrow and proceeds. Actual matching and correspondence to public balances remain separate. |
| `compose_two_venue_ports_always_safe`, `composed_venues_always_safe` | For two ports satisfying their local cash laws, balance all eight asset flows. The two external mint liabilities track cumulative deposits and withdrawals. Either port may sit out a step. |
| `financial_coalgebras_inhabited`, `cross_venue_basis_and_prop_fill_example` | Concrete runs include both close orders, a partial burn between fills, an escrow buying A from a vault and a second spot purchase with a 1× short. These are specification examples. |

**[Mechanized]** `honest_keeper_executes_reactive_policy` constructs a run and identifies the exact Mealy outputs on every tick. `compromised_tee_custody_backstop_always_safe` allows arbitrary proposals. The settlement filter checks the observation fields and the witness, and restricts positive spends to tagged notes or a primary fill escrow. Each tag constrains the whole note, action, slot, confidence and regime. Fills must reach the specified inbox and minimum. **[Assumed]** The user withholds unrestricted keys, the granted notes and escrows are authentic and observations are authenticated. Per-note limits give no aggregate spending budget. Availability, privacy and attestation are separate concerns.

### Frozen deployment targets

**[Mechanized, conditional]** `frozen_north_star_deployment_safety` specializes the production assembly theorem to the parsed image, its decoded slots and protected-token `Life`. In the absence of a break associated with a settled receipt it concludes final census coverage, spent persistence, at most one burn per key and a decoded, financially valid private witness for every settled receipt. Two **[Open]** hypotheses remain.

- `GuestStepRefinementTarget elf` must prove `CheckTurn.Checked` for each reachable successful turn. When a ready receipt closes, it must bind the pre-state statement, digest and proof hash to a verified proof. `guest_of_histories` gives an alternative formulation over histories.
- `SpliffExtractorTarget` must recover a witness from verifier acceptance or supply a `HardProblemBreak` for that statement and proof. `extractor_of_opening` exposes the remaining recovery premise after decoding and the verifier checks. The permitted alternatives are a nonzero short kernel vector for the actual block or leaf key modulo `P_LS`, a collision at two listed hash inputs, or a zero Fiat–Shamir seed at `preAlpha`. The proposed squared bound is four times the response norm bound. The fixed exceptional seed has one outcome in a uniform 256-bit draw. Neither the reduction nor the distribution or a composed security level follows from this interface.

### Trace routing

**[Tested]** The deterministic PropVault mint, tagged fill and redemption use 63, 50 and 45 SHA-256 compression columns. A two-spend mint fits the successor only, even after bootstrap. A redemption omits the publicly dummy right path and includes the prior state when present. A fill includes both states and the curve. The curve supplies the fill lookup table and the first two spend tags can override columns 1 and 2. The producer checks the selected cells, product tiles and digest outputs in Lean and JavaScript.

Each tagged owner plus rule costs three additional columns. Create, cancel, crossing and PropVault mint leave fewer than three free. Actions 8–10 reserve space for one rule, preferring the left spend. Other schedules admit both. Omitted preimages still require host validation. The impact operand `2f+q` can exceed 64 bits. Four 16-bit tiles cover only its low word. **[Open]** Complete range, carry and wiring enforcement by public verification. Host work can depend on the private extension and runtime behavior, so these checks give no constant-time guarantee.

**[Mechanized]** In [SpliffSchedule](../../lean/Smashies/SpliffSchedule.lean), `unpriced_covenants_absent` follows from the covenant predicate. Given a base of `b` columns and `u` included rules within a budget `B`, `priced_schedule_independent` proves `b+3u+3(B-u)=b+3B` for the executable schedule. `finished_trace_schedule` bounds successful traces and checks both array lengths. **[Tested]** The producer counts actual padded SHA blocks. Tests connect those counts to the following priced layouts.

| Layout | Columns before rules | Budget | Scheduled columns |
|---|---:|---:|---:|
| Deposit, transfer, withdrawal | 58 | 2 | 64 |
| Create, cancel, cross | 62 / 63 / 64 | 0 | 62 / 63 / 64 |
| Limit, OCO, DCA fill | 45 | 2 | 51 |
| AMM or partition, fresh / existing | 60 / 61 | 1 | 63 / 64 |
| Perp liquidity / other perp actions | 46 / 48 | 2 | 52 / 54 |
| PropVault mint / fill / redemption | 63 / 47 / 45 | 0 / 2 / 2 | 63 / 53 / 51 |

A priced transfer with neither, either or both inputs tagged used 58, 61 or 64 real columns. All 16 commitment intervals agreed, including the last witness block’s gap `[231,250)`. The six blinders remain live. The affine unit uses a masked 64-term sum. These checks cover the work bounds of the commitment and linear operations. **[Open]** Derive the entire message schedule from every successful witness in Lean and establish end-to-end timing properties.

## Boundary wiring and proposed exits

[Smashies.PublicWiringBridge](../../lean/Smashies/PublicWiringBridge.lean) uses a supplied schedule, trace and digest ports.

- **[Mechanized]** `checkPublicWiring_iff` and `boundary_defect_zero_iff` characterize the same IV, continuation and six statement-field equalities. `boundary_eqs_annihilate_horner_fp3` gives forward equality in the extension field. `schwartz_zippel_linear_fold_sound` bounds collisions by the equation count minus one over distinct base-field challenges when a boundary fails and all absolute differences are below `P_LS`.
- **[Mechanized]** `chained_columns_authenticate_multiblock_sha` lifts a supplied one-step compression law over nonempty contiguous blocks. `sha256_multiblock_padding_sound` checks two padding examples and the two-block fold identity. The wiring example uses identity compression.
- **[Mechanized]** `two_transcript_special_soundness` relates differences for two distinct ternary challenges, bounded responses and the same recovered commitment. `special_sound_extract_opening` additionally needs an inverse in every slot. `special_sound_nonvacuity_example` supplies a model instance. **[Open]** Establish those premises from verifier acceptance, authenticate every stripe and recover a valid private witness. This leaves `SpliffExtractorTarget` open.

[Smashies.UnilateralExit](../../lean/Smashies/UnilateralExit.lean) models a proposed ticket and freeze protocol.

- **[Mechanized]** `live_keeper_immune_to_disclosure_grief` covers cycles served within the grace period. `dead_keeper_allows_unilateral_unwind` requires a valid ticket, a timeout strictly beyond 150 slots and a matching opening. `escape_hatch_nonvacuity_example` instantiates the model.
- **[Mechanized]** `unilateral_perp_unwind_solvent` assumes covered reservations. `unilateral_prop_lp_unwind_exhaustive_and_fair` assumes positive burns totaling at most the supply and proves exact reserve exhaustion on full burn. `zero_salt_perp_vault_fallback_solvent` assumes vault cash covers the sum of proposed public claims.
- **[Open]** Current 184-byte `SPLFLSE1` leases commit privately to the position through `L_POSITION`. They expose no `lockedClaim = C + G`. The guest has no public-unwind instruction. Timeout alone cannot reconstruct a missing opening.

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
cargo test --locked -p smashies-keeper
cargo test --locked --release -p smashies-tests -- --nocapture
SMASHIES_JS_PROVER=1 cargo test --locked --release -p smashies-tests -- --nocapture
node --test web/verify_node.mjs
node web/verify_fallback.mjs
node web/verify_webgpu.mjs
node web/verify_playwright.mjs
# macOS
(cd ios && swift test -c release)
```

[Smashies.Audit](../../lean/Smashies/Audit.lean) checks required theorem names, dependency closures, forbidden references and identity-shaped statements. Allowed standard axioms are `propext`, `Classical.choice` and `Quot.sound`. The gate cannot decide whether every hypothesis is satisfiable or describes the right system. Use [the ELF procedure](WIRE_SPEC.md#reproduce-and-compare) to check reproducibility.

### Guest measurements

[The external harness](../../crates/smashies-tests/src/lib.rs) meters signed Agave 4.3.2 LiteSVM transactions. Distinguish Stage 1 start, its eight separate continuations and the four Stage 2 calls. The 1.4 million CU budget applies per transaction. The [browser plan](WIRE_SPEC.md#transaction-size) reserves signature space, but never signs. Peak measurements do not establish worst-case bounds or live inclusion.

**[Tested]** The candidate ELF has **495,032 bytes** and **45,432 instruction slots**, SHA-256 `a6d7ec7c436c6cd15dc7acdb744849e18f58e3805f5466d7d4593e2c8c244470`. All 10 `smashies-tests` cases passed with each prover, and all 13 `smashies-keeper` cases passed. The Lean run logged 8,616 successes and 85 expected refusals. The JavaScript run logged 8,616 successes and 85 expected refusals. The table shows successful transactions from the latter run. Signer arrangements and meter counts can vary.

| Operation | Samples | Signed bytes | CU per transaction |
|---|---:|---:|---:|
| Scratch creation | 79 | 332 | 150 |
| Proof upload | 711 | 3,587–4,055 | 73,696–81,892 |
| Stage 1 start | 75 | 604–700 | 251,895–264,043 |
| Stage 1 continuation | 584 | 283–379 | 1,074,295–1,241,531 |
| Stage 2 part | 287 | 283–379 | 1,237,961–1,270,226 |
| Funded fill | 5 | 513 | 16,526–19,550 |
| Paired cross | 1 | 742 | 42,496 |
| Perp liquidity | 3 | 480–544 | 17,868–25,433 |
| Perp open | 4 | 617 | 15,266–27,282 |
| Perp close or heartbeat | 5 | 521 | 15,154–18,128 |
| Perp expiry | 1 | 521 | 16,636 |
| PropVault | 4 | 480–600 | 14,919–26,935 |
| Register or retire | 5 | 479–687 | 3,825–12,825 |
| Open keeper lease | 4 | 568 | 3,963–11,463 |
| Claim keeper bounty | 3 | 544 | 3,865–3,884 |
| Close keeper lease | 4 | 382 | 3,627–11,127 |

**[Tested]** The earlier 463,360-byte guest with SHA-256 `116dcd8a4a5c9370532efaa704cc38e54e812008bc78d59ed16893d96849c016` passed seven tests in each mode, with 6,960 successful transactions and 41 expected refusals per run. Its measurements are historical.

Counts include tests that stop before settlement. The browser’s single-uploader Limit plan peaks at 4,023 bytes. Recheck sizes after choosing real signers and addresses. Keep the `MEASURE` lines with the prover mode and guest digest.

### Independent lean-audit-kit run

**[Tested]** Compiled and kernel inspection of `FinancialCoalgebra`, `DreggLease`, `PublicWiringBridge` and `UnilateralExit` examined 1,046 theorem entries and 998 IR bodies. It returned zero P0, zero P1, 434 P2 diagnostics and no analysis errors. The diagnostics include duplicate proof terms, compiler allocation and sharing, premises without direct callers, a closed padding example and a constructor-coverage heuristic. `boundary_pins_all_statement_fields` explicitly projects all six digests. This four-module run excludes the trace builder, compiler and guest verifier.

**[Mechanized]** In [DreggLease](../../lean/Smashies/DreggLease.lean), `registry_bond_directions`, `lease_open_funds_principal_and_pool`, `lease_claim_debits_only_bounty` and `lease_close_refunds_and_clears` check selected commands of the actual statement trees. **[Tested]** Mutation across the four modules plus `SpliffSchedule` initially left 27 keeper variants alive under a conditional deployment theorem. After adding the command checks, kernel replay killed 126 of 200, 74 were inconclusive and none survived. The checks constrain the transfer directions, arithmetic and writes before compilation. **[Open]** Prove the corresponding runtime effects under the host contracts.

Use a prebuilt `lean-audit-kit` with the same compiler, matching IR and private artifacts. Set `LEAN_AUDIT` to its absolute binary path if it is outside the default sibling checkout. The following commands use `lake env` to expose both the project and dependency libraries. Run from the repository root.

```sh
set -eu
mkdir -p target/audit
cd lean
audit="${LEAN_AUDIT:-../../lean-audit-kit/.lake/build/bin/lean-audit}"
test -x "$audit"
lake build
set -- Smashies
for src in Smashies/*.lean
do
  name=${src#Smashies/}
  set -- "$@" "Smashies.${name%.lean}"
done
lake env "$audit" --compiled --kernel --json ../target/audit/kernel.json "$@"
lake env "$audit" --compiled --kernel Smashies.FinancialCoalgebra Smashies.DreggLease Smashies.PublicWiringBridge Smashies.UnilateralExit
lake env "$audit" --only proofs --mutate Smashies.FinancialCoalgebra Smashies.DreggLease Smashies.PublicWiringBridge Smashies.UnilateralExit Smashies.SpliffSchedule
lake env "$audit" --only proofs --mutate Smashies.FinancialCoalgebra Smashies.PropAmm Smashies.Covenant Smashies.Perps
for module in Perps PropAmm Covenant EpochPir TachyonNullifiers DiversifiedStealth SpliffAbi SpliffCircuit ProgramProofs CheckTurn
do
  lake env "$audit" --mutate --json "../target/audit/mutate-$module.json" "Smashies.$module"
done
```

Use compiled and kernel inspection for the field implementation. Exclude `Smashies.SpliffField` from mutation runs because kernel reduction of its large butterfly arrays can stall. Account for every root, skipped declaration, error, timeout and inconclusive variant when interpreting coverage. Check the exact revision and dependencies of each report.

### Historical reference runs

**[Tested]** The eleven-module v2 snapshot with `intt_normalized` and `recoverD4_get` replayed 481 theorem entries and inspected 2,515 compiled bodies. It reported 0 P0, 16 P1, 222 P2 and no analysis errors. The axiom union was `propext`, `Classical.choice` and `Quot.sound`. The compiled graph flagged three list rescans, two through `Amounts.total` and one through `readBook`. The selected roots omit, among others, the CLI, witness and trace builders, guest dispatch, custody and venue handlers.

**[Open]** P1 findings include allocation, recursion and sharing. The tool detected no specification use of the four sets of cone ports or the note salt. At P2 it found no caller that discharged the hypotheses of `accepted_opening`, `fill_debit` or `checked_program_life` without further premises. Check those premises against the intended deployment. An absent caller does not imply a false theorem.

**[Tested]** The two-module mutation check tested 54 variants. Kernel replay killed 45, generated witnesses refuted six, three were inconclusive and zero survived. In a separate five-module run **before** the added coordinate and layout lemmas, 6 of 200 variants were killed, 16 were inconclusive and 178 survived. They included changes to slot indexing, decoding, canonical roots and the recovery equations. An implication that simply exposes a called check can continue to hold when the called function changes. Such survivors identify gaps in the propositions tested. They do not by themselves establish a runtime defect.

An earlier run had seven survivors involving `SPLIFF_Z_MAX`, `Amounts.total` and `Note.dummyOK`. The new `fold_bound`, `Amounts.total_cons` and `Note.dummy_iff` lemmas check the sum of selected fold coefficients, each asset contribution and both settings of the dummy flag. The repeated-append finding in `SpliffPages.emptyRoots` cleared after preallocating the buffer. Inspect errors, selected modules, theorem premises, axioms and inconclusive cases in the JSON. Keep the reports with the tested revision, feature set, packet measurements, executable digests and logs.
