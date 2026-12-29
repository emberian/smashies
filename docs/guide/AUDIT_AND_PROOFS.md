# Audit and proof boundaries

[Overview](../../README.md) · [Wallet](README.md) · [Wire](WIRE_SPEC.md) · [Keeper](KEEPER_AND_VENUES.md) · [Paper](../paper/smashies.pdf)

## Three master system theorems

Read the first three pages of the [paper](../paper/smashies.pdf) as a specification. Start each audit by checking the quantified inputs in the declarations below. A status-2 receipt records acceptance of the guest’s staged checks. Applying a financial law to that receipt also requires the corresponding witness and state-transition premises.

| Master statement in the specification | Evidence to inspect |
|---|---|
| I · `master_theorem_I_elf_safety_and_financial_refinement` | [Machine to book](#from-machine-bytes-to-the-book), [financial invariants](#open-financial-systems) and [deployment premises](#frozen-deployment-targets). The conditional theorem also admits a sumcheck root event. |
| II · `master_theorem_II_universal_progress_and_drainability` | [Progress](#progress-and-drainability) quantifies over valid forest states and constructs a finite path. Inclusion, scheduling, available data and representable counters matter to an actual exit. |
| III · `master_theorem_III_hvzk_and_public_schedule_privacy` | [Simulator](#imported-results), [public schedule](#trace-routing) and [matcher view](#rendezvous-and-venue-composition). The three results describe different observers. |

These identifiers specify the interface proposed for `MasterSystemTheorems.lean`. At `ccc69af` the repository contains neither that module nor `SpliffCoreBridge.lean`. Check the [manifest](../../lean/lake-manifest.json) and the [ABI comparison](WIRE_SPEC.md#choose-the-matching-parameters) before attributing a library theorem or benchmark to the running guest. The source descriptions below include additional working-tree declarations where indicated.

**[Mechanized]** identifies a Lean result within its hypotheses. **[Assumed]** identifies an external dependency. Measurements give the input, executable and observation separately. A checked witness, an accepted proof, a committed transaction and a complete history each answer a different question.

## Imported results

The [Lake dependency](../../lean/lakefile.lean) in the executable snapshot selects [PositiveConeGram at e86440e7](https://github.com/emberian/spliff/tree/e86440e7a2f39af1ff92fcd15daa7b6b587eff46/lean/PositiveConeGram). The separate [SpliffCore reference](https://github.com/emberian/spliff/blob/cd00c06488dfcb21c2efb32ca50eab8f511a096f/lean/SpliffCore.lean) is `emberian/spliff` commit `cd00c06488dfcb21c2efb32ca50eab8f511a096f`. Read declarations under `lean/.lake/packages/PositiveConeGram/lean/PositiveConeGram/` in a provisioned checkout. The prefix in this table is `PositiveConeGram.`.

| Declaration | Exact scope |
|---|---|
| **[Mechanized]** `TopLevel.compileDag_sat_iff` | Given `WfDag` and `DistinctInputs`, existence of integer wires making all compiled affine rows binary is equivalent to existence of a Boolean environment satisfying that DAG. No statement about the particular emitted cone follows without a correspondence proof. |
| **[Mechanized]** `SchwartzZippel.int8_sym_tau17_k64_lt_2neg128` | `romPerQueryGramError 64 255 17 < Frac.twoNeg 128`. Per-query Gram error expression for the 255-element alphabet. |
| **[Mechanized]** `TopLevel.closed_affine_gram_soundness` | With a well-formed DAG, affine rewind family, bounded reference openings, accepted anchor and arithmetic hypotheses, the disjunction includes commitment collisions, bad projection or Gram events, or satisfying openings for all columns. It requires positive `theta`. |
| `Extraction.AcceptGram` | A defined predicate covering projection norms, symmetry, folded norms, commitment and projection maps, the linear tie V6 and quadratic tie V7. Its definition alone proves no public-port check V8. |
| `SecurityReduction.CertifiedStrictProfile` | A decidable **predicate** on `GramParams`. **[Mechanized]** `SecurityReduction.profileB4_strict_certified` covers its own B4 records. See the parameter comparison below. |

### SpliffCore results and their application

**[Mechanized]** [SystemTheorems](https://github.com/emberian/spliff/blob/cd00c06488dfcb21c2efb32ca50eab8f511a096f/lean/Spliff/SystemTheorems.lean) uses the namespace `Spliff.System`.

- `spliff_succinct_end_to_end_knowledge_soundness` distinguishes rejected malformed cones, the checked leaf sumcheck bound and a two-stage extraction statement. The latter needs a strict profile, challenge alphabets, cone dimensions, shared inputs, public ties and an acceptance fraction above its threshold. It gives a satisfying cone witness or a short Module-SIS vector. Public ports supply V8 in addition to the V1–V7 Gram relation.
- `spliff_honest_completeness_and_liveness` requires a well-formed cone, tied public inputs and binary satisfying columns. Under the listed bounds it gives honest acceptance when the projection gate passes, a nonzero success count and `(1/41)^24 < 2^−128`. For an actual retry bound below that number, each fresh attempt must have conditional failure below `1/41`. [SpliffProver](../../lean/Smashies/SpliffProver.lean) calls `projection` once per `proveTrace`, independently of terminal rejection retries.
- `spliff_zero_knowledge_simulator_hiding` uses `runSimZK`, `OnePreimage` translations for the pad, Libra and terminal masks, bounded shifts, interior acceptance and a hybrid-count premise. Instantiate the round count at 15 for the cubic-field example.

**[Mechanized]** In [ZeroKnowledge](https://github.com/emberian/spliff/blob/cd00c06488dfcb21c2efb32ca50eab8f511a096f/lean/Spliff/ZeroKnowledge.lean), `Spliff.ZK.mkSimZkView` uses no witness. `hyb1_sim_exact_filter_count_eq` equates counts even for a distinguisher observing aborts. The accepted `zTail` is uniform over the interior box in the full uniform coin experiment. `concrete_zk_simulator_mlwe_reduction` bounds the real-to-simulated advantage by the real-to-uniform-pad advantage, with no additional factor, under the rank, validity, rejection, shift and full-coin-space premises. Identifying the latter advantage with `Adv_MLWE` is **[Assumed]**. The required application bridge must connect those distributions, the serialized transcript, actual retries, cone and public ports to this experiment.

### Which parameter set is certified?

[SpliffAbi](../../lean/Smashies/SpliffAbi.lean) defines `smashiesGramParams` by overriding `profileB4_strict_M20_K64`. Compare the actual records before instantiating a result.

| Quantity | Imported B4 strict K64 | Smashies |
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

**[Mechanized]** [PlsUnitsAndDerived](../../lean/Smashies/PlsUnitsAndDerived.lean) proves the local invertibility statements without an external small-element theorem.

| Declaration | Result |
|---|---|
| `forward_slot`, `no_proper_binomial_factor`, `extGcdPoly_spec` | The actual three-layer transform evaluates at each of eight slots. The degree-32 binomial admits no proper canonical factor and the inverse has a polynomial certificate. |
| `nonzero_short_poly_unit_in_all_pls_slots` | A nonzero 256-coefficient input with squared norm at most 215 has a multiplicative inverse in every slot. |
| `bounded_coefficients_unit` | The separate coordinate criterion permits dense nonzero inputs with infinity norm at most 5. Each eight-entry block contributes at most 200. |
| `pls_unconditional_two_transcript_opening_extraction` | For distinct ternary challenges of weight at most 23 and two bounded 4,096-coordinate responses recovering the same commitment, the inverse premise is discharged. The numerator has coordinate bound `2B`. The conclusion is a slot opening. |
| `four_products_bound`, `split_fold`, `simd_accumulation_exact` | Four canonical products fit a 64-bit word. With at most 2,048 groups, the low and high sums are below `2^42` and `2^44`. The recombination `lo + 399 hi` is below `2^53` and has the exact residue. |

**[Mechanized]** The integer comparisons in `Smashies.SpliffAbi.post_forking_accounting` check a supplied scaling only. The inputs remain assumptions.

**[Assumed]** A calculator based on the Chen–GSA model or a Chailloux–Loyer sieving estimate uses heuristics. A rational root-Hermite comparison, even when proved exactly, would only certify that comparison. A classical Bellare–Neven forking argument would require a reduction for this transcript, query accounting and explicit loss. It would still need separate justification for a quantum random oracle.

No composed bit count follows from these entries. The ledger must account for each projection, Gram and sumcheck event, commitment binding and hiding, rejection sampling, hash preimage and collision requirements, multi-user queries and composition over the actual state machine. The project target remains `common128`.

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
| `ConeSemantics` · `lookup_sound`, `lookup_policy_bit_sound` | With Boolean ambient wires, prefix and room bounds, and the actual 256 bits loaded, the mux result equals the policy bit indexed by the eight supplied bits. The caller supplies the regime address. |
| [SpliffProofs](../../lean/Smashies/SpliffProofs.lean) · `Spliff.Cone.diagonal_iff`, `Spliff.Cone.select_sound` | On the evaluator’s result, equality of the sum and squared norm is equivalent to every entry being binary. With binary inputs and zero combined defect the two-way selector returns the designated bit. |
| Same file · `Spliff.Spend.membership_of_positive`, `Spliff.witness_authenticates`, `Spliff.transfer_balances` | A positive valid spend has a bounded index, matching key and authenticating path. Successful `checkWitness` gives the domain, positive-input paths, nullifiers and output commitments. For transfers it gives per-asset equality. |
| Same file · `Spliff.verify_requires_checks` | Successful `verifySpliff` implies a decoded statement, successful sumcheck and a true leaf check. This conclusion contains no witness. |
| Same file · `Spliff.accepted_opening` | From acceptance by the Lean verifier derive the wire size, canonical roots, transformed challenge length, both integer response bounds and seed equality after `recoverT` and `recoverD4`. |
| [Opening](../../lean/Smashies/SpliffOpening.lean) and [pages](../../lean/Smashies/SpliffPages.lean) · `Spliff.Wire.wire_bounds`, `SpliffPages.page_bounds` | Selected offset equalities, frame and response bounds, mapped sizes and workspace inequalities. |
| Opening · `Spliff.packed_vector`, `transform_pair`, `product_offsets`, `matVec_padded_pair` | Fixed bit-extraction examples, an ordered two-ring transform, eight slot offsets for two 256-element operands and the two-column case with the first column skipped. |
| Opening · `Spliff.canonicalRoots_iff`, `decodeZ_get`, `recoverT_get`, `recoverD4_get` | A quantifier over the three packed roots and the coordinate formulas for in-range indices. A caller must check the frame length separately. |
| [Verifier](../../lean/Smashies/SpliffVerifierAsm.lean) · `SpliffVerifierAsm.crank_bounds` | Eight Stage 1 continuations cover the row count. Four Stage 2 parts cover seven rank rows. The declaration checks selected workspace and accumulator inequalities. It gives no CU bound. |
| [PlsUnitsAndDerived](../../lean/Smashies/PlsUnitsAndDerived.lean) · `cone_encoded_size`, `cone_binary_bytes_exact` | Header plus one byte per row and three per edge. Given 32,768 rows and 117,310 edges the file has 384,706 bytes. A separate executable guard counts the reference DAG. |
| Same file · `d4_slot_projection_cancels_secret_exact`, `splf_frame_kib_ratio_exact` | Given four evaluation equalities, recovery cancels the secret terms. The frame occupies 32.15625 KiB. |
| Same file · `append_pair_syscall_cu_budget_exact`, `v1_bytes_formula`, `staged_verification_scratch_and_v1_packet_plan_exact` | The depth-seven SHA cost model gives 1,574 CU. The signed Limit template gives 25 packets totaling 40,385 bytes with a maximum of 4,023. The guest scratch size is 1,638,680 bytes. |

### Builder and compact scratch

**[Mechanized]** In the working source `ConeSemantics`, `ambientBool_of_diagonal` supplies Booleanity. `gateOp_sound` and `wideOp_sound` characterize carries. `addWords_66_no_wrap`, `mulTile_sound` and `four_column_mul64x64_sound` connect scoped constructions and their arithmetic specifications. Each use still needs its prefix, operand and wiring premises.

**[Mechanized]** [CompactScratch](../../lean/Smashies/CompactScratch.lean) proves `compact_scratch_rent_strictly_below_0_30_sol`. The proposed `96 + 32,928 + 8,192 = 41,216` bytes require 287,754,240 lamports at the model rate, about 0.2878 SOL. The original allocation requires 11,406,103,680 lamports, more than 39.6 times as much. `compact_stage2_memory_disjoint_in_32k_heap_and_8k_work` checks the 32 KiB heap and account workspace separately. `expandOneRing_words` and `one_ring_fits` describe the 2,048-byte window for `macFn`. `compactStage2_recovers_identical_T_and_D4` equates both model schedules. `circular_or_remap_virtual_adjoint_equiv` needs the weights and a `liveBound` for the selected DAG. No change to the accepted page size follows.

## From machine bytes to the book

1. **[Mechanized]** [SbpfDecode](../../lean/Smashies/SbpfDecode.lean) contains `Sbpf.decode_encode_roundtrip` for representable instructions, `raw_slot_roundtrip` for packed slots and `assemble_checked_sound`. Successful checked assembly identifies ELF bytes, static code checks, entry slot zero, padded read-only data and the exact decoded slot array.
2. **[Mechanized]** [World](../../lean/Smashies/World.lean) defines the loader and `Life`. `World.agaveInputBuffer_of_serialize` connects a successful serialization to its input predicate. `World.Turn.frame` uses the runtime commit premises to bound changed keys and preserve the lamport sum. [ProgramProofs](../../lean/Smashies/ProgramProofs.lean) gives `walk_non_dup_distinct` and `stm_eval_sound` for the account walk. Given a valid input buffer and successful [walk evaluation](../../lean/Smashies/WalkEval.lean) of `walkAccountsStm`, the latter gives account shapes and the instruction pointer, length and program ID pointer in the input-relative heap model. It does not cover every compiled handler.
3. **[Mechanized]** `ProgramProofs.ShieldedBook.total` adds notes, escrow, AMM, partition, perps and PropVault cash. The visible `readBook` is the aggregate liability of one vault and side. `census_value` and `census_book` show independence of the complete enumeration. For prior liability and reserve `x,r` and subsequent `y,s`, `Posting` requires `x+s=y+r` or `x=y ∧ r≤s`. `Posting.backed` carries `x≤r` to `y≤s`. `shielded_backing` requires a **post-state opening equality** between the new private total and the public liability. No public snapshot can reconstruct that opening by itself.
4. **[Mechanized]** Under `Posts` and `Life` with `protectedToken`, `ProgramProofs.life_per_mint_solvency` yields a census and coverage for each external mint. Under `WritesOnly`, `nullifier_spent_irreversible` and `nullifier_once` give persistence and at most one burn per key. `Foreign` restricts external changes, including nondecrease of protected reserves. The history fixes the executable and PDA derivation.
5. **[Mechanized]** [CheckTurn](../../lean/Smashies/CheckTurn.lean) gives `CheckTurn.certify_iff`, `certified_backing` and `writable_sound`. `checked_refines` derives `Posts ∧ WritesOnly` from `Checked`. Each recorded pair needs a common complete census, the write check and a posting check **for every asset**. `checked_elf_life` combines successful checked assembly with `Life` and `Checked` to conclude backing for every complete final census, spent persistence and pairwise uniqueness of burns. `checked_program_life` specializes the result to a successful `Program.build`. `checked_elf_life_example` supplies a concrete one-instruction exit program with padded read-only bytes and a checked turn on an empty world. The production program has its own premises.
6. Apply those premises for every successful deployed turn, including external token changes, alias handling, instruction lowering, memory bounds, syscall behavior, rollback and loader semantics. The executable `smashies-emit check-turn FILE` checks supplied snapshots for one vault and a supplied authority. Omitted keys, provenance, complete history and correct authority derivation remain obligations of the supplier.

### Statement lowering and guest effects

The working sources `StmSound` and `GuestRefinement` extend the trace from compiler operations to handler contracts. Check their build and audit coverage separately from the historical runs below.

| Declaration | Premises and direction |
|---|---|
| `StmSound.expr_compile_exec_sound`, `test_compileSetup_sound` | From successful expression evaluation and frame, register, spill, offset, code and compute bounds to matching VM steps. |
| `walkEval_eval_of_stmExec`, `compileEntryFunction_accepts_of_body_steps` | The former assumes a valid loader buffer and statement execution. The latter assumes body steps. Neither starts with arbitrary guest acceptance. |
| `GuestRefinement.program_handlers_never_mutate_spent_nullifier` | Given a runtime commit and `SlotNullifierSafe`, guarded writes preserve spent and sealed epoch records. |
| `funded_exec_satisfies_posting`, `ready_exec_binds_sealed_receipt` | The former uses complete censuses and `FundedHostConsistent`. The latter assumes `ReadySettleConsistent`, which already requires an authenticated anchor and successful `verifySpliff` on the sealed bytes. It relates these to the closed accounts. |
| `dregg_claim_stm_refines_book_step`, `dregg_close_stm_refines_ownerClose` | Translate claims and owner closes under their respective consistency predicates. |
| `guestStepRefinementTarget_of_turn_soundness` | Requires the joint census, write, posting and bound-receipt facts for every turn of the decoded image. |

### Venue and custody lemmas

**[Mechanized]** `ProgramProofs.cross_of_check` derives the modeled crossing condition from a successful `checkCross?`. `checkCross_complete` proves success on a modeled cross and `checkCross_rejects_same_side` excludes equal sides. `ProgramProofs.cow_cross_zero_rug_conservation` assumes `Cross` for two legs, including opposite sides, complementary payments, floors and delivery. It derives the crossed floors, recipient identities and total conservation. `partition_predecessor` describes the possible last steps and `partition_split_redeem_conservation` is an induction over `PartitionLife`, with one backed winning supply after resolution. `dca_rollover_conservation` assumes a positive partial slice and a strictly later wrapped slot. `amm_swap_product` proves the floor-rounded product inequality in naturals. `measured_transfer_balanced` assumes both monotonicity and the two measured differences. `scratch_close_lamport_balanced` concerns the modeled refund with its key and amount conditions. None of these results extracts private amounts from a receipt.

### Funded settlement

**[Mechanized]** `Smashies.Spliff.fill_debit` assumes a successful `checkWitness` and action 5. It gives both reserve hashes, the nondecreasing product and direction-specific credit and debit equalities. [Mini.privateOrder](../../lean/Smashies/Mini.lean) checks the initialized, registered writable pool, order and live observation, binds old and new commitments and writes the successor. No private balance is sent to the guest. `PlsUnitsAndDerived.zero_rug_order_fill_guarantees` gives the cap and inbox payment from the same witness premise. An unchanged public liability alone cannot supply the private opening needed by `shielded_backing`.

### Markets, covenants and retrieval

| Source and declaration | Evidence and limit |
|---|---|
| [PerpProofs](../../lean/Smashies/PerpProofs.lean) · `Smashies.Perp.witness_open`, `witness_cash_payout`, `witness_rollover` | **[Mechanized]** Decompose successful `checkWitness` with dispatch premises. [Perps](../../lean/Smashies/Perps.lean) proves the clamp, maintenance and expiry arithmetic. Public verification still needs a witness-extraction argument. |
| [PropAmm](../../lean/Smashies/PropAmm.lean) · `split_order_exact_impact_invariance`, `no_toxic_drain_sound`, `rebase_preserves_peak` | **[Mechanized]** The exact directional impact telescopes before rounding. The mark bounds require successful risk checks. Supply changes need the stated rebasing premises. |
| [PropProofs](../../lean/Smashies/PropProofs.lean) · `Smashies.Spliff.prop_fill_witness`, `prop_mint_witness`, `prop_burn_witness`, `witness_covenants` | **[Mechanized]** Conditional on successful host checking and applicable action, branch and asset hypotheses. An accepted proof file or a custom cone digest supplies none of these hypotheses by itself. |
| [ProgramProofs](../../lean/Smashies/ProgramProofs.lean) · `perp_settlement_backed`, `prop_post_conserves` | **[Mechanized]** Bounded posted debits preserve the modeled book. The caller must establish the debit and private opening. |
| [EpochPir](../../lean/Smashies/EpochPir.lean) · `decrypt_response`, `vpir_merkle_sound_or_located_collision` | **[Mechanized]** The byte decoder needs a strict error margin. Shard integrity requires an honest tree with the supplied root and gives an equality or a located collision. |
| [TachyonNullifiers](../../lean/Smashies/TachyonNullifiers.lean) · `nonmembership_sound_or_located_collision`, `union_path` | **[Mechanized]** An authenticated gap in an honest tree excludes the key or exposes a collision. The guest uses spent PDAs. |
| [DiversifiedStealth](../../lean/Smashies/DiversifiedStealth.lean) · `Smashies.Stealth.roundtrip`, `fo_reencrypt_rejects_tampered_ciphertext` | **[Mechanized]** Honest model recovery and rejection of inconsistent re-encryption. Concrete security, unlinkability and implementation timing lie outside these results. |

Read the [market and sync examples](MARKETS_AND_PRIVATE_SYNC.md) for precise units, observation rules and availability assumptions. The client CLI and JS use separate implementations. The Node tests compare the address, ciphertext and recovered payload and check a selected Lean epoch entry. The browser demo uses local transport.

## Open financial systems

[FinancialCoalgebra](../../lean/Smashies/FinancialCoalgebra.lean) uses the namespace `Smashies.Coalgebra`. An environment can choose observations and actions at every step. **[Mechanized]** `always_unfold_iff` characterizes the greatest invariant, `always_infinite_stream` covers each time on any infinite run, and `always_pullback_of_refines` transports safety through a simulation preserving observations and outputs. These results quantify over accepted steps. They do not guarantee that a particular transaction will land.

| [Mechanized] result | Scope |
|---|---|
| `perp_book_always_solvent` | Distinct active IDs, exact equality of total collateral plus gain caps to the reservation, and coverage by gross cash. Heartbeats update the basis in place. |
| `perp_simultaneous_crash_spike_mass_payout_solvent`, `perp_concurrent_closes_commute` | Each lease can have its own adverse mark for the aggregate bound. For commutation, both leases must be live under the same admitted mark. Both orders have the same payments by ID and the same remaining book. |
| `prop_vault_always_per_share_drawdown_safe` | Before and after observations at positive supply stay in the benchmark list until full exit. For each pair `(N,S)` and fill ending at `(N',S')`, the invariant gives `(10000-dd) N S' ≤ 10000 N' S`. The model records post-fill peaks immediately. The executable `PropState.next` records the pre-fill mark on trades. See the same-mark and immediate peak results below. |
| `prop_multi_split_payment_dominance` | Same direction, fixed price, confidence, curve, age and unit value. Each piece starts after the earlier quantities. An initially heavy side remains heavy. Exact impact numerators telescope before rounding. |
| `witness_all_actions_balance_book` | From `checkWitness`, all 15 actions respect tagged spends and order delivery. For either mint, `Covers` prevents bucket underflow and `postBook` gives the exact external delta. A cross includes the opposing escrow and proceeds. Actual matching and correspondence to public balances remain separate. |
| `compose_two_venue_ports_always_safe`, `composed_venues_always_safe` | For two ports satisfying their local cash laws, balance all eight asset flows. The two external mint liabilities track cumulative deposits and withdrawals. Either port may sit out a step. |
| `financial_coalgebras_inhabited`, `cross_venue_basis_and_prop_fill_example` | Concrete runs include both close orders, a partial burn between fills, an escrow buying A from a vault and a second spot purchase with a 1× short. These are specification examples. |

**[Mechanized]** `honest_keeper_executes_reactive_policy` constructs a run and identifies the exact Mealy outputs on every tick. `compromised_tee_cannot_break_covenant_or_zero_rug` gives the one-step result and `compromised_tee_custody_backstop_always_safe` allows arbitrary proposals. The settlement filter checks the observation fields and the witness, and restricts positive spends to tagged notes or a primary fill escrow. Each tag constrains the whole note, action, slot, confidence and regime. Fills must reach the specified inbox and minimum. **[Assumed]** The user withholds unrestricted keys, the granted notes and escrows are authentic and observations are authenticated. Per-note limits give no aggregate spending budget. Availability, privacy and attestation are separate concerns.

### Frozen deployment targets

**[Mechanized]** `frozen_north_star_deployment_safety` specializes the production assembly theorem to the parsed image, its decoded slots and protected-token `Life`. In the absence of a break associated with a settled receipt it concludes final census coverage, spent persistence, at most one burn per key and a decoded, financially valid private witness for every settled receipt. It assumes a successful build and two further inputs.

- `GuestStepRefinementTarget elf` must prove `CheckTurn.Checked` for each reachable successful turn. When a ready receipt closes, it must bind the pre-state statement, digest and proof hash to a verified proof. `guest_of_histories` gives an alternative formulation over histories.
- `SpliffExtractorTarget` must recover a witness from verifier acceptance or supply a `HardProblemBreak` for that statement and proof. `extractor_of_opening` exposes the remaining recovery premise after decoding and the verifier checks. The permitted alternatives are a nonzero short kernel vector for the actual block or leaf key modulo `P_LS`, a collision at two listed hash inputs, or `SumcheckRootHit`. The squared bound is four times the response norm bound. `break_scope` permits an existential nonzero quadratic vanishing at a checked challenge. The constructor imposes no pre-challenge commitment to its coefficients. Its type alone supplies no probability bound.

### Chained histories and backing

**[Mechanized]** [ChainedProtocolLife](../../lean/Smashies/ChainedProtocolLife.lean) checks multi-step preimages and commitments. `chained_life_foreign_preserves_venue_commitments` uses protected foreign steps. `chained_shielded_book_history_backed` requires a chained book, initial coverage, aggregate posting and final opening equality to conclude `notes + escrow + amm + partition + perps + prop ≤ vault_spl_reserve` on each mint. `PlsUnitsAndDerived.external_mint_surplus_invariant_across_flow` gives exact integer surplus conservation under matched flows.

Given the corresponding histories and no collision among their specified preimages, `chained_prop_history_implies_coalgebra_trace` links successive PropVault openings, `chained_perp_history_implies_book_solvency` bounds mass payout and `chained_dca_history_exact_slices` totals the slices and minimum payments of a completed A-side DCA.

### Trace routing

**[Mechanized]** `PlsUnitsAndDerived.compression_input_sizes` and `column_counts` evaluate the seven-level budgets. The deterministic PropVault mint, tagged fill and redemption use 63, 50 and 45 SHA-256 compression columns. A two-spend mint fits the successor only, even after bootstrap. A redemption omits the publicly dummy right path and includes the prior state when present. A fill includes both states and the curve. The curve supplies the fill lookup table and the first two spend tags can override columns 1 and 2. The producer checks the selected cells, product tiles and digest outputs in Lean and JavaScript.

Each tagged owner plus rule costs three additional columns. Create, cancel, crossing and PropVault mint leave fewer than three free. Actions 8–10 and sponsored withdrawals reserve space for one rule, preferring the left spend. Other schedules admit both. Omitted preimages still require host validation.

**[Mechanized]** [CancelAndUnwind](../../lean/Smashies/CancelAndUnwind.lean) gives `PropAmm.prop_window_flow_no_u64_wrap` under `f+q ≤ reserveBefore < 2^63` or a successful `checkImpactWidth`. Then `2f+q < 2^64` and `impact_four_columns` reconstructs the product with carries. `prop_quote_implies_nav_nondecreasing` uses a liquid accepted quote. `prop_post_fill_peak_captured_at_next_step` compares two fills at one price. `nextStrictPeak_refines_coalgebra_immediately` implements the stronger immediate rule up to salt.

**[Mechanized]** In [SpliffSchedule](../../lean/Smashies/SpliffSchedule.lean), `unpriced_covenants_absent` follows from the covenant predicate. Given a base of `b` columns and `u` included rules within a budget `B`, `priced_schedule_independent` proves `b+3u+3(B-u)=b+3B` for the executable schedule. `finished_trace_schedule` bounds successful traces and checks both array lengths. The table applies the [trace builder](../../lean/Smashies/SpliffTrace.lean) to the corresponding public layouts.

| Layout | Columns before rules | Budget | Scheduled columns |
|---|---:|---:|---:|
| Deposit, transfer, self-withdrawal | 58 | 2 | 64 |
| Sponsored withdrawal | 59 | 1 | 62 |
| Create, cancel, cross | 62 / 63 / 64 | 0 | 62 / 63 / 64 |
| Limit, OCO, DCA fill | 45 | 2 | 51 |
| AMM or partition, fresh / existing | 60 / 61 | 1 | 63 / 64 |
| Perp liquidity / other perp actions | 46 / 48 | 2 | 52 / 54 |
| PropVault mint / fill / redemption | 63 / 47 / 45 | 0 / 2 / 2 | 63 / 53 / 51 |

**[Mechanized]** `PlsUnitsAndDerived.priced_transfer_schedule_exact` covers a priced transfer with zero, one or two tagged inputs using 58, 61 or 64 real columns. All 16 commitment intervals agreed, including the last witness block’s gap `[231,250)`. The six blinders remain live. The affine unit uses a masked 64-term sum. These checks cover the work bounds of the commitment and linear operations. Message construction, validation, JIT state, hardware and rejection sampling can affect wall time.

## Boundary wiring and proposed exits

[Smashies.PublicWiringBridge](../../lean/Smashies/PublicWiringBridge.lean) uses a supplied schedule, trace and digest ports.

- **[Mechanized]** `checkPublicWiring_iff` and `boundary_defect_zero_iff` characterize the same IV, continuation and six statement-field equalities. `boundary_eqs_annihilate_horner_fp3` gives forward equality in the extension field. `schwartz_zippel_linear_fold_sound` bounds collisions by the equation count minus one over distinct base-field challenges when a boundary fails and all absolute differences are below `P_LS`.
- **[Mechanized]** `chained_columns_authenticate_multiblock_sha` lifts a supplied one-step compression law over nonempty contiguous blocks. `sha256_multiblock_padding_sound` checks two padding examples and the two-block fold identity. The wiring example uses identity compression.
- **[Mechanized]** `two_transcript_special_soundness` relates differences for two distinct ternary challenges, bounded responses and the same recovered commitment. `special_sound_extract_opening` additionally needs an inverse in every slot. `special_sound_nonvacuity_example` supplies a model instance. `PlsUnitsAndDerived.pls_unconditional_two_transcript_opening_extraction` supplies the inverse for its challenge domain. A single accepted file alone cannot supply the second transcript.

[Smashies.UnilateralExit](../../lean/Smashies/UnilateralExit.lean) models a proposed ticket and freeze protocol.

- **[Mechanized]** `live_keeper_immune_to_disclosure_grief` covers cycles served within the grace period. `dead_keeper_allows_unilateral_unwind` requires a valid ticket, a timeout strictly beyond 150 slots and a matching opening. `escape_hatch_nonvacuity_example` instantiates the model.
- **[Mechanized]** `unilateral_perp_unwind_solvent` assumes covered reservations. `unilateral_prop_lp_unwind_exhaustive_and_fair` assumes positive burns totaling at most the supply and proves exact reserve exhaustion on full burn. `zero_salt_perp_vault_fallback_solvent` assumes vault cash covers the sum of proposed public claims.
- Current 184-byte `SPLFLSE1` leases commit privately to the position through `L_POSITION`. They expose no `lockedClaim = C + G`. The guest has no public-unwind instruction. Timeout alone cannot reconstruct a missing opening.

## Progress and drainability

| Source | [Mechanized] claim | Scope |
|---|---|---|
| [ProtocolProgress](../../lean/Smashies/ProtocolProgress.lean) | `latest_root_path_always_exists`, `historical_note_two_step_withdraw_progress` | Rebuild an in-range path from leaves. A live note has a direct exit or a rollover followed by an exit. |
| Same module | `forest_vault_never_terminal`, `forest_always_enabled`, `drain_trace`, `full_drain_terminates_at_zero_liability` | From `ForestInv`, some action stays enabled and a trace of at most twice the live-note count clears both mint liabilities. The forest uses natural-number epochs. |
| [EpochRollover](../../lean/Smashies/EpochRollover.lean) | `epoch_root_layout_exact`, `epoch_root_irreversible_across_life`, `guest_rollover_step_matches_forest` | Opcode 26 seals an 80-byte `SPLFEPC1` record. Persistence needs `WritesOnly`. The executable step needs a representable next epoch and agreement with the model. |
| [Paymaster](../../lean/Smashies/Paymaster.lean) | `withdrawal_wire_formats`, `paymaster_domain_binds_recipient_and_fee_or_collision`, `paymaster_u64_split_exact`, `virgin_wallet_zero_sol_unboarding_sound` | Nine instruction bytes, 72 context bytes and exact gross debit split. Positive receipt needs a fee below gross, a funded sponsor, correct account ownership, an initialized destination and the measured balance changes. |
| [CancelAndUnwind](../../lean/Smashies/CancelAndUnwind.lean) | `delegated_cancel_fixes_refund_to_maker_inbox`, `world_prop_dead_manager_liveness_to_zero_reserve` | Delegated cancellation fixes the refund through `checkDelegatedCancel`. An unanswered `SPLFEXT1` ticket permits freezing strictly after 150 slots. Full redemption requires the matching opening, funded accounts, sufficient holder shares and representable balances. |
| [DreggLease](../../lean/Smashies/DreggLease.lean) | `history_balance`, `owner_close_recovers_full_principal_and_unspent_bounty` | With no outside deposits, successful claims spend only bounty. Owner close returns recorded principal and unused bounty without needing a live node. |

The [guest dispatcher](../../lean/Smashies/Program.lean) includes sponsorship, rollover, expiry and keeper close. The delegated cancellation and public escape relations have stronger requirements than the basic guest path. Model progress gives neither an inclusion deadline nor missing private data.

## Rendezvous and venue composition

**[Mechanized]** [CrossVenueAndDiscovery](../../lean/Smashies/CrossVenueAndDiscovery.lean) connects the following systems.

- `BlindRendezvous.modeB_matcher_zero_policy_leakage_bijection` equates ticket bytes for qualifying policies with the same lot and public ticket inputs. `enqueue_preserves_fifo` excludes repeated IDs and `rendezvous_fifo_fair_and_no_stale_match` selects from the ordered queue after expiry pruning.
- `Tachyon.tachyon_four_word_state_bisimulates_pda_nullifier_set` gives two simulations and the collision alternative for a spent key. `pda_two_root_opening_iff` needs census and binding assumptions. `header_exact` covers a 112-byte header.
- `CrossVenue.fill_eight_asset_conservation` and `atomic_cross_venue_always_safe` preserve the eight totals, inbox delivery and vault safety in the joint MiniSmashie and PropVault model. `fill_quote_and_risk_compliance` includes the impact width.

**[Mechanized]** [ExternalDexAndDecimals](../../lean/Smashies/ExternalDexAndDecimals.lean) gives `external_dex_cpi_balance_sandwich` and `external_dex_cpi_preserves_posting_both_mints` under modeled settlement effects. `batch_net_residual_crossing_minimizes_external_dex_volume` saves `2 × min(B,S)` of gross routing. `decimal_scale_coprime_and_exact_ratio` and `staging_window_exact` treat unequal decimals and a 20-slot window. `serverless_perp_no_operator_salt_needed_and_always_solvent` preserves the zero-salt aggregate book. Compare the [executable limits](KEEPER_AND_VENUES.md#netting-and-external-settlement) before using any of these models.

## Host and cryptographic assumptions

**[Assumed]** The deployment uses the intended Agave sBPFv3 loader, account isolation, CPI, rollback and native syscall behavior, classic SPL Token (Tokenkeg), Clock and authentic Pyth feeds. Delegation relies on client hardware quote verification and user custody of unrestricted keys. A live withdrawal needs a payer, available openings and inclusion. Module-SIS and Module-LWE hardness, independent randomness, SHA-256 collision resistance and the stated random-oracle experiment remain external. The Chen–GSA and Chailloux–Loyer BKZ cost models are heuristic.

[SpliffWitness](../../lean/Smashies/SpliffWitness.lean) checks private inputs. [SpliffTrace](../../lean/Smashies/SpliffTrace.lean) constructs columns and [SpliffGram](../../lean/Smashies/SpliffGram.lean) computes commitments, projections and routes. The [terminal hash](WIRE_SPEC.md#transcript) covers 1,792 recovered commitment words and four recovered constants. Successful file verification establishes the verifier checks. Apply the deployment theorem only when its additional premises hold.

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

[The external harness](../../crates/smashies-tests/src/lib.rs) meters signed Agave 4.3.2 LiteSVM transactions. Distinguish Stage 1 start, its eight separate continuations and the four Stage 2 calls. The 1.4 million CU budget applies per transaction. The [browser template](WIRE_SPEC.md#transaction-size) reserves signature space before wallet signing. Peak measurements do not establish worst-case bounds or live inclusion.

The **543,184-byte** guest with 51,451 slots has SHA-256 `b49f93c939b737b6efae6ebabdcc4ebfd0feaad7e0ed587dac050deba0b9ec1e`. The [sponsorship and rollover cases](../../crates/smashies-tests/src/paymaster_rollover.rs) ran with both provers.

| LiteSVM operation | Observed effect | CU per transaction |
|---|---|---:|
| Sponsored withdrawal | 1,000 debit, 985 recipient credit, 15 fee | 21,688–23,188 |
| Rollover | Full epoch 0 sealed, empty epoch 1 | 10,569 |
| Historical withdrawal | Epoch 0 path used in epoch 1 | 18,865 |

The following stage profile is from a separate build. The earlier ELF has **495,032 bytes** and **45,432 instruction slots**, SHA-256 `a6d7ec7c436c6cd15dc7acdb744849e18f58e3805f5466d7d4593e2c8c244470`. All 10 `smashies-tests` cases passed with each prover, and all 13 `smashies-keeper` cases passed. The Lean run logged 8,616 successes and 85 expected refusals. The JavaScript run logged 8,616 successes and 85 expected refusals. The table shows successful transactions from the latter run. Signer arrangements and meter counts can vary.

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

The earlier 463,360-byte guest with SHA-256 `116dcd8a4a5c9370532efaa704cc38e54e812008bc78d59ed16893d96849c016` passed seven tests in each mode, with 6,960 successful transactions and 41 expected refusals per run. Its measurements are historical.

Counts include tests that stop before settlement. The browser’s single-uploader Limit plan peaks at 4,023 bytes. Recheck sizes after choosing real signers and addresses. Keep the `MEASURE` lines with the prover mode and guest digest.

### Client resource and benchmark tables

WebGPU and Swift 6 / Metal 3.0 figures are reported samples without accompanying device logs here. The two warm SIMD128 rows are separate ten-proof runs of the Node pool with eight workers. They illustrate sensitivity to system load.

| Client and workload | Prove (ms) | Verify (ms) | Other operation (ms) |
|---|---:|---:|---:|
| WebGPU Limit, warm median | 50.9 | 1.4 | — |
| WebGPU DCA | 43.1 | — | — |
| WebGPU EpochPIR | — | — | 10.2 |
| WebGPU stealth scan, 16,384 candidates | — | — | 116.1 |
| Wasm SIMD128 Limit, median | 106.48 | 1.76 | — |
| Wasm SIMD128 Limit, repeat median | 253.71 | 1.93 | — |

| Apple release client | Full proof (ms) | Verify (ms) | Physical footprint (MiB) |
|---|---:|---:|---:|
| Swift 6 and Metal 3.0 | 100.38 | 1.22 | 29.70 |
| macOS SwiftPM CPU, three attempts | 1,450.36 | 4.18 | 44.97 |
| macOS XCTest CPU, one attempt | 416.22 | 2.01 | 42.42 |

The reported `phys_footprint` values fall below the 48 MiB extension budget. Post-proof samples cannot establish peak allocation or a Jetsam guarantee. The macOS CPU run skipped the GPU-only benchmark. Use `node web/verify_webgpu.mjs --browser` for the device path and record the actual adapter.

[FullProverTests](../../ios/Tests/SmashiesTests/FullProverTests.swift) checks all 15 actions in 25 deterministic fixtures. All 25 Swift proof hashes matched the Lean reference, also reproduced by JavaScript. Limit has a direct 32,928-byte comparison. All 25 Swift packet-plan hashes matched the concatenated JavaScript templates. No live signing, deployment or cross-device latency bound follows.

### Independent lean-audit-kit run

Compiled and kernel inspection of `FinancialCoalgebra`, `DreggLease`, `PublicWiringBridge` and `UnilateralExit` examined 1,046 theorem entries and 998 IR bodies. It returned zero P0, zero P1, 434 P2 diagnostics and no analysis errors. The diagnostics include duplicate proof terms, compiler allocation and sharing, premises without direct callers, a closed padding example and a constructor-coverage heuristic. `boundary_pins_all_statement_fields` explicitly projects all six digests. This four-module run excludes the trace builder, compiler and guest verifier.

**[Mechanized]** In [DreggLease](../../lean/Smashies/DreggLease.lean), `registry_bond_directions`, `lease_open_funds_principal_and_pool`, `lease_claim_debits_only_bounty` and `lease_close_refunds_and_clears` check selected commands of the actual statement trees. Mutation across the four modules plus `SpliffSchedule` initially left 27 keeper variants alive under a conditional deployment theorem. After adding the command checks, kernel replay killed 126 of 200, 74 were inconclusive and none survived. The checks constrain the transfer directions, arithmetic and writes before compilation. Runtime effects require the host consistency contracts.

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
for module in Perps PropAmm Covenant EpochPir TachyonNullifiers DiversifiedStealth \
  SpliffAbi SpliffCircuit ProgramProofs CheckTurn Paymaster ProtocolProgress \
  EpochRollover ChainedProtocolLife PlsUnitsAndDerived CompactScratch \
  CancelAndUnwind CrossVenueAndDiscovery ExternalDexAndDecimals
do
  lake env "$audit" --mutate --json "../target/audit/mutate-$module.json" "Smashies.$module"
done
```

Use compiled and kernel inspection for the field implementation. Exclude `Smashies.SpliffField` from mutation runs because kernel reduction of its large butterfly arrays can stall. Account for every root, skipped declaration, error, timeout and inconclusive variant when interpreting coverage. Check the exact revision and dependencies of each report.

### Historical reference runs

Separate mutation runs for `EpochRollover`, `Paymaster` and `ProtocolProgress` covered 48, 39 and 28 variants respectively. Kernel replay killed 77 and generated witnesses refuted 38. There were no survivors or inconclusive variants among those 115 mutations. This scope excludes the compiler, guest effects and simulator.


The eleven-module snapshot with `intt_normalized` and `recoverD4_get` replayed 481 theorem entries and inspected 2,515 compiled bodies. It reported 0 P0, 16 P1, 222 P2 and no analysis errors. The axiom union was `propext`, `Classical.choice` and `Quot.sound`. The compiled graph flagged three list rescans, two through `Amounts.total` and one through `readBook`. The selected roots omit, among others, the CLI, witness and trace builders, guest dispatch, custody and venue handlers.

P1 findings include allocation, recursion and sharing. The tool detected no specification use of the four sets of cone ports or the note salt. At P2 it found no caller that discharged the hypotheses of `accepted_opening`, `fill_debit` or `checked_program_life` without further premises. Check those premises against the intended deployment. An absent caller does not imply a false theorem.

The two-module mutation check tested 54 variants. Kernel replay killed 45, generated witnesses refuted six, three were inconclusive and zero survived. In a separate five-module run **before** the added coordinate and layout lemmas, 6 of 200 variants were killed, 16 were inconclusive and 178 survived. They included changes to slot indexing, decoding, canonical roots and the recovery equations. An implication that simply exposes a called check can continue to hold when the called function changes. Such survivors identify gaps in the propositions tested. They do not by themselves establish a runtime defect.

An earlier run had seven survivors involving `SPLIFF_Z_MAX`, `Amounts.total` and `Note.dummyOK`. The new `fold_bound`, `Amounts.total_cons` and `Note.dummy_iff` lemmas check the sum of selected fold coefficients, each asset contribution and both settings of the dummy flag. The repeated-append finding in `SpliffPages.emptyRoots` cleared after preallocating the buffer. Inspect errors, selected modules, theorem premises, axioms and inconclusive cases in the JSON. Keep the reports with the tested revision, feature set, packet measurements, executable digests and logs.
