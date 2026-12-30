# Audit and proof boundaries

[Overview](../../README.md) · [Wallet](README.md) · [Wire](WIRE_SPEC.md) · [Keeper](KEEPER_AND_VENUES.md) · [Paper](../paper/smashies.tex)

## Three master system theorems

Read the opening results of the [paper](../paper/smashies.tex) with their quantified premises. Status 2 records the staged guest checks. Applying a financial law also requires the corresponding witness and state-transition premises.

| Master statement | Evidence to inspect |
|---|---|
| I · `master_theorem_I_elf_safety_and_financial_refinement` | [Machine to book](#from-machine-bytes-to-the-book), [financial invariants](#open-financial-systems) and [deployment premises](#frozen-deployment-targets). The aggregate uses `CheckTurn.Checked` and makes settlement conditional on `Evidence`. |
| II · `master_theorem_II_universal_progress_and_drainability` | [Progress](#progress-and-drainability) quantifies over valid forest states and constructs a finite path. Inclusion, scheduling, available data and representable counters matter to an actual exit. |
| III · `master_theorem_III_hvzk_and_public_schedule_privacy` | [Simulator](#imported-results), [public schedule](#trace-routing) and [matcher view](#rendezvous-and-venue-composition). The three results describe different observers. |

[MasterSystemTheorems](../../lean/Smashies/System/MasterSystemTheorems.lean) collects the three results. In I, `HistorySafety` applies to `Life` histories of a successful build under the checked-turn premise. The receipt implication needs a valid linked game and fork. In II, `ProgressAt` includes an enabled action, a drain that preserves the archive, and an exit for every live note with at most one preceding rollover. In III the simulator, prover schedule and matching ticket expose different information.

Check the [manifest](../../lean/lake-manifest.json) and [ABI](WIRE_SPEC.md#choose-the-matching-parameters) before applying a library theorem or interpreting a benchmark.

**[Mechanized]** identifies a Lean result within its hypotheses. **[Assumed]** identifies an external dependency. Measurements give the input, executable and observation separately. A checked witness, an accepted proof, a committed transaction and a complete history each answer a different question.

## Imported results

The [Lake dependency](../../lean/lakefile.lean) pins [SpliffCore](https://github.com/emberian/spliff/blob/f8e349ce2dee9bbc9ae81ffdd495374e39a78660/lean/SpliffCore.lean) and PositiveConeGram at `f8e349c`. The [application bridge](../../lean/Smashies/Spliff/SpliffCoreBridge.lean) connects the local cone, routing and opening interfaces to that library.

| Declaration | Exact scope |
|---|---|
| **[Mechanized]** `TopLevel.compileDag_sat_iff` | Given `WfDag` and `DistinctInputs`, existence of integer wires making all compiled affine rows binary is equivalent to existence of a Boolean environment satisfying that DAG. No statement about the particular emitted cone follows without a correspondence proof. |
| **[Mechanized]** `SchwartzZippel.int8_sym_tau17_k64_lt_2neg128` | `romPerQueryGramError 64 255 17 < Frac.twoNeg 128`. Per-query Gram error expression for the 255-element alphabet. |
| **[Mechanized]** `TopLevel.closed_affine_gram_soundness` | With a well-formed DAG, affine rewind family, bounded reference openings, accepted anchor and arithmetic hypotheses, the disjunction includes commitment collisions, bad projection or Gram events, or satisfying openings for all columns. It requires positive `theta`. |
| `Extraction.AcceptGram` | A defined predicate covering projection norms, symmetry, folded norms, commitment and projection maps, the linear tie V6 and quadratic tie V7. Its definition alone proves no public-port check V8. |
| `SecurityReduction.CertifiedStrictProfile` | A decidable **predicate** on `GramParams`. **[Mechanized]** `SecurityReduction.profileB4_strict_certified` covers its own B4 records. See the parameter comparison below. |

### SpliffCore results and their application

**[Mechanized]** [SystemTheorems](https://github.com/emberian/spliff/blob/f8e349ce2dee9bbc9ae81ffdd495374e39a78660/lean/Spliff/SystemTheorems.lean) uses the namespace `Spliff.System`.

- `spliff_succinct_end_to_end_knowledge_soundness` distinguishes rejected malformed cones, the checked leaf sumcheck bound and a two-stage extraction statement. The latter needs a strict profile, challenge alphabets, cone dimensions, shared inputs, public ties and an acceptance fraction above its threshold. It gives a satisfying cone witness or a short Module-SIS vector. Public ports supply V8 in addition to the V1–V7 Gram relation.
- `spliff_honest_completeness_and_liveness` requires a well-formed cone, tied public inputs and binary satisfying columns. Under the listed bounds it gives honest acceptance when the projection gate passes, a nonzero success count and `(1/41)^24 < 2^−128`. For an actual retry bound below that number, each fresh attempt must have conditional failure below `1/41`. [SpliffProver](../../lean/Smashies/Spliff/SpliffProver.lean) calls `projection` once per `proveTrace`, independently of terminal rejection retries.
- `spliff_zero_knowledge_simulator_hiding` uses `runSimZK`, `OnePreimage` translations for the pad, Libra and terminal masks, bounded shifts, interior acceptance and a hybrid-count premise. Instantiate the round count at 15 for the cubic-field example.

**[Mechanized]** In [ZeroKnowledge](https://github.com/emberian/spliff/blob/f8e349ce2dee9bbc9ae81ffdd495374e39a78660/lean/Spliff/ZeroKnowledge.lean), `Spliff.ZK.mkSimZkView` uses no witness. `hyb1_sim_exact_filter_count_eq` equates counts even for a distinguisher observing aborts. The accepted `zTail` is uniform over the interior box in the full uniform coin experiment. `concrete_zk_simulator_mlwe_reduction` bounds the real-to-simulated advantage by the real-to-uniform-pad advantage, with no additional factor, under the rank, validity, rejection, shift and full-coin-space premises. Identifying the latter advantage with `Adv_MLWE` is **[Assumed]**. The required application bridge must connect those distributions, the serialized transcript, actual retries, cone and public ports to this experiment.

**[Mechanized]** `cone_dag_lowers_to_spliff_system_relation` needs a valid fork and game, a well-formed codec, scoped ports, sufficient acceptance and a link between the experiments. It opens the fork and yields a game witness or a short vector. `checked_action_of_columns` uses explicit layout and private checks. `smashies_honest_prover_completeness_and_retry_tail` requires the diagonal equations, codec and retry counts.

**[Mechanized]** [AdaptiveQrom](https://github.com/emberian/spliff/blob/f8e349ce2dee9bbc9ae81ffdd495374e39a78660/lean/Spliff/AdaptiveQrom.lean) proves `spliff_bona_fide_adaptive_qrom_soundness`. The bridge’s `smashies_adaptive_qrom_and_cascade_soundness` keeps the pinned game, false opening, injectivity and switch, measurement and binding bounds as premises. `smashies_hvzk_simulator_and_mlwe_hiding` relates the honest-verifier simulator to a valid finite experiment. Transferring these results to a serialized transcript requires matching experiments.

### Which parameter set is certified?

[SpliffAbi](../../lean/Smashies/Spliff/SpliffAbi.lean) defines `smashiesGramParams` by overriding `profileB4_strict_M20_K64`. Compare the actual records before instantiating a result.

| Quantity | Imported B4 strict K64 | Smashies |
|---|---:|---:|
| Modulus | 2,147,483,137 × 2,147,478,017 | 2,147,483,249 |
| M | 1,048,576 | 32,768 |
| Columns | 64 | 128 |
| Rank × degree | 7 × 256 | 7 × 256 |
| Fold width | 17 | 14 |
| Projection rows | 256 | 256 |
| `beta0`, `bProj` | 1,024 and 36,864 | 182 and 6,552 |
| `theta` | 0 | 0 |

**[Mechanized]** `Smashies.SpliffAbi.fold_error` gives `romPerQueryGramError 128 255 14 < Frac.twoNeg 104` and **`¬ CertifiedStrictProfile smashiesGramParams`**. The integer comparisons in `fold_interval` put the per-query exponent between 104.89 and 104.90. The bridge’s separate `strict_dimensions_example` changes the challenge alphabet and fold width. The production record needs its own composed argument.

### Ring arithmetic and security claims

**[Mechanized]** `Smashies.SpliffAbi.ls_parameters` checks `P_LS = 2^31 − 399`, its residue 17 modulo 32, `P_LS^32 ≡ 1` and `P_LS^16 ≢ 1` modulo 512, and `2^8 × 8^4 < P_LS`. It also checks the lazy reduction bound `(P_LS − 1) + 4 × (P_LS − 1)^2 < 2^64` and coverage of centered residues by eight base-15 digits in [−7,7]. The output dimension is 1,792.

**[Mechanized]** [PlsUnitsAndDerived](../../lean/Smashies/Spliff/PlsUnitsAndDerived.lean) proves the local invertibility statements without an external small-element theorem.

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
| [SpliffField](../../lean/Smashies/Spliff/SpliffField.lean) · `Spliff.pls_prime`, `pls_generator_surj` | Coprimality for every positive canonical residue and coverage by powers of 3. |
| [SpliffField](../../lean/Smashies/Spliff/SpliffField.lean) · `Spliff.Fp3.cubic_relation`, `euler_residue`, `mul_comm`, `add_assoc`, `mul_assoc`, `mul_add`, `inv_mul_cancel` | The cubic generator identity, a specific exponentiation result, multiplication commutativity, associativity, distributivity and inverse cancellation under the norm gcd hypothesis. |
| Same file · `Spliff.root_period`, `digits_bounded`, `recombine_base15` | The eighth and sixteenth powers of `ZETA16`, digit bounds and integer recombination when `−15^n < 2x < 15^n`. |
| Same file · `Spliff.reverse3_order`, `butterflies_get`, `ntt_forward`, `intt_normalized` | The block permutation, a butterfly output at an index below 256, the three forward layers and the normalized inverse layers on a 256-element input. These equalities describe the implementation. A general polynomial multiplication theorem would require additional work. |
| Same file · `Spliff.cdt_variance`, `checkRespBounds_iff` | Nominal Level-9 variance 27,894,275,200. The Boolean response check enforces both absolute and squared-norm limits. Length is a separate wire check. |
| [SpliffCone](../../lean/Smashies/Spliff/SpliffCone.lean) · `Spliff.Cone.carry_sound` | For a sum from 0 through 7 with the two required defects summing to zero, recover low carry, high carry and parity. |
| [SpliffCircuit](../../lean/Smashies/Spliff/SpliffCircuit.lean) · `Spliff.Tree.append_pair_correct`, `Spliff.Note.dummy_zero_only` | Successful pure append authenticates both fresh siblings through the returned path. A note passing the dummy guard as a dummy has value zero. These results do not identify all prior leaves or prove assembly equivalence. |
| Same file · `Spliff.Amounts.add66_no_wrap`, `mul64x64_no_wrap`, `compare64_iff`, `asset_conservation_sound` | Three bounded terms survive 66-bit reduction, a product survives 128-bit reduction, the comparison implements natural order and a successful `balanced` check gives equality of `total` for each of the eight asset indices. |
| Same file · `Spliff.Policy.limit_band_iff`, `oco_disjunction_iff`, `dca_remaining_exact` | Inclusive interval, branch-specific disjunction, positive slice and strictly decreasing exact remainder. |
| Same file · `Spliff.Policy.confidence_bps_iff`, `slippage_e6_iff` | Confidence is bounded by the floor of the basis-point allowance. Slippage implies the rounded-up output floor and conversely, under the defined integer formula. |
| `ConeSemantics` · `lookup_sound`, `lookup_policy_bit_sound` | With Boolean ambient wires, prefix and room bounds, and the actual 256 bits loaded, the mux result equals the policy bit indexed by the eight supplied bits. The caller supplies the regime address. |
| [SpliffProofs](../../lean/Smashies/Spliff/SpliffProofs.lean) · `Spliff.Cone.diagonal_iff`, `Spliff.Cone.select_sound` | On the evaluator’s result, equality of the sum and squared norm is equivalent to every entry being binary. With binary inputs and zero combined defect the two-way selector returns the designated bit. |
| Same file · `Spliff.Spend.membership_of_positive`, `Spliff.witness_authenticates`, `Spliff.transfer_balances` | A positive valid spend has a bounded index, matching key and authenticating path. Successful `checkWitness` gives the domain, positive-input paths, nullifiers and output commitments. For transfers it gives per-asset equality. |
| Same file · `Spliff.verify_requires_checks` | Successful `verifySpliff` implies a decoded statement, successful sumcheck and a true leaf check. This conclusion contains no witness. |
| Same file · `Spliff.accepted_opening` | From acceptance by the Lean verifier derive the wire size, canonical roots, transformed challenge length, both integer response bounds and seed equality after `recoverT` and `recoverRing`. |
| [Opening](../../lean/Smashies/Spliff/SpliffOpening.lean) and [pages](../../lean/Smashies/Guest/SpliffPages.lean) · `Spliff.Wire.wire_bounds`, `SpliffPages.page_bounds` | Selected offset equalities, frame and response bounds, mapped sizes and workspace inequalities. |
| Opening · `Spliff.packed_vector`, `transform_pair`, `product_offsets`, `matVec_padded_pair` | Fixed bit-extraction examples, an ordered two-ring transform, eight slot offsets for two 256-element operands and the two-column case with the first column skipped. |
| Opening · `Spliff.canonicalRoots_iff`, `decodeZ_get`, `recoverT_get`, `recoverRing_get` | A quantifier over the four packed roots and the coordinate formulas for in-range indices. A caller must check the frame length separately. |
| [Verifier](../../lean/Smashies/Guest/SpliffVerifierAsm.lean) · `SpliffVerifierAsm.crank_bounds` | Eight Stage 1 continuations cover the row count. Four Stage 2 parts cover seven rank rows. The declaration checks selected workspace and accumulator inequalities. It gives no CU bound. |
| [PlsUnitsAndDerived](../../lean/Smashies/Spliff/PlsUnitsAndDerived.lean) · `cone_encoded_size`, `cone_binary_bytes_exact` | Eight-byte header, four bytes per row boundary including the end, one count per row and three bytes per edge. Given 32,768 rows and 117,310 edges the file has 515,782 bytes. A separate executable guard counts the reference DAG. |
| [SmashLang](../../lean/Smashies/Lang/SmashLang.lean) · `compile_iff`, `compile_eval_sound` | Compilation succeeds exactly for an in-budget list of gates whose padded image passes the scope check. Given Boolean W and Boolean virtual rows from `Cone.evaluate`, the source majority equations hold and every declared comparison holds on the little-endian word values. This proves the lowering of the gates and assertions. Translation of business intent, binding to private state and deployed code equivalence remain separate. |
| Same file · `ring_projection_cancels_secret_exact`, `splf_frame_kib_ratio_exact` | Given 256 evaluation equalities, recovery cancels the secret terms. The frame occupies 39.5703125 KiB. |
| Same file · `append_pair_syscall_cu_budget_exact`, `v1_bytes_formula`, `staged_verification_scratch_and_v1_packet_plan_exact` | The depth-16 SHA cost model gives 2,915 CU. The signed Limit template gives 27 packets totaling 48,495 bytes with a maximum of 4,023. Scratch occupies 42,664 bytes. |

The [proof frame](WIRE_SPEC.md#proof-frame) places `u3` after the first 15-round terminal, at byte 14,688. `TAG_FS_U3 = 0x48` absorbs the statement and prefix through this root. [SpliffProver](../../lean/Smashies/Spliff/SpliffProver.lean) folds all 4,096 coordinates of three masked tables through a 12-round outer tie sumcheck over `Fp3`. The initial guest Stage 1 call checks the batch against the equality polynomial and the 72-byte terminal. The following eight calls process cone rows.

**[Mechanized]** `Spliff.accepted_outer` derives both replays with the same first challenge vector from file acceptance. [OuterEvaluation](../../lean/Smashies/Spliff/OuterEvaluation.lean) proves `fixed_leaf_mle_bound` for two fixed tables differing at a specified index. The agreement count on a duplicate-free alphabet of size `P61³` gives probability below 2⁻¹⁷⁹ for uniform independent draws. The bound does not extend to a table chosen after those draws. `pls_tight_limb_bridge` needs the same bounded integer and quotient in both congruences. The pinned `OuterCascade.tight_limb_bridge` uses a different modulus.

**[Mechanized]** `PublicWiringBridge.radix_product` identifies the 16-term Horner calculation with a matrix row. `radix_recovery` identifies every serialized projection word with the corresponding reconstructed slot coefficient. `SpliffCoreBridge.fork_ring_opening` uses a valid fork and equality of the 256 reconstructed words for one common prefix. Its single extracted vector satisfies the leaf and radix equations. Deriving those common values by rewinding, and linking them to the cubic-field evaluations, remain **[Open]**.

### Builder and compact scratch

**[Mechanized]** [ConeSemantics](../../lean/Smashies/Spliff/ConeSemantics.lean) proves `positive_cone_column_end_to_end_sound : ConeTemplateSpec Cone.template` for all 32,768 rows. `compression_sound` covers 27,648 FIPS 180-4 SHA-256 compression rows with Boolean ambient wires and the specified state and block inputs. The other 5,120 rows include multiplication, lookup, additions and padding. `four_column_mul64x64_sound` requires linked operands and carries. Multi-block routing and application policy need their own premises.

**[Mechanized]** [CompactScratch](../../lean/Smashies/Guest/CompactScratch.lean) proves `compact_scratch_rent_strictly_below_0_30_sol`. The executable `96 + 40,520 + 2,048 = 42,664` bytes require 297,832,320 lamports at the model rate, about 0.2978 SOL. The 2,048-byte workspace holds challenges and a running SHA-256 digest. Each stage starts its chain at zero. Stage 1 absorbs eight 6,168-byte buffers. Stage 2 absorbs seven recovered rows in groups of 1, 2, 2 and 2. `compact_stage2_memory_disjoint_in_32k_heap_and_2k_work` checks the 32 KiB heap and account workspace separately. `expandOneRing_words` and `one_ring_fits` describe the 2,048-byte window for `macFn`. `compactStage2_recovers_identical_T_and_ring` equates both model schedules. `circular_or_remap_virtual_adjoint_equiv` needs the weights and a `liveBound` for the selected DAG. The current Stage 1 folded diagnostic has separate semantics. See the [receipt](WIRE_SPEC.md#receipt).

## From machine bytes to the book

1. **[Mechanized]** [SbpfDecode](../../lean/Smashies/Vm/SbpfDecode.lean) contains `Sbpf.decode_encode_roundtrip` for representable instructions, `raw_slot_roundtrip` for packed slots and `assemble_checked_sound`. Successful checked assembly identifies ELF bytes, static code checks, entry slot zero, padded read-only data and the exact decoded slot array.
2. **[Mechanized]** [World](../../lean/Smashies/System/World.lean) defines the loader and `Life`. `World.agaveInputBuffer_of_serialize` connects a successful serialization to its input predicate. `World.Turn.frame` uses the runtime commit premises to bound changed keys and preserve the lamport sum. [ProgramProofs](../../lean/Smashies/System/ProgramProofs.lean) gives `walk_non_dup_distinct` and `stm_eval_sound` for the account walk. Given a valid input buffer and successful [walk evaluation](../../lean/Smashies/Vm/WalkEval.lean) of `walkAccountsStm`, the latter gives account shapes and the instruction pointer, length and program ID pointer in the input-relative heap model. It does not cover every compiled handler.
3. **[Mechanized]** `ProgramProofs.ShieldedBook.total` adds notes, escrow, AMM, partition, perps and PropVault cash. The visible `readBook` is the aggregate liability of one vault and side. `census_value` and `census_book` show independence of the complete enumeration. For prior liability and reserve `x,r` and subsequent `y,s`, `Posting` requires `x+s=y+r` or `x=y ∧ r≤s`. `Posting.backed` carries `x≤r` to `y≤s`. `shielded_backing` requires a **post-state opening equality** between the new private total and the public liability. No public snapshot can reconstruct that opening by itself.
4. **[Mechanized]** Under `Posts` and `Life` with `protectedToken`, `ProgramProofs.life_per_mint_solvency` yields a census and coverage for each external mint. Under `WritesOnly`, `nullifier_spent_irreversible` and `nullifier_once` give persistence and at most one burn per key. `Foreign` restricts external changes, including nondecrease of protected reserves. The history fixes the executable and PDA derivation.
5. **[Mechanized]** [CheckTurn](../../lean/Smashies/System/CheckTurn.lean) gives `CheckTurn.certify_iff`, `certified_backing` and `writable_sound`. `checked_refines` derives `Posts ∧ WritesOnly` from `Checked`. Each recorded pair needs a common complete census, the write check and a posting check **for every asset**. `checked_elf_life` combines successful checked assembly with `Life` and `Checked` to conclude backing for every complete final census, spent persistence and pairwise uniqueness of burns. `checked_program_life` specializes the result to a successful `Program.build`. `checked_elf_life_example` supplies a concrete one-instruction exit program with padded read-only bytes and a checked turn on an empty world. The production program has its own premises.
6. Apply those premises for every successful deployed turn, including external token changes, alias handling, instruction lowering, memory bounds, syscall behavior, rollback and loader semantics. The executable `smashies-emit check-turn FILE` checks supplied snapshots for one vault and a supplied authority. Omitted keys, provenance, complete history and correct authority derivation remain obligations of the supplier.

### Statement lowering and guest effects

**[Mechanized]** [StmSound](../../lean/Smashies/Vm/StmSound.lean) relates statement compilation to VM steps. [GuestRefinement](../../lean/Smashies/Guest/GuestRefinement.lean) connects selected handler executions to their effects. Inspect the direction of each implication.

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

**[Mechanized]** `Smashies.Spliff.fill_debit` assumes a successful `checkWitness`, action 5 and `w.external = false`. It gives both reserve hashes, the nondecreasing product and direction-specific credit and debit equalities. [Mini.privateOrder](../../lean/Smashies/Guest/Mini.lean) checks the initialized, registered writable pool, order and live observation, binds old and new commitments and writes the successor. No private balance is sent to the guest. `PlsUnitsAndDerived.zero_rug_order_fill_guarantees` gives the cap and inbox payment from the same witness premise. An unchanged public liability alone cannot supply the private opening needed by `shielded_backing`.

### Markets, covenants and retrieval

| Source and declaration | Evidence and limit |
|---|---|
| [PerpProofs](../../lean/Smashies/Protocol/PerpProofs.lean) · `Smashies.Perp.witness_open`, `witness_cash_payout`, `witness_rollover` | **[Mechanized]** Decompose successful `checkWitness` with dispatch premises. [Perps](../../lean/Smashies/Protocol/Perps.lean) proves the clamp, maintenance and expiry arithmetic. Public verification still needs a witness-extraction argument. |
| [PropAmm](../../lean/Smashies/Protocol/PropAmm.lean) · `split_order_exact_impact_invariance`, `no_toxic_drain_sound`, `rebase_preserves_peak` | **[Mechanized]** The exact directional impact telescopes before rounding. The mark bounds require successful risk checks. Supply changes need the stated rebasing premises. |
| [PropProofs](../../lean/Smashies/Protocol/PropProofs.lean) · `Smashies.Spliff.prop_fill_witness`, `prop_mint_witness`, `prop_burn_witness`, `witness_covenants` | **[Mechanized]** Conditional on successful host checking and applicable action, branch and asset hypotheses. An accepted proof file or a custom cone digest supplies none of these hypotheses by itself. |
| [ProgramProofs](../../lean/Smashies/System/ProgramProofs.lean) · `perp_settlement_backed`, `prop_post_conserves` | **[Mechanized]** Bounded posted debits preserve the modeled book. The caller must establish the debit and private opening. |
| [EpochPir](../../lean/Smashies/Protocol/EpochPir.lean) · `decrypt_response`, `vpir_merkle_sound_or_located_collision` | **[Mechanized]** The byte decoder needs a strict error margin. Shard integrity requires an honest tree with the supplied root and gives an equality or a located collision. |
| [TachyonNullifiers](../../lean/Smashies/Protocol/TachyonNullifiers.lean) · `nonmembership_sound_or_located_collision`, `union_path` | **[Mechanized]** An authenticated gap in an honest tree excludes the key or exposes a collision. See [the two vault modes](#nullifier-stores-and-rollover) for the separate split-tree result. |
| [DiversifiedStealth](../../lean/Smashies/Protocol/DiversifiedStealth.lean) · `Smashies.Stealth.roundtrip`, `fo_reencrypt_rejects_tampered_ciphertext` | **[Mechanized]** Honest model recovery and rejection of inconsistent re-encryption. Concrete security, unlinkability and implementation timing lie outside these results. |

### Nullifier stores and rollover

[Vault byte 386](WIRE_SPEC.md#sharded-nullifier-settlement) fixes mode 0 for permanent 48-byte `SPLFSPNT` PDAs or mode 1 for 256 prefix shards. Each initialized `SPLFTCH1` is 120 bytes. Opcode 31 commits the padded sentinel under both roots. Opcode 35 checks both paths for each nullifier, splits both gaps with `sol_sha256` and dispatches settlement in the same transaction. Opcode 32 advances the window and resets the active root. The union already contains every burn, so rollover needs no trusted merge.

**[Mechanized]** In [`Tachyon.Live`](../../lean/Smashies/Protocol/TachyonNullifiers.lean), `init_refines` identifies the padded initial tree. Given a valid tree, a strict gap within the sentinel bound, 32-byte siblings and `Bound` excluding collisions on the path and tree inputs, `split_refines` derives `Changes` from the matching root. `step_preserves_valid` and `never_reopens` cover later burns and rollovers. Under the corresponding premises, `burned_nullifier_never_verifies_without_collision` excludes a subsequent union opening for that cut.

**[Mechanized]** [TachyonGuest](../../lean/Smashies/Guest/Tachyon.lean) gives `tachyon_radix256_borrow_iff_lt` and `tachyon_radix256_successor_eq_word_succ` for the 33-byte comparison and increment. `tachyon_init_and_rollover_stm_exact` and `tachyon_split_and_burn_stm_exact` characterize the statement trees. [GuestRefinement](../../lean/Smashies/Guest/GuestRefinement.lean) gives `tachyon_cross_serverless_dispatch` for handlers 31–35, split subroutine 45 and write guards. The permanent-record preservation theorem concerns immutable records. Shards are mutable.

**[Tested]** [`tachyon_spend_and_rollover`](../../crates/smashies-tests/src/tachyon.rs) covers distinct and repeated prefixes, unchanged shard funding, absence of new spent accounts and replay rejection before and after rollover. Extra permanent nullifier rent per burn is 0 lamports (0.0000 SOL) after initialization. **[Open]** Proving that the decoded VM path loop implements the tree transition requires more than the arithmetic and handler results. Path availability and signed packet fit also need checking for each spend.

### Cached EpochPIR recovery

**[Mechanized]** [EpochPir](../../lean/Smashies/Protocol/EpochPir.lean) gives `folded_response`, `modulus_switch_rounding_error_bound` and `hint_error`. The byte-row noise and 10-bit reply rounding sum to `391,680 + 1,048,577 = 1,440,257`. For secret and error coefficients of magnitude at most three, the cached 19-bit hint adds at most 1,573,632, giving `3,013,889 < 4,194,303 = Δ/2`. See `compressed_epoch_pir_decrypt_bit_exact` and `compressed_record_exact`. `block10_exact` covers four-residue packing. `compressed_merkle_sound_or_located_collision` requires an honest tree at the authenticated root.

**[Tested]** [Keeper HTTP](../../crates/smashies-keeper/src/http.rs) serves `/pir/epoch` and `/pir/query`. The cached `EPQR\x00` reply has 1,960 payload bytes and 1,965 framed bytes. Browser and Swift [loopback checks](../../web/test/verify_pir.mjs) used a separate simulated RPC. See [transport and timing limits](MARKETS_AND_PRIVATE_SYNC.md#binary-frames). **[Open]** The cached theorem does not cover the stateless transport, foreign runtime equivalence or composed query privacy.

## Open financial systems

[FinancialCoalgebra](../../lean/Smashies/System/FinancialCoalgebra.lean) uses the namespace `Smashies.Coalgebra`. An environment can choose observations and actions at every step. **[Mechanized]** `always_unfold_iff` characterizes the greatest invariant, `always_infinite_stream` covers each time on any infinite run, and `always_pullback_of_refines` transports safety through a simulation preserving observations and outputs. These results quantify over accepted steps. They do not guarantee that a particular transaction will land.

| [Mechanized] result | Scope |
|---|---|
| `perp_book_always_solvent` | Distinct active IDs, exact equality of total collateral plus gain caps to the reservation, and coverage by gross cash. Heartbeats update the basis in place. |
| `perp_simultaneous_crash_spike_mass_payout_solvent`, `perp_concurrent_closes_commute` | Each lease can have its own adverse mark for the aggregate bound. For commutation, both leases must be live under the same admitted mark. Both orders have the same payments by ID and the same remaining book. |
| `prop_vault_always_per_share_drawdown_safe` | Before and after observations at positive supply stay in the benchmark list until full exit. For each pair `(N,S)` and fill ending at `(N',S')`, the invariant gives `(10000-dd) N S' ≤ 10000 N' S`. The model records post-fill peaks immediately. The executable `PropState.next` records the pre-fill mark on trades. See the same-mark and immediate peak results below. |
| `prop_multi_split_payment_dominance` | Same direction, fixed price, confidence, curve, age and unit value. Each piece starts after the earlier quantities. An initially heavy side remains heavy. Exact impact numerators telescope before rounding. |
| `witness_all_actions_balance_book` | From `checkWitness`, all 16 actions respect tagged spends and order delivery. For either mint, `Covers` prevents bucket underflow and `postBook` gives the exact external delta. Action 7 includes the opposing escrow and proceeds. Action 16 charges the venue for the payment. Actual matching and correspondence to public balances remain separate. |
| `compose_two_venue_ports_always_safe`, `composed_venues_always_safe` | For two ports satisfying their local cash laws, balance all eight asset flows. The two external mint liabilities track cumulative deposits and withdrawals. Either port may sit out a step. |
| `financial_coalgebras_inhabited`, `cross_venue_basis_and_prop_fill_example` | Concrete runs include both close orders, a partial burn between fills, an escrow buying A from a vault and a second spot purchase with a 1× short. These are specification examples. |

**[Mechanized]** `honest_keeper_executes_reactive_policy` constructs a run and identifies the exact Mealy outputs on every tick. `compromised_tee_cannot_break_covenant_or_zero_rug` gives the one-step result and `compromised_tee_custody_backstop_always_safe` allows arbitrary proposals. The settlement filter checks the observation fields and the witness, and restricts positive spends to tagged notes or a primary fill escrow. Each tag constrains the whole note, action, slot, confidence and regime. Fills must reach the specified inbox and minimum. **[Assumed]** The user withholds unrestricted keys, the granted notes and escrows are authentic and observations are authenticated. Per-note limits give no aggregate spending budget. Availability, privacy and attestation are separate concerns.

### Frozen deployment targets

**[Mechanized]** `frozen_north_star_deployment_safety` specializes the production assembly theorem to the parsed image, its decoded slots and protected-token `Life`. In the absence of a break associated with a settled receipt it concludes final census coverage, spent persistence, at most one burn per key and a decoded, financially valid private witness for every settled receipt. It assumes a successful build and two further inputs.

- `GuestStepRefinementTarget elf` must prove `CheckTurn.Checked` for each reachable successful turn. When a ready receipt closes, it must bind the pre-state statement, digest and proof hash to a verified proof. `guest_of_histories` gives an alternative formulation over histories.
- `SpliffExtractorTarget` must recover a witness from verifier acceptance or supply a `HardProblemBreak` for that statement and proof. `extractor_of_opening` exposes the remaining recovery premise after decoding and the verifier checks. The permitted alternatives are a nonzero short kernel vector for the actual block or leaf key modulo `P_LS`, a collision at two listed hash inputs, or `SumcheckRootHit`. The squared bound is four times the response norm bound. `break_scope` permits an existential nonzero quadratic vanishing at a checked challenge. The constructor imposes no pre-challenge commitment to its coefficients. Its type alone supplies no probability bound.

### Chained histories and backing

**[Mechanized]** [ChainedProtocolLife](../../lean/Smashies/System/ChainedProtocolLife.lean) checks multi-step preimages and commitments. `chained_life_foreign_preserves_venue_commitments` uses protected foreign steps. `chained_shielded_book_history_backed` requires a chained book, initial coverage, aggregate posting and final opening equality to conclude `notes + escrow + amm + partition + perps + prop ≤ vault_spl_reserve` on each mint. `PlsUnitsAndDerived.external_mint_surplus_invariant_across_flow` gives exact integer surplus conservation under matched flows.

Given the corresponding histories and no collision among their specified preimages, `chained_prop_history_implies_coalgebra_trace` links successive PropVault openings, `chained_perp_history_implies_book_solvency` bounds mass payout and `chained_dca_history_exact_slices` totals the slices and minimum payments of a completed A-side DCA.

### Trace routing

**[Mechanized]** `PlsUnitsAndDerived.compression_input_sizes` and `column_counts` evaluate the depth-16 budgets. PropVault bootstrap, tagged fill and redemption use 117, 77 and 72 active columns. Adding liquidity against a nonzero prior commitment uses 120. Every nonzero prior state contributes its message, including on two-input mints.

Each tagged owner plus rule costs three additional columns. Create, cancel, paired crossing and PropVault mint have zero rule slots in the public schedule. Actions 8–10 and sponsored withdrawals reserve one, preferring the left spend. Other layouts admit both. The host checks both owners.

**[Mechanized]** [CancelAndUnwind](../../lean/Smashies/Protocol/CancelAndUnwind.lean) gives `PropAmm.prop_window_flow_no_u64_wrap` under `f+q ≤ reserveBefore < 2^63` or a successful `checkImpactWidth`. Then `2f+q < 2^64` and `impact_four_columns` reconstructs the product with carries. `prop_quote_implies_nav_nondecreasing` uses a liquid accepted quote. `prop_post_fill_peak_captured_at_next_step` compares two fills at one price. `nextStrictPeak_refines_coalgebra_immediately` implements the stronger immediate rule up to salt.

**[Mechanized]** In [SpliffSchedule](../../lean/Smashies/Spliff/SpliffSchedule.lean), `unpriced_covenants_absent` follows from the covenant predicate. Given a base of `b` columns and `u` included rules within a budget `B`, `priced_schedule_independent` proves `b+3u+3(B-u)=b+3B` for the executable schedule. `finished_trace_schedule` bounds successful traces and checks both array lengths. The table applies the [trace builder](../../lean/Smashies/Spliff/SpliffTrace.lean) to the corresponding public layouts.

| Layout | Columns before rules | Budget | Scheduled columns |
|---|---:|---:|---:|
| Deposit, transfer, self-withdrawal | 112 | 2 | 118 |
| Sponsored withdrawal | 113 | 1 | 116 |
| Create, cancel, paired cross | 116 / 117 / 118 | 0 | 116 / 117 / 118 |
| Limit, OCO, DCA fill | 72 | 2 | 78 |
| AMM or partition, fresh / existing | 114 / 115 | 1 | 117 / 118 |
| Perp liquidity / other perp actions | 73 / 75 | 2 | 79 / 81 |
| PropVault bootstrap / add | 117 / 120 | 0 | 117 / 120 |
| PropVault fill / redemption | 74 / 72 | 2 | 80 / 78 |
| Order against PropVault (16) | 80 | 2 | 86 |

**[Derived]** Relative to a PropVault fill, action 16 adds four compression blocks for the 218-byte maker policy message and two more for the change from 224 to 336 execution-domain bytes.

**[Mechanized]** `PlsUnitsAndDerived.priced_transfer_schedule_exact` covers priced transfers with zero, one or two tagged inputs using 112, 115 or 118 real columns. All three schedule 118. The six blinders remain active in every commitment block. The affine unit uses 128 masked terms. These work counts give no runtime timing guarantee.

## Boundary wiring and proposed exits

[Smashies.PublicWiringBridge](../../lean/Smashies/Spliff/PublicWiringBridge.lean) uses a supplied schedule, trace and digest ports.

- **[Mechanized]** `checkPublicWiring_iff` and `boundary_defect_zero_iff` characterize the same IV, continuation and six statement-field equalities. `boundary_eqs_annihilate_horner_fp3` gives forward equality in the extension field. `schwartz_zippel_linear_fold_sound` bounds collisions by the equation count minus one over distinct base-field challenges when a boundary fails and all absolute differences are below `P_LS`.
- **[Mechanized]** `chained_columns_authenticate_multiblock_sha` lifts a supplied one-step compression law over nonempty contiguous blocks. `sha256_multiblock_padding_sound` checks two padding examples and the two-block fold identity. The wiring example uses identity compression.
- **[Mechanized]** `two_transcript_special_soundness` relates differences for two distinct ternary challenges, bounded responses and the same recovered commitment. `special_sound_extract_opening` additionally needs an inverse in every slot. `special_sound_nonvacuity_example` supplies a model instance. `PlsUnitsAndDerived.pls_unconditional_two_transcript_opening_extraction` supplies the inverse for its challenge domain. A single accepted file alone cannot supply the second transcript.

[Smashies.UnilateralExit](../../lean/Smashies/System/UnilateralExit.lean) models a proposed ticket and freeze protocol.

- **[Mechanized]** `live_keeper_immune_to_disclosure_grief` covers cycles served within the grace period. `dead_keeper_allows_unilateral_unwind` requires a valid ticket, a timeout strictly beyond 150 slots and a matching opening. `escape_hatch_nonvacuity_example` instantiates the model.
- **[Mechanized]** `unilateral_perp_unwind_solvent` assumes covered reservations. `unilateral_prop_lp_unwind_exhaustive_and_fair` assumes positive burns totaling at most the supply and proves exact reserve exhaustion on full burn. `zero_salt_perp_vault_fallback_solvent` assumes vault cash covers the sum of proposed public claims.
- Current 184-byte `SPLFLSE1` leases commit privately to the position through `L_POSITION`. They expose no `lockedClaim = C + G`. The PropVault guest ticket uses a verified redemption and a matching snapshot. It leaves the venue live during grace. Timeout alone cannot reconstruct a missing opening.

## Progress and drainability

| Source | [Mechanized] claim | Scope |
|---|---|---|
| [ProtocolProgress](../../lean/Smashies/System/ProtocolProgress.lean) | `latest_root_path_always_exists`, `historical_note_two_step_withdraw_progress` | Rebuild an in-range path from leaves. A live note has a direct exit or a rollover followed by an exit. |
| Same module | `forest_vault_never_terminal`, `forest_always_enabled`, `drain_trace`, `full_drain_terminates_at_zero_liability` | From `ForestInv`, some action stays enabled and a trace of at most twice the live-note count clears both mint liabilities. The forest uses natural-number epochs. |
| [EpochRollover](../../lean/Smashies/Protocol/EpochRollover.lean) | `epoch_root_layout_exact`, `epoch_root_irreversible_across_life`, `guest_rollover_step_matches_forest` | Opcode 26 seals an 80-byte `SPLFEPC1` record. Persistence needs `WritesOnly`. The executable step needs a representable next epoch and agreement with the model. |
| [Paymaster](../../lean/Smashies/Protocol/Paymaster.lean) | `withdrawal_wire_formats`, `paymaster_domain_binds_recipient_and_fee_or_collision`, `paymaster_u64_split_exact`, `virgin_wallet_zero_sol_unboarding_sound` | Nine instruction bytes, 72 context bytes and exact gross debit split. Positive receipt needs a fee below gross, a funded sponsor, correct account ownership, an initialized destination and the measured balance changes. |
| [CancelAndUnwind](../../lean/Smashies/Protocol/CancelAndUnwind.lean) | `delegated_cancel_fixes_refund_to_maker_inbox`, `world_prop_dead_manager_liveness_to_zero_reserve` | Delegated cancellation fixes the refund through `checkDelegatedCancel`. An unanswered `SPLFEXT1` ticket permits freezing strictly after 150 slots. Full redemption requires the matching opening, funded accounts, sufficient holder shares and representable balances. |
| [DreggLease](../../lean/Smashies/Guest/DreggLease.lean) | `history_balance`, `owner_close_recovers_full_principal_and_unspent_bounty` | With no outside deposits, successful claims spend only bounty. Owner close returns recorded principal and unused bounty without needing a live node. |

The [guest dispatcher](../../lean/Smashies/Guest/Program.lean) separates ordinary orders from delegated cancellation. Review the [wire layouts](WIRE_SPEC.md#instructions) alongside the model premises. Model progress supplies neither missing data nor an inclusion deadline.

## Rendezvous and venue composition

**[Mechanized]** [CrossVenueAndDiscovery](../../lean/Smashies/Protocol/CrossVenueAndDiscovery.lean) connects the following systems.

- `BlindRendezvous.modeB_matcher_zero_policy_leakage_bijection` equates ticket bytes for qualifying policies with the same lot and public ticket inputs. `enqueue_preserves_fifo` excludes repeated IDs and `rendezvous_fifo_fair_and_no_stale_match` selects from the ordered queue after expiry pruning.
- `Tachyon.tachyon_four_word_state_bisimulates_pda_nullifier_set` gives two simulations and the collision alternative for a spent key. `pda_two_root_opening_iff` needs census and binding assumptions. `header_exact` covers the 112-byte abstract encoding. The guest account uses the [120-byte shard layout](WIRE_SPEC.md#vault-order-and-spent-records).
- `CrossVenue.fill_eight_asset_conservation` and `atomic_cross_venue_always_safe` preserve the eight totals, inbox delivery and vault safety in the joint MiniSmashie and PropVault model. `fill_quote_and_risk_compliance` includes the impact width.

**[Mechanized]** [ExternalDexAndDecimals](../../lean/Smashies/Protocol/ExternalDexAndDecimals.lean) gives `external_dex_cpi_balance_sandwich` and `external_dex_cpi_preserves_posting_both_mints` under modeled settlement effects. `batch_net_residual_crossing_minimizes_external_dex_volume` saves `2 × min(B,S)` of gross routing. `decimal_scale_coprime_and_exact_ratio` and `staging_window_exact` treat unequal decimals and a 20-slot window. `serverless_perp_no_operator_salt_needed_and_always_solvent` preserves the zero-salt aggregate book. Compare the [executable limits](KEEPER_AND_VENUES.md#netting-and-external-settlement) before using any of these models.

### Guest venue instructions

**[Mechanized]** For [opcode 33](WIRE_SPEC.md#minismashie-to-propvault), `ProgramProofs.cross_mini_prop_posting` and `GuestRefinement.crossMiniProp_book_and_posting_sound` give posting and conservation under their accounting premises. The latter requires `locked = sold + remainder`, sufficient escrow and sufficient PropVault funds. The guest checks the order, venue, live oracle, matcher and context. The [action-16 witness](../../lean/Smashies/Spliff/SpliffWitness.lean) checks the private quantities, delivery, quote and risk limits.

**[Mechanized]** For [opcode 34](WIRE_SPEC.md#public-perpetual-markets), `GuestRefinement.serverlessPerp_public_genesis_and_guards_sound` fixes the 128-byte layout, offsets 72 and 80, the zero-salt genesis commitment and initialization guards. The [guest](../../lean/Smashies/Guest/PerpGuest.lean) checks both public digests, reservation bounds and slot on 17–20. Private position and lease obligations remain.

**[Tested]** [`cross_mini_prop_limit_and_dca`](../../crates/smashies-tests/src/prop.rs) covers Limit completion, DCA continuation and completion, producer refusal of an out-of-charter quote, and guest refusal of a wrong successor or late call. [`serverless_perp_lifecycle`](../../crates/smashies-tests/src/lib.rs) covers public genesis, LP liquidity, open, heartbeat, cash close and expiry. These are tests of the emitted ELF in LiteSVM.

## Keeper attestation

**[Mechanized]** [TeeAttestation](../../lean/Smashies/Protocol/TeeAttestation.lean) specifies the quote formats and release checks. `verified_tee_quote_authenticates_dregg_keeper_node_or_collision` recovers the accepted evidence, a validated root key with its platform-specific SPKI pin, safe mode, expected image, registry binding, nonce and endpoint hash. Given the address the enclave encoded, a different delivery address exhibits two distinct tagged inputs with equal SHA-256. The following refusal results hold for arbitrary external validators.

| Declaration in `Smashies.TeeAttestation` | Rejected evidence |
|---|---|
| `sev_snp_debug_or_migratable_always_rejected` | SEV-SNP debug or migration enabled |
| `nitro_zero_pcr0_debug_always_rejected` | Nitro PCR0 entirely zero |
| `tdx_debug_or_sept_ve_always_rejected` | TDX debug enabled or SEPT_VE_DISABLE clear |

**[Tested]** [Rust](../../crates/smashies-keeper/src/tee.rs), [WebCrypto](../../web/src/tee-verify.js) and [CryptoKit](../../ios/Sources/SmashiesCore/TeeQuoteVerifier.swift) check pinned X.509 paths and ECDSA signatures on SEV-SNP reports and Nitro `COSE_Sign1` documents (P-384) and TDX v4 quotes (P-256). They recompute `K_BINDING = SHA256(0x3c ‖ LE8(p) ‖ measurement48 ‖ stealthAddr2096)` and check the digest followed by a fresh 32-byte challenge. [Signed fixtures and historical vendor samples](TEE_ATTESTATION.md#release-and-evidence) exercise policy and signature checks separately.

**[Open]** Lean takes certificate and signature validators as parameters. Client equivalence, live hardware delegation, automatic revocation refresh and full Intel collateral policy remain outside these results. The guest stores commitments and never processes vendor certificates.

## Host and cryptographic assumptions

**[Assumed]** The deployment uses the intended Agave sBPFv3 loader, account isolation, CPI, rollback and native syscall behavior, classic SPL Token (Tokenkeg), Clock and authentic Pyth feeds. Delegation relies on authentic registry reads, a trusted measurement and TCB policy, hardware and issuer integrity, a fresh client challenge, correct measured code and user custody of unrestricted keys. A live withdrawal needs a payer, available openings and inclusion. Module-SIS and Module-LWE hardness, independent randomness, SHA-256 collision resistance and the stated random-oracle experiment remain external. The Chen–GSA and Chailloux–Loyer BKZ cost models are heuristic.

[SpliffWitness](../../lean/Smashies/Spliff/SpliffWitness.lean) checks private inputs. [SpliffTrace](../../lean/Smashies/Spliff/SpliffTrace.lean) constructs columns and [SpliffGram](../../lean/Smashies/Spliff/SpliffGram.lean) computes commitments, projections and routes. The [terminal hash](WIRE_SPEC.md#transcript) includes a chained digest over 1,792 recovered commitment words and all 1,024 bytes of the 256-word ring projection. Successful file verification establishes the verifier checks. Apply the deployment theorem only when its additional premises hold.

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
node --test web/test/verify_node.mjs
node web/test/verify_fallback.mjs
node web/test/verify_webgpu.mjs
node web/test/verify_playwright.mjs
# macOS
(cd ios && swift test -c release)
```

[Smashies.Audit](../../lean/Smashies/Tools/Audit.lean) checks required theorem names, dependency closures, forbidden references and identity-shaped statements. Allowed standard axioms are `propext`, `Classical.choice` and `Quot.sound`. The gate cannot decide whether every hypothesis is satisfiable or describes the right system. Use [the ELF procedure](WIRE_SPEC.md#reproduce-and-compare) to check reproducibility.

### Guest measurements

[The external harness](../../crates/smashies-tests/src/lib.rs) meters signed Agave 4.3.2 LiteSVM transactions. Distinguish Stage 1 start, its eight kernel or 32 custom continuations and the four Stage 2 calls. The research target is below 1.35 million CU per transaction. The [browser template](WIRE_SPEC.md#transaction-size) reserves signature space before wallet signing. Peak measurements do not establish worst-case bounds or live inclusion.

The earlier measured `smashies.so` had **783,056 bytes**, **81,399 instruction slots** and SHA-256 `027b191ccca0ba10382c00179e6386b738e4f1a10574e8f22efa3a7fa2b842a8`. The Lean CLI rebuilt the image and compared its bytes. The release LiteSVM run with the JavaScript prover passed 18 cases and logged 14,823 successful transactions and 150 refusals. The table groups successful calls by instruction. The [settlement cases](../../crates/smashies-tests/src/settlement.rs) cover router balances, timing and delegated refunds. The [PropVault cases](../../crates/smashies-tests/src/prop.rs) exercise the ticket deadline.

| Operation | Samples | Signed bytes | CU per transaction |
|---|---:|---:|---:|
| Scratch creation | 129 | 332 | 150 |
| Proof upload | 1,419 | 3,779–4,050 | 77,970–81,942 |
| Stage 1 start | 118 | 604–700 | 147,648–161,179 |
| Stage 1 continuation | 928 | 283–379 | 1,082,217–1,278,335 |
| Stage 2 part | 459 | 283–379 | 671,217–1,293,879 |
| Funded pool fill | 5 | 513 | 17,192–27,716 |
| Paired cross | 1 | 742 | 33,276 |
| Perp liquidity | 5 | 480–544 | 17,038–29,099 |
| Perp open | 7 | 617–665 | 17,430–22,439 |
| Perp close or heartbeat | 8 | 521–569 | 17,324–21,913 |
| Perp expiry | 2 | 521–569 | 19,307–23,306 |
| PropVault | 4 | 480–600 | 17,085–18,730 |
| Register or retire | 5 | 479–687 | 3,633–11,375 |
| Open keeper lease | 4 | 568 | 4,013–7,013 |
| Claim keeper bounty | 3 | 544 | 3,923–6,915 |
| Close keeper lease | 4 | 382 | 3,677–6,677 |
| Rollover | 1 | 379 | 11,275 |
| External fill | 1 | 759 | 31,192 |
| Delegated cancellation | 1 | 447 | 24,098 |
| Request exit | 1 | 447 | 13,146 |
| Force exit | 1 | 488 | 16,538 |
| Shard initialization | 3 | 285 | 5,217–8,217 |
| Shard rollover | 2 | 250 | 6,708 |
| Cross with PropVault | 3 | 513 | 17,278–24,819 |
| Public perp creation | 1 | 314 | 726 |
| Shard burn and settlement | 2 | 719–818 | 46,510–47,632 |

Counts include tests that stop before settlement. The browser’s single-uploader Limit plan peaks at 4,023 bytes. Recheck sizes after choosing real signers and addresses. Keep the `MEASURE` lines with the prover mode and guest digest.

### Client resource and benchmark tables

The following local samples use the 40,520-byte proof on a shared host under load. Timing includes runtime and driver effects. Warm proof medians cover ten trials. The Node pool used eight workers.

| Client and workload | Elapsed time (ms) |
|---|---:|
| Chromium WebGPU Limit, warm median | 140.30 |
| Chromium WebGPU DCA, single proof | 134.6 |
| WebGPU EpochPIR, two local samples | 13.3 / 13.9 |
| WebGPU stealth scan, 16,384 candidates | 115.1 |
| Node Wasm SIMD128 Limit, median prove / verify | 596.14 / 2.62 |

`node web/test/verify_webgpu.mjs --browser` checks actual GPU submissions, including the 128-column fold. The plain Node check uses a WGSL arithmetic model and CPU fallback. A post-proof macOS `phys_footprint` snapshot cannot establish peak allocation or guarantee iOS extension survival.

[FullProverTests](../../ios/Tests/SmashiesTests/FullProverTests.swift) checks actions 1–15 in 25 baseline fixtures plus three optional order cases. The action-16 guest test is separate. Set `SMASHIES_LEAN_VECTORS` to the absolute path of `ios/.build` after bundling to compare each Swift proof directly with the CLI file. The packet checks include both PropVault ticket instructions. Dedicated Apple release test processes sampled 32.72 MiB after a transfer proof and 9.52 MiB with retrieval buffers live. Earlier full-suite samples of 45.88 and 30.24 MiB included prior allocations. Retrieval now submits at most 128 rows at a time. No live signing, deployment or cross-device latency bound follows.

### Audit coverage

The project audit for the 35-handler build inspected 6,894 visible theorem names across 70 modules and required 452 declarations. It reported no custom axioms, forbidden references or authored identity statements. The allowed transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. This gate checks dependencies and statement shape. It does not establish the truth of every host premise.

**[Tested]** The following scoped compiled and kernel inspections each reported zero P0, P1 and analysis errors. Counts are per run. The opening scope includes the ABI, prover, field-counting result, bridge, guest verification and system modules.

| Scope | Theorem entries | IR bodies | P2 |
|---|---:|---:|---:|
| Opening and related modules (14) | 1,275 | 3,616 | 683 |
| Guest and protocol shard modules | 232 | 443 | 58 |
| EpochPir | 169 | 318 | 91 |
| TeeAttestation | 83 | 165 | 15 |

P2 includes duplicated terms, allocation diagnostics and premises without unconditional callers. Mutation runs for the two shard modules killed 75 of 78 variants and left three inconclusive. EpochPir killed 71 of 116 with 45 inconclusive. TeeAttestation killed or refuted all 50. A bounded opening rerun killed or refuted 88 of 187 with 99 inconclusive and no survivors. The full default-budget run for that module is incomplete. None of these checks establishes VM or client equivalence.

An earlier compiled and kernel inspection covered 6,506 theorem entries and 10,109 IR bodies, with zero P0 diagnostics, 61 P1, 2,777 P2 and zero analysis errors. The P1 findings include size-only coverage for the cone encoding and compiler allocation, recursion and sharing reports. Treat the conditional game hypotheses as separate obligations when using the bridge. The counts describe one inspection scope and exclude later incremental checks.

### Earlier independent lean-audit-kit run

Compiled and kernel inspection of `FinancialCoalgebra`, `DreggLease`, `PublicWiringBridge` and `UnilateralExit` examined 1,046 theorem entries and 998 IR bodies. It returned zero P0, zero P1, 434 P2 diagnostics and no analysis errors. The diagnostics include duplicate proof terms, compiler allocation and sharing, premises without direct callers, a closed padding example and a constructor-coverage heuristic. `boundary_pins_all_statement_fields` explicitly projects all six digests. This four-module run excludes the trace builder, compiler and guest verifier.

**[Mechanized]** In [DreggLease](../../lean/Smashies/Guest/DreggLease.lean), `registry_bond_directions`, `lease_open_funds_principal_and_pool`, `lease_claim_debits_only_bounty` and `lease_close_refunds_and_clears` check selected commands of the actual statement trees. Mutation across the four modules plus `SpliffSchedule` initially left 27 keeper variants alive under a conditional deployment theorem. After adding the command checks, kernel replay killed 126 of 200, 74 were inconclusive and none survived. The checks constrain the transfer directions, arithmetic and writes before compilation. Runtime effects require the host consistency contracts.

Use a prebuilt `lean-audit-kit` with the same compiler, matching IR and private artifacts. Set `LEAN_AUDIT` to its absolute binary path if it is outside the default sibling checkout. The following commands use `lake env` to expose both the project and dependency libraries. Run from the repository root.

```sh
set -eu
mkdir -p target/audit
cd lean
audit="${LEAN_AUDIT:-../../lean-audit-kit/.lake/build/bin/lean-audit}"
test -x "$audit"
lake build
set -- Smashies
for src in Smashies/*/*.lean
do
  module=$(printf '%s' "$src" | sed 's/\.lean$//' | tr / .)
  set -- "$@" "$module"
done
lake env "$audit" --compiled --kernel --json ../target/audit/kernel.json "$@"
for module in "$@"
do
  case "$module" in Smashies|Smashies.Spliff.SpliffField) continue ;; esac
  lake env "$audit" --only proofs --mutate --json "../target/audit/mutate-$module.json" "$module"
done
```

Use compiled and kernel inspection for the field implementation. Exclude `Smashies.Spliff.SpliffField` from mutation runs because kernel reduction of its large butterfly arrays can stall. Account for every root, skipped declaration, error, timeout and inconclusive variant when interpreting coverage. Check the exact revision and dependencies of each report.

### Historical reference runs

Separate mutation runs for `EpochRollover`, `Paymaster` and `ProtocolProgress` covered 48, 39 and 28 variants respectively. Kernel replay killed 77 and generated witnesses refuted 38. There were no survivors or inconclusive variants among those 115 mutations. This scope excludes the compiler, guest effects and simulator.


The eleven-module snapshot with `intt_normalized` and `recoverD4_get` replayed 481 theorem entries and inspected 2,515 compiled bodies. It reported 0 P0, 16 P1, 222 P2 and no analysis errors. The axiom union was `propext`, `Classical.choice` and `Quot.sound`. The compiled graph flagged three list rescans, two through `Amounts.total` and one through `readBook`. The selected roots omit, among others, the CLI, witness and trace builders, guest dispatch, custody and venue handlers.

P1 findings include allocation, recursion and sharing. The tool detected no specification use of the four sets of cone ports or the note salt. At P2 it found no caller that discharged the hypotheses of `accepted_opening`, `fill_debit` or `checked_program_life` without further premises. Check those premises against the intended deployment. An absent caller does not imply a false theorem.

The two-module mutation check tested 54 variants. Kernel replay killed 45, generated witnesses refuted six, three were inconclusive and zero survived. In a separate five-module run **before** the added coordinate and layout lemmas, 6 of 200 variants were killed, 16 were inconclusive and 178 survived. They included changes to slot indexing, decoding, canonical roots and the recovery equations. An implication that simply exposes a called check can continue to hold when the called function changes. Such survivors identify gaps in the propositions tested. They do not by themselves establish a runtime defect.

An earlier run had seven survivors involving `SPLIFF_Z_MAX`, `Amounts.total` and `Note.dummyOK`. The new `fold_bound`, `Amounts.total_cons` and `Note.dummy_iff` lemmas check the sum of selected fold coefficients, each asset contribution and both settings of the dummy flag. The repeated-append finding in `SpliffPages.emptyRoots` cleared after preallocating the buffer. Inspect errors, selected modules, theorem premises, axioms and inconclusive cases in the JSON. Keep the reports with the tested revision, feature set, packet measurements, executable digests and logs.
