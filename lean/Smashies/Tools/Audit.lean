-- SPDX-License-Identifier: AGPL-3.0-only
/- Full compiled-environment audit, arithmetic, VM and planted refusal checks. -/
import Lean
/- The adaptive model enumerates the complete cubic field in a closed
definition. Native linking would construct that list before main. Load the
full Smashies environment in auditEnvironmentAxioms, including both proof
modules and all dependencies, and link just the runtime checks here. -/
import Smashies.Tools.SpliffTests
import Smashies.Lang.Registry
import Smashies.Lang.SmashLang
import Smashies.Guest.CompactScratch
import Smashies.Guest.GuestRefinement
import Smashies.Protocol.CancelAndUnwind
import Smashies.Protocol.CrossVenueAndDiscovery
import Smashies.Protocol.ExternalDexAndDecimals
import Smashies.Spliff.ConeSemantics
import Smashies.Spliff.PlsUnitsAndDerived
import Smashies.Protocol.VenuePorts
import Smashies.Protocol.Inbox
import Smashies.Protocol.TeeAttestation

open Lean
open Smashies.Field
open Smashies.SpliffAbi
open Smashies.Spliff
open Smashies.Sbpf

def checkBool (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"[FAIL] {label}"
  IO.println s!"  [OK] {label}"

def allowedStandardAxioms : List Name :=
  [`propext, `Quot.sound, `Classical.choice]

def coreMechanizedTheorems : List Name :=
  [ ``Smashies.Field.modPow_eq_pow_mod
  , ``Smashies.Field.euclid_dvd
  , ``Smashies.World.distinct_pubkeys_of_non_dup_markers
  , ``Smashies.Custody.cpi_space
  , ``Smashies.Lang.RecordSchema.field_interval_in_bounds
  , ``Smashies.Lang.RecordSchema.distinct_fields_disjoint
  , ``Smashies.Lang.RecordSchema.magic_header_disjoint
  , ``Smashies.Lang.RecordSchema.named_field_in_bounds
  , ``Smashies.Layout.record_schemas_well_formed
  , ``Smashies.Layout.deployed_discriminators_exact
  , ``Smashies.Layout.deployed_layout_exact
  , ``Smashies.Lang.Registry.exports_representable
  , ``Smashies.Layout.static_heap_layout_exact
  , ``Smashies.CheckTurn.certified_backing
  , ``Smashies.CheckTurn.writable_sound
  , ``Smashies.CheckTurn.checked_elf_life
  , ``Smashies.CheckTurn.checked_program_life
  , ``Smashies.CheckTurn.checked_elf_life_example
  , ``Smashies.CheckTurn.certify_iff
  , ``Smashies.Perp.clamped_conservation_exact
  , ``Smashies.Perp.zero_bad_debt_all_prices
  , ``Smashies.Perp.hedged_delta_neutral_pnl_cancels
  , ``Smashies.Perp.funding_step_bounded
  , ``Smashies.Perp.heartbeat_requires_maintenance_margin
  , ``Smashies.Perp.heartbeat_preserves_total_claim
  , ``Smashies.Perp.lp_mint_redeem_no_dilution_and_respects_reserved
  , ``Smashies.Perp.expired_lease_unlocks_lp_reserve
  , ``Smashies.Perp.open_reserves_claim
  , ``Smashies.Perp.gain_only_counterexample
  , ``Smashies.Perp.portfolio_formula
  , ``Smashies.Perp.lp_rounding
  , ``Smashies.Perp.equity_clamp
  , ``Smashies.ProgramProofs.perp_fund_conserves
  , ``Smashies.ProgramProofs.perp_cash_conserves
  , ``Smashies.ProgramProofs.perp_settlement_backed
  , ``Smashies.Perp.funded_market_step
  , ``Smashies.Perp.mark_resets_basis
  , ``Smashies.Perp.lp_step_no_dilution
  , ``Smashies.Perp.witness_open
  , ``Smashies.Perp.witness_cash_payout
  , ``Smashies.Perp.witness_rollover
  , ``Smashies.CheckTurn.checked_perp_witness
  , ``Smashies.CheckTurn.checked_perp_payout
  , ``Smashies.Program.dispatch_slots
  , ``Smashies.Program.handler_modes
  , ``Smashies.DreggLease.registry_bond_directions
  , ``Smashies.DreggLease.target_progress_modes
  , ``Smashies.DreggLease.lease_open_funds_principal_and_pool
  , ``Smashies.DreggLease.lease_claim_debits_only_bounty
  , ``Smashies.DreggLease.lease_close_refunds_and_clears
  , ``Smashies.DreggLease.dregg_mint_words_exact
  , ``Smashies.DreggLease.tier_slots_monotone_and_positive
  , ``Smashies.DreggLease.keeper_claim_preserves_parked_principal_exact
  , ``Smashies.DreggLease.history_balance
  , ``Smashies.DreggLease.cancelled_order_pays_zero_keeper_bounty
  , ``Smashies.DreggLease.owner_close_recovers_full_principal_and_unspent_bounty
  , ``Smashies.DreggLease.retired_keeper_cannot_strand_existing_lease
  , ``Smashies.DreggLease.attestation_stealth_binding_domain_separated
  , ``Smashies.ProgramProofs.shielded_backing
  , ``Smashies.ProgramProofs.checkCross_complete
  , ``Smashies.World.agaveInputBuffer_of_serialize
  , ``Smashies.Sbpf.return_frame
  , ``Smashies.ProgramProofs.amm_swap_product
  , ``Smashies.ProgramProofs.measured_transfer_balanced
  , ``Smashies.ProgramProofs.census_book
  , ``Smashies.ProgramProofs.walk_non_dup_distinct
  , ``Smashies.ProgramProofs.stm_eval_sound
  , ``Smashies.ProgramProofs.life_per_mint_solvency
  , ``Smashies.ProgramProofs.nullifier_spent_irreversible
  , ``Smashies.ProgramProofs.nullifier_once
  , ``Smashies.ProgramProofs.cow_cross_zero_rug_conservation
  , ``Smashies.ProgramProofs.partition_split_redeem_conservation
  , ``Smashies.ProgramProofs.dca_rollover_conservation
  , ``Smashies.ProgramProofs.scratch_close_lamport_balanced
  , ``Smashies.Sbpf.decode_encode_roundtrip
  , ``Smashies.Sbpf.raw_slot_roundtrip
  , ``Smashies.Sbpf.assemble_checked_sound
  , ``Smashies.SpliffAbi.spliff_abi_arithmetic_sound
  , ``Smashies.Spliff.Fp3.cubic_relation
  , ``Smashies.Spliff.Fp3.inv_mul_cancel
  , ``Smashies.SpliffAbi.ls_parameters
  , ``Smashies.SpliffAbi.fold_interval
  , ``Smashies.SpliffAbi.post_forking_accounting
  , ``Smashies.SpliffAbi.fold_error
  , ``Smashies.SpliffAbi.challenge_space
  , ``Smashies.Spliff.pls_prime
  , ``Smashies.Spliff.ntt_zero_ring
  , ``Smashies.Spliff.slot_mac_bounds
  , ``Smashies.Spliff.coeff_roundtrip
  , ``Smashies.Spliff.reduced_chunks_eq
  , ``Smashies.Spliff.Small.limits
  , ``Smashies.Spliff.Small.rejection_vectors
  , ``Smashies.Spliff.Small.discard_partial
  , ``Smashies.Spliff.blockTransform_first_pad
  , ``Smashies.Spliff.blockCommit_skip_zero_rings_eq
  , ``Smashies.ProgramProofs.prop_post_conserves
  , ``Smashies.Spliff.witness_covenants
  , ``Smashies.Spliff.prop_fill_witness
  , ``Smashies.Spliff.prop_mint_witness
  , ``Smashies.Spliff.prop_burn_witness
  , ``Smashies.PropAmm.state_preimage
  , ``Smashies.PropAmm.split_order_exact_impact_invariance
  , ``Smashies.PropAmm.lp_mint_redeem_no_dilution
  , ``Smashies.PropAmm.redemption_floor
  , ``Smashies.PropAmm.staleness_widens_maker_protection
  , ``Smashies.PropAmm.no_toxic_drain_sound
  , ``Smashies.PropAmm.high_water_forever
  , ``Smashies.PropAmm.rebase_preserves_peak
  , ``Smashies.PropAmm.window_flows
  , ``Smashies.PropAmm.fill_balances
  , ``Smashies.PropAmm.lp_balances
  , ``Smashies.PropAmm.quote_floor
  , ``Smashies.VenuePorts.custom_venue_isolation_and_conservation
  , ``Smashies.Covenant.recursive_treasury_single_step_conservation
  , ``Smashies.Covenant.recursive_treasury_k_step_outflow_bounded
  , ``Smashies.Covenant.capability_bits
  , ``Smashies.Covenant.combined_change_bound
  , ``Smashies.Covenant.spend_checks
  , ``Smashies.Program.venue_dispatch
  , ``Smashies.Covenant.owner_domains
  , ``Smashies.Covenant.permits_iff
  , ``Smashies.Covenant.action_mask_enforced
  , ``Smashies.Covenant.value_cap_and_window_sound
  , ``Smashies.Covenant.regime_lut_enforced
  , ``Smashies.Spliff.fill_debit
  , ``Smashies.Spliff.root_period
  , ``Smashies.Spliff.recombine_base15
  , ``Smashies.Spliff.checkRespBounds_iff
  , ``Smashies.Spliff.cdt_variance
  , ``Smashies.Spliff.Cone.carry_sound
  , ``Smashies.Spliff.Cone.diagonal_iff
  , ``Smashies.Spliff.Cone.select_sound
  , ``Smashies.Spliff.Spend.membership_of_positive
  , ``Smashies.Spliff.witness_authenticates
  , ``Smashies.Spliff.transfer_balances
  , ``Smashies.Spliff.verify_requires_checks
  , ``Smashies.Spliff.accepted_outer
  , `Smashies.OuterEvaluation.mle_agreement_count
  , `Smashies.OuterEvaluation.fixed_leaf_mle_bound
  , `Smashies.OuterEvaluation.pls_tight_limb_bridge
  , ``Smashies.Spliff.accepted_opening
  , ``Smashies.Spliff.butterflies_get
  , ``Smashies.Spliff.ntt_forward
  , ``Smashies.Spliff.intt_normalized
  , ``Smashies.Spliff.draw_fresh
  , ``Smashies.Spliff.draw_skip
  , ``Smashies.Spliff.canonicalRoots_iff
  , ``Smashies.Spliff.decodeZ_get
  , ``Smashies.Spliff.recoverT_get
  , ``Smashies.Spliff.recoverRing_get
  , ``Smashies.Spliff.matVec_padded_pair
  , ``Smashies.Spliff.Tree.append_pair_correct
  , ``Smashies.Spliff.Note.dummy_zero_only
  , ``Smashies.Spliff.Amounts.add66_no_wrap
  , ``Smashies.Spliff.Amounts.mul64x64_no_wrap
  , ``Smashies.Spliff.Amounts.compare64_iff
  , ``Smashies.Spliff.Amounts.asset_conservation_sound
  , ``Smashies.Spliff.Policy.limit_band_iff
  , ``Smashies.Spliff.Policy.oco_disjunction_iff
  , ``Smashies.Spliff.Policy.dca_remaining_exact
  , ``Smashies.Spliff.Policy.confidence_bps_iff
  , ``Smashies.Spliff.Policy.slippage_e6_iff
  , ``Smashies.Spliff.Wire.wire_bounds
  , ``Smashies.SpliffVerifierAsm.crank_bounds
  , ``Smashies.SpliffPages.page_bounds
  , ``Smashies.sha256_kat_abc
  , ``Smashies.EpochPir.rotated_hint_toeplitz_equiv
  , ``Smashies.EpochPir.decrypt_exact_of_noise_margin
  , ``Smashies.EpochPir.decrypt_shard
  , ``Smashies.EpochPir.decrypt_response
  , ``Smashies.EpochPir.sampled_decrypt
  , ``Smashies.EpochPir.modulus_switch_rounding_error_bound
  , ``Smashies.EpochPir.compressed_epoch_pir_decrypt_bit_exact
  , ``Smashies.EpochPir.compressed_record_exact
  , ``Smashies.EpochPir.block10_exact
  , ``Smashies.EpochPir.compressed_merkle_sound_or_located_collision
  , ``Smashies.EpochPir.vpir_merkle_sound_or_located_collision
  , ``Smashies.Tachyon.growTree_preserves_lookup_and_tail_empty
  , ``Smashies.Tachyon.rollover_prunes_hot_window
  , ``Smashies.Tachyon.gap_split_strict_partition
  , ``Smashies.Tachyon.nonmembership_sound_or_located_collision
  , ``Smashies.Tachyon.union_path
  , ``Smashies.Tachyon.insertion_exact
  , ``Smashies.Tachyon.covers_rollover
  , ``Smashies.Tachyon.Live.padding
  , ``Smashies.Tachyon.Live.init_refines
  , ``Smashies.Tachyon.Live.split_refines
  , ``Smashies.Tachyon.Live.step_preserves_valid
  , ``Smashies.Tachyon.Live.never_reopens
  , ``Smashies.Tachyon.Live.burned_nullifier_never_verifies_without_collision
  , ``Smashies.TachyonGuest.tachyon_split_subroutine_slot
  , ``Smashies.TachyonGuest.tachyon_radix256_borrow_iff_lt
  , ``Smashies.TachyonGuest.tachyon_radix256_successor_eq_word_succ
  , ``Smashies.TachyonGuest.tachyon_init_and_rollover_stm_exact
  , ``Smashies.TachyonGuest.tachyon_split_and_burn_stm_exact
  , ``Smashies.Stealth.negacyclic_bilinear_transpose
  , ``Smashies.Stealth.decrypt_noise_bound_and_bit_exact
  , ``Smashies.Stealth.roundtrip
  , ``Smashies.Stealth.fo_reencrypt_rejects_tampered_ciphertext
  , ``Smashies.TeeAttestation.sev_snp_debug_or_migratable_always_rejected
  , ``Smashies.TeeAttestation.nitro_zero_pcr0_debug_always_rejected
  , ``Smashies.TeeAttestation.tdx_debug_or_sept_ve_always_rejected
  , ``Smashies.TeeAttestation.verified_tee_quote_authenticates_dregg_keeper_node_or_collision
  , ``Smashies.ProgramProofs.tokenProfile_iff
  , ``Smashies.Coalgebra.always_coinduct
  , ``Smashies.Coalgebra.always_unfold_iff
  , ``Smashies.Coalgebra.always_mono
  , ``Smashies.Coalgebra.always_infinite_stream
  , ``Smashies.Coalgebra.refines_refl
  , ``Smashies.Coalgebra.refines_trans
  , ``Smashies.Coalgebra.always_pullback_of_refines
  , ``Smashies.Coalgebra.perp_simultaneous_crash_spike_mass_payout_solvent
  , ``Smashies.Coalgebra.perp_book_always_solvent
  , ``Smashies.Coalgebra.perp_concurrent_closes_commute
  , ``Smashies.Coalgebra.prop_vault_always_per_share_drawdown_safe
  , ``Smashies.Coalgebra.heavy_persists
  , ``Smashies.Coalgebra.prop_multi_split_payment_dominance
  , ``Smashies.Coalgebra.witness_all_actions_balance_book
  , ``Smashies.Coalgebra.break_scope
  , ``Smashies.Coalgebra.guest_history
  , ``Smashies.Coalgebra.frozen_north_star_deployment_safety
  , ``Smashies.Coalgebra.leg_sound
  , ``Smashies.Coalgebra.multi_port_atomic_routing_conserves
  , ``Smashies.Coalgebra.compose_two_venue_ports_always_safe
  , ``Smashies.Coalgebra.composed_venues_always_safe
  , ``Smashies.Coalgebra.perp_admission
  , ``Smashies.Coalgebra.vault_admission
  , ``Smashies.Coalgebra.extractor_of_opening
  , ``Smashies.Coalgebra.guest_of_histories
  , ``Smashies.Coalgebra.honest_keeper_executes_reactive_policy
  , ``Smashies.Coalgebra.compromised_tee_cannot_break_covenant_or_zero_rug
  , ``Smashies.Coalgebra.compromised_tee_custody_backstop_always_safe
  , ``Smashies.Coalgebra.keeper_refines_arbitrary
  , ``Smashies.Coalgebra.Example.fund
  , ``Smashies.Coalgebra.Example.seed
  , ``Smashies.Coalgebra.Example.fill
  , ``Smashies.Coalgebra.financial_coalgebras_inhabited
  , ``Smashies.Coalgebra.cross_venue_basis_and_prop_fill_example
  , ``Smashies.PublicWiringBridge.checkPublicWiring_iff
  , ``Smashies.PublicWiringBridge.boundary_defect_zero_iff
  , ``Smashies.PublicWiringBridge.horner_batch_homomorphism_fp3
  , ``Smashies.PublicWiringBridge.boundary_eqs_annihilate_horner_fp3
  , ``Smashies.PublicWiringBridge.schwartz_zippel_linear_fold_sound
  , ``Smashies.PublicWiringBridge.chained_columns_authenticate_multiblock_sha
  , ``Smashies.PublicWiringBridge.terminal_column_pins_statement_digest
  , ``Smashies.PublicWiringBridge.sha256_multiblock_padding_sound
  , ``Smashies.PublicWiringBridge.two_transcript_special_soundness
  , ``Smashies.PublicWiringBridge.special_sound_extract_opening
  , ``Smashies.PublicWiringBridge.special_sound_nonvacuity_example
  , ``Smashies.PublicWiringBridge.public_wiring_nonvacuity_example
  , ``Smashies.UnilateralExit.live_keeper_immune_to_disclosure_grief
  , ``Smashies.UnilateralExit.dead_keeper_allows_unilateral_unwind
  , ``Smashies.UnilateralExit.unilateral_perp_unwind_solvent
  , ``Smashies.UnilateralExit.zero_salt_perp_vault_fallback_solvent
  , ``Smashies.UnilateralExit.unilateral_prop_lp_unwind_exhaustive_and_fair
  , ``Smashies.UnilateralExit.escape_hatch_nonvacuity_example
  , ``Smashies.Spliff.unpriced_covenants_absent
  , ``Smashies.Spliff.priced_schedule_independent
  , ``Smashies.Spliff.finished_trace_schedule
  , ``Smashies.Paymaster.paymaster_domain_binds_recipient_and_fee_or_collision
  , ``Smashies.Paymaster.withdrawal_context_width
  , ``Smashies.Paymaster.witness_wire_sizes_disjoint
  , ``Smashies.Paymaster.paymaster_split_transfer_balanced
  , ``Smashies.Paymaster.virgin_wallet_zero_sol_unboarding_sound
  , ``Smashies.Paymaster.paymaster_handler_wired_in_program
  , ``Smashies.ProtocolProgress.sponsored_withdraw_witness_always_enabled
  , ``Smashies.ProtocolProgress.forest_vault_never_terminal
  , ``Smashies.ProtocolProgress.forest_always_enabled
  , ``Smashies.ProtocolProgress.historical_note_two_step_withdraw_progress
  , ``Smashies.ProtocolProgress.full_drain_terminates_at_zero_liability
  , ``Smashies.EpochRollover.epoch_root_immutable_forever
  , ``Smashies.EpochRollover.rollover_handler_wired_in_program
  , ``Smashies.EpochRollover.epoch_root_irreversible_across_life
  , ``Smashies.EpochRollover.epoch_zero_backward_compatible
  , ``Smashies.EpochRollover.packed_append_pair_step_exact
  , ``Smashies.EpochRollover.packed_rollover_step_exact
  , ``Smashies.EpochRollover.appendPairPure_zero_ignores_stale_frontier
  , ``Smashies.EpochRollover.guest_forest_live_note_anchor_accepted
  , ``Smashies.EpochRollover.guest_rollover_step_matches_forest
  , ``Smashies.EpochRollover.epoch_rollover_nonvacuity_example
  , ``Smashies.ChainedProtocolLife.le_inj
  , ``Smashies.ChainedProtocolLife.i64_inj
  , ``Smashies.ChainedProtocolLife.getLE_inj_of_size
  , ``Smashies.ChainedProtocolLife.note_commit_unique_or_located_collision
  , ``Smashies.ChainedProtocolLife.terms_commit_unique_or_located_collision
  , ``Smashies.ChainedProtocolLife.propCurve_commit_unique_or_located_collision
  , ``Smashies.ChainedProtocolLife.propState_commit_unique_or_located_collision
  , ``Smashies.ChainedProtocolLife.perpState_commit_unique_or_located_collision
  , ``Smashies.ChainedProtocolLife.position_commit_unique_or_located_collision
  , ``Smashies.ChainedProtocolLife.amm_state_commit_unique_or_located_collision
  , ``Smashies.ChainedProtocolLife.venue_openings_unique_or_located_collision
  , ``Smashies.ChainedProtocolLife.prop_witness_induces_coalgebra_step
  , ``Smashies.ChainedProtocolLife.prop_fill_nondecreasing_nav
  , ``Smashies.ChainedProtocolLife.chained_prop_vault_history_sound
  , ``Smashies.ChainedProtocolLife.chained_prop_history_implies_coalgebra_trace
  , ``Smashies.ChainedProtocolLife.chained_perp_market_and_leases_sound
  , ``Smashies.ChainedProtocolLife.chained_perp_history_implies_book_solvency
  , ``Smashies.ChainedProtocolLife.chained_dca_order_schedule_sound
  , ``Smashies.ChainedProtocolLife.chained_dca_history_exact_slices
  , ``Smashies.ChainedProtocolLife.chained_life_foreign_preserves_venue_commitments
  , ``Smashies.ChainedProtocolLife.chained_shielded_book_history_backed
  , ``Smashies.GuestDsl.heap_regions_disjoint
  , ``Smashies.GuestDsl.place_aligned
  , ``Smashies.GuestDsl.withBytes_disjoint
  , ``Smashies.GuestDsl.withWord_disjoint
  , ``Smashies.GuestDsl.sha_descriptors_reserved
  , ``Smashies.GuestDsl.typed_write_target
  , ``Smashies.GuestDsl.write_above_cursor_preserves_slot
  , ``Smashies.Program.all_handlers_scratch_within_heap
  , ``Smashies.StmSound.entry_regionsDisjoint
  , ``Smashies.StmSound.storeWord?_b8_stack_spec
  , ``Smashies.StmSound.storeWord?_b8_heap_spec
  , ``Smashies.StmSound.expr_eval?_withoutStack_to_stack
  , ``Smashies.StmSound.expr_eval?_of_withoutStack
  , ``Smashies.StmSound.dst_le_maxTemp
  , ``Smashies.StmSound.maxSpill_lt_maxTemp
  , ``Smashies.StmSound.maxSpill_le_five_of_regBound_le_six
  , ``Smashies.StmSound.maxTemp_boundary_checks
  , ``Smashies.StmSound.runVm_of_runSteps
  , ``Smashies.StmSound.expr_compile_exec_sound
  , ``Smashies.StmSound.evalJmp64_negateCond
  , ``Smashies.StmSound.evalCond_negate
  , ``Smashies.StmSound.test_compileSetup_sound
  , ``Smashies.StmSound.cond_jump_step_iff
  , ``Smashies.StmSound.postorder_foldl_combine_eq
  , ``Smashies.StmSound.stm_compile_eq_compileTree
  , ``Smashies.StmSound.stm_compile_leaf
  , ``Smashies.StmSound.must_inversion
  , ``Smashies.StmSound.memeq32_inversion
  , ``Smashies.StmSound.seq_inversion
  , ``Smashies.StmSound.stm_all_iff_execStmList
  , ``Smashies.StmSound.four_words_eq_bytes32
  , ``Smashies.StmSound.must_compile_exec_sound
  , ``Smashies.StmSound.storeHeap_compile_exec_sound
  , ``Smashies.StmSound.compileEntryFunction_accepts_of_body_steps
  , ``Smashies.StmSound.walkEval_of_stmExec
  , ``Smashies.StmSound.walkEval_eval_of_stmExec
  , ``Smashies.GuestRefinement.exprEq_sound
  , ``Smashies.GuestRefinement.isDeadContradiction_sound
  , ``Smashies.GuestRefinement.isMutableTag_iff
  , ``Smashies.GuestRefinement.allHandlersGuarded_true
  , ``Smashies.GuestRefinement.settlement_dispatch
  , ``Smashies.GuestRefinement.exit_ticket_persistence
  , ``Smashies.GuestRefinement.external_fill_snapshot_sound
  , ``Smashies.CheckTurn.dexDeltas_posting
  , ``Smashies.GuestRefinement.guardProvesMutable_refusal_checks
  , ``Smashies.GuestRefinement.mutableTag_of_short_data
  , ``Smashies.GuestRefinement.mutableTag_of_non_program_owner
  , ``Smashies.GuestRefinement.mutableTag_of_first_word
  , ``Smashies.GuestRefinement.mutableTag_of_lamport_credit
  , ``Smashies.GuestRefinement.guardProvesMutable_sound
  , ``Smashies.GuestRefinement.program_handlers_never_mutate_spent_nullifier
  , ``Smashies.GuestRefinement.funded_stmExec_branches
  , ``Smashies.GuestRefinement.funded_exec_satisfies_posting
  , ``Smashies.GuestRefinement.non_funded_handlers_preserve_pool_bal_and_never_debit_vault
  , ``Smashies.GuestRefinement.poolBal_static_refusal_checks
  , ``Smashies.GuestRefinement.ready_stmExec_inversion
  , ``Smashies.GuestRefinement.ready_exec_binds_sealed_receipt
  , ``Smashies.GuestRefinement.guestStepRefinementTarget_of_turn_soundness
  , ``Smashies.GuestRefinement.readTargetProgress_claim_exec_sound
  , ``Smashies.GuestRefinement.dregg_claim_stm_refines_book_step
  , ``Smashies.GuestRefinement.dregg_close_stm_refines_ownerClose
  , ``Smashies.ProgramProofs.cross_mini_prop_posting
  , ``Smashies.GuestRefinement.tachyon_cross_serverless_dispatch
  , ``Smashies.GuestRefinement.crossMiniProp_book_and_posting_sound
  , ``Smashies.GuestRefinement.serverlessPerp_public_genesis_and_guards_sound
  , ``Smashies.Lang.allActions_ids_canonical
  , ``Smashies.Lang.actionKind_id
  , ``Smashies.Lang.validStatementFlags_eq
  , ``Smashies.Lang.privateTailBytes_eq
  , ``Smashies.Lang.covenantBudget_eq
  , ``Smashies.Lang.omitRightPath_eq
  , ``Smashies.Spliff.SpliffStatement.valid_eq
  , ``Smashies.SmashLang.compile_iff
  , ``Smashies.SmashLang.compile_eval_sound
  , ``Smashies.ConeSemantics.gate_parity_forces_carry
  , ``Smashies.ConeSemantics.gate_sum_le_three_unique
  , ``Smashies.ConeSemantics.choose_pair_disjoint_and_exact
  , ``Smashies.ConeSemantics.wide_two_row_forces_high_carry
  , ``Smashies.ConeSemantics.wide_sum_le_seven_unique
  , ``Smashies.ConeSemantics.ambientBool_of_diagonal
  , ``Smashies.ConeSemantics.addWords_sound
  , ``Smashies.ConeSemantics.addWords_66_no_wrap
  , ``Smashies.ConeSemantics.lookup_sound
  , ``Smashies.ConeSemantics.lookup_policy_bit_sound
  , ``Smashies.ConeSemantics.mulTile_sound
  , ``Smashies.ConeSemantics.four_column_mul64x64_sound
  , ``Smashies.ConeSemantics.sigma_sound
  , ``Smashies.ConeSemantics.wideWord_sound
  , ``Smashies.ConeSemantics.multiblock_fold_eq_sha256
  , ``Smashies.ConeSemantics.compression_sound
  , ``Smashies.ConeSemantics.sumsLoopBuild_sound
  , ``Smashies.ConeSemantics.cone_template_eq_mirror
  , ``Smashies.ConeSemantics.positive_cone_column_end_to_end_sound
  , ``Smashies.PlsUnitsAndDerived.append_pair_syscall_cu_budget_exact
  , ``Smashies.PlsUnitsAndDerived.external_mint_surplus_invariant_across_flow
  , ``Smashies.PlsUnitsAndDerived.zero_rug_order_fill_guarantees
  , ``Smashies.PlsUnitsAndDerived.ring_projection_cancels_secret_exact
  , ``Smashies.PlsUnitsAndDerived.staged_verification_scratch_and_v1_packet_plan_exact
  , ``Smashies.PlsUnitsAndDerived.simd_accumulation_exact
  , ``Smashies.PlsUnitsAndDerived.pls_prime_and_ord512_eq_32
  , ``Smashies.PlsUnitsAndDerived.forward_slot
  , ``Smashies.PlsUnitsAndDerived.no_proper_binomial_factor
  , ``Smashies.PlsUnitsAndDerived.extGcdPoly_spec
  , ``Smashies.PlsUnitsAndDerived.nonzero_short_poly_unit_in_all_pls_slots
  , ``Smashies.PlsUnitsAndDerived.bounded_coefficients_unit
  , ``Smashies.PlsUnitsAndDerived.pls_unconditional_two_transcript_opening_extraction
  , ``Smashies.PlsUnitsAndDerived.column_counts
  , ``Smashies.CancelAndUnwind.delegated_cancel_fixes_refund_to_maker_inbox
  , ``Smashies.CancelAndUnwind.delegated_cancel_complete
  , ``Smashies.CancelAndUnwind.delegated_cancel_and_fill_mutually_exclusive_on_order_status
  , ``Smashies.CancelAndUnwind.delegated_cancel_key_domain_disjoint_from_spend_owner_and_nullifier
  , ``Smashies.CancelAndUnwind.escape_shell_roundtrip
  , ``Smashies.CancelAndUnwind.world_prop_escape_preserves_posting_and_writable
  , ``Smashies.CancelAndUnwind.world_escape_protected_accounts_untouched
  , ``Smashies.CancelAndUnwind.world_ticket_readback
  , ``Smashies.CancelAndUnwind.world_perp_open_covered
  , ``Smashies.CancelAndUnwind.world_public_burn_exact
  , ``Smashies.CancelAndUnwind.world_prop_dead_manager_liveness_to_zero_reserve
  , ``Smashies.BlindRendezvous.rendezvous_tag_binds_canonical_lot_or_located_collision
  , ``Smashies.BlindRendezvous.modeB_matcher_zero_policy_leakage_bijection
  , ``Smashies.BlindRendezvous.rendezvous_fifo_fair_and_no_stale_match
  , ``Smashies.Tachyon.tachyon_four_word_state_bisimulates_pda_nullifier_set
  , ``Smashies.Tachyon.pda_two_root_opening_iff
  , ``Smashies.CrossVenue.fill_eight_asset_conservation
  , ``Smashies.CrossVenue.partial_fill_preserves_escrow_owner_and_capability
  , ``Smashies.CrossVenue.atomic_cross_venue_always_safe
  , ``Smashies.ExternalDexAndDecimals.decimal_scale_coprime_and_exact_ratio
  , ``Smashies.ExternalDexAndDecimals.wsol_usdc_9_6_canonical_lots_and_slippage_no_overflow
  , ``Smashies.ExternalDexAndDecimals.frontier_history_boundary
  , ``Smashies.ExternalDexAndDecimals.external_dex_cpi_balance_sandwich
  , ``Smashies.ExternalDexAndDecimals.external_dex_cpi_preserves_posting_both_mints
  , ``Smashies.ExternalDexAndDecimals.external_dex_solver_paid_only_excess
  , ``Smashies.ExternalDexAndDecimals.external_dex_authenticated_delivery
  , ``Smashies.ExternalDexAndDecimals.external_dex_cpi_zero_rug_and_book_backed
  , ``Smashies.ExternalDexAndDecimals.staging_window_blocks_stale_replay_and_preserves_dca_cadence
  , ``Smashies.ExternalDexAndDecimals.batch_net_residual_crossing_minimizes_external_dex_volume
  , ``Smashies.ExternalDexAndDecimals.serverless_perp_no_operator_salt_needed_and_always_solvent
  , ``Smashies.ExternalDexAndDecimals.serverless_perp_hides_direction_and_leverage
  , ``Smashies.CompactScratch.compact_scratch_rent_strictly_below_0_30_sol
  , ``Smashies.CompactScratch.compact_stage1_memory
  , ``Smashies.CompactScratch.commitment_byte_budget
  , ``Smashies.CompactScratch.compact_stage2_memory_disjoint_in_32k_heap_and_2k_work
  , ``Smashies.CompactScratch.compactStage2_recovers_identical_T_and_ring
  , ``Smashies.CompactScratch.compactStage2_widths
  , ``Smashies.CompactScratch.circular_or_remap_virtual_adjoint_equiv
  -- Resolved in the imported proof environment below, with the same authored-name check.
  , ``Smashies.PublicWiringBridge.slotMul_scalar
  , ``Smashies.PublicWiringBridge.radix_product
  , ``Smashies.PublicWiringBridge.radix_recovery
  , `Smashies.SpliffCoreBridge.fork_ring_opening
  , `Smashies.SpliffCoreBridge.descriptor_well_formed
  , `Smashies.SpliffCoreBridge.evalCone_iff_diagonal
  , `Smashies.SpliffCoreBridge.column_ports
  , `Smashies.SpliffCoreBridge.authenticated_digest
  , `Smashies.SpliffCoreBridge.checked_action_of_columns
  , `Smashies.SpliffCoreBridge.fork_opening
  , `Smashies.SpliffCoreBridge.production_profile_bounds
  , `Smashies.SpliffCoreBridge.strict_dimensions_example
  , `Smashies.SpliffCoreBridge.cone_dag_lowers_to_spliff_system_relation
  , `Smashies.SpliffCoreBridge.heavy_leaf_forces_integer_gram
  , `Smashies.SpliffCoreBridge.smashies_adaptive_qrom_and_cascade_soundness
  , `Smashies.SpliffCoreBridge.retry_counts_tail
  , `Smashies.SpliffCoreBridge.accepted_shift_variance
  , `Smashies.SpliffCoreBridge.smashies_honest_prover_completeness_and_retry_tail
  , `Smashies.SpliffCoreBridge.schedule_public
  , `Smashies.SpliffCoreBridge.shift_bound
  , `Smashies.SpliffCoreBridge.smashies_hvzk_simulator_and_mlwe_hiding
  , `Smashies.MasterSystemTheorems.split_cost_exact
  , `Smashies.MasterSystemTheorems.market_histories
  , `Smashies.MasterSystemTheorems.order_histories
  , `Smashies.MasterSystemTheorems.routing_safety
  , `Smashies.MasterSystemTheorems.settlement_of_evidence
  , `Smashies.MasterSystemTheorems.body_turn
  , `Smashies.MasterSystemTheorems.two_calls_with_foreign
  , `Smashies.MasterSystemTheorems.continuous_progress
  , `Smashies.MasterSystemTheorems.cancel_exit
  , `Smashies.MasterSystemTheorems.clean_lease_exits
  , `Smashies.MasterSystemTheorems.clean_vault_exit
  , `Smashies.MasterSystemTheorems.sponsored_exit
  , `Smashies.MasterSystemTheorems.uniform_query
  , `Smashies.MasterSystemTheorems.matcher_privacy
  , `Smashies.MasterSystemTheorems.paid_lease_example
  , `Smashies.MasterSystemTheorems.foreign_example
  , `Smashies.MasterSystemTheorems.master_theorem_I_elf_safety_and_financial_refinement
  , `Smashies.MasterSystemTheorems.master_theorem_II_universal_progress_and_drainability
  , `Smashies.MasterSystemTheorems.master_theorem_III_hvzk_and_public_schedule_privacy
  , `Smashies.MasterSystemTheorems.master_theorems_nonvacuous_on_production_elf
  ]

private def dependencies (info : ConstantInfo) : Array Name := Id.run do
  let mut deps := info.type.getUsedConstants
  if let some value := info.value? (allowOpaque := true) then
    deps := deps ++ value.getUsedConstants
  if let .inductInfo i := info then deps := deps ++ i.ctors.toArray
  return deps

private def forbidden (n : Name) :=
  [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat].contains n

/-- Open the quantifiers one at a time. At each nondependent arrow compare
    the premise with the entire remaining proposition, including any arrows
    inside it. Definitional equality also recognizes negation written as an implication. -/
private partial def hasIdentitySuffix (type : Expr) : MetaM Bool := do
  let type := type.consumeMData
  if let .letE _ _ val body _ := type then
    return ← hasIdentitySuffix (body.instantiate1 val)
  let .forallE n dom body bi := type | return false
  if !body.hasLooseBVars then
    if (← Meta.isProp dom) && (← Meta.isDefEq dom body) then return true
  Meta.withLocalDecl n bi dom fun x => hasIdentitySuffix (body.instantiate1 x)

/-- Exercise the detector on types only, without introducing any theorem. -/
private def checkIdentityDetector : MetaM Bool := do
  let bind := fun dom body => mkForall .anonymous .default dom body
  let allP := bind (mkSort .zero)
  let p := mkBVar 0
  let negP := mkApp (mkConst ``Not) p
  let expanded := bind (mkBVar 1) (mkConst ``False)
  return (← hasIdentitySuffix (allP (bind p (mkBVar 1)))) &&
    (← hasIdentitySuffix (allP (bind negP expanded))) &&
    !(← hasIdentitySuffix (allP (bind p (mkConst ``True))))

/-- Lean emits auxiliary proofs (._proof_*), equation lemmas (.eq_*) and
    other generated theorems without a source range. Structure projections
    inherit field ranges. Private theorems retain their declaration ranges. -/
private def isAuthored (env : Environment) (name : Name) : Bool :=
  (declRangeExt.find? env name (level := .private)).isSome && !env.isProjectionFn name

private structure Coverage where
  modules : NameSet := {}
  theorems : NameSet := {}
  records : Nat := 0
  generated : Nat := 0
  axioms : NameSet := {}

/-- Executables share imports but each declares its own top-level main.
    Scan each declaring module once and check dependencies in its own environment. -/
private def inspectModules (imports : Array Import) (prior : Coverage) : IO Coverage := do
  let env ← importModules imports {}
  let mut modules := prior.modules
  let mut theorems := prior.theorems
  let mut records := prior.records
  let mut generated := prior.generated
  let mut pending := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Smashies).isPrefixOf mod && !modules.contains mod do continue
    modules := modules.insert mod
    for info in data.constants do
      let name := info.name
      if let .axiomInfo _ := info then throw (IO.userError s!"Custom axiom {name}")
      for dep in dependencies info do
        if forbidden dep then throw (IO.userError s!"Forbidden {dep} in {name}")
      if let .thmInfo _ := info then
        records := records + 1
        pending := pending.push name
        if theorems.contains name then continue
        theorems := theorems.insert name
        if !isAuthored env name then
          generated := generated + 1
        else
          let (identity, _, _) ← (hasIdentitySuffix info.type).toIO
            {fileName := name.toString, fileMap := default} {env}
          if identity then throw (IO.userError s!"Vacuous theorem {name} has identity form P → P")
  if prior.modules.isEmpty then
    let (ok, _, _) ← checkIdentityDetector.toIO {fileName := "audit", fileMap := default} {env}
    checkBool "Identity detector recognizes quantified and unfolded implications" ok
    for root in coreMechanizedTheorems do
      unless theorems.contains root && isAuthored env root do
        throw (IO.userError s!"Missing authored core theorem {root}")
    pending := pending.push ``Smashies.Spliff.checkWitness
    pending := pending.push ``Smashies.Spliff.verifySpliff
  let mut seen : NameSet := {}
  let mut axioms := prior.axioms
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throw (IO.userError s!"Missing dependency {name}")
    if forbidden name then throw (IO.userError s!"Forbidden theorem dependency {name}")
    if let .axiomInfo _ := info then
      unless allowedStandardAxioms.contains name do
        throw (IO.userError s!"Forbidden theorem axiom {name}")
      axioms := axioms.insert name
    for dep in dependencies info do
      if !seen.contains dep then pending := pending.push dep
  return {modules, theorems, records, generated, axioms}

def auditEnvironmentAxioms : IO Unit := do
  IO.println "--- [1/4] Full kernel environment and transitive axiom audit ---"
  let lib := (← IO.appDir) / ".." / "lib" / "lean"
  let lake := (← IO.appDir) / ".." / ".."
  let pkg := lake / "packages" / "PositiveConeGram" / "lean" / ".lake" / "build" / "lib" / "lean"
  initSearchPath (← findSysroot) [lib,pkg]
  let mains := [`Smashies.Tools.Audit, `Smashies.Tools.Cli, `Smashies.Tools.Emit,
    `Smashies.Tools.WebParams, `Smashies.Tools.ActionSpecs, `Smashies.Tools.Smashc]
  let mut imports : Array Import := #[{module := `Smashies}]
  -- Enumerate current sources. Incremental builds retain stale objects for deleted modules.
  let src := lake / ".."
  for file in ← (src / "Smashies").walkDir do
    if file.extension == some "lean" then
      let mod ← moduleNameOfFileName file (some src)
      unless mains.contains mod do imports := imports.push {module := mod}
  let mut checked ← inspectModules imports {}
  for mod in mains do
    checked ← inspectModules #[{module := mod}] checked
  let visible := checked.theorems.toArray.size
  IO.println s!"  [OK] {visible} visible theorem names across {checked.modules.toArray.size} modules including executable roots, {coreMechanizedTheorems.length} required theorems"
  IO.println s!"  [OK] {visible - checked.generated} authored (including proof instances), {checked.generated} compiler-generated, {checked.records - visible} duplicate module records"
  IO.println "  [OK] 0 authored theorems of the form ∀ ..., P → P"
  IO.println s!"  [OK] 0 custom axioms, 0 forbidden references, transitive axioms {checked.axioms.toArray}"

/- Execute a write, a continuation and an abort on the decoded production
image. The scratch account is funded before the first instruction. -/
open Smashies.Layout Smashies.ProgramProofs Smashies.World in
private def scratchLifecycle (img : LoadedElf) : IO Unit := do
  let code ← IO.ofExcept (decodeSlots img.text)
  let key := fun (n : UInt8) => ByteArray.mk (Array.replicate 32 n)
  let id := key 9
  let payer := key 1
  let scratch := key 2
  let system := zero32
  let rent := (Smashies.CompactScratch.solanaRentExemptLamports Smashies.SpliffPages.scratchLen).toUInt64
  let initial : World := fun k =>
    if k == scratch then ⟨rent,⟨Array.replicate Smashies.SpliffPages.scratchLen 0⟩,id,false⟩
    else if k == payer then ⟨1000000,.empty,system,false⟩
    else ⟨1,.empty,system,true⟩
  let env : HostEnv := { sha256 := Smashies.sha256, clockSlot := 1, clockTs := 0,
                         findPda := fun _ _ => (zero32,0) }
  let call := fun (w : World) (ms : List AccountMetaSpec) (ix : ByteArray) => do
    let some (input,offs,_) := serializeAgaveInputBuffer w ms ix id
      | throw (IO.userError "loader rejected scratch fixture")
    let .returned rc mem left := runVm code env MAX_CU (mkEntryVm img.rodata input)
      | throw (IO.userError "scratch fixture VM fault")
    if rc != 0 || left == 0 then throw (IO.userError s!"scratch call {ix[0]!} rc={rc} left={left}")
    let u : World := fun k =>
      if k == payer then readPostAccount mem.input offs[0]! false
      else if k == scratch then readPostAccount mem.input offs[1]! false
      else w k
    let keys := [payer,scratch,system]
    for m in ms, off in offs do
      if !m.isWritable then
        let a := w m.pubkey
        let b := readPostAccount mem.input off a.executable
        unless a.lamports == b.lamports && a.owner == b.owner && a.data == b.data do
          throw (IO.userError "scratch changed a read-only account")
    unless Smashies.CheckTurn.writable id keys w u &&
        [false,true].all (fun m => Smashies.CheckTurn.postingCheck id env.findPda ⟨scratch,m⟩ keys w u) &&
        (w payer).lamports.toNat + (w scratch).lamports.toNat =
          (u payer).lamports.toNat + (u scratch).lamports.toNat do
      throw (IO.userError "scratch accounting check failed")
    return (u,MAX_CU-left)
  let write := fun (off : UInt32) (payload : ByteArray) =>
    pushU32LE (pushU32LE ⟨#[IX_WRITE_PAGE.toUInt8,3]⟩ off) Wire.size.toUInt32 ++ payload
  let owner : AccountMetaSpec := ⟨payer,true,true⟩
  let metas := [owner,⟨scratch,true,true⟩,⟨system,false,false⟩]
  let (w,c₁) ← call initial metas (write 0 (Wire.magic.extract 0 2))
  let (u,c₂) ← call w metas (write 2 (Wire.magic.extract 2 Wire.magic.size))
  unless (u scratch).data.extract SCRATCH_HEADER_LEN (SCRATCH_HEADER_LEN+Wire.magic.size) == Wire.magic &&
      (readU32LE (u scratch).data 44).toNat == Wire.magic.size do
    throw (IO.userError "scratch append cursor or payload mismatch")
  let (f,c₃) ← call u [owner,⟨scratch,false,true⟩] ⟨#[IX_ABORT.toUInt8]⟩
  unless (f scratch).lamports == 0 && (f scratch).data.isEmpty &&
      (f payer).lamports == (initial payer).lamports + rent do
    throw (IO.userError "scratch refund mismatch")
  IO.println s!"  [OK] decoded ELF scratch writes and abort, refunded {rent} lamports, VM CU {c₁}/{c₂}/{c₃}"

private def checkDescriptorBounds : IO Unit := do
  let tpl := Cone.template
  checkBool "DAG row and digest bounds for the core descriptor"
    (tpl.2.size == SPLIFF_M && tpl.2.all (fun row =>
      row.length ≤ 10 && row.all (fun t =>
        t.1 < 2*SPLIFF_M && -128 ≤ t.2 && t.2 ≤ 127 && t.2 != 0)) &&
      tpl.1.digest.size == 256 && tpl.1.digest.all (fun u =>
        u < 32767 || (SPLIFF_M ≤ u && u < SPLIFF_M+32767)))

/- Recover the six terminal indices from the executable message schedule.
For a fixture with no policy commitment use the first zero padding column.
This is a test adapter. The verifier must authenticate this layout itself. -/
open Smashies.PublicWiringBridge in
private def checkFixtureWiring (s : SpliffStatement) (w : Witness) : IO Unit := do
  let tr ← IO.ofExcept (buildTrace s w)
  let mut starts := #[]
  let mut ends := #[]
  let mut next := 0
  for msg in messages s w do
    starts := starts.push next
    next := next + Smashies.PlsUnitsAndDerived.shaBlocks msg.size
    ends := ends.push (msg, next-1)
  unless next == tr.active do throw (IO.userError "SHA column count")
  let terminal := fun (msg : ByteArray) => do
    let some (_,i) := ends.find? (fun e => e.1 == msg)
      | throw (IO.userError "missing terminal message")
    return i
  let nf := fun (sp : Spend) => nfMessage w.domain sp.sk (sp.note.cm w.domain) sp.idx (sp.note.value == 0)
  let cm := fun (n : Note) => noteMessage w.domain n.asset n.value n.pk n.salt
  let policy ← if s.policyCommit == zero32 then do
    unless next < SPLIFF_K do throw (IO.userError "missing policy padding")
    pure next
  else terminal (frame #[tag TAG_ORDER_POL,w.opening,w.terms.encode])
  if h : tr.active ≤ SPLIFF_K then
    let sc : ScheduleSpec := ⟨tr.active,h,starts.contains,
      ← terminal (frame #[w.pool,w.context]),← terminal (nf w.left),← terminal (nf w.right),
      ← terminal (cm w.out0),← terminal (cm w.out1),policy⟩
    let ok := fun stmt => checkPublicWiring Cone.template.1.digest stmt sc (.ofTrace tr)
    unless ok s && !ok {s with cm0 := s.cm0.set! 0 (s.cm0[0]! ^^^ 1)} do
      throw (IO.userError s!"public SHA wiring for action {s.action}")
  else throw (IO.userError "active columns exceed the grid")

open Smashies.Layout in
private def checkRecordLenses : Option Bool := do
  let b := ByteArray.mk (Array.replicate VAULT_DATA_LEN 0xa5)
  let v : UInt64 := 0xfedcba9876543210
  let updated ← vaultSchema.writeU64LE b "leaf_count" v
  let m : GuestMem := ⟨.empty, .empty, .empty, b⟩
  let .store width addr off value ← vaultSchema.store? .inputAddr "leaf_count" (.lit v) | none
  let m' ← m.storeWord? width ((← addr.eval? m) + off.toUInt64) (← value.eval? m)
  let load ← vaultSchema.load? .inputAddr "leaf_count"
  let (frontier, len) := vaultSchema.slice .inputAddr "frontier"
  let short := b.extract 0 (V_OFF_LEAF_COUNT + 7)
  return updated == m'.input && load.eval? m' == some v &&
    updated == b.extract 0 V_OFF_LEAF_COUNT ++ le v.toNat 8 ++ b.extract V_OFF_POOL_BAL b.size &&
    vaultSchema.readU64LE updated "leaf_count" == some v &&
    frontier.eval? m == some (VADDR_INPUT + V_FRONTIER.toUInt64) && len == V_HISTORY - V_FRONTIER &&
    (vaultSchema.readU64LE short "leaf_count").isNone &&
    (vaultSchema.writeU64LE short "leaf_count" v).isNone &&
    (vaultSchema.extractField short "leaf_count").isNone &&
    (vaultSchema.writeU64LE b "decimals_a" v).isNone &&
    (vaultSchema.load? .inputAddr "authority").isNone &&
    (vaultSchema.offsetOf? "unknown").isNone

private def checkActionLayouts : IO Unit := do
  let examples := Smashies.SpliffTests.actions ++
    ["perp-lp","perp-open-long","perp-close","perp-expire","prop-fill","cross-mini-prop"]
  unless examples.length == Smashies.Lang.allActions.size do
    throw (IO.userError "expected one fixture for each action")
  for name in examples, spec in Smashies.Lang.allActions do
    let (s,w) ← IO.ofExcept (Smashies.SpliffTests.fixture name)
    unless s.action == spec.id && checkWitness s w do
      throw (IO.userError s!"invalid action fixture {name}")
    unless (SpliffStatement.decode s.encode).map (·.encode) == some s.encode do
      throw (IO.userError s!"statement codec mismatch for {name}")
    let plan := Smashies.Lang.venuePortSpec s.action s w
    unless plan.mulOperands.size * 4 == SPLIFF_K && plan.addOperands.size == 9 do
      throw (IO.userError s!"wrong arithmetic port count for {name}")
    checkFixtureWiring s w
  IO.println s!"  [OK] {examples.length} statement round trips, action layouts and altered output refusals"

def main : IO UInt32 := do
  IO.println "=== Smashies Lean v4.37.1 Verification, Axiom-Hygiene & Planted-Refusal Audit ==="
  auditEnvironmentAxioms
  checkBool "Record byte lenses, guest loads, stores and bounds" (checkRecordLenses == some true)

  IO.println "--- [2/4] SPLIFF P_LS, P61 & Root-of-Unity Arithmetic Certificates ---"
  checkBool "P_LS Lucas witness 3^(P_LS-1) mod P_LS == 1" (modPow 3 (P_LS - 1) P_LS == 1)
  checkBool "P_LS generator non-square 3^((P_LS-1)/2) mod P_LS != 1" (modPow 3 ((P_LS - 1) / 2) P_LS != 1)
  checkBool "P_LS 16th root ZETA16 == 3^((P_LS-1)/16) mod P_LS" (modPow 3 ((P_LS - 1) / 16) P_LS == ZETA16)
  checkBool "ZETA16 half-period ZETA16^8 mod P_LS == P_LS - 1" (modPow ZETA16 8 P_LS == P_LS - 1)
  checkBool "ZETA16 full-period ZETA16^16 mod P_LS == 1" (modPow ZETA16 16 P_LS == 1)
  checkBool "NTT 8-slot inverse scale 8 * 8^(P_LS-2) mod P_LS == 1" ((modPow 8 (P_LS - 2) P_LS * 8) % P_LS == 1)
  checkBool "Mersenne-61 Fp3 cubic nonresidue 5^((P61-1)/3) mod P61 != 1"
    (modPow FP3_NONRESIDUE ((P61 - 1) / 3) P61 != 1)

  IO.println "--- [3/4] SPLIFF Terms eligibility, regime LUT & planted refusal fixtures ---"
  let inboxPk := ByteArray.mk (Array.replicate 32 0xA1)
  let allowAll := ByteArray.mk (Array.replicate 32 0xFF)
  let denySlot0 := allowAll.set! 0 0xFE
  let limitTerms : Terms :=
    ⟨0, 900_000, 1_100_000, 0, 0, 200, 100, 25_000_000, 24_750_000, 400_000, 0, 0,
     inboxPk, allowAll, zero32⟩
  let dcaTerms : Terms :=
    ⟨2, 900_000, 1_100_000, 0, 0, 200, 100, 30_000_000, 9_900_000, 400_000, 10_000_000, 50,
     inboxPk, allowAll, zero32⟩
  checkBool "Limit Terms valid and accepts in-band fill above minOut and slippage floor"
    (limitTerms.eligible 0 1_000_000 1_000 100 0 25_000_000 25_000_000 24_800_000)
  checkBool "Expired slot rejected by Terms.eligible"
    (!(limitTerms.eligible 0 1_000_000 1_000 400_001 0 25_000_000 25_000_000 24_800_000))
  checkBool "Out-of-band oracle price rejected by Terms.eligible"
    (!(limitTerms.eligible 0 1_200_000 1_000 100 0 25_000_000 25_000_000 29_900_000))
  checkBool "Excess oracle confidence rejected by Terms.eligible"
    (!(limitTerms.eligible 0 1_000_000 30_000 100 0 25_000_000 25_000_000 24_800_000))
  checkBool "Output below minOut rejected by Terms.eligible"
    (!(limitTerms.eligible 0 1_000_000 1_000 100 0 25_000_000 25_000_000 24_700_000))
  checkBool "Cleared 256-bit regime table bit rejected by Terms.eligible"
    (!({ limitTerms with allow := denySlot0 }.eligible 0 1_000_000 0 0 0 25_000_000 25_000_000 25_000_000))
  checkBool "DCA partial slice requires rollover branch 128"
    (dcaTerms.eligible 128 1_000_000 1_000 100 100 30_000_000 10_000_000 9_950_000 &&
     !(dcaTerms.eligible 0 1_000_000 1_000 100 100 30_000_000 10_000_000 9_950_000))
  checkBool "DCA terminal slice requires smash branch 0"
    (dcaTerms.eligible 0 1_000_000 1_000 200 150 10_000_000 10_000_000 9_950_000 &&
     !(dcaTerms.eligible 128 1_000_000 1_000 200 150 10_000_000 10_000_000 9_950_000))

  IO.println "--- [4/4] Production sBPFv3 ELF & ZK-SPLIFF fixtures ---"
  let elf ← match Smashies.Program.build with
    | .ok b => pure b
    | .error e => throw (IO.userError s!"Program.build failed: {e}")
  let img ← match parseSbpfV3Elf elf with
    | .ok i => pure i
    | .error e => throw (IO.userError s!"parseSbpfV3Elf failed: {e}")
  checkBool "Production sBPFv3 ELF parses with entryPc == 0 and decoded instruction slots"
    (img.entryPc == 0 && (decodeSlots img.text).isOk)
  scratchLifecycle img
  checkDescriptorBounds
  checkActionLayouts
  Smashies.SpliffTests.selfTest
  checkBool "Inbox ChaCha20-Poly1305 independent vector and authentication" Smashies.Inbox.checkVector
  checkBool "256-slot PIR and Vault path rejection" (Smashies.EpochPir.selfTest "7c-test-epoch".toUTF8)
  checkBool "Tachyon rollover and forged openings" Smashies.Tachyon.selfTest
  checkBool "Stealth key, wire and FO rejection" (Smashies.Stealth.selfTest "7c-test-key".toUTF8)

  IO.println "=== ALL LEAN v4.37.1 KERNEL AXIOM, sBPFv3 VM & REFUSAL CHECKS PASSED ==="
  return 0
