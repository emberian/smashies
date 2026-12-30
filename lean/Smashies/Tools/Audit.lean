-- SPDX-License-Identifier: AGPL-3.0-only
/- Full compiled-environment audit, arithmetic, VM and planted refusal checks. -/
import Lean
import Smashies
import Smashies.Protocol.Inbox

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
  , ``Smashies.DreggLease.registry_bond_directions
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
  , ``Smashies.Spliff.accepted_opening
  , ``Smashies.Spliff.butterflies_get
  , ``Smashies.Spliff.ntt_forward
  , ``Smashies.Spliff.intt_normalized
  , ``Smashies.Spliff.draw_fresh
  , ``Smashies.Spliff.draw_skip
  , ``Smashies.Spliff.canonicalRoots_iff
  , ``Smashies.Spliff.decodeZ_get
  , ``Smashies.Spliff.recoverT_get
  , ``Smashies.Spliff.recoverD4_get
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
  , ``Smashies.EpochPir.vpir_merkle_sound_or_located_collision
  , ``Smashies.Tachyon.growTree_preserves_lookup_and_tail_empty
  , ``Smashies.Tachyon.rollover_prunes_hot_window
  , ``Smashies.Tachyon.gap_split_strict_partition
  , ``Smashies.Tachyon.nonmembership_sound_or_located_collision
  , ``Smashies.Tachyon.union_path
  , ``Smashies.Tachyon.insertion_exact
  , ``Smashies.Tachyon.covers_rollover
  , ``Smashies.Stealth.negacyclic_bilinear_transpose
  , ``Smashies.Stealth.decrypt_noise_bound_and_bit_exact
  , ``Smashies.Stealth.roundtrip
  , ``Smashies.Stealth.fo_reencrypt_rejects_tampered_ciphertext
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
  let mains := [`Smashies.Tools.Audit, `Smashies.Tools.Cli, `Smashies.Tools.Emit, `Smashies.Tools.WebParams]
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

def main : IO UInt32 := do
  IO.println "=== Smashies Lean v4.37.1 Verification, Axiom-Hygiene & Planted-Refusal Audit ==="
  auditEnvironmentAxioms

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
  Smashies.SpliffTests.selfTest
  checkBool "Inbox ChaCha20-Poly1305 independent vector and authentication" Smashies.Inbox.checkVector
  checkBool "256-slot PIR and Vault path rejection" (Smashies.EpochPir.selfTest "7c-test-epoch".toUTF8)
  checkBool "Tachyon rollover and forged openings" Smashies.Tachyon.selfTest
  checkBool "Stealth key, wire and FO rejection" (Smashies.Stealth.selfTest "7c-test-key".toUTF8)

  IO.println "=== ALL LEAN v4.37.1 KERNEL AXIOM, sBPFv3 VM & REFUSAL CHECKS PASSED ==="
  return 0
