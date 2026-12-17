import EqAbsCert

/-!
# EqAbsCert.VerifyAxioms
Kernel axiom audit across all 5 Pure-`Init` Lean 4.37.0 modules.
Every exported theorem must have:
- `0` `sorryAx`
- `0` `Classical.choice`
- `0` `Lean.ofReduceBool` / `Lean.trustCompiler`
-/

-- Module 1: AbstractDomainCore (21 theorems)
#print axioms EqAbsCert.boundLe_refl
#print axioms EqAbsCert.boundLe_trans
#print axioms EqAbsCert.boundLe_min_left
#print axioms EqAbsCert.boundLe_min_right
#print axioms EqAbsCert.boundLe_max_left
#print axioms EqAbsCert.boundLe_max_right
#print axioms EqAbsCert.boundLe_max_lub
#print axioms EqAbsCert.boundLe_min_glb
#print axioms EqAbsCert.IntInterval.gammaInt_bot_empty
#print axioms EqAbsCert.IntInterval.gammaInt_top
#print axioms EqAbsCert.IntInterval.ea1b_meet_sound
#print axioms EqAbsCert.IntInterval.ea1b_meet_elim
#print axioms EqAbsCert.IntInterval.ea1b_meet_iff
#print axioms EqAbsCert.IntInterval.join_sound_left
#print axioms EqAbsCert.IntInterval.join_sound_right
#print axioms EqAbsCert.IntInterval.widen_sound_left
#print axioms EqAbsCert.IntInterval.widen_sound_right
#print axioms EqAbsCert.IntInterval.nz_sound
#print axioms EqAbsCert.IntInterval.meet_wellFormed
#print axioms EqAbsCert.IntInterval.reduced_product_empty_refutation
#print axioms EqAbsCert.IntInterval.interval_join_contains_interior

-- Module 2: FlowEqSatSoundness (11 theorems)
#print axioms EqAbsCert.ea1a_decreasing_rewrite_sound
#print axioms EqAbsCert.ea1b_reduced_product_state_sound
#print axioms EqAbsCert.branchGuard_sound
#print axioms EqAbsCert.ea2a_join_sound_left
#print axioms EqAbsCert.ea2a_join_sound_right
#print axioms EqAbsCert.ea2a_join_union_sound
#print axioms EqAbsCert.widen_union_sound
#print axioms EqAbsCert.ea2b_guarded_div_mul_sound
#print axioms EqAbsCert.cfg_postfixpoint_inductive_sound
#print axioms EqAbsCert.bug1a_branch_leaked_eq_refutation
#print axioms EqAbsCert.bug1b_unguarded_div_zero_refutation

-- Module 3: BHyperpathCycles (11 core theorems)
#print axioms EqAbsCert.bReachIter_stabilizes
#print axioms EqAbsCert.bReachIter_le_fixpoint
#print axioms EqAbsCert.legalDAG_below_rank_bReach
#print axioms EqAbsCert.ea3b_local_live_imp_bReach
#print axioms EqAbsCert.discoveryTier_spec
#print axioms EqAbsCert.witnessNodeOpt_some
#print axioms EqAbsCert.ea3a_bReach_imp_local_live
#print axioms EqAbsCert.ea3_local_live_iff
#print axioms EqAbsCert.ea3_prune_local_dead_lossless
#print axioms EqAbsCert.bug2_mutual_cycle_local_dead
#print axioms EqAbsCert.self_loop_local_dead

-- Module 4: CycleExtractionAndDRed (14 theorems)
#print axioms EqAbsCert.ea4a_root_context_dead_prune_lossless
#print axioms EqAbsCert.ea4b_tcf_deletion_lossy
#print axioms EqAbsCert.tcfOptDAG_cost
#print axioms EqAbsCert.tcfDualDAG_cost
#print axioms EqAbsCert.tcf_both_root_context_live
#print axioms EqAbsCert.bug3_heuristic_break_forces_cost_ge_11
#print axioms EqAbsCert.ea4c_depPath_rank_strict
#print axioms EqAbsCert.ea4c_strict_rank_forbids_all_cycles
#print axioms EqAbsCert.ea4c_forbids_2cycle
#print axioms EqAbsCert.ea4c_forbids_3cycle
#print axioms EqAbsCert.bug4_tcf_min_legal_cost_ge_3
#print axioms EqAbsCert.ea5_dred_zero_ghost_soundness
#print axioms EqAbsCert.ea5_dred_completeness
#print axioms EqAbsCert.bug5_ghost_eq_eliminated

-- Module 5: InhabitationAndRefinement (7 theorems)
#print axioms EqAbsCert.witness_then_inhabited_and_nz
#print axioms EqAbsCert.witness_join_inhabited
#print axioms EqAbsCert.witness_mixed_cycle_exact_classification
#print axioms EqAbsCert.witness_dred_alternative_survives_ghost_dies
#print axioms EqAbsCert.checkExtractionCert_sound
#print axioms EqAbsCert.checkExtractionCert_tcf_opt_accepts
#print axioms EqAbsCert.checkExtractionCert_tcf_cyclic_cheat_rejects
