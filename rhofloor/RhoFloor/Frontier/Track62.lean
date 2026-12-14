module

public import RhoFloor.Frontier.Track62WordDag
public import RhoFloor.Frontier.Track62AncillaFree
public import RhoFloor.Frontier.Track62TwoSweepCnotAndDepth3Wall

@[expose] public section
namespace RhoFloor.Track62

/-- Every public component theorem, in dependency and source order. -/
theorem track62_master_capstone :
    (type_of% @bifixWord_singleBoundary_exclusive) ∧
    (type_of% @brooksCount_l1_defect_le_two) ∧
    (type_of% @brooksCount_l1_defect_eq_two_witness) ∧
    (type_of% @columnGershgorin_l1_rank_full_rat) ∧
    (type_of% @brooks_support_sharp) ∧
    (type_of% @f2xF2_proofDag_l1Brooks_lb_2n_sub_3) ∧
    (type_of% @f2xF2_homSlp_l1Brooks_lb) ∧
    (type_of% @f2xF2_caterpillar_m1_lb) ∧
    (type_of% @f2xF2_caterpillar_homSlp_lb) ∧
    (type_of% @track56_proofDag_to_track59_of_ne_one) ∧
    (type_of% @f2xF2_track56_proofDag_l1Brooks_lb_2n_sub_3) ∧
    (type_of% @f2xF2_track56_caterpillar_m1_lb) ∧
    (type_of% @totalVariation_piecewiseConst_rank_ceiling) ∧
    (type_of% @sanovHom_injective) ∧
    (type_of% @sanovHom_entry_bound) ∧
    (type_of% @f2xF2_target_compressed) ∧
    (type_of% @caterpillar_area_eq) ∧
    (type_of% @caterpillar_length) ∧
    (type_of% @positive_fill_reachable) ∧
    (type_of% @positive_fill_chain_reachable) ∧
    (type_of% @sharp_separation) ∧
    (type_of% @caterpillar_reachable) ∧
    (type_of% @separation_in_input_lengths) ∧
    (type_of% @mooreMatrix_mul_dual_eq_one) ∧
    (type_of% @mooreMatrix_det_eq_one_charTwo) ∧
    (type_of% @gf2n_invPow_topCoeffs_eq_dualMinors) ∧
    (type_of% @trace_coordinates) ∧
    (type_of% @trace_output) ∧
    (type_of% @mersenne_mod_three) ∧
    (type_of% @gold_apply) ∧
    (type_of% @gold_radical) ∧
    (type_of% @gf2n_gold_symplectic_rank_eq_pred) ∧
    (type_of% @track38CircuitToLayer_eval) ∧
    (type_of% @goldBool_symplecticMatrix_eq) ∧
    (type_of% @goldBool_f2Degree_le_two) ∧
    (type_of% @gold_half_rank) ∧
    (type_of% @gf2n_inversion_sign) ∧
    (type_of% @gf2n_powerPerm_sign_jacobi) ∧
    (type_of% @ToffoliAncCircuit.compileAll) ∧
    (type_of% @toffoliAncCircuit_to_mcCircuit) ∧
    (type_of% @gf2n_x_inv_toffoli_ge_2N_sub_3) ∧
    (type_of% @gf2n_x_m4_toffoli_ge_2N_sub_3) ∧
    (type_of% @gf2n_x3_toffoli_ge_three_halves) ∧
    (type_of% @deg_pred_top_annihilator_diff_drop) ∧
    (type_of% @even_permutation_ancillaFree) ∧
    (type_of% @ancillaFree_even) ∧
    (type_of% @permutation_oneAncilla) ∧
    (type_of% @gf2n_inv_and_cube_reachable) ∧
    (type_of% @gf2n_inv_and_cube_no_ancillaFree) ∧
    (type_of% @gf2n_x_m4_ancillaFree) ∧
    (type_of% @nonCascadingCnotLayer_nnz_le) ∧
    (type_of% @matrixRigidity_perm_invariant) ∧
    (type_of% @optimalPivot_PLU_legendreHankel_fillIn_gt_logSq) ∧
    (type_of% @twoSweepCnot_legendreHankel_gt_logSq) ∧
    (type_of% @matching_weight) ∧
    (type_of% @parallelMatching_depth) ∧
    (type_of% @depth3_geometricProfile_wireMass_eq) ∧
    (type_of% @depth3_geometricProfile_cuts) ∧
    (type_of% @depth3_geometricProfile_beats_t57_and_sss) ∧
    (type_of% @depth_deletion_threshold) ∧
    (type_of% @depth3_threshold) ∧
    (type_of% @rigidity_deletion_threshold) ∧
    (type_of% @depth3_superlinear_of_rigidity) :=
  ⟨@bifixWord_singleBoundary_exclusive,
   @brooksCount_l1_defect_le_two,
   @brooksCount_l1_defect_eq_two_witness,
   @columnGershgorin_l1_rank_full_rat,
   @brooks_support_sharp,
   @f2xF2_proofDag_l1Brooks_lb_2n_sub_3,
   @f2xF2_homSlp_l1Brooks_lb,
   @f2xF2_caterpillar_m1_lb,
   @f2xF2_caterpillar_homSlp_lb,
   @track56_proofDag_to_track59_of_ne_one,
   @f2xF2_track56_proofDag_l1Brooks_lb_2n_sub_3,
   @f2xF2_track56_caterpillar_m1_lb,
   @totalVariation_piecewiseConst_rank_ceiling,
   @sanovHom_injective,
   @sanovHom_entry_bound,
   @f2xF2_target_compressed,
   @caterpillar_area_eq,
   @caterpillar_length,
   @positive_fill_reachable,
   @positive_fill_chain_reachable,
   @sharp_separation,
   @caterpillar_reachable,
   @separation_in_input_lengths,
   @mooreMatrix_mul_dual_eq_one,
   @mooreMatrix_det_eq_one_charTwo,
   @gf2n_invPow_topCoeffs_eq_dualMinors,
   @trace_coordinates,
   @trace_output,
   @mersenne_mod_three,
   @gold_apply,
   @gold_radical,
   @gf2n_gold_symplectic_rank_eq_pred,
   @track38CircuitToLayer_eval,
   @goldBool_symplecticMatrix_eq,
   @goldBool_f2Degree_le_two,
   @gold_half_rank,
   @gf2n_inversion_sign,
   @gf2n_powerPerm_sign_jacobi,
   @ToffoliAncCircuit.compileAll,
   @toffoliAncCircuit_to_mcCircuit,
   @gf2n_x_inv_toffoli_ge_2N_sub_3,
   @gf2n_x_m4_toffoli_ge_2N_sub_3,
   @gf2n_x3_toffoli_ge_three_halves,
   @deg_pred_top_annihilator_diff_drop,
   @even_permutation_ancillaFree,
   @ancillaFree_even,
   @permutation_oneAncilla,
   @gf2n_inv_and_cube_reachable,
   @gf2n_inv_and_cube_no_ancillaFree,
   @gf2n_x_m4_ancillaFree,
   @nonCascadingCnotLayer_nnz_le,
   @matrixRigidity_perm_invariant,
   @optimalPivot_PLU_legendreHankel_fillIn_gt_logSq,
   @twoSweepCnot_legendreHankel_gt_logSq,
   @matching_weight,
   @parallelMatching_depth,
   @depth3_geometricProfile_wireMass_eq,
   @depth3_geometricProfile_cuts,
   @depth3_geometricProfile_beats_t57_and_sss,
   @depth_deletion_threshold,
   @depth3_threshold,
   @rigidity_deletion_threshold,
   @depth3_superlinear_of_rigidity⟩

end RhoFloor.Track62
