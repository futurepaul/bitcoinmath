module

public import RhoFloor.Frontier.Track57PolyRankWeilAndKernelWalls
public import RhoFloor.Frontier.Track57SubquadWhiteBoxAvoid
public import RhoFloor.Frontier.Track57RigidSubspacesAndMixedAvoid

@[expose] public section

namespace RhoFloor.Track57

/-- One conjunct per public theorem in the three component modules, in source order.
Using the type of each fully explicit constant retains every quantifier and guard. -/
theorem track57_master_capstone :
    (type_of% @width_budget) ∧
    (type_of% @width_small) ∧
    (type_of% @signal_budget) ∧
    (type_of% @rank_budget) ∧
    (type_of% @polyRank_of_overlap) ∧
    (type_of% @polyLegendreMatrix_polyRank_logSq_rigidity) ∧
    (type_of% @legendreHankelF2_polyRank_logSq_rigidity) ∧
    (type_of% @circulantLegendreToeplitzF2_polyRank_logSq_rigidity) ∧
    (type_of% @legendreHankelF2_polyRank_beats_sss_by_log) ∧
    (type_of% @even_probe_for_rank) ∧
    (type_of% @interpolation_bound) ∧
    (type_of% @legendre_entire_spectrum) ∧
    (type_of% @polyLegendre_entire_spectrum) ∧
    (type_of% @rigidity_bridge) ∧
    (type_of% @moment_jensen) ∧
    (type_of% @weighted_welch_second_moment_lb) ∧
    (type_of% @diagonal_collision) ∧
    (type_of% @arbitrary_dist_ttStar_weight_split_ceiling) ∧
    (type_of% @dft_three_l1) ∧
    (type_of% @character_add) ∧
    (type_of% @character_delta) ∧
    (type_of% @walsh_inversion) ∧
    (type_of% @spectrum_nonnegative) ∧
    (type_of% @spectrum_total) ∧
    (type_of% @shiftInvariant_kernel_walsh_diag_lb) ∧
    (type_of% @two_case_ceiling) ∧
    (type_of% @expected_signal) ∧
    (type_of% @shiftInvariant_nonlinear_kernel_ceiling) ∧
    (type_of% @lightBall_bound) ∧
    (type_of% @envelope_half_life) ∧
    (type_of% @arbitrary_distribution_dyadic_ceiling) ∧
    (type_of% @bit_cases) ∧
    (type_of% @twice_zero) ∧
    (type_of% @polar_symm) ∧
    (type_of% @quadratic_kernel_step) ∧
    (type_of% @dense_peel) ∧
    (type_of% @printer_quadratic) ∧
    (type_of% @denseQuadPrinter_peeling_avoid_choose2_succ) ∧
    (type_of% @dense_two_counterexample) ∧
    (type_of% @sharpSix_no_kernel) ∧
    (type_of% @nc02_peeling_avoid) ∧
    (type_of% @handshake) ∧
    (type_of% @greedy_uncovered) ∧
    (type_of% @greedy_vertex_cover_telescoping_nat) ∧
    (type_of% @mem_affineImage) ∧
    (type_of% @mem_slice) ∧
    (type_of% @affine_slice_card_eq_two_pow_rank_diff) ∧
    (type_of% @affine_image_card) ∧
    (type_of% @potential_split) ∧
    (type_of% @chooseBits_sound) ∧
    (type_of% @pure_nat_cond_exp_affine_union_avoid) ∧
    (type_of% @branch_linear) ∧
    (type_of% @singleAndQuadPrinter_subquad_whitebox_avoid) ∧
    (type_of% @goldreich_singleAnd) ∧
    (type_of% @goldreich4_subquad_whitebox_avoid) ∧
    (type_of% @maj3_no_one_variable_linearizer) ∧
    (type_of% @affine_slice_by_rank) ∧
    (type_of% @dense_exact_threshold) ∧
    (type_of% @nc02_exact_threshold) ∧
    (type_of% @shiftMap_support) ∧
    (type_of% @nonWrapShiftedLegendre_not_isSquare) ∧
    (type_of% @shiftedWeilSubspace_all_nonzero_overlap_le) ∧
    (type_of% @shifted_polynomial_rank) ∧
    (type_of% @shiftedWeilSubspace_rigidity) ∧
    (type_of% @shifted_entire_spectrum) ∧
    (type_of% @shifted_quarter_power) ∧
    (type_of% @regular_inverse) ∧
    (type_of% @fieldAction_distance) ∧
    (type_of% @fieldAction_code_rigid_subspace) ∧
    (type_of% @rank_difference) ∧
    (type_of% @sparse_difference) ∧
    (type_of% @difference_cancellation) ∧
    (type_of% @winner_count) ∧
    (type_of% @rigid_subspace_difference_cancellation) ∧
    (type_of% @mixed_of_coset) ∧
    (type_of% @mixedRigidityGen_whitebox_pullback_avoid) ∧
    (type_of% @rank_deficient_avoid) ∧
    (type_of% @fixed_target_kill) ∧
    (type_of% @linearized_kernel_bound) ∧
    (type_of% @gabidulin_rank) ∧
    (type_of% @zero_sparse_iff_rank) ∧
    (type_of% @gabidulin_space) ∧
    (type_of% @gabidulin_mixed_avoid) ∧
    (type_of% @quadPrinter_eq_projected_rank1_bilinear) ∧
    (type_of% @projection_nullity) ∧
    (type_of% @projection_deficient_example) ∧
    (type_of% @augmented_rank_one) ∧
    (type_of% @mixed_matrix_pullback) ∧
    (type_of% @fieldAction_dimension) :=
  ⟨@width_budget,
   @width_small,
   @signal_budget,
   @rank_budget,
   @polyRank_of_overlap,
   @polyLegendreMatrix_polyRank_logSq_rigidity,
   @legendreHankelF2_polyRank_logSq_rigidity,
   @circulantLegendreToeplitzF2_polyRank_logSq_rigidity,
   @legendreHankelF2_polyRank_beats_sss_by_log,
   @even_probe_for_rank,
   @interpolation_bound,
   @legendre_entire_spectrum,
   @polyLegendre_entire_spectrum,
   @rigidity_bridge,
   @moment_jensen,
   @weighted_welch_second_moment_lb,
   @diagonal_collision,
   @arbitrary_dist_ttStar_weight_split_ceiling,
   @dft_three_l1,
   @character_add,
   @character_delta,
   @walsh_inversion,
   @spectrum_nonnegative,
   @spectrum_total,
   @shiftInvariant_kernel_walsh_diag_lb,
   @two_case_ceiling,
   @expected_signal,
   @shiftInvariant_nonlinear_kernel_ceiling,
   @lightBall_bound,
   @envelope_half_life,
   @arbitrary_distribution_dyadic_ceiling,
   @bit_cases,
   @twice_zero,
   @polar_symm,
   @quadratic_kernel_step,
   @dense_peel,
   @printer_quadratic,
   @denseQuadPrinter_peeling_avoid_choose2_succ,
   @dense_two_counterexample,
   @sharpSix_no_kernel,
   @nc02_peeling_avoid,
   @handshake,
   @greedy_uncovered,
   @greedy_vertex_cover_telescoping_nat,
   @mem_affineImage,
   @mem_slice,
   @affine_slice_card_eq_two_pow_rank_diff,
   @affine_image_card,
   @potential_split,
   @chooseBits_sound,
   @pure_nat_cond_exp_affine_union_avoid,
   @branch_linear,
   @singleAndQuadPrinter_subquad_whitebox_avoid,
   @goldreich_singleAnd,
   @goldreich4_subquad_whitebox_avoid,
   @maj3_no_one_variable_linearizer,
   @affine_slice_by_rank,
   @dense_exact_threshold,
   @nc02_exact_threshold,
   @shiftMap_support,
   @nonWrapShiftedLegendre_not_isSquare,
   @shiftedWeilSubspace_all_nonzero_overlap_le,
   @shifted_polynomial_rank,
   @shiftedWeilSubspace_rigidity,
   @shifted_entire_spectrum,
   @shifted_quarter_power,
   @regular_inverse,
   @fieldAction_distance,
   @fieldAction_code_rigid_subspace,
   @rank_difference,
   @sparse_difference,
   @difference_cancellation,
   @winner_count,
   @rigid_subspace_difference_cancellation,
   @mixed_of_coset,
   @mixedRigidityGen_whitebox_pullback_avoid,
   @rank_deficient_avoid,
   @fixed_target_kill,
   @linearized_kernel_bound,
   @gabidulin_rank,
   @zero_sparse_iff_rank,
   @gabidulin_space,
   @gabidulin_mixed_avoid,
   @quadPrinter_eq_projected_rank1_bilinear,
   @projection_nullity,
   @projection_deficient_example,
   @augmented_rank_one,
   @mixed_matrix_pullback,
   @fieldAction_dimension⟩

end RhoFloor.Track57
