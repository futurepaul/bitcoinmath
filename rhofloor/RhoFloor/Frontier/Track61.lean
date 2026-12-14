module

public import RhoFloor.Frontier.Track61RealPermBorderDC
public import RhoFloor.Frontier.Track61ComplexFermatAndHessAlg
public import RhoFloor.Frontier.Track61DistanceExample
public import RhoFloor.Frontier.Track61DualKernel
public import RhoFloor.Frontier.Track61UnrestrictedMultiOutputMC

@[expose] public section

namespace RhoFloor.Track61

/-- All component theorems, including supporting lemmas and boundary cases. -/
theorem track61_master_capstone :
    (type_of% @factorial_step) ∧
    (type_of% @extend_count) ∧
    (type_of% @count_one) ∧
    (type_of% @count_two) ∧
    (type_of% @count_three) ∧
    (type_of% @minor_sum) ∧
    (type_of% @literal_zero) ∧
    (type_of% @grad_minor) ∧
    (type_of% @hess_minor) ∧
    (type_of% @minor_deriv) ∧
    (type_of% @literal_deriv) ∧
    (type_of% @literal_second) ∧
    (type_of% @differential_corner) ∧
    (type_of% @literal_smooth) ∧
    (type_of% @centered_lower) ∧
    (type_of% @inner_eq) ∧
    (type_of% @edge_factor) ∧
    (type_of% @skip_sum) ∧
    (type_of% @interior_sum) ∧
    (type_of% @edge_sum) ∧
    (type_of% @other_sum) ∧
    (type_of% @pieces_tangent) ∧
    (type_of% @pieces_interior) ∧
    (type_of% @pieces_edge) ∧
    (type_of% @pieces_other) ∧
    (type_of% @pieces_squares) ∧
    (type_of% @centered_spec) ∧
    (type_of% @fourSquares_pos) ∧
    (type_of% @negative_properties) ∧
    (type_of% @relabel_perm) ∧
    (type_of% @relabel_corner) ∧
    (type_of% @relabel_alpha) ∧
    (type_of% @isotropic) ∧
    (type_of% @row_witness) ∧
    (type_of% @tangent_count) ∧
    (type_of% @option_exact) ∧
    (type_of% @permForm_matrix) ∧
    (type_of% @point_last) ∧
    (type_of% @permAn_smooth_zero_and_hess) ∧
    (type_of% @permAn_zero) ∧
    (type_of% @permAnNegSubspace_finrank_eq) ∧
    (type_of% @permAn_hess_fourTerm_sos_negDef) ∧
    (type_of% @alphaLin_real_permAn_eq) ∧
    (type_of% @real_perm_border_dc_ge_pred_sq_add_one) ∧
    (type_of% @information_set) ∧
    (type_of% @isolate_congruence) ∧
    (type_of% @diagonal_congruence_offDiag_rank_ge_half) ∧
    (type_of% @diagonal_congruence_GL) ∧
    (type_of% @Pivots.u_mem) ∧
    (type_of% @Pivots.u_at) ∧
    (type_of% @Pivots.expand) ∧
    (type_of% @Pivots.pure_site) ∧
    (type_of% @equal_powers) ∧
    (type_of% @powers_mono) ∧
    (type_of% @powers_include) ∧
    (type_of% @pure_section) ∧
    (type_of% @pure_direct_sum) ∧
    (type_of% @pure_split) ∧
    (type_of% @fermat_catalecticant_directSum_orth) ∧
    (type_of% @mixed_separates) ∧
    (type_of% @mixed_product) ∧
    (type_of% @quadratic_base) ∧
    (type_of% @veronese_twoStep_dual_ladder) ∧
    (type_of% @fermat_hilbert_growth) ∧
    (type_of% @fermat_code_bound) ∧
    (type_of% @fermat_cap) ∧
    (type_of% @complex_fermat_asymptotic_border_dc_lb) ∧
    (type_of% @triangular_dual) ∧
    (type_of% @lagrangian_split) ∧
    (type_of% @lagrangian_closure) ∧
    (type_of% @lagrangian_operator) ∧
    (type_of% @lagrangian_hessianAlgebra_charpoly_sq) ∧
    (type_of% @even_fermat_corollary) ∧
    (type_of% @Distance.degree_bound) ∧
    (type_of% @Distance.support_bound) ∧
    (type_of% @Distance.detect) ∧
    (type_of% @Distance.code_dimension) ∧
    (type_of% @Distance.code_distance) ∧
    (type_of% @Distance.code_mul) ∧
    (type_of% @Distance.cubic_span) ∧
    (type_of% @Distance.cubic_exact) ∧
    (type_of% @Distance.distance_counterexample) ∧
    (type_of% @line_deriv) ∧
    (type_of% @det_diff) ∧
    (type_of% @det_null_deriv) ∧
    (type_of% @pencil_gauss) ∧
    (type_of% @dual_frame) ∧
    (type_of% @joint_deriv) ∧
    (type_of% @gauss_limit) ∧
    (type_of% @dual_incidence) ∧
    (type_of% @gauss_through) ∧
    (type_of% @dual_kernel_gauss_border_dc_lb) ∧
    (type_of% @cube_vanish) ∧
    (type_of% @RM_mono) ∧
    (type_of% @RM_mul) ∧
    (type_of% @wire_one) ∧
    (type_of% @product_mono) ∧
    (type_of% @one_gate_square) ∧
    (type_of% @one_gate_products) ∧
    (type_of% @peel_products) ∧
    (type_of% @affine_products) ∧
    (type_of% @wire_degree) ∧
    (type_of% @drop_legal) ∧
    (type_of% @top_cost) ∧
    (type_of% @capacity_eq) ∧
    (type_of% @wireSpace_degreeCapacity_le) ∧
    (type_of% @unrestricted_multiOutput_degree_lb) ∧
    (type_of% @restricted_products) ∧
    (type_of% @conditioned_middle) ∧
    (type_of% @three_segment_bound) ∧
    (type_of% @unrestricted_multiOutput_mc_ge_arank_div_d) ∧
    (type_of% @unrestricted_multiOutput_linear_middle) ∧
    (type_of% @component_diff) ∧
    (type_of% @component_low) ∧
    (type_of% @component_bias) ∧
    (type_of% @finite_field_multiplication_lb) ∧
    (type_of% @pullback_RM) ∧
    (type_of% @sum_as_difference) ∧
    (type_of% @low_even) ∧
    (type_of% @parity_barrier) ∧
    (type_of% @mask_high) ∧
    (type_of% @zero_capacity) ∧
    (type_of% @teleportation_suffix_killed_by_degCapacity) ∧
    (type_of% @Wild.cross_sq) ∧
    (type_of% @Wild.cross_apply) ∧
    (type_of% @Wild.left_low) ∧
    (type_of% @Wild.right_low) ∧
    (type_of% @Wild.y_low) ∧
    (type_of% @Wild.z_low) ∧
    (type_of% @Wild.seed_low) ∧
    (type_of% @Wild.y_affine) ∧
    (type_of% @Wild.z_affine) ∧
    (type_of% @Wild.out_degree) ∧
    (type_of% @Wild.cancel) ∧
    (type_of% @Wild.detect_low) ∧
    (type_of% @Wild.seed_diff) ∧
    (type_of% @Wild.z_shift) ∧
    (type_of% @Wild.detect_out) ∧
    (type_of% @Wild.is_wild) ∧
    (type_of% @Wild.build) ∧
    (type_of% @Wild.wild_list) ∧
    (type_of% @Wild.ordered) ∧
    (type_of% @Wild.mem_generated) ∧
    (type_of% @Wild.out_mem) ∧
    (type_of% @Wild.compute) ∧
    (type_of% @Wild.detect_rank) ∧
    (type_of% @Wild.wild_rank) ∧
    (type_of% @Wild.quadratic_gap) ∧
    (type_of% @wildCancellation_J2tMinusI_sharpness) :=
  ⟨@factorial_step,
   @extend_count,
   @count_one,
   @count_two,
   @count_three,
   @minor_sum,
   @literal_zero,
   @grad_minor,
   @hess_minor,
   @minor_deriv,
   @literal_deriv,
   @literal_second,
   @differential_corner,
   @literal_smooth,
   @centered_lower,
   @inner_eq,
   @edge_factor,
   @skip_sum,
   @interior_sum,
   @edge_sum,
   @other_sum,
   @pieces_tangent,
   @pieces_interior,
   @pieces_edge,
   @pieces_other,
   @pieces_squares,
   @centered_spec,
   @fourSquares_pos,
   @negative_properties,
   @relabel_perm,
   @relabel_corner,
   @relabel_alpha,
   @isotropic,
   @row_witness,
   @tangent_count,
   @option_exact,
   @permForm_matrix,
   @point_last,
   @permAn_smooth_zero_and_hess,
   @permAn_zero,
   @permAnNegSubspace_finrank_eq,
   @permAn_hess_fourTerm_sos_negDef,
   @alphaLin_real_permAn_eq,
   @real_perm_border_dc_ge_pred_sq_add_one,
   @information_set,
   @isolate_congruence,
   @diagonal_congruence_offDiag_rank_ge_half,
   @diagonal_congruence_GL,
   @Pivots.u_mem,
   @Pivots.u_at,
   @Pivots.expand,
   @Pivots.pure_site,
   @equal_powers,
   @powers_mono,
   @powers_include,
   @pure_section,
   @pure_direct_sum,
   @pure_split,
   @fermat_catalecticant_directSum_orth,
   @mixed_separates,
   @mixed_product,
   @quadratic_base,
   @veronese_twoStep_dual_ladder,
   @fermat_hilbert_growth,
   @fermat_code_bound,
   @fermat_cap,
   @complex_fermat_asymptotic_border_dc_lb,
   @triangular_dual,
   @lagrangian_split,
   @lagrangian_closure,
   @lagrangian_operator,
   @lagrangian_hessianAlgebra_charpoly_sq,
   @even_fermat_corollary,
   @Distance.degree_bound,
   @Distance.support_bound,
   @Distance.detect,
   @Distance.code_dimension,
   @Distance.code_distance,
   @Distance.code_mul,
   @Distance.cubic_span,
   @Distance.cubic_exact,
   @Distance.distance_counterexample,
   @line_deriv,
   @det_diff,
   @det_null_deriv,
   @pencil_gauss,
   @dual_frame,
   @joint_deriv,
   @gauss_limit,
   @dual_incidence,
   @gauss_through,
   @dual_kernel_gauss_border_dc_lb,
   @cube_vanish,
   @RM_mono,
   @RM_mul,
   @wire_one,
   @product_mono,
   @one_gate_square,
   @one_gate_products,
   @peel_products,
   @affine_products,
   @wire_degree,
   @drop_legal,
   @top_cost,
   @capacity_eq,
   @wireSpace_degreeCapacity_le,
   @unrestricted_multiOutput_degree_lb,
   @restricted_products,
   @conditioned_middle,
   @three_segment_bound,
   @unrestricted_multiOutput_mc_ge_arank_div_d,
   @unrestricted_multiOutput_linear_middle,
   @component_diff,
   @component_low,
   @component_bias,
   @finite_field_multiplication_lb,
   @pullback_RM,
   @sum_as_difference,
   @low_even,
   @parity_barrier,
   @mask_high,
   @zero_capacity,
   @teleportation_suffix_killed_by_degCapacity,
   @Wild.cross_sq,
   @Wild.cross_apply,
   @Wild.left_low,
   @Wild.right_low,
   @Wild.y_low,
   @Wild.z_low,
   @Wild.seed_low,
   @Wild.y_affine,
   @Wild.z_affine,
   @Wild.out_degree,
   @Wild.cancel,
   @Wild.detect_low,
   @Wild.seed_diff,
   @Wild.z_shift,
   @Wild.detect_out,
   @Wild.is_wild,
   @Wild.build,
   @Wild.wild_list,
   @Wild.ordered,
   @Wild.mem_generated,
   @Wild.out_mem,
   @Wild.compute,
   @Wild.detect_rank,
   @Wild.wild_rank,
   @Wild.quadratic_gap,
   @wildCancellation_J2tMinusI_sharpness⟩

end RhoFloor.Track61
