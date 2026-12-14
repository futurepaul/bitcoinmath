module

public import RhoFloor.Frontier.Track58HybridDegDAndUnrestrictedMC
public import RhoFloor.Frontier.Track58GrassmannianBorderDC
public import RhoFloor.Frontier.Track58BoundaryCertsAndTeleportation
public import RhoFloor.Frontier.Track58PaddingDominance

@[expose] public section

namespace RhoFloor.Track58

/-- Every component theorem with its original quantifiers and hypotheses. -/
theorem track58_master_capstone :
    (type_of% @bit_cases) ∧
    (type_of% @twice) ∧
    (type_of% @phase_add) ∧
    (type_of% @avg_const) ∧
    (type_of% @avg_mono) ∧
    (type_of% @avg_swap) ∧
    (type_of% @avg_mul) ∧
    (type_of% @avg_sq) ∧
    (type_of% @diff_apply) ∧
    (type_of% @cube_cons) ∧
    (type_of% @cube_diff) ∧
    (type_of% @rm_succ) ∧
    (type_of% @last_add) ∧
    (type_of% @Phi_d_add) ∧
    (type_of% @avg_cons) ∧
    (type_of% @bias_succ) ∧
    (type_of% @gowersSum_step_sq_le) ∧
    (type_of% @jensen) ∧
    (type_of% @gowers_mono) ∧
    (type_of% @char_avg) ∧
    (type_of% @char_pos_mul) ∧
    (type_of% @avg_prod) ∧
    (type_of% @multilin_tensorBias_mul_le_add) ∧
    (type_of% @bias_nonneg) ∧
    (type_of% @bias_zero) ∧
    (type_of% @avg_subspace) ∧
    (type_of% @bias_ge_subspace) ∧
    (type_of% @affine_high) ∧
    (type_of% @affine_low) ∧
    (type_of% @affine_bias) ∧
    (type_of% @corr_gate) ∧
    (type_of% @corrected_gate_bias) ∧
    (type_of% @root_lift) ∧
    (type_of% @valAt_smooth) ∧
    (type_of% @pencil_frame) ∧
    (type_of% @compact_frame) ∧
    (type_of% @incidence_limit) ∧
    (type_of% @through_origin) ∧
    (type_of% @grassmannian_linearSubspace_border_dc_lb) ∧
    (type_of% @real_lorentz_border_dc_ge_pred_N) ∧
    (type_of% @schur_complement_real_lorentz_ub) ∧
    (type_of% @reducible_padding_blockDiag_mem_detImage) ∧
    (type_of% @reducible_padding_closure) ∧
    (type_of% @state_p) ∧
    (type_of% @state_q) ∧
    (type_of% @state_off) ∧
    (type_of% @kStep_suffix_teleportation_inflation) ∧
    (type_of% @absorbing_inputs_independent) ∧
    (type_of% @suffix_nonredundant) ∧
    (type_of% @dual_mem_forms) ∧
    (type_of% @no_three_of_not_in_plane) ∧
    (type_of% @homogeneous_cubic_gradient) ∧
    (type_of% @finite_separation) ∧
    (type_of% @evaluation_rank) ∧
    (type_of% @jac4_rank_lower_semicontinuous) ∧
    (type_of% @jac4_six_nodes_closure) ∧
    (type_of% @two_zero_obstruction) ∧
    (type_of% @weighted_dimension) ∧
    (type_of% @polar_step) ∧
    (type_of% @weighted_lower) ∧
    (type_of% @weighted_products) ∧
    (type_of% @rigid_grows) ∧
    (type_of% @one_extra) ∧
    (type_of% @off_diagonal_rank_one_rigidity) ∧
    (type_of% @binaryWeight_sum) ∧
    (type_of% @positive_binary_sum) ∧
    (type_of% @binaryWeight_ne) ∧
    (type_of% @subset_sum_free) ∧
    (type_of% @weighted_rigid) ∧
    (type_of% @binary_rigid) ∧
    (type_of% @diagonal_hessian) ∧
    (type_of% @three_square_vandermonde) ∧
    (type_of% @three_square_proportional) ∧
    (type_of% @grouped_quartic_bounds) ∧
    (type_of% @fermat_point) ∧
    (type_of% @complex_fermat_linearSubspace_cap) ∧
    (type_of% @complex_fermat_border_dc_lbs) ∧
    (type_of% @padded_slice) ∧
    (type_of% @affine_schur_det) ∧
    (type_of% @real_lorentz_dc_ub) ∧
    (type_of% @support_degree_lower_bound) ∧
    (type_of% @free_hyperplane) ∧
    (type_of% @perm_rowScaling_free_rank) ∧
    (type_of% @padding_wall) ∧
    (type_of% @generated_append) ∧
    (type_of% @sum_dim) ∧
    (type_of% @generated_cost) ∧
    (type_of% @correct_all) ∧
    (type_of% @cheap_span) ∧
    (type_of% @disjoint_cost) ∧
    (type_of% @budget) ∧
    (type_of% @gap_cost) ∧
    (type_of% @hybridDegD_wild_penalty_prefix_lb) ∧
    (type_of% @cube_restrict) ∧
    (type_of% @freeze) ∧
    (type_of% @unrestricted_bias) ∧
    (type_of% @unrestricted_mc_ge_arank_div_d) ∧
    (type_of% @postDegD_indicator_conditioning_lb) ∧
    (type_of% @postDegD_multi) ∧
    (type_of% @pair_diff) ∧
    (type_of% @pair_low) ∧
    (type_of% @pair_bias) ∧
    (type_of% @build_parallel) ∧
    (type_of% @S₂_exact_mc) ∧
    (type_of% @sum_weight) ∧
    (type_of% @cube_twice) ∧
    (type_of% @xorConvolution_sq_eq_weight_smul_one) ∧
    (type_of% @xor_swap) ∧
    (type_of% @shift_range) ∧
    (type_of% @shift_not_derivative) ∧
    (type_of% @derivative_dim) ∧
    (type_of% @xorConvolution_parity) ∧
    (type_of% @split_gate_fourier) ∧
    (type_of% @eliminate_gate) ∧
    (type_of% @suffix_correlation) ∧
    (type_of% @postDegD_indicator_witness) ∧
    (type_of% @selector_gap) ∧
    (type_of% @JacCert.verify_spec) ∧
    (type_of% @JacCert.entry_check) ∧
    (type_of% @JacCert.inverse_check) ∧
    (type_of% @jac_eval_le) ∧
    (type_of% @JacCert.dot_eq) ∧
    (type_of% @JacCert.minor_mod) ∧
    (type_of% @JacCert.product) ∧
    (type_of% @JacCert.minor_ne) ∧
    (type_of% @JacCert.cast_cubic) ∧
    (type_of% @JacCert.cast_polar) ∧
    (type_of% @perm3_C5_jac4_rank_65_cert) ∧
    (type_of% @quartics_span) ∧
    (type_of% @quartics_cap) ∧
    (type_of% @jac_quartic) ∧
    (type_of% @det3_six_independent_nodes_jac4_rank_le_64) ∧
    (type_of% @no_three_quartic_evaluations) ∧
    (type_of% @image_basis) ∧
    (type_of% @skew_rank_even) ∧
    (type_of% @matrix_rank_closed) ∧
    (type_of% @symK1_skew) ∧
    (type_of% @adj_symm) ∧
    (type_of% @tri_det) ∧
    (type_of% @correction_trace) ∧
    (type_of% @adj_one) ∧
    (type_of% @commutation) ∧
    (type_of% @commutator_kernel) ∧
    (type_of% @dim_mat) ∧
    (type_of% @extra_kernel) ∧
    (type_of% @adj_add) ∧
    (type_of% @adj_smul) ∧
    (type_of% @kernel_eqs) ∧
    (type_of% @action_rank) ∧
    (type_of% @normalized_cost) ∧
    (type_of% @detBlock_change) ∧
    (type_of% @detBlock_unit_cost) ∧
    (type_of% @detBlock_cost) ∧
    (type_of% @symK1_det3_rank_le_24) ∧
    (type_of% @symK1_det3_closure) ∧
    (type_of% @jacobian_closure_bound) ∧
    (type_of% @tangent_line_image) ∧
    (type_of% @vary_one) ∧
    (type_of% @cubicSample_smooth) ∧
    (type_of% @cofactor_tangent) ∧
    (type_of% @ordered_products) ∧
    (type_of% @cubic_tangent) ∧
    (type_of% @sample_cubic_tangent) ∧
    (type_of% @triple_mem_cubics4) ∧
    (type_of% @pencil_cubics4) ∧
    (type_of% @quaternary_cubic_local) ∧
    (type_of% @four_variable_padding_wall) ∧
    (type_of% @perm3_restriction_padding_wall) ∧
    (type_of% @evaluation_equation_entire) ∧
    (type_of% @small_pencil_padding_equation) ∧
    (type_of% @perm3_padding_equation_le_four) ∧
    (type_of% @principal_vanishes) ∧
    (type_of% @PfCert.swap_sign) ∧
    (type_of% @PfCert.U_tri) ∧
    (type_of% @PfCert.U_det) ∧
    (type_of% @PfCert.innerSum_eq) ∧
    (type_of% @PfCert.elimination) ∧
    (type_of% @PfCert.L_det) ∧
    (type_of% @PfCert.det_integer) ∧
    (type_of% @perm_cast) ∧
    (type_of% @tri_cast) ∧
    (type_of% @principal_cast) ∧
    (type_of% @symK1_perm3_pfaffian26_deg13_cert) ∧
    (type_of% @symK1_perm3_nonzero) ∧
    (type_of% @perm3_not_mem_det3_closure) ∧
    (type_of% @perm_rowScaling) ∧
    (type_of% @perm_rowScaling_linearSubspace_dim) ∧
    (type_of% @pointed_subspace) ∧
    (type_of% @perm_rowScaling_subspace) ∧
    (type_of% @skew_scalar) ∧
    (type_of% @inverse_skew) ∧
    (type_of% @skew_square_field) ∧
    (type_of% @skew_square_ring) ∧
    (type_of% @universal_skew) ∧
    (type_of% @universal_eval) ∧
    (type_of% @universal_degree) ∧
    (type_of% @degree13_pfaffian_separator) :=
  ⟨@bit_cases,
   @twice,
   @phase_add,
   @avg_const,
   @avg_mono,
   @avg_swap,
   @avg_mul,
   @avg_sq,
   @diff_apply,
   @cube_cons,
   @cube_diff,
   @rm_succ,
   @last_add,
   @Phi_d_add,
   @avg_cons,
   @bias_succ,
   @gowersSum_step_sq_le,
   @jensen,
   @gowers_mono,
   @char_avg,
   @char_pos_mul,
   @avg_prod,
   @multilin_tensorBias_mul_le_add,
   @bias_nonneg,
   @bias_zero,
   @avg_subspace,
   @bias_ge_subspace,
   @affine_high,
   @affine_low,
   @affine_bias,
   @corr_gate,
   @corrected_gate_bias,
   @root_lift,
   @valAt_smooth,
   @pencil_frame,
   @compact_frame,
   @incidence_limit,
   @through_origin,
   @grassmannian_linearSubspace_border_dc_lb,
   @real_lorentz_border_dc_ge_pred_N,
   @schur_complement_real_lorentz_ub,
   @reducible_padding_blockDiag_mem_detImage,
   @reducible_padding_closure,
   @state_p,
   @state_q,
   @state_off,
   @kStep_suffix_teleportation_inflation,
   @absorbing_inputs_independent,
   @suffix_nonredundant,
   @dual_mem_forms,
   @no_three_of_not_in_plane,
   @homogeneous_cubic_gradient,
   @finite_separation,
   @evaluation_rank,
   @jac4_rank_lower_semicontinuous,
   @jac4_six_nodes_closure,
   @two_zero_obstruction,
   @weighted_dimension,
   @polar_step,
   @weighted_lower,
   @weighted_products,
   @rigid_grows,
   @one_extra,
   @off_diagonal_rank_one_rigidity,
   @binaryWeight_sum,
   @positive_binary_sum,
   @binaryWeight_ne,
   @subset_sum_free,
   @weighted_rigid,
   @binary_rigid,
   @diagonal_hessian,
   @three_square_vandermonde,
   @three_square_proportional,
   @grouped_quartic_bounds,
   @fermat_point,
   @complex_fermat_linearSubspace_cap,
   @complex_fermat_border_dc_lbs,
   @padded_slice,
   @affine_schur_det,
   @real_lorentz_dc_ub,
   @support_degree_lower_bound,
   @free_hyperplane,
   @perm_rowScaling_free_rank,
   @padding_wall,
   @generated_append,
   @sum_dim,
   @generated_cost,
   @correct_all,
   @cheap_span,
   @disjoint_cost,
   @budget,
   @gap_cost,
   @hybridDegD_wild_penalty_prefix_lb,
   @cube_restrict,
   @freeze,
   @unrestricted_bias,
   @unrestricted_mc_ge_arank_div_d,
   @postDegD_indicator_conditioning_lb,
   @postDegD_multi,
   @pair_diff,
   @pair_low,
   @pair_bias,
   @build_parallel,
   @S₂_exact_mc,
   @sum_weight,
   @cube_twice,
   @xorConvolution_sq_eq_weight_smul_one,
   @xor_swap,
   @shift_range,
   @shift_not_derivative,
   @derivative_dim,
   @xorConvolution_parity,
   @split_gate_fourier,
   @eliminate_gate,
   @suffix_correlation,
   @postDegD_indicator_witness,
   @selector_gap,
   @JacCert.verify_spec,
   @JacCert.entry_check,
   @JacCert.inverse_check,
   @jac_eval_le,
   @JacCert.dot_eq,
   @JacCert.minor_mod,
   @JacCert.product,
   @JacCert.minor_ne,
   @JacCert.cast_cubic,
   @JacCert.cast_polar,
   @perm3_C5_jac4_rank_65_cert,
   @quartics_span,
   @quartics_cap,
   @jac_quartic,
   @det3_six_independent_nodes_jac4_rank_le_64,
   @no_three_quartic_evaluations,
   @image_basis,
   @skew_rank_even,
   @matrix_rank_closed,
   @symK1_skew,
   @adj_symm,
   @tri_det,
   @correction_trace,
   @adj_one,
   @commutation,
   @commutator_kernel,
   @dim_mat,
   @extra_kernel,
   @adj_add,
   @adj_smul,
   @kernel_eqs,
   @action_rank,
   @normalized_cost,
   @detBlock_change,
   @detBlock_unit_cost,
   @detBlock_cost,
   @symK1_det3_rank_le_24,
   @symK1_det3_closure,
   @jacobian_closure_bound,
   @tangent_line_image,
   @vary_one,
   @cubicSample_smooth,
   @cofactor_tangent,
   @ordered_products,
   @cubic_tangent,
   @sample_cubic_tangent,
   @triple_mem_cubics4,
   @pencil_cubics4,
   @quaternary_cubic_local,
   @four_variable_padding_wall,
   @perm3_restriction_padding_wall,
   @evaluation_equation_entire,
   @small_pencil_padding_equation,
   @perm3_padding_equation_le_four,
   @principal_vanishes,
   @PfCert.swap_sign,
   @PfCert.U_tri,
   @PfCert.U_det,
   @PfCert.innerSum_eq,
   @PfCert.elimination,
   @PfCert.L_det,
   @PfCert.det_integer,
   @perm_cast,
   @tri_cast,
   @principal_cast,
   @symK1_perm3_pfaffian26_deg13_cert,
   @symK1_perm3_nonzero,
   @perm3_not_mem_det3_closure,
   @perm_rowScaling,
   @perm_rowScaling_linearSubspace_dim,
   @pointed_subspace,
   @perm_rowScaling_subspace,
   @skew_scalar,
   @inverse_skew,
   @skew_square_field,
   @skew_square_ring,
   @universal_skew,
   @universal_eval,
   @universal_degree,
   @degree13_pfaffian_separator⟩

end RhoFloor.Track58
