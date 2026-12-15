module

public import RhoFloor.Frontier.Track64Perm
public import RhoFloor.Frontier.Track64Cubics
public import RhoFloor.Frontier.Track64Trace
public import RhoFloor.Frontier.Track64Hooks
public import RhoFloor.Frontier.Track64Blade
public import RhoFloor.Frontier.Track64Registers
public import RhoFloor.Frontier.Track64Moore

@[expose] public section

namespace RhoFloor.Track64

/-- All public component statements, in module and declaration order. -/
theorem track64_master_capstone :
    (type_of% @allBits_exact) ∧
    (type_of% @pureBlade_mc_ge_deg) ∧
    (type_of% @affine_dim) ∧
    (type_of% @Run.reverse) ∧
    (type_of% @Run.bounds) ∧
    (type_of% @Run.resize) ∧
    (type_of% @input_rank) ∧
    (type_of% @output_rank) ∧
    (type_of% @clean_cut_rank) ∧
    (type_of% @cleanToffoli_scratch_compression) ∧
    (type_of% @bennett_span_le_mc_add_mc_inv) ∧
    (type_of% @singleCubicMonomial_hessOp_charpoly) ∧
    (type_of% @complex_sumDisjointCubics_border_dc_gt_half) ∧
    (type_of% @Budget.low) ∧
    (type_of% @Budget.add) ∧
    (type_of% @Budget.der) ∧
    (type_of% @top_iff) ∧
    (type_of% @top_codim) ∧
    (type_of% @saturated_properties) ∧
    (type_of% @saturated_kfold_annihilator_diff_deg_le) ∧
    (type_of% @saturated_one_extra_drop) ∧
    (type_of% @saturated_zero_top_diff) ∧
    (type_of% @saturated_boundary_zero) ∧
    (type_of% @saturated_coset_deg_le) ∧
    (type_of% @saturated_weighted_deg_le) ∧
    (type_of% @elementary_power) ∧
    (type_of% @complete_power) ∧
    (type_of% @hook_power) ∧
    (type_of% @complex_elemSym_border_dc_ge_threeFifths) ∧
    (type_of% @complex_compHomSym_border_dc_ge_threeFifths) ∧
    (type_of% @complex_hookSchur_border_dc_ge_threeFifths) ∧
    (type_of% @Power.pos) ∧
    (type_of% @Power.cont) ∧
    (type_of% @Power.hom) ∧
    (type_of% @jet_eval) ∧
    (type_of% @jet_coeff) ∧
    (type_of% @newton_tangentJet_s3_weightedFermat) ∧
    (type_of% @Power.smooth) ∧
    (type_of% @coupled_jet) ∧
    (type_of% @mon_low) ∧
    (type_of% @flags_moment_test_implies_mc_inv_ge) ∧
    (type_of% @affine_wires) ∧
    (type_of% @plane_cost) ∧
    (type_of% @fourPointIndicator_mc_le_N_sub_2) ∧
    (type_of% @twoEnd_commonSignal_universal_cap) ∧
    (type_of% @flags_one_universal_cap) ∧
    (type_of% @correction_linear) ∧
    (type_of% @inv_first_zero) ∧
    (type_of% @inv_second_wedge) ∧
    (type_of% @momentForm_apply) ∧
    (type_of% @gf2n_inv_oneRevGate_all_rank_two) ∧
    (type_of% @perm_univSubspace_dim_ge_2n_sub_2) ∧
    (type_of% @min_alphaLin_real_perm_eq_2n_sub_2) ∧
    (type_of% @perm_real_hess_inertia_le_pred_sq) ∧
    (type_of% @free_layer) ∧
    (type_of% @Physical.run) ∧
    (type_of% @Run.compile) ∧
    (type_of% @physical_scratch_compression) ∧
    (type_of% @sym3TraceCube_norm_values) ∧
    (type_of% @sym3TraceCube_branch_norms_ne_zero) ∧
    (type_of% @sym3TraceCubeForm_eq_trace) ∧
    (type_of% @complex_sym3_traceCube_border_dc_ge_4) ∧
    (type_of% @trinomial_TN_add_T_add_one_separable) ∧
    (type_of% @vandermonde_subsetSum_jacobian_fullRank) ∧
    (type_of% @free_point_exists) ∧
    (type_of% @weighted_fermat_cap) ∧
    (type_of% @weighted_jet_border) ∧
    (type_of% @complex_symmetric_border_dc_ge_threeFifths) ∧
    (type_of% @complex_powerSumCoupled_highSlope_border_dc_lb) :=
  ⟨@allBits_exact,
   @pureBlade_mc_ge_deg,
   @affine_dim,
   @Run.reverse,
   @Run.bounds,
   @Run.resize,
   @input_rank,
   @output_rank,
   @clean_cut_rank,
   @cleanToffoli_scratch_compression,
   @bennett_span_le_mc_add_mc_inv,
   @singleCubicMonomial_hessOp_charpoly,
   @complex_sumDisjointCubics_border_dc_gt_half,
   @Budget.low,
   @Budget.add,
   @Budget.der,
   @top_iff,
   @top_codim,
   @saturated_properties,
   @saturated_kfold_annihilator_diff_deg_le,
   @saturated_one_extra_drop,
   @saturated_zero_top_diff,
   @saturated_boundary_zero,
   @saturated_coset_deg_le,
   @saturated_weighted_deg_le,
   @elementary_power,
   @complete_power,
   @hook_power,
   @complex_elemSym_border_dc_ge_threeFifths,
   @complex_compHomSym_border_dc_ge_threeFifths,
   @complex_hookSchur_border_dc_ge_threeFifths,
   @Power.pos,
   @Power.cont,
   @Power.hom,
   @jet_eval,
   @jet_coeff,
   @newton_tangentJet_s3_weightedFermat,
   @Power.smooth,
   @coupled_jet,
   @mon_low,
   @flags_moment_test_implies_mc_inv_ge,
   @affine_wires,
   @plane_cost,
   @fourPointIndicator_mc_le_N_sub_2,
   @twoEnd_commonSignal_universal_cap,
   @flags_one_universal_cap,
   @correction_linear,
   @inv_first_zero,
   @inv_second_wedge,
   @momentForm_apply,
   @gf2n_inv_oneRevGate_all_rank_two,
   @perm_univSubspace_dim_ge_2n_sub_2,
   @min_alphaLin_real_perm_eq_2n_sub_2,
   @perm_real_hess_inertia_le_pred_sq,
   @free_layer,
   @Physical.run,
   @Run.compile,
   @physical_scratch_compression,
   @sym3TraceCube_norm_values,
   @sym3TraceCube_branch_norms_ne_zero,
   @sym3TraceCubeForm_eq_trace,
   @complex_sym3_traceCube_border_dc_ge_4,
   @trinomial_TN_add_T_add_one_separable,
   @vandermonde_subsetSum_jacobian_fullRank,
   @free_point_exists,
   @weighted_fermat_cap,
   @weighted_jet_border,
   @complex_symmetric_border_dc_ge_threeFifths,
   @complex_powerSumCoupled_highSlope_border_dc_lb⟩

end RhoFloor.Track64
