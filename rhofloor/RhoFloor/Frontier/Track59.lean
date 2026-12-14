module

public import RhoFloor.Frontier.Track59SlpVsLogAreaF2xF2
public import RhoFloor.Frontier.Track59Depth2LinearViaWeil
public import RhoFloor.Frontier.Track59TopologyCnotAndToffoli

@[expose] public section
namespace RhoFloor.Track59

/-- Every exported component theorem in declaration order. -/
theorem track59_master_capstone :
    (type_of% @red_split) ∧
    (type_of% @brooksCount_defect_le_one) ∧
    (type_of% @bifixWord_spec) ∧
    (type_of% @bifixWord_no_self_overlap) ∧
    (type_of% @brooksCount_orthogonal) ∧
    (type_of% @Dag.shift_lt) ∧
    (type_of% @supportProduct) ∧
    (type_of% @f2xF2_supportProduct_subset) ∧
    (type_of% @gershgorin_rowDiagDom_rank_full_rat) ∧
    (type_of% @brooks_support_lower_bound) ∧
    (type_of% @trace_rank_bound) ∧
    (type_of% @trace_sharpening) ∧
    (type_of% @brooks_support_trace) ∧
    (type_of% @Travel.pos_mul) ∧
    (type_of% @Travel.pos_inv) ∧
    (type_of% @Travel.pos_one) ∧
    (type_of% @Travel.fee_mul) ∧
    (type_of% @Travel.fee_inv) ∧
    (type_of% @Travel.fee_one) ∧
    (type_of% @Travel.conj_fee) ∧
    (type_of% @path_pos) ∧
    (type_of% @square_dest) ∧
    (type_of% @treeCut_step) ∧
    (type_of% @f2xF2_treeCutDeltaCochain) ∧
    (type_of% @retract_map) ∧
    (type_of% @retract_defRel) ∧
    (type_of% @dest_inl) ∧
    (type_of% @fill_fee) ∧
    (type_of% @cell_fee) ∧
    (type_of% @totalCut_cell) ∧
    (type_of% @f2xF2TargetWord_area_eq) ∧
    (type_of% @target_length) ∧
    (type_of% @target_hit) ∧
    (type_of% @chain_places) ∧
    (type_of% @proof_places) ∧
    (type_of% @f2xF2_homSlp_exp_sep_from_logArea) ∧
    (type_of% @f2xF2_proofDag_exp_sep_from_logArea) ∧
    (type_of% @f2xF2_homSlp_trace) ∧
    (type_of% @f2xF2_proofDag_trace) ∧
    (type_of% @target_coefficient) ∧
    (type_of% @signedSupport_forced) ∧
    (type_of% @freeRed_subword_card_mul_le) ∧
    (type_of% @slpDehn_subword_complexity_lb) ∧
    (type_of% @slpDehn_extended_lb) ∧
    (type_of% @deBruijn_loop_lb) ∧
    (type_of% @preferA_deBruijn) ∧
    (type_of% @deBruijn_separation) ∧
    (type_of% @supportCube) ∧
    (type_of% @hadamard_cramer_gap) ∧
    (type_of% @supportCube_gap) ∧
    (type_of% @legendreHankelF2_sq_eq_one_of_mod_eight_eq_three) ∧
    (type_of% @paley_determinants) ∧
    (type_of% @Depth2LinearCircuit.wire_eq) ∧
    (type_of% @Depth2LinearCircuit.split_rigidity) ∧
    (type_of% @depth2_dyadic_bucketing_telescoping) ∧
    (type_of% @dyadic_probe) ∧
    (type_of% @depth2_wireSize_gt_logSq) ∧
    (type_of% @legendreHankelF2_depth2_wireSize_gt_logSq) ∧
    (type_of% @circulantLegendreToeplitzF2_depth2_wireSize_gt_logSq) ∧
    (type_of% @load_le) ∧
    (type_of% @cutRank_step) ∧
    (type_of% @cnotGraph_dualCutRank_lb) ∧
    (type_of% @pairRank_le) ∧
    (type_of% @cutRankPotential_le_edgeExpansion_ceiling) ∧
    (type_of% @route_load) ∧
    (type_of% @cutRankPotential_le_averageDistance_ceiling) ∧
    (type_of% @disjointCuts_lb) ∧
    (type_of% @tree_full_block_lb) ∧
    (type_of% @permutation_block_lb) ∧
    (type_of% @tree_cnot_lb) ∧
    (type_of% @grid_pairRank) ∧
    (type_of% @dGrid_rev_cnot_lb) ∧
    (type_of% @anfCoeff_monomial) ∧
    (type_of% @Poly.raise) ∧
    (type_of% @Poly.times) ∧
    (type_of% @Poly.bound) ∧
    (type_of% @proj_poly) ∧
    (type_of% @logic_poly) ∧
    (type_of% @toffoli_anf_degree_le_succ) ∧
    (type_of% @controlledX_toffoli_lb) ∧
    (type_of% @cascade_step) ∧
    (type_of% @bijection_anf_degree_lt_N) :=
  ⟨@red_split,
   @brooksCount_defect_le_one,
   @bifixWord_spec,
   @bifixWord_no_self_overlap,
   @brooksCount_orthogonal,
   @Dag.shift_lt,
   @supportProduct,
   @f2xF2_supportProduct_subset,
   @gershgorin_rowDiagDom_rank_full_rat,
   @brooks_support_lower_bound,
   @trace_rank_bound,
   @trace_sharpening,
   @brooks_support_trace,
   @Travel.pos_mul,
   @Travel.pos_inv,
   @Travel.pos_one,
   @Travel.fee_mul,
   @Travel.fee_inv,
   @Travel.fee_one,
   @Travel.conj_fee,
   @path_pos,
   @square_dest,
   @treeCut_step,
   @f2xF2_treeCutDeltaCochain,
   @retract_map,
   @retract_defRel,
   @dest_inl,
   @fill_fee,
   @cell_fee,
   @totalCut_cell,
   @f2xF2TargetWord_area_eq,
   @target_length,
   @target_hit,
   @chain_places,
   @proof_places,
   @f2xF2_homSlp_exp_sep_from_logArea,
   @f2xF2_proofDag_exp_sep_from_logArea,
   @f2xF2_homSlp_trace,
   @f2xF2_proofDag_trace,
   @target_coefficient,
   @signedSupport_forced,
   @freeRed_subword_card_mul_le,
   @slpDehn_subword_complexity_lb,
   @slpDehn_extended_lb,
   @deBruijn_loop_lb,
   @preferA_deBruijn,
   @deBruijn_separation,
   @supportCube,
   @hadamard_cramer_gap,
   @supportCube_gap,
   @legendreHankelF2_sq_eq_one_of_mod_eight_eq_three,
   @paley_determinants,
   @Depth2LinearCircuit.wire_eq,
   @Depth2LinearCircuit.split_rigidity,
   @depth2_dyadic_bucketing_telescoping,
   @dyadic_probe,
   @depth2_wireSize_gt_logSq,
   @legendreHankelF2_depth2_wireSize_gt_logSq,
   @circulantLegendreToeplitzF2_depth2_wireSize_gt_logSq,
   @load_le,
   @cutRank_step,
   @cnotGraph_dualCutRank_lb,
   @pairRank_le,
   @cutRankPotential_le_edgeExpansion_ceiling,
   @route_load,
   @cutRankPotential_le_averageDistance_ceiling,
   @disjointCuts_lb,
   @tree_full_block_lb,
   @permutation_block_lb,
   @tree_cnot_lb,
   @grid_pairRank,
   @dGrid_rev_cnot_lb,
   @anfCoeff_monomial,
   @Poly.raise,
   @Poly.times,
   @Poly.bound,
   @proj_poly,
   @logic_poly,
   @toffoli_anf_degree_le_succ,
   @controlledX_toffoli_lb,
   @cascade_step,
   @bijection_anf_degree_lt_N⟩

end RhoFloor.Track59
