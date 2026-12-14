module

public import RhoFloor.Frontier.Track60Depth2DyadicAndSubspaceWalls
public import RhoFloor.Frontier.Track60NC03LinearAndTraceAvoid
public import RhoFloor.Frontier.Track60TiledCosetAvoidAndGBHardness

@[expose] public section
namespace RhoFloor.Track60

/-- The complete types of the component theorems, in file and declaration order. -/
theorem track60_master_capstone :
    (type_of% @dyadic_rigidity_to_depth2_wire_lb) ∧
    (type_of% @legendreHankelF2_depth2_wire_lb_logSq) ∧
    (type_of% @circulantLegendreToeplitzF2_depth2_wire_lb_logSq) ∧
    (type_of% @rowLaw_walsh) ∧
    (type_of% @subspace_noise_chi2_eq_weightEnum) ∧
    (type_of% @subspace_systematic_basis_bounds) ∧
    (type_of% @disjoint_enumerator) ∧
    (type_of% @mTuple_shiftInvariant_chi2_welch_ceiling) ∧
    (type_of% @overlapping_light_word) ∧
    (type_of% @disjoint_mTuple_ceiling) ∧
    (type_of% @odd_triple_obstruction) ∧
    (type_of% @even_convolution_collapse) ∧
    (type_of% @feature_shiftPSD) ∧
    (type_of% @disjoint_support_weight) ∧
    (type_of% @disjoint_sparse_rank_bound) ∧
    (type_of% @convolution_collision) ∧
    (type_of% @card_le_three_subset_proper_affine_hyperplane) ∧
    (type_of% @affineHull_peeling_200_nc03_avoid) ∧
    (type_of% @single_gate_coordinate_forcing) ∧
    (type_of% @minimalDenseSubhypergraph_avalanche_kill) ∧
    (type_of% @maj3_mux_linear_2m_avoid) ∧
    (type_of% @mixed_232_linear_3m_avoid) ∧
    (type_of% @greedy_sharpness) ∧
    (type_of% @cherry_forced_linearization) ∧
    (type_of% @cherry_matching_reachable_of_disjoint) ∧
    (type_of% @andXor_pureZ_trace_soundness) ∧
    (type_of% @independent_centered_cancellation) ∧
    (type_of% @matching_walk_trace_expectation_le) ∧
    (type_of% @paired_identity) ∧
    (type_of% @andXor_trace_certificate) ∧
    (type_of% @tile_block) ∧
    (type_of% @blockRankCertifier_sound) ∧
    (type_of% @tiled_gabidulin_space) ∧
    (type_of% @blockTiling_doubleCounting_difference_cancellation) ∧
    (type_of% @mixedRigidityGen_sPos_tiled_coset_avoid) ∧
    (type_of% @gabidulin_tiled_avoid) ∧
    (type_of% @galeBerlekamp_eq_rank1_f2_rigidity) :=
  ⟨@dyadic_rigidity_to_depth2_wire_lb,
   @legendreHankelF2_depth2_wire_lb_logSq,
   @circulantLegendreToeplitzF2_depth2_wire_lb_logSq,
   @rowLaw_walsh,
   @subspace_noise_chi2_eq_weightEnum,
   @subspace_systematic_basis_bounds,
   @disjoint_enumerator,
   @mTuple_shiftInvariant_chi2_welch_ceiling,
   @overlapping_light_word,
   @disjoint_mTuple_ceiling,
   @odd_triple_obstruction,
   @even_convolution_collapse,
   @feature_shiftPSD,
   @disjoint_support_weight,
   @disjoint_sparse_rank_bound,
   @convolution_collision,
   @card_le_three_subset_proper_affine_hyperplane,
   @affineHull_peeling_200_nc03_avoid,
   @single_gate_coordinate_forcing,
   @minimalDenseSubhypergraph_avalanche_kill,
   @maj3_mux_linear_2m_avoid,
   @mixed_232_linear_3m_avoid,
   @greedy_sharpness,
   @cherry_forced_linearization,
   @cherry_matching_reachable_of_disjoint,
   @andXor_pureZ_trace_soundness,
   @independent_centered_cancellation,
   @matching_walk_trace_expectation_le,
   @paired_identity,
   @andXor_trace_certificate,
   @tile_block,
   @blockRankCertifier_sound,
   @tiled_gabidulin_space,
   @blockTiling_doubleCounting_difference_cancellation,
   @mixedRigidityGen_sPos_tiled_coset_avoid,
   @gabidulin_tiled_avoid,
   @galeBerlekamp_eq_rank1_f2_rigidity⟩

end RhoFloor.Track60
