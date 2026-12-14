module

public import RhoFloor.Frontier.Track56SlpDehnRetraction
public import RhoFloor.Frontier.Track56HydraTowerSlpDehn
public import RhoFloor.Frontier.Track56SemanticHolonomyHypercube
public import RhoFloor.Frontier.Track56CircuitCurvatureAndRimWall

@[expose] public section
set_option autoImplicit false
namespace RhoFloor.Track56

/-- One conjunct per public source theorem in dependency order. The elaborator
reads the full type including all parameters, hypotheses and implicit binders. -/
theorem track56_master_capstone :
    (type_of% (@Run.weaken)) ∧
    (type_of% (@Run.join)) ∧
    (type_of% (@AreaLE.mono)) ∧
    (type_of% (@AreaLE.rel)) ∧
    (type_of% (@AreaLE.mul)) ∧
    (type_of% (@AreaLE.inv)) ∧
    (type_of% (@AreaLE.shift)) ∧
    (type_of% (@proofDag_vanKampen_area_le_two_pow_mulDepth)) ∧
    (type_of% (@retract_inl)) ∧
    (type_of% (@retract_def)) ∧
    (type_of% (@Has.mono)) ∧
    (type_of% (@slpDehn_ext_retraction_invariance)) ∧
    (type_of% (@retractProof_sound)) ∧
    (type_of% (@retractProof_size_le)) ∧
    (type_of% (@wordSize_retract)) ∧
    (type_of% (@dx_zero)) ∧
    (type_of% (@dx_next)) ∧
    (type_of% (@dx_add)) ∧
    (type_of% (@heisenberg_loop_log_slp_dehn)) ∧
    (type_of% (@proofDag_complete)) ∧
    (type_of% (@extension_proof_exists)) ∧
    (type_of% (@Move.one_act)) ∧
    (type_of% (@Move.one_fee)) ∧
    (type_of% (@Move.mul_act)) ∧
    (type_of% (@Move.mul_fee)) ∧
    (type_of% (@Move.inv_fee)) ∧
    (type_of% (@Move.cancel)) ∧
    (type_of% (@Move.cancel')) ∧
    (type_of% (@AreaLE.hom)) ∧
    (type_of% (@gersten_bound)) ∧
    (type_of% (@moveDifference)) ∧
    (type_of% (@moveComm)) ∧
    (type_of% (@heisenberg_homological_floor)) ∧
    (type_of% (@bs12_two_adic_gersten_cochain)) ∧
    (type_of% (@bs12_homological_area_exact)) ∧
    (type_of% (@thetaOf)) ∧
    (type_of% (@tiOf)) ∧
    (type_of% (@hydraTheta_inverse)) ∧
    (type_of% (@hydra_theta_inv_exact_prefix)) ∧
    (type_of% (@hydra_bucket_disjoint)) ∧
    (type_of% (@hydra_subgroup_free_ping_pong)) ∧
    (type_of% (@hydra3_exact_recurrence)) ∧
    (type_of% (@hydraPath_length)) ∧
    (type_of% (@hydraPath_travel)) ∧
    (type_of% (@hydra_conjugate)) ∧
    (type_of% (@hydra3_identity)) ∧
    (type_of% (@dist_eval)) ∧
    (type_of% (@hydra_metric)) ∧
    (type_of% (@dist_lipschitz)) ∧
    (type_of% (@phiHa)) ∧
    (type_of% (@phiT)) ∧
    (type_of% (@phiS)) ∧
    (type_of% (@hydra_cells_bounded)) ∧
    (type_of% (@hydra_phi_target)) ∧
    (type_of% (@double_commutator_cochain_area_lb)) ∧
    (type_of% (@hydra3_slp_dehn_tower_lb_with_extensions)) ∧
    (type_of% (@gamma_subgroup_free)) ∧
    (type_of% (@hydra_proof_exists)) ∧
    (type_of% (@hydra_word_length)) ∧
    (type_of% (@SemanticHolonomyGraph.sound_spokes)) ∧
    (type_of% (@SemanticHolonomyGraph.sound_walk)) ∧
    (type_of% (@semantic_cone_sound_iff_flat)) ∧
    (type_of% (@twisted_c4_no_cone)) ∧
    (type_of% (@cup_square)) ∧
    (type_of% (@semantic_hypercube_cocycle_vanishes_on_comm)) ∧
    (type_of% (@cup_geo)) ∧
    (type_of% (@cup_triangle)) ∧
    (type_of% (@silent_count)) ∧
    (type_of% (@disjoint_pair_count)) ∧
    (type_of% (@semantic_disjoint_pairs)) ∧
    (type_of% (@semantic_hypercube_canonical_triangle_arf1_and_three_eighths)) ∧
    (type_of% (@cnot_row)) ∧
    (type_of% (@cnot_self)) ∧
    (type_of% (@cnot_steinberg_heisenberg_commutator)) ∧
    (type_of% (@toffoli_self)) ∧
    (type_of% (@toffoli_commutator_eq_cccx)) ∧
    (type_of% (@cnot1D_cutRank_potential_step_le_one)) ∧
    (type_of% (@cutRank_id)) ∧
    (type_of% (@cutRank_bound)) ∧
    (type_of% (@antiTriangular_det)) ∧
    (type_of% (@antiTriangular_cut)) ∧
    (type_of% (@antiTriangular_cutRank)) ∧
    (type_of% (@antiTriangular_cnot1D_lb_ge_half_sq)) ∧
    (type_of% (@mobiusKantor16_girth_eq_six)) ∧
    (type_of% (@encoded_triangle)) ∧
    (type_of% (@k4_fillable_single)) ∧
    (type_of% (@k4xk4_b1_congestion_eq_three_over_32)) :=
  ⟨@Run.weaken,
   @Run.join,
   @AreaLE.mono,
   @AreaLE.rel,
   @AreaLE.mul,
   @AreaLE.inv,
   @AreaLE.shift,
   @proofDag_vanKampen_area_le_two_pow_mulDepth,
   @retract_inl,
   @retract_def,
   @Has.mono,
   @slpDehn_ext_retraction_invariance,
   @retractProof_sound,
   @retractProof_size_le,
   @wordSize_retract,
   @dx_zero,
   @dx_next,
   @dx_add,
   @heisenberg_loop_log_slp_dehn,
   @proofDag_complete,
   @extension_proof_exists,
   @Move.one_act,
   @Move.one_fee,
   @Move.mul_act,
   @Move.mul_fee,
   @Move.inv_fee,
   @Move.cancel,
   @Move.cancel',
   @AreaLE.hom,
   @gersten_bound,
   @moveDifference,
   @moveComm,
   @heisenberg_homological_floor,
   @bs12_two_adic_gersten_cochain,
   @bs12_homological_area_exact,
   @thetaOf,
   @tiOf,
   @hydraTheta_inverse,
   @hydra_theta_inv_exact_prefix,
   @hydra_bucket_disjoint,
   @hydra_subgroup_free_ping_pong,
   @hydra3_exact_recurrence,
   @hydraPath_length,
   @hydraPath_travel,
   @hydra_conjugate,
   @hydra3_identity,
   @dist_eval,
   @hydra_metric,
   @dist_lipschitz,
   @phiHa,
   @phiT,
   @phiS,
   @hydra_cells_bounded,
   @hydra_phi_target,
   @double_commutator_cochain_area_lb,
   @hydra3_slp_dehn_tower_lb_with_extensions,
   @gamma_subgroup_free,
   @hydra_proof_exists,
   @hydra_word_length,
   @SemanticHolonomyGraph.sound_spokes,
   @SemanticHolonomyGraph.sound_walk,
   @semantic_cone_sound_iff_flat,
   @twisted_c4_no_cone,
   @cup_square,
   @semantic_hypercube_cocycle_vanishes_on_comm,
   @cup_geo,
   @cup_triangle,
   @silent_count,
   @disjoint_pair_count,
   @semantic_disjoint_pairs,
   @semantic_hypercube_canonical_triangle_arf1_and_three_eighths,
   @cnot_row,
   @cnot_self,
   @cnot_steinberg_heisenberg_commutator,
   @toffoli_self,
   @toffoli_commutator_eq_cccx,
   @cnot1D_cutRank_potential_step_le_one,
   @cutRank_id,
   @cutRank_bound,
   @antiTriangular_det,
   @antiTriangular_cut,
   @antiTriangular_cutRank,
   @antiTriangular_cnot1D_lb_ge_half_sq,
   @mobiusKantor16_girth_eq_six,
   @encoded_triangle,
   @k4_fillable_single,
   @k4xk4_b1_congestion_eq_three_over_32⟩

end RhoFloor.Track56
