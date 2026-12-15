module

public import RhoFloor.Frontier.Track71AFKL
public import RhoFloor.Frontier.Track71Forwarding
public import RhoFloor.Frontier.Track71Fiedler
public import RhoFloor.Frontier.Track71Vamos
public import RhoFloor.Frontier.Track71Farkas
public import RhoFloor.Frontier.Track71Cancellation

@[expose] public section

namespace RhoFloor.Track71

/-- The network, information, finite search, sign and cancellation results
with their hypotheses preserved. Each group corresponds to one module. -/
theorem track71_master_capstone :
    ((type_of% @handshaking) ∧
     (type_of% @mem_edges) ∧
     (type_of% @mem_neighbors) ∧
     (type_of% @ball_step) ∧
     (type_of% @ball_move) ∧
     (type_of% @walk_mem_ball) ∧
     (type_of% @ball_to_walk) ∧
     (type_of% @shell_prev) ∧
     (type_of% @shell_bound) ∧
     (type_of% @ball_shell_card) ∧
     (type_of% @moore_ball_bound) ∧
     (type_of% @moore_four) ∧
     (type_of% @moore_three)) ∧
    ((type_of% @clipped_exists) ∧
     (type_of% @clippedDist_le) ∧
     (type_of% @clippedDist_far) ∧
     (type_of% @row_distance) ∧
     (type_of% @cyclic_shift_averaging) ∧
     (type_of% @count_traversals) ∧
     (type_of% @routes_distance) ∧
     (type_of% @flow_metric_bound) ∧
     (type_of% @flow_capacity)) ∧
    ((type_of% @BoolCircuit.computesShift_outWire_injective) ∧
     (type_of% @BoolCircuit.parent_spec) ∧
     (type_of% @BoolCircuit.parent_injective) ∧
     (type_of% @BoolCircuit.parent_time) ∧
     (type_of% @BoolCircuit.target_time) ∧
     (type_of% @BoolCircuit.link_time) ∧
     (type_of% @BoolCircuit.balanced_edges) ∧
     (type_of% @BoolCircuit.out_unique) ∧
     (type_of% @BoolCircuit.balanced_degree)) ∧
    ((type_of% @BoolCircuit.balanced_bounds) ∧
     (type_of% @afkl_strong) ∧
     (type_of% @afkl_shift_circuit_lower_bound) ∧
     (type_of% @afkl_shift_circuit_omega_n_log_n)) ∧
    ((type_of% @butterfly_recover) ∧
     (type_of% @butterfly_directed_unique) ∧
     (type_of% @butterfly_directed_optimum) ∧
     (type_of% @butterfly_crosses) ∧
     (type_of% @butterfly_cut_load) ∧
     (type_of% @butterfly_optimum)) ∧
    ((type_of% @fiber_total) ∧
     (type_of% @broadcast_lower) ∧
     (type_of% @directional_lower) ∧
     (type_of% @bipartite_shannon)) ∧
    ((type_of% @BiInstance.upper) ∧
     (type_of% @BiInstance.edge_count) ∧
     (type_of% @BiInstance.routing_upper) ∧
     (type_of% @k23_census) ∧
     (type_of% @k33minus_census) ∧
     (type_of% @k33_census) ∧
     (type_of% @bipartite_counts) ∧
     (type_of% @k23_li_li) ∧
     (type_of% @k23_routing_optimum) ∧
     (type_of% @k33minus_li_li) ∧
     (type_of% @k33minus_routing_optimum) ∧
     (type_of% @k33_li_li) ∧
     (type_of% @k33_routing_optimum)) ∧
    ((type_of% @BiInstance.forwarding_code) ∧
     (type_of% @k23_shannon_attains) ∧
     (type_of% @k33minus_shannon_attains) ∧
     (type_of% @k33_shannon_attains)) ∧
    ((type_of% @ind_sum) ∧
     (type_of% @centeredInd_sum_zero) ∧
     (type_of% @centeredInd_norm_sq) ∧
     (type_of% @laplacianQuad_centeredInd) ∧
     (type_of% @fiedler_cut_lower_bound) ∧
     (type_of% @fiedler_flow_cut_ratio_ge)) ∧
    ((type_of% @vamos_shannon_upper) ∧
     (type_of% @vamos_zy_upper) ∧
     (type_of% @vamos_ingleton_upper) ∧
     (type_of% @vamos_shannon_attains) ∧
     (type_of% @vamos_violations) ∧
     (type_of% @vamos_zy_attains) ∧
     (type_of% @vamos_ingleton_attains) ∧
     (type_of% @vamos_strict) ∧
     (type_of% @vamos_optima)) ∧
    ((type_of% @rwphp_of_pwpp) ∧
     (type_of% @pwpp_total) ∧
     (type_of% @rwphp_total) ∧
     (type_of% @ppp_total) ∧
     (type_of% @pwpp_of_ppp) ∧
     (type_of% @rwphp_from_ppp) ∧
     (type_of% @empty_iff_rwphp_with_oracle) ∧
     (type_of% @truth_masks) ∧
     (type_of% @agl_affine) ∧
     (type_of% @agl_collapse) ∧
     (type_of% @lin_cnf_1ee1) ∧
     (type_of% @lin_cnf_1be4)) ∧
    ((type_of% @dual_1ee1) ∧
     (type_of% @dual_1be4) ∧
     (type_of% @farkas_orthogonal) ∧
     (type_of% @orthogonal_1ee1) ∧
     (type_of% @orthogonal_1be4) ∧
     (type_of% @dual_excludes) ∧
     (type_of% @no_deg2_sign_rep_1ee1) ∧
     (type_of% @no_deg2_sign_rep_1be4) ∧
     (type_of% @ptf_6aaa) ∧
     (type_of% @ptf_0359) ∧
     (type_of% @ptf_sign)) ∧
    ((type_of% @MV.verts_cons) ∧
     (type_of% @MV.verts_pack) ∧
     (type_of% @MV.head_mem) ∧
     (type_of% @MV.rooted_min) ∧
     (type_of% @MV.valid_cons) ∧
     (type_of% @MV.clean_heads) ∧
     (type_of% @MV.valid_pack) ∧
     (type_of% @MV.min_decomp) ∧
     (type_of% @MV.pack_unique) ∧
     (type_of% @MV.rotate_to) ∧
     (type_of% @MV.rotate_unique) ∧
     (type_of% @MV.canonical_cycle) ∧
     (type_of% @MV.canonical_unique)) ∧
    ((type_of% @MV.first_hit) ∧
     (type_of% @MV.hit_prefix) ∧
     (type_of% @MV.hit_unique) ∧
     (type_of% @MV.first_occurrence) ∧
     (type_of% @MV.Pivot.cycle_eq) ∧
     (type_of% @MV.Pivot.before) ∧
     (type_of% @MV.Pivot.away) ∧
     (type_of% @MV.Pivot.long_hit) ∧
     (type_of% @MV.Pivot.short_hit) ∧
     (type_of% @MV.Pivot.visits_eq) ∧
     (type_of% @MV.Pivot.bad) ∧
     (type_of% @MV.Pivot.long_injective) ∧
     (type_of% @MV.Pivot.short_injective) ∧
     (type_of% @MV.Pivot.incompatible)) ∧
    ((type_of% @MV.switch_exists) ∧
     (type_of% @MV.Switch.symm) ∧
     (type_of% @MV.Switch.unique) ∧
     (type_of% @MV.Switch.visits) ∧
     (type_of% @MV.Switch.clean) ∧
     (type_of% @MV.Switch.bad) ∧
     (type_of% @MV.Switch.valid) ∧
     (type_of% @MV.exchange_exists) ∧
     (type_of% @MV.Exchange.verts_eq) ∧
     (type_of% @MV.Exchange.symm) ∧
     (type_of% @MV.Exchange.bad) ∧
     (type_of% @MV.Exchange.valid) ∧
     (type_of% @MV.Exchange.unpack) ∧
     (type_of% @MV.Exchange.unique) ∧
     (type_of% @MV.Exchange.count)) ∧
    ((type_of% @MV.trail_append) ∧
     (type_of% @MV.loop_rotate) ∧
     (type_of% @MV.Pivot.arcs_eq) ∧
     (type_of% @MV.Exchange.arcs_eq) ∧
     (type_of% @clow_tail_bound) ∧
     (type_of% @partner_exists) ∧
     (type_of% @mv_exchange) ∧
     (type_of% @mvInvolution_preserves_noncover) ∧
     (type_of% @mvInvolution_involutive) ∧
     (type_of% @mvInvolution_weight_eq) ∧
     (type_of% @mvInvolution_sign_neg)) ∧
    ((type_of% @sum_cancel_of_sign_reversing_involution) ∧
     (type_of% @cycleCover_all) ∧
     (type_of% @mem_nonCovers) ∧
     (type_of% @mv_fixed_free) ∧
     (type_of% @mv_noncover_sum_zero) ∧
     (type_of% @clow_partition) ∧
     (type_of% @mv_cover_reduction) ∧
     (type_of% @clowWeight_nonneg) ∧
     (type_of% @perm_le_clowPerm) ∧
     (type_of% @noncover_min_size) ∧
     (type_of% @noncovers_iff) ∧
     (type_of% @perm_strict_ones)) :=
  ⟨⟨@handshaking,
    @mem_edges,
    @mem_neighbors,
    @ball_step,
    @ball_move,
    @walk_mem_ball,
    @ball_to_walk,
    @shell_prev,
    @shell_bound,
    @ball_shell_card,
    @moore_ball_bound,
    @moore_four,
    @moore_three⟩,
   ⟨@clipped_exists,
    @clippedDist_le,
    @clippedDist_far,
    @row_distance,
    @cyclic_shift_averaging,
    @count_traversals,
    @routes_distance,
    @flow_metric_bound,
    @flow_capacity⟩,
   ⟨@BoolCircuit.computesShift_outWire_injective,
    @BoolCircuit.parent_spec,
    @BoolCircuit.parent_injective,
    @BoolCircuit.parent_time,
    @BoolCircuit.target_time,
    @BoolCircuit.link_time,
    @BoolCircuit.balanced_edges,
    @BoolCircuit.out_unique,
    @BoolCircuit.balanced_degree⟩,
   ⟨@BoolCircuit.balanced_bounds,
    @afkl_strong,
    @afkl_shift_circuit_lower_bound,
    @afkl_shift_circuit_omega_n_log_n⟩,
   ⟨@butterfly_recover,
    @butterfly_directed_unique,
    @butterfly_directed_optimum,
    @butterfly_crosses,
    @butterfly_cut_load,
    @butterfly_optimum⟩,
   ⟨@fiber_total,
    @broadcast_lower,
    @directional_lower,
    @bipartite_shannon⟩,
   ⟨@BiInstance.upper,
    @BiInstance.edge_count,
    @BiInstance.routing_upper,
    @k23_census,
    @k33minus_census,
    @k33_census,
    @bipartite_counts,
    @k23_li_li,
    @k23_routing_optimum,
    @k33minus_li_li,
    @k33minus_routing_optimum,
    @k33_li_li,
    @k33_routing_optimum⟩,
   ⟨@BiInstance.forwarding_code,
    @k23_shannon_attains,
    @k33minus_shannon_attains,
    @k33_shannon_attains⟩,
   ⟨@ind_sum,
    @centeredInd_sum_zero,
    @centeredInd_norm_sq,
    @laplacianQuad_centeredInd,
    @fiedler_cut_lower_bound,
    @fiedler_flow_cut_ratio_ge⟩,
   ⟨@vamos_shannon_upper,
    @vamos_zy_upper,
    @vamos_ingleton_upper,
    @vamos_shannon_attains,
    @vamos_violations,
    @vamos_zy_attains,
    @vamos_ingleton_attains,
    @vamos_strict,
    @vamos_optima⟩,
   ⟨@rwphp_of_pwpp,
    @pwpp_total,
    @rwphp_total,
    @ppp_total,
    @pwpp_of_ppp,
    @rwphp_from_ppp,
    @empty_iff_rwphp_with_oracle,
    @truth_masks,
    @agl_affine,
    @agl_collapse,
    @lin_cnf_1ee1,
    @lin_cnf_1be4⟩,
   ⟨@dual_1ee1,
    @dual_1be4,
    @farkas_orthogonal,
    @orthogonal_1ee1,
    @orthogonal_1be4,
    @dual_excludes,
    @no_deg2_sign_rep_1ee1,
    @no_deg2_sign_rep_1be4,
    @ptf_6aaa,
    @ptf_0359,
    @ptf_sign⟩,
   ⟨@MV.verts_cons,
    @MV.verts_pack,
    @MV.head_mem,
    @MV.rooted_min,
    @MV.valid_cons,
    @MV.clean_heads,
    @MV.valid_pack,
    @MV.min_decomp,
    @MV.pack_unique,
    @MV.rotate_to,
    @MV.rotate_unique,
    @MV.canonical_cycle,
    @MV.canonical_unique⟩,
   ⟨@MV.first_hit,
    @MV.hit_prefix,
    @MV.hit_unique,
    @MV.first_occurrence,
    @MV.Pivot.cycle_eq,
    @MV.Pivot.before,
    @MV.Pivot.away,
    @MV.Pivot.long_hit,
    @MV.Pivot.short_hit,
    @MV.Pivot.visits_eq,
    @MV.Pivot.bad,
    @MV.Pivot.long_injective,
    @MV.Pivot.short_injective,
    @MV.Pivot.incompatible⟩,
   ⟨@MV.switch_exists,
    @MV.Switch.symm,
    @MV.Switch.unique,
    @MV.Switch.visits,
    @MV.Switch.clean,
    @MV.Switch.bad,
    @MV.Switch.valid,
    @MV.exchange_exists,
    @MV.Exchange.verts_eq,
    @MV.Exchange.symm,
    @MV.Exchange.bad,
    @MV.Exchange.valid,
    @MV.Exchange.unpack,
    @MV.Exchange.unique,
    @MV.Exchange.count⟩,
   ⟨@MV.trail_append,
    @MV.loop_rotate,
    @MV.Pivot.arcs_eq,
    @MV.Exchange.arcs_eq,
    @clow_tail_bound,
    @partner_exists,
    @mv_exchange,
    @mvInvolution_preserves_noncover,
    @mvInvolution_involutive,
    @mvInvolution_weight_eq,
    @mvInvolution_sign_neg⟩,
   ⟨@sum_cancel_of_sign_reversing_involution,
    @cycleCover_all,
    @mem_nonCovers,
    @mv_fixed_free,
    @mv_noncover_sum_zero,
    @clow_partition,
    @mv_cover_reduction,
    @clowWeight_nonneg,
    @perm_le_clowPerm,
    @noncover_min_size,
    @noncovers_iff,
    @perm_strict_ones⟩⟩

end RhoFloor.Track71
