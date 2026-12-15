module

public import RhoFloor.Frontier.Track86Applications
public import RhoFloor.Frontier.Track86Atlas
public import RhoFloor.Frontier.Track86Coupled
public import RhoFloor.Frontier.Track86Cycles
public import RhoFloor.Frontier.Track86Dual
public import RhoFloor.Frontier.Track86Edges
public import RhoFloor.Frontier.Track86Gates
public import RhoFloor.Frontier.Track86Goldreich
public import RhoFloor.Frontier.Track86Gram
public import RhoFloor.Frontier.Track86Ideals
public import RhoFloor.Frontier.Track86Limits
public import RhoFloor.Frontier.Track86NC
public import RhoFloor.Frontier.Track86Offsets
public import RhoFloor.Frontier.Track86Pairs
public import RhoFloor.Frontier.Track86Pass
public import RhoFloor.Frontier.Track86Plane
public import RhoFloor.Frontier.Track86Product
public import RhoFloor.Frontier.Track86Round
public import RhoFloor.Frontier.Track86SOS
public import RhoFloor.Frontier.Track86Schur
public import RhoFloor.Frontier.Track86Shared
public import RhoFloor.Frontier.Track86Triangle
public import RhoFloor.Frontier.Track86UVLaw
public import RhoFloor.Frontier.Track86Valiant

@[expose] public section
namespace RhoFloor.Track86

theorem track86_master_capstone :
    (type_of% @plane_intersection) ∧
    (type_of% @order_four_cover) ∧
    (type_of% @kernel_tests) ∧
    (type_of% @packed_mux) ∧
    (type_of% @packed_triangles) ∧
    (type_of% @planes_census) ∧
    (type_of% @plane_xor) ∧
    (type_of% @mux_table) ∧
    (type_of% @matched_bijection) ∧
    (type_of% @truth_tables) ∧
    (type_of% @ejection) ∧
    (type_of% @hard_substitution) ∧
    (type_of% @effective_size) ∧
    (type_of% @equal_rows) ∧
    (type_of% @kernel_projection) ∧
    (type_of% @pinned_rewire) ∧
    (type_of% @kernel_avoid) ∧
    (type_of% @coupled_avoid) ∧
    (type_of% @total_reward) ∧
    (type_of% @cycle_sweep) ∧
    (type_of% @odd_cycles) ∧
    (type_of% @cycle_constants) ∧
    (type_of% @restriction) ∧
    (type_of% @annihilate) ∧
    (type_of% @bipartite_barrier) ∧
    (type_of% @cross_rank) ∧
    (type_of% @cycle_major) ∧
    (type_of% @mux_identity) ∧
    (type_of% @odd_reward) ∧
    (type_of% @spin_norm) ∧
    (type_of% @edge_eval) ∧
    (type_of% @edge_valid) ∧
    (type_of% @spin_xor) ∧
    (type_of% @lift_norm) ∧
    (type_of% @pinned_signal) ∧
    (type_of% @signal3) ∧
    (type_of% @pure03fc) ∧
    (type_of% @pure01fe) ∧
    (type_of% @and4_pin) ∧
    (type_of% @and5_pin) ∧
    (type_of% @aik06) ∧
    (type_of% @Gold.goldreich_pd) ∧
    (type_of% @ldl_pd) ∧
    (type_of% @ldl_entry) ∧
    (type_of% @ldl_single) ∧
    (type_of% @full_quad) ∧
    (type_of% @full_xor) ∧
    (type_of% @localLift_eval) ∧
    (type_of% @scalar_schur) ∧
    (type_of% @constant_ceiling) ∧
    (type_of% @constant_equality) ∧
    (type_of% @greedy_tail) ∧
    (type_of% @bent_threshold) ∧
    (type_of% @entry_denominator) ∧
    (type_of% @sorted_cap) ∧
    (type_of% @greedy_cost) ∧
    (type_of% @all_nc03) ∧
    (type_of% @no_offset) ∧
    (type_of% @exact_seven) ∧
    (type_of% @pair_eval) ∧
    (type_of% @pair_major) ∧
    (type_of% @convex_pair) ∧
    (type_of% @signals) ∧
    (type_of% @covers3) ∧
    (type_of% @covers4) ∧
    (type_of% @covers_mix) ∧
    (type_of% @covers5) ∧
    (type_of% @covers6) ∧
    (type_of% @budget3) ∧
    (type_of% @sweep_bound) ∧
    (type_of% @aggregate_pass) ∧
    (type_of% @one_pass) ∧
    (type_of% @blocks) ∧
    (type_of% @stream_eq) ∧
    (type_of% @twin_cover) ∧
    (type_of% @twin_triples) ∧
    (type_of% @twin_bias) ∧
    (type_of% @plane_counts) ∧
    (type_of% @plane4) ∧
    (type_of% @factor) ∧
    (type_of% @chaos_pair) ∧
    (type_of% @moment_ldl) ∧
    (type_of% @rounded) ∧
    (type_of% @cubic_identity) ∧
    (type_of% @cubic_bound) ∧
    (type_of% @constant_greedy) ∧
    (type_of% @squareLift_eval) ∧
    (type_of% @squareLift_ldl) ∧
    (type_of% @extend_spins) ∧
    (type_of% @sos_barrier) ∧
    (type_of% @polarized) ∧
    (type_of% @schur_drop) ∧
    (type_of% @direct_drop) ∧
    (type_of% @shared_rates) ∧
    (type_of% @shared_cycles) ∧
    (type_of% @offset069f) ∧
    (type_of% @triangle_sum) ∧
    (type_of% @pair_rank) ∧
    (type_of% @triangle_signal) ∧
    (type_of% @triangles069f) ∧
    (type_of% @UV.prob_ok) ∧
    (type_of% @UV.leaves_exact) ∧
    (type_of% @UV.true_gram) ∧
    (type_of% @UV.pivot_floor) ∧
    (type_of% @UV.leaf_equations) ∧
    (type_of% @UV.node_equations) ∧
    (type_of% @UV.valiant_pd) :=
  ⟨@plane_intersection,
   @order_four_cover,
   @kernel_tests,
   @packed_mux,
   @packed_triangles,
   @planes_census,
   @plane_xor,
   @mux_table,
   @matched_bijection,
   @truth_tables,
   @ejection,
   @hard_substitution,
   @effective_size,
   @equal_rows,
   @kernel_projection,
   @pinned_rewire,
   @kernel_avoid,
   @coupled_avoid,
   @total_reward,
   @cycle_sweep,
   @odd_cycles,
   @cycle_constants,
   @restriction,
   @annihilate,
   @bipartite_barrier,
   @cross_rank,
   @cycle_major,
   @mux_identity,
   @odd_reward,
   @spin_norm,
   @edge_eval,
   @edge_valid,
   @spin_xor,
   @lift_norm,
   @pinned_signal,
   @signal3,
   @pure03fc,
   @pure01fe,
   @and4_pin,
   @and5_pin,
   @aik06,
   @Gold.goldreich_pd,
   @ldl_pd,
   @ldl_entry,
   @ldl_single,
   @full_quad,
   @full_xor,
   @localLift_eval,
   @scalar_schur,
   @constant_ceiling,
   @constant_equality,
   @greedy_tail,
   @bent_threshold,
   @entry_denominator,
   @sorted_cap,
   @greedy_cost,
   @all_nc03,
   @no_offset,
   @exact_seven,
   @pair_eval,
   @pair_major,
   @convex_pair,
   @signals,
   @covers3,
   @covers4,
   @covers_mix,
   @covers5,
   @covers6,
   @budget3,
   @sweep_bound,
   @aggregate_pass,
   @one_pass,
   @blocks,
   @stream_eq,
   @twin_cover,
   @twin_triples,
   @twin_bias,
   @plane_counts,
   @plane4,
   @factor,
   @chaos_pair,
   @moment_ldl,
   @rounded,
   @cubic_identity,
   @cubic_bound,
   @constant_greedy,
   @squareLift_eval,
   @squareLift_ldl,
   @extend_spins,
   @sos_barrier,
   @polarized,
   @schur_drop,
   @direct_drop,
   @shared_rates,
   @shared_cycles,
   @offset069f,
   @triangle_sum,
   @pair_rank,
   @triangle_signal,
   @triangles069f,
   @UV.prob_ok,
   @UV.leaves_exact,
   @UV.true_gram,
   @UV.pivot_floor,
   @UV.leaf_equations,
   @UV.node_equations,
   @UV.valiant_pd⟩

end RhoFloor.Track86
