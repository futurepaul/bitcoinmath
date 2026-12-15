module

public import RhoFloor.Frontier.Track92Binary
public import RhoFloor.Frontier.Track92Boards
public import RhoFloor.Frontier.Track92Cages
public import RhoFloor.Frontier.Track92Causal
public import RhoFloor.Frontier.Track92Characteristic
public import RhoFloor.Frontier.Track92Geometry
public import RhoFloor.Frontier.Track92Heawood
public import RhoFloor.Frontier.Track92History
public import RhoFloor.Frontier.Track92Incidence
public import RhoFloor.Frontier.Track92Linear
public import RhoFloor.Frontier.Track92Masks
public import RhoFloor.Frontier.Track92Ordinary
public import RhoFloor.Frontier.Track92Packing
public import RhoFloor.Frontier.Track92Pad
public import RhoFloor.Frontier.Track92Pairs
public import RhoFloor.Frontier.Track92Point
public import RhoFloor.Frontier.Track92Quartets
public import RhoFloor.Frontier.Track92Rank
public import RhoFloor.Frontier.Track92Reduce
public import RhoFloor.Frontier.Track92Residual
public import RhoFloor.Frontier.Track92Scalar
public import RhoFloor.Frontier.Track92Spaces
public import RhoFloor.Frontier.Track92Symmetry
public import RhoFloor.Frontier.Track92Tutte
public import RhoFloor.Frontier.Track92Twist
public import RhoFloor.Frontier.Track92Views

@[expose] public section
namespace RhoFloor.Track92

/-- Every public component with its original quantifiers. -/
theorem track92_master_capstone :
    (type_of% @six_spans) ∧
    (type_of% @vector_capacity) ∧
    (type_of% @component_sum) ∧
    (type_of% @two_shores) ∧
    (type_of% @heawood_shannon) ∧
    (type_of% @tutte_shannon) ∧
    (type_of% @biclique_shannon) ∧
    (type_of% @heawood_linear) ∧
    (type_of% @tutte_linear) ∧
    (type_of% @biclique_linear) ∧
    (type_of% @collect_poly) ∧
    (type_of% @binary_account) ∧
    (type_of% @partition_account) ∧
    (type_of% @causal_history) ∧
    (type_of% @nonfano_intersection) ∧
    (type_of% @nonfano_kernel) ∧
    (type_of% @nonfano_bound) ∧
    (type_of% @fano_intersection) ∧
    (type_of% @pure_intersection) ∧
    (type_of% @doubled) ∧
    (type_of% @fano_bound) ∧
    (type_of% @common_field) ∧
    (type_of% @heawood_geometry) ∧
    (type_of% @automorphisms) ∧
    (type_of% @orbit_partition) ∧
    (type_of% @heawood_integer) ∧
    (type_of% @heawood_ceiling) ∧
    (type_of% @heawood_rate) ∧
    (type_of% @Poly.merge) ∧
    (type_of% @Poly.weaken) ∧
    (type_of% @Poly.attach) ∧
    (type_of% @Poly.batch) ∧
    (type_of% @cut_recovery) ∧
    (type_of% @component_split) ∧
    (type_of% @replay) ∧
    (type_of% @incidence_geometry) ∧
    (type_of% @special_quartets) ∧
    (type_of% @endpoint_choices) ∧
    (type_of% @trace_reduction) ∧
    (type_of% @linear_routing) ∧
    (type_of% @bag_join) ∧
    (type_of% @bag_le) ∧
    (type_of% @mask_mono) ∧
    (type_of% @cost_weaken) ∧
    (type_of% @cost_antitone) ∧
    (type_of% @cost_two) ∧
    (type_of% @cost_three) ∧
    (type_of% @cost_four) ∧
    (type_of% @pure_count) ∧
    (type_of% @cut_price) ∧
    (type_of% @island_replay) ∧
    (type_of% @stars_total) ∧
    (type_of% @word_price) ∧
    (type_of% @pack_f) ∧
    (type_of% @pack_n) ∧
    (type_of% @exact_length) ∧
    (type_of% @packing_size) ∧
    (type_of% @packing) ∧
    (type_of% @nonlinear_capacity) ∧
    (type_of% @eleven_prime) ∧
    (type_of% @pad_adjacent) ∧
    (type_of% @distinct_columns) ∧
    (type_of% @window_rank) ∧
    (type_of% @window_shift) ∧
    (type_of% @window_marginals) ∧
    (type_of% @pad_loop) ∧
    (type_of% @global_pad) ∧
    (type_of% @double_cover) ∧
    (type_of% @member_bounds) ∧
    (type_of% @pair_bounds) ∧
    (type_of% @pair_floor) ∧
    (type_of% @star_charge) ∧
    (type_of% @both_stars) ∧
    (type_of% @point_keys) ∧
    (type_of% @overlap_gap) ∧
    (type_of% @ingleton_gap) ∧
    (type_of% @singleton_gap) ∧
    (type_of% @overlap_law) ∧
    (type_of% @overlap_exclusion) ∧
    (type_of% @singleton_exclusion) ∧
    (type_of% @board_replay) ∧
    (type_of% @silence) ∧
    (type_of% @score_poly) ∧
    (type_of% @routing_history) ∧
    (type_of% @linear_history) ∧
    (type_of% @emptyX) ∧
    (type_of% @endpoint) ∧
    (type_of% @view_residual) ∧
    (type_of% @seen_union) ∧
    (type_of% @common_named) ∧
    (type_of% @cmi_nonneg) ∧
    (type_of% @adaptive_decoder) ∧
    (type_of% @rank_poly) ∧
    (type_of% @scalar_poly) ∧
    (type_of% @scalar_sides) ∧
    (type_of% @scalar_network) ∧
    (type_of% @universal_rows) ∧
    (type_of% @scalar_separation) ∧
    (type_of% @axes) ∧
    (type_of% @omit_c) ∧
    (type_of% @omit_b) ∧
    (type_of% @omit_a) ∧
    (type_of% @decode_dimension) ∧
    (type_of% @middle_size) ∧
    (type_of% @restrictions) ∧
    (type_of% @transport) ∧
    (type_of% @symmetrize) ∧
    (type_of% @quartet_estimates) ∧
    (type_of% @tutte_first) ∧
    (type_of% @ledger_flat) ∧
    (type_of% @triple_lower) ∧
    (type_of% @tutte_ceiling) ∧
    (type_of% @tutte_rate) ∧
    (type_of% @route_geometry) ∧
    (type_of% @local_lifts) ∧
    (type_of% @rescale_hop) ∧
    (type_of% @scalar_profile) ∧
    (type_of% @no_return) ∧
    (type_of% @order_cycle) ∧
    (type_of% @split_views) ∧
    (type_of% @no_inside) ∧
    (type_of% @drop_island) ∧
    (type_of% @partition_price) ∧
    (type_of% @orbit_step) :=
  ⟨@six_spans,
   @vector_capacity,
   @component_sum,
   @two_shores,
   @heawood_shannon,
   @tutte_shannon,
   @biclique_shannon,
   @heawood_linear,
   @tutte_linear,
   @biclique_linear,
   @collect_poly,
   @binary_account,
   @partition_account,
   @causal_history,
   @nonfano_intersection,
   @nonfano_kernel,
   @nonfano_bound,
   @fano_intersection,
   @pure_intersection,
   @doubled,
   @fano_bound,
   @common_field,
   @heawood_geometry,
   @automorphisms,
   @orbit_partition,
   @heawood_integer,
   @heawood_ceiling,
   @heawood_rate,
   @Poly.merge,
   @Poly.weaken,
   @Poly.attach,
   @Poly.batch,
   @cut_recovery,
   @component_split,
   @replay,
   @incidence_geometry,
   @special_quartets,
   @endpoint_choices,
   @trace_reduction,
   @linear_routing,
   @bag_join,
   @bag_le,
   @mask_mono,
   @cost_weaken,
   @cost_antitone,
   @cost_two,
   @cost_three,
   @cost_four,
   @pure_count,
   @cut_price,
   @island_replay,
   @stars_total,
   @word_price,
   @pack_f,
   @pack_n,
   @exact_length,
   @packing_size,
   @packing,
   @nonlinear_capacity,
   @eleven_prime,
   @pad_adjacent,
   @distinct_columns,
   @window_rank,
   @window_shift,
   @window_marginals,
   @pad_loop,
   @global_pad,
   @double_cover,
   @member_bounds,
   @pair_bounds,
   @pair_floor,
   @star_charge,
   @both_stars,
   @point_keys,
   @overlap_gap,
   @ingleton_gap,
   @singleton_gap,
   @overlap_law,
   @overlap_exclusion,
   @singleton_exclusion,
   @board_replay,
   @silence,
   @score_poly,
   @routing_history,
   @linear_history,
   @emptyX,
   @endpoint,
   @view_residual,
   @seen_union,
   @common_named,
   @cmi_nonneg,
   @adaptive_decoder,
   @rank_poly,
   @scalar_poly,
   @scalar_sides,
   @scalar_network,
   @universal_rows,
   @scalar_separation,
   @axes,
   @omit_c,
   @omit_b,
   @omit_a,
   @decode_dimension,
   @middle_size,
   @restrictions,
   @transport,
   @symmetrize,
   @quartet_estimates,
   @tutte_first,
   @ledger_flat,
   @triple_lower,
   @tutte_ceiling,
   @tutte_rate,
   @route_geometry,
   @local_lifts,
   @rescale_hop,
   @scalar_profile,
   @no_return,
   @order_cycle,
   @split_views,
   @no_inside,
   @drop_island,
   @partition_price,
   @orbit_step⟩

end RhoFloor.Track92
