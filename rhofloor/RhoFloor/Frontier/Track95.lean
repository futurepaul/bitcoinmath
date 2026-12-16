module

public import RhoFloor.Frontier.Track95Addition
public import RhoFloor.Frontier.Track95Boundary
public import RhoFloor.Frontier.Track95Bucket
public import RhoFloor.Frontier.Track95Capacity
public import RhoFloor.Frontier.Track95Choice
public import RhoFloor.Frontier.Track95Circuit
public import RhoFloor.Frontier.Track95Coefficient
public import RhoFloor.Frontier.Track95Compiler
public import RhoFloor.Frontier.Track95Counts
public import RhoFloor.Frontier.Track95Cover
public import RhoFloor.Frontier.Track95Distance
public import RhoFloor.Frontier.Track95Embedding
public import RhoFloor.Frontier.Track95Exponents
public import RhoFloor.Frontier.Track95Heap
public import RhoFloor.Frontier.Track95Influence
public import RhoFloor.Frontier.Track95Moments
public import RhoFloor.Frontier.Track95Penalty
public import RhoFloor.Frontier.Track95Phase
public import RhoFloor.Frontier.Track95Pivots
public import RhoFloor.Frontier.Track95Route
public import RhoFloor.Frontier.Track95Slices
public import RhoFloor.Frontier.Track95Solver
public import RhoFloor.Frontier.Track95Threshold
public import RhoFloor.Frontier.Track95Translate
public import RhoFloor.Frontier.Track95Vector
public import RhoFloor.Frontier.Track95Walk

@[expose] public section
namespace RhoFloor.Track95

/-- Component types and witnesses, ordered by module and source position. -/
theorem track95_master_capstone :
    (type_of% @ripple_chain) ∧
    (type_of% @ripple_eval) ∧
    (type_of% @addition_optimal) ∧
    (type_of% @boundary_step) ∧
    (type_of% @boundary_expansion) ∧
    (type_of% @character_prod) ∧
    (type_of% @arbitrary_phase) ∧
    (type_of% @bucket_exact) ∧
    (type_of% @bucket_mod) ∧
    (type_of% @bucket_bound) ∧
    (type_of% @centered_unique) ∧
    (type_of% @clause_capacity) ∧
    (type_of% @three_capacity) ∧
    (type_of% @degree_floor) ∧
    (type_of% @xor_capacity) ∧
    (type_of% @carry_bit) ∧
    (type_of% @addition_minimum) ∧
    (type_of% @picnic_bills) ∧
    (type_of% @primitive_bills) ∧
    (type_of% @potential_start) ∧
    (type_of% @condition_step) ∧
    (type_of% @rank_cap) ∧
    (type_of% @below_half) ∧
    (type_of% @williams_transfer) ∧
    (type_of% @raw_blend) ∧
    (type_of% @factor_permutation) ∧
    (type_of% @full_coefficient) ∧
    (type_of% @suffix_filling) ∧
    (type_of% @route_sound) ∧
    (type_of% @branch_average) ∧
    (type_of% @paid_pair) ∧
    (type_of% @clause_compiled) ∧
    (type_of% @clause_mass) ∧
    (type_of% @score_gap) ∧
    (type_of% @seed_lower) ∧
    (type_of% @seed_zero) ∧
    (type_of% @compiled_average) ∧
    (type_of% @honest_pair) ∧
    (type_of% @cover_event) ∧
    (type_of% @fixed_cover) ∧
    (type_of% @all_cuts) ∧
    (type_of% @mixed_count) ∧
    (type_of% @marginal) ∧
    (type_of% @alteration_mean) ∧
    (type_of% @hitting_set) ∧
    (type_of% @grouped_parity) ∧
    (type_of% @density_certificate) ∧
    (type_of% @retained_cost) ∧
    (type_of% @limiting_curve) ∧
    (type_of% @support_bound) ∧
    (type_of% @difference_cost) ∧
    (type_of% @heap_obstruction) ∧
    (type_of% @multi_succ) ∧
    (type_of% @multi_zero) ∧
    (type_of% @quadratic_distance) ∧
    (type_of% @direct_distance) ∧
    (type_of% @parity_bias) ∧
    (type_of% @additive_embedding) ∧
    (type_of% @compiler_bill) ∧
    (type_of% @binomial_bill) ∧
    (type_of% @weighted_masks) ∧
    (type_of% @balanced_bound) ∧
    (type_of% @unequal_masks) ∧
    (type_of% @unequal_bound) ∧
    (type_of% @rectangle_slack) ∧
    (type_of% @raw_index) ∧
    (type_of% @heap_equation) ∧
    (type_of% @heap_injective) ∧
    (type_of% @heap_inverse) ∧
    (type_of% @heap_quarter) ∧
    (type_of% @self_below) ∧
    (type_of% @below_trans) ∧
    (type_of% @below_le) ∧
    (type_of% @below_child) ∧
    (type_of% @left_below) ∧
    (type_of% @right_below) ∧
    (type_of% @disjoint_child) ∧
    (type_of% @below_root) ∧
    (type_of% @oriented) ∧
    (type_of% @single_copy) ∧
    (type_of% @shift_query) ∧
    (type_of% @shared_prefix) ∧
    (type_of% @expected_budget) ∧
    (type_of% @error_budget) ∧
    (type_of% @decision_gap) ∧
    (type_of% @word_transfer) ∧
    (type_of% @padding_clock) ∧
    (type_of% @pairing_count) ∧
    (type_of% @mask_moment) ∧
    (type_of% @heavy_tail) ∧
    (type_of% @powering_tail) ∧
    (type_of% @reference_domination) ∧
    (type_of% @walk_domination) ∧
    (type_of% @honest_walk) ∧
    (type_of% @decoder_gap) ∧
    (type_of% @doubled_penalty) ∧
    (type_of% @unary_difference) ∧
    (type_of% @fourth_criterion) ∧
    (type_of% @raw_add) ∧
    (type_of% @pivot_count) ∧
    (type_of% @pivot_selection) ∧
    (type_of% @permutation_route) ∧
    (type_of% @signed_projection_route) ∧
    (type_of% @conditional_shift) ∧
    (type_of% @common_shift) ∧
    (type_of% @flat_character) ∧
    (type_of% @key_rectangles) ∧
    (type_of% @key_size) ∧
    (type_of% @tile) ∧
    (type_of% @sparse_correction) ∧
    (type_of% @affine_input) ∧
    (type_of% @share_translation) ∧
    (type_of% @estimator_clock) ∧
    (type_of% @influence_exclusion) ∧
    (type_of% @zero_word_rejection) ∧
    (type_of% @finite_nonvacuity) ∧
    (type_of% @earlier) ∧
    (type_of% @heap_circuit) ∧
    (type_of% @half_threshold) ∧
    (type_of% @raw_cover) ∧
    (type_of% @leaf_certificate) ∧
    (type_of% @square_root_row) ∧
    (type_of% @random_leaves) ∧
    (type_of% @delta_equation) ∧
    (type_of% @subtree_local) ∧
    (type_of% @toggle_node) ∧
    (type_of% @toggle_outside) ∧
    (type_of% @boundary_flip) ∧
    (type_of% @top_add) ∧
    (type_of% @top_const) ∧
    (type_of% @top_product) ∧
    (type_of% @vector_span) ∧
    (type_of% @polar_surjective) ∧
    (type_of% @pair_minimum) ∧
    (type_of% @goldreich) ∧
    (type_of% @lowmc_minimum) ∧
    (type_of% @odd_cube) ∧
    (type_of% @mimc_minimum) ∧
    (type_of% @walk_append) ∧
    (type_of% @cube_walk) ∧
    (type_of% @tagged_walk) :=
  ⟨@ripple_chain,
   @ripple_eval,
   @addition_optimal,
   @boundary_step,
   @boundary_expansion,
   @character_prod,
   @arbitrary_phase,
   @bucket_exact,
   @bucket_mod,
   @bucket_bound,
   @centered_unique,
   @clause_capacity,
   @three_capacity,
   @degree_floor,
   @xor_capacity,
   @carry_bit,
   @addition_minimum,
   @picnic_bills,
   @primitive_bills,
   @potential_start,
   @condition_step,
   @rank_cap,
   @below_half,
   @williams_transfer,
   @raw_blend,
   @factor_permutation,
   @full_coefficient,
   @suffix_filling,
   @route_sound,
   @branch_average,
   @paid_pair,
   @clause_compiled,
   @clause_mass,
   @score_gap,
   @seed_lower,
   @seed_zero,
   @compiled_average,
   @honest_pair,
   @cover_event,
   @fixed_cover,
   @all_cuts,
   @mixed_count,
   @marginal,
   @alteration_mean,
   @hitting_set,
   @grouped_parity,
   @density_certificate,
   @retained_cost,
   @limiting_curve,
   @support_bound,
   @difference_cost,
   @heap_obstruction,
   @multi_succ,
   @multi_zero,
   @quadratic_distance,
   @direct_distance,
   @parity_bias,
   @additive_embedding,
   @compiler_bill,
   @binomial_bill,
   @weighted_masks,
   @balanced_bound,
   @unequal_masks,
   @unequal_bound,
   @rectangle_slack,
   @raw_index,
   @heap_equation,
   @heap_injective,
   @heap_inverse,
   @heap_quarter,
   @self_below,
   @below_trans,
   @below_le,
   @below_child,
   @left_below,
   @right_below,
   @disjoint_child,
   @below_root,
   @oriented,
   @single_copy,
   @shift_query,
   @shared_prefix,
   @expected_budget,
   @error_budget,
   @decision_gap,
   @word_transfer,
   @padding_clock,
   @pairing_count,
   @mask_moment,
   @heavy_tail,
   @powering_tail,
   @reference_domination,
   @walk_domination,
   @honest_walk,
   @decoder_gap,
   @doubled_penalty,
   @unary_difference,
   @fourth_criterion,
   @raw_add,
   @pivot_count,
   @pivot_selection,
   @permutation_route,
   @signed_projection_route,
   @conditional_shift,
   @common_shift,
   @flat_character,
   @key_rectangles,
   @key_size,
   @tile,
   @sparse_correction,
   @affine_input,
   @share_translation,
   @estimator_clock,
   @influence_exclusion,
   @zero_word_rejection,
   @finite_nonvacuity,
   @earlier,
   @heap_circuit,
   @half_threshold,
   @raw_cover,
   @leaf_certificate,
   @square_root_row,
   @random_leaves,
   @delta_equation,
   @subtree_local,
   @toggle_node,
   @toggle_outside,
   @boundary_flip,
   @top_add,
   @top_const,
   @top_product,
   @vector_span,
   @polar_surjective,
   @pair_minimum,
   @goldreich,
   @lowmc_minimum,
   @odd_cube,
   @mimc_minimum,
   @walk_append,
   @cube_walk,
   @tagged_walk⟩

end RhoFloor.Track95
