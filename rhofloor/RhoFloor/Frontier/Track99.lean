module

public import RhoFloor.Frontier.Track99Checks
public import RhoFloor.Frontier.Track99Circuit
public import RhoFloor.Frontier.Track99Cover
public import RhoFloor.Frontier.Track99Flats
public import RhoFloor.Frontier.Track99Fourier
public import RhoFloor.Frontier.Track99Growth
public import RhoFloor.Frontier.Track99History
public import RhoFloor.Frontier.Track99Mixture
public import RhoFloor.Frontier.Track99Moments
public import RhoFloor.Frontier.Track99Periods
public import RhoFloor.Frontier.Track99Pinning
public import RhoFloor.Frontier.Track99Potential
public import RhoFloor.Frontier.Track99Rank
public import RhoFloor.Frontier.Track99Readout
public import RhoFloor.Frontier.Track99Tensor
public import RhoFloor.Frontier.Track99Threshold
public import RhoFloor.Frontier.Track99Tree
public import RhoFloor.Frontier.Track99Wedge
public import RhoFloor.Frontier.Track99Witnesses

@[expose] public section
namespace RhoFloor.Track99

/-- The four finite arguments and their witnesses, in module and source order. -/
theorem track99_master_capstone :
    (type_of% @wedge_trial) ∧
    (type_of% @kernel_trial) ∧
    (type_of% @tensor_trial) ∧
    (type_of% @tensor_bias_trial) ∧
    (type_of% @history_trial) ∧
    (type_of% @adaptive_trial) ∧
    (type_of% @edit_trial) ∧
    (type_of% @leaf_trial) ∧
    (type_of% @charge_trial) ∧
    (type_of% @cover_trial) ∧
    (type_of% @block_trial) ∧
    (type_of% @circuit_factor) ∧
    (type_of% @resistant_full) ∧
    (type_of% @circuit_threshold) ∧
    (type_of% @circuit_infimum) ∧
    (type_of% @circuit_witness) ∧
    (type_of% @quadratic_translate) ∧
    (type_of% @translation_average) ∧
    (type_of% @average_hit) ∧
    (type_of% @hereditary_ratio) ∧
    (type_of% @cover_lower) ∧
    (type_of% @greedy_cover) ∧
    (type_of% @radius_one) ∧
    (type_of% @cover_examples) ∧
    (type_of% @high_degree_circuit) ∧
    (type_of% @cubic_bill) ∧
    (type_of% @cubic_all_flats) ∧
    (type_of% @finite_flat_bank) ∧
    (type_of% @phase_add) ∧
    (type_of% @linear_character) ∧
    (type_of% @bilinear_bias) ∧
    (type_of% @fourier_indicator) ∧
    (type_of% @low_rank_count) ∧
    (type_of% @fourier_split) ∧
    (type_of% @product_readout) ∧
    (type_of% @triple_readout) ∧
    (type_of% @endpoint_selector) ∧
    (type_of% @all_flats) ∧
    (type_of% @fourier_example) ∧
    (type_of% @leading_union) ∧
    (type_of% @leading_coefficient) ∧
    (type_of% @deficiency_mono) ∧
    (type_of% @overlapping_candidates) ∧
    (type_of% @distinct_extensions) ∧
    (type_of% @deficient_failure) ∧
    (type_of% @union_count) ∧
    (type_of% @pivot_growth) ∧
    (type_of% @selector_span) ∧
    (type_of% @growth_example) ∧
    (type_of% @active_pattern) ∧
    (type_of% @check_bias) ∧
    (type_of% @check_product) ∧
    (type_of% @prefix_bound) ∧
    (type_of% @late_moment) ∧
    (type_of% @adaptive_completion) ∧
    (type_of% @horizontal_stack) ∧
    (type_of% @exposure_bound) ∧
    (type_of% @exposure_subsets) ∧
    (type_of% @history_examples) ∧
    (type_of% @polar_mixture) ∧
    (type_of% @mixture_sum) ∧
    (type_of% @deterministic_bank) ∧
    (type_of% @bank_example) ∧
    (type_of% @pairing_cover) ∧
    (type_of% @even_moment) ∧
    (type_of% @moment_constants) ∧
    (type_of% @fourth_union) ∧
    (type_of% @eighth_resistance) ∧
    (type_of% @fit_correlation) ∧
    (type_of% @small_fiber_examples) ∧
    (type_of% @full_lookup) ∧
    (type_of% @stacked_rank) ∧
    (type_of% @common_kernel) ∧
    (type_of% @rank_subadditive) ∧
    (type_of% @low_rank_coset) ∧
    (type_of% @triangular_inverse) ∧
    (type_of% @designated_edge) ∧
    (type_of% @tilted_period) ∧
    (type_of% @period_examples) ∧
    (type_of% @paired_pinning) ∧
    (type_of% @paired_affine) ∧
    (type_of% @gauss_eliminate) ∧
    (type_of% @pin_dimension) ∧
    (type_of% @explicit_upper) ∧
    (type_of% @residual_codimension) ∧
    (type_of% @edit_tiling) ∧
    (type_of% @leaf_cover) ∧
    (type_of% @exponent_squeeze) ∧
    (type_of% @leaf_exponents) ∧
    (type_of% @asymmetric_charge) ∧
    (type_of% @rejection_gap) ∧
    (type_of% @pin_examples) ∧
    (type_of% @inactive_weight) ∧
    (type_of% @log_margin) ∧
    (type_of% @decay_margin) ∧
    (type_of% @greedy_invariance) ∧
    (type_of% @greedy_choice) ∧
    (type_of% @greedy_trajectory) ∧
    (type_of% @small_potential) ∧
    (type_of% @character_agreement) ∧
    (type_of% @grouping_lower) ∧
    (type_of% @product_bill) ∧
    (type_of% @cross_block) ∧
    (type_of% @potential_examples) ∧
    (type_of% @pivot_rank) ∧
    (type_of% @restricted_products) ∧
    (type_of% @polar_square) ∧
    (type_of% @match_expansion) ∧
    (type_of% @block_rank) ∧
    (type_of% @rank_examples) ∧
    (type_of% @light_masks) ∧
    (type_of% @triple_collision) ∧
    (type_of% @triple_union) ∧
    (type_of% @rank_collision_example) ∧
    (type_of% @chain_decay) ∧
    (type_of% @discarded_mass) ∧
    (type_of% @separate_column) ∧
    (type_of% @tensor_contraction) ∧
    (type_of% @tensor_bias) ∧
    (type_of% @twisted_blocks) ∧
    (type_of% @tensor_examples) ∧
    (type_of% @derivative_edits) ∧
    (type_of% @paired_anchors) ∧
    (type_of% @anchor_average) ∧
    (type_of% @edit_transfer) ∧
    (type_of% @tilt_dimension) ∧
    (type_of% @half_lower) ∧
    (type_of% @period_necessity) ∧
    (type_of% @period_infimum) ∧
    (type_of% @half_example) ∧
    (type_of% @edit_example) ∧
    (type_of% @wire_add) ∧
    (type_of% @wire_input) ∧
    (type_of% @gate_split) ∧
    (type_of% @common_tree) ∧
    (type_of% @joint_leaf_bound) ∧
    (type_of% @tree_example) ∧
    (type_of% @pair_entry) ∧
    (type_of% @exceptional_cap) ∧
    (type_of% @wedge_seeding) ∧
    (type_of% @wedge_example) ∧
    (type_of% @cubic_flat_witness) ∧
    (type_of% @all_flats_witness) ∧
    (type_of% @seeding_growth_witness) ∧
    (type_of% @coset_witness) ∧
    (type_of% @readout_witness) ∧
    (type_of% @stack_witness) ∧
    (type_of% @late_witness) ∧
    (type_of% @moment_witness) ∧
    (type_of% @moment_resistance_witness) ∧
    (type_of% @tree_witness) ∧
    (type_of% @exponent_witness) ∧
    (type_of% @covering_witness) :=
  ⟨@wedge_trial,
   @kernel_trial,
   @tensor_trial,
   @tensor_bias_trial,
   @history_trial,
   @adaptive_trial,
   @edit_trial,
   @leaf_trial,
   @charge_trial,
   @cover_trial,
   @block_trial,
   @circuit_factor,
   @resistant_full,
   @circuit_threshold,
   @circuit_infimum,
   @circuit_witness,
   @quadratic_translate,
   @translation_average,
   @average_hit,
   @hereditary_ratio,
   @cover_lower,
   @greedy_cover,
   @radius_one,
   @cover_examples,
   @high_degree_circuit,
   @cubic_bill,
   @cubic_all_flats,
   @finite_flat_bank,
   @phase_add,
   @linear_character,
   @bilinear_bias,
   @fourier_indicator,
   @low_rank_count,
   @fourier_split,
   @product_readout,
   @triple_readout,
   @endpoint_selector,
   @all_flats,
   @fourier_example,
   @leading_union,
   @leading_coefficient,
   @deficiency_mono,
   @overlapping_candidates,
   @distinct_extensions,
   @deficient_failure,
   @union_count,
   @pivot_growth,
   @selector_span,
   @growth_example,
   @active_pattern,
   @check_bias,
   @check_product,
   @prefix_bound,
   @late_moment,
   @adaptive_completion,
   @horizontal_stack,
   @exposure_bound,
   @exposure_subsets,
   @history_examples,
   @polar_mixture,
   @mixture_sum,
   @deterministic_bank,
   @bank_example,
   @pairing_cover,
   @even_moment,
   @moment_constants,
   @fourth_union,
   @eighth_resistance,
   @fit_correlation,
   @small_fiber_examples,
   @full_lookup,
   @stacked_rank,
   @common_kernel,
   @rank_subadditive,
   @low_rank_coset,
   @triangular_inverse,
   @designated_edge,
   @tilted_period,
   @period_examples,
   @paired_pinning,
   @paired_affine,
   @gauss_eliminate,
   @pin_dimension,
   @explicit_upper,
   @residual_codimension,
   @edit_tiling,
   @leaf_cover,
   @exponent_squeeze,
   @leaf_exponents,
   @asymmetric_charge,
   @rejection_gap,
   @pin_examples,
   @inactive_weight,
   @log_margin,
   @decay_margin,
   @greedy_invariance,
   @greedy_choice,
   @greedy_trajectory,
   @small_potential,
   @character_agreement,
   @grouping_lower,
   @product_bill,
   @cross_block,
   @potential_examples,
   @pivot_rank,
   @restricted_products,
   @polar_square,
   @match_expansion,
   @block_rank,
   @rank_examples,
   @light_masks,
   @triple_collision,
   @triple_union,
   @rank_collision_example,
   @chain_decay,
   @discarded_mass,
   @separate_column,
   @tensor_contraction,
   @tensor_bias,
   @twisted_blocks,
   @tensor_examples,
   @derivative_edits,
   @paired_anchors,
   @anchor_average,
   @edit_transfer,
   @tilt_dimension,
   @half_lower,
   @period_necessity,
   @period_infimum,
   @half_example,
   @edit_example,
   @wire_add,
   @wire_input,
   @gate_split,
   @common_tree,
   @joint_leaf_bound,
   @tree_example,
   @pair_entry,
   @exceptional_cap,
   @wedge_seeding,
   @wedge_example,
   @cubic_flat_witness,
   @all_flats_witness,
   @seeding_growth_witness,
   @coset_witness,
   @readout_witness,
   @stack_witness,
   @late_witness,
   @moment_witness,
   @moment_resistance_witness,
   @tree_witness,
   @exponent_witness,
   @covering_witness⟩

end RhoFloor.Track99
