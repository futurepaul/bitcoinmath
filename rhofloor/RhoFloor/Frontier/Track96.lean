module

public import RhoFloor.Frontier.Track96Adversary
public import RhoFloor.Frontier.Track96Blocks
public import RhoFloor.Frontier.Track96Centroid
public import RhoFloor.Frontier.Track96Chart
public import RhoFloor.Frontier.Track96Constants
public import RhoFloor.Frontier.Track96Elimination
public import RhoFloor.Frontier.Track96Error
public import RhoFloor.Frontier.Track96Fibers
public import RhoFloor.Frontier.Track96Floor
public import RhoFloor.Frontier.Track96Fourier
public import RhoFloor.Frontier.Track96Law
public import RhoFloor.Frontier.Track96Local
public import RhoFloor.Frontier.Track96Matching
public import RhoFloor.Frontier.Track96Minimum
public import RhoFloor.Frontier.Track96Moments
public import RhoFloor.Frontier.Track96Packing
public import RhoFloor.Frontier.Track96Pads
public import RhoFloor.Frontier.Track96Pass
public import RhoFloor.Frontier.Track96Pivots
public import RhoFloor.Frontier.Track96Prices
public import RhoFloor.Frontier.Track96Rectangle
public import RhoFloor.Frontier.Track96Restriction
public import RhoFloor.Frontier.Track96Schur
public import RhoFloor.Frontier.Track96Signed
public import RhoFloor.Frontier.Track96Squares
public import RhoFloor.Frontier.Track96Transport
public import RhoFloor.Frontier.Track96Tree
public import RhoFloor.Frontier.Track96TreeRank
public import RhoFloor.Frontier.Track96Triangular
public import RhoFloor.Frontier.Track96Triples

@[expose] public section
namespace RhoFloor.Track96

/-- All public component statements in module and source order. -/
theorem track96_master_capstone :
    (type_of% @coordinate_injective) ∧
    (type_of% @effective_matching) ∧
    (type_of% @all_targets) ∧
    (type_of% @balanced_residue) ∧
    (type_of% @four_local_mc) ∧
    (type_of% @reverse_degree) ∧
    (type_of% @heavy_descent) ∧
    (type_of% @weighted_centroid) ∧
    (type_of% @table_size) ∧
    (type_of% @tabulate) ∧
    (type_of% @four_tables) ∧
    (type_of% @rotate_row) ∧
    (type_of% @rotate_fixed) ∧
    (type_of% @chart_succ) ∧
    (type_of% @chart_perm) ∧
    (type_of% @no_tail) ∧
    (type_of% @chart_bound) ∧
    (type_of% @low_rank_chart) ∧
    (type_of% @threshold) ∧
    (type_of% @genuine_sos) ∧
    (type_of% @linear_cut) ∧
    (type_of% @triangle_sum) ∧
    (type_of% @fast_margins) ∧
    (type_of% @slow_margins) ∧
    (type_of% @rank_checks) ∧
    (type_of% @elimination) ∧
    (type_of% @effective_count) ∧
    (type_of% @finite_counts) ∧
    (type_of% @product_rank) ∧
    (type_of% @quotient_image) ∧
    (type_of% @spike_weight) ∧
    (type_of% @clean_spikes) ∧
    (type_of% @error_escape) ∧
    (type_of% @xor_kernel) ∧
    (type_of% @xor_vanishing) ∧
    (type_of% @product_vanishing) ∧
    (type_of% @fourier_mass) ∧
    (type_of% @pin_extreme) ∧
    (type_of% @tail_extreme) ∧
    (type_of% @weighted_floor) ∧
    (type_of% @scalar_floor) ∧
    (type_of% @old_law) ∧
    (type_of% @matching_capacity) ∧
    (type_of% @triple_law) ∧
    (type_of% @spin_sq) ∧
    (type_of% @density_pos) ∧
    (type_of% @total_mass) ∧
    (type_of% @factor) ∧
    (type_of% @bit_avg) ∧
    (type_of% @pin_fair) ∧
    (type_of% @fair_factor) ∧
    (type_of% @disjoint_pair) ∧
    (type_of% @disjoint_triple) ∧
    (type_of% @pair_flip) ∧
    (type_of% @pair_self) ∧
    (type_of% @shared_left) ∧
    (type_of% @shared_right) ∧
    (type_of% @apart_far) ∧
    (type_of% @product_multiple) ∧
    (type_of% @boolean_multiple) ∧
    (type_of% @xor_equations) ∧
    (type_of% @positive_gram) ∧
    (type_of% @match_labels) ∧
    (type_of% @code_injective) ∧
    (type_of% @make_line) ∧
    (type_of% @independent_line) ∧
    (type_of% @line_capacity) ∧
    (type_of% @rectangle_hole) ∧
    (type_of% @project_rectangle) ∧
    (type_of% @step_eval) ∧
    (type_of% @square_completion) ∧
    (type_of% @attained) ∧
    (type_of% @minimum_change) ∧
    (type_of% @gain) ∧
    (type_of% @choose_sign) ∧
    (type_of% @matching) ∧
    (type_of% @cycle_line) ∧
    (type_of% @swap_line) ∧
    (type_of% @unique_third) ∧
    (type_of% @within_matching) ∧
    (type_of% @compatible) ∧
    (type_of% @moment_spec) ∧
    (type_of% @force_value) ∧
    (type_of% @xor_multiple) ∧
    (type_of% @symmetric_moment) ∧
    (type_of% @chart_count) ∧
    (type_of% @chart_budget) ∧
    (type_of% @leading_zeros) ∧
    (type_of% @tail_room) ∧
    (type_of% @decoder) ∧
    (type_of% @exact_ratio) ∧
    (type_of% @pad_floor) ∧
    (type_of% @parity_necessary) ∧
    (type_of% @parity_path) ∧
    (type_of% @path_slots) ∧
    (type_of% @missed_block) ∧
    (type_of% @monomial_tables) ∧
    (type_of% @local_bound) ∧
    (type_of% @cost_identity) ∧
    (type_of% @drop_step) ∧
    (type_of% @start) ∧
    (type_of% @sweep_law) ∧
    (type_of% @certificate) ∧
    (type_of% @pure_avoid) ∧
    (type_of% @label_count) ∧
    (type_of% @independent) ∧
    (type_of% @pivot_kernel) ∧
    (type_of% @label_injection) ∧
    (type_of% @pivot_line) ∧
    (type_of% @mixed_counts) ∧
    (type_of% @densities) ∧
    (type_of% @region_one) ∧
    (type_of% @region_two) ∧
    (type_of% @region_three) ∧
    (type_of% @region_four) ∧
    (type_of% @covered) ∧
    (type_of% @prices) ∧
    (type_of% @equal_loss) ∧
    (type_of% @selected_pivots) ∧
    (type_of% @rectangle_lift) ∧
    (type_of% @cyclic_window) ∧
    (type_of% @vertex_label) ∧
    (type_of% @pivot_description) ∧
    (type_of% @pivot_surjective) ∧
    (type_of% @consecutive_labels) ∧
    (type_of% @selected_mem) ∧
    (type_of% @consecutive_row) ∧
    (type_of% @independent_projection) ∧
    (type_of% @least_frequent) ∧
    (type_of% @contracted) ∧
    (type_of% @restriction_words) ∧
    (type_of% @small_hole) ∧
    (type_of% @direct_restriction) ∧
    (type_of% @logarithmic_cut) ∧
    (type_of% @subfunction_floor) ∧
    (type_of% @block_floor) ∧
    (type_of% @addressed) ∧
    (type_of% @update_eval) ∧
    (type_of% @update_pos) ∧
    (type_of% @scalar_elim) ∧
    (type_of% @update_inverse) ∧
    (type_of% @positive_det) ∧
    (type_of% @inverse_block) ∧
    (type_of% @spin_norm) ∧
    (type_of% @signed_hit) ∧
    (type_of% @signed_avoid) ∧
    (type_of% @mixed_avoid) ∧
    (type_of% @gram_squares) ∧
    (type_of% @real_squares) ∧
    (type_of% @real_minimum) ∧
    (type_of% @four_sos) ∧
    (type_of% @affine_dependency) ∧
    (type_of% @signed_fiber) ∧
    (type_of% @signed_parity) ∧
    (type_of% @signed_marginal) ∧
    (type_of% @affine_fibers) ∧
    (type_of% @signed_gram) ∧
    (type_of% @inverse_matrix) ∧
    (type_of% @cut_count) ∧
    (type_of% @mask_injective) ∧
    (type_of% @effective_edges) ∧
    (type_of% @tree_lift) ∧
    (type_of% @quotient_cell) ∧
    (type_of% @branches) ∧
    (type_of% @internal_count) ∧
    (type_of% @tree_rank) ∧
    (type_of% @triangular_rank) ∧
    (type_of% @triangular_quotient) ∧
    (type_of% @omitted_triples) ∧
    (type_of% @centroid_hole) :=
  ⟨@coordinate_injective,
   @effective_matching,
   @all_targets,
   @balanced_residue,
   @four_local_mc,
   @reverse_degree,
   @heavy_descent,
   @weighted_centroid,
   @table_size,
   @tabulate,
   @four_tables,
   @rotate_row,
   @rotate_fixed,
   @chart_succ,
   @chart_perm,
   @no_tail,
   @chart_bound,
   @low_rank_chart,
   @threshold,
   @genuine_sos,
   @linear_cut,
   @triangle_sum,
   @fast_margins,
   @slow_margins,
   @rank_checks,
   @elimination,
   @effective_count,
   @finite_counts,
   @product_rank,
   @quotient_image,
   @spike_weight,
   @clean_spikes,
   @error_escape,
   @xor_kernel,
   @xor_vanishing,
   @product_vanishing,
   @fourier_mass,
   @pin_extreme,
   @tail_extreme,
   @weighted_floor,
   @scalar_floor,
   @old_law,
   @matching_capacity,
   @triple_law,
   @spin_sq,
   @density_pos,
   @total_mass,
   @factor,
   @bit_avg,
   @pin_fair,
   @fair_factor,
   @disjoint_pair,
   @disjoint_triple,
   @pair_flip,
   @pair_self,
   @shared_left,
   @shared_right,
   @apart_far,
   @product_multiple,
   @boolean_multiple,
   @xor_equations,
   @positive_gram,
   @match_labels,
   @code_injective,
   @make_line,
   @independent_line,
   @line_capacity,
   @rectangle_hole,
   @project_rectangle,
   @step_eval,
   @square_completion,
   @attained,
   @minimum_change,
   @gain,
   @choose_sign,
   @matching,
   @cycle_line,
   @swap_line,
   @unique_third,
   @within_matching,
   @compatible,
   @moment_spec,
   @force_value,
   @xor_multiple,
   @symmetric_moment,
   @chart_count,
   @chart_budget,
   @leading_zeros,
   @tail_room,
   @decoder,
   @exact_ratio,
   @pad_floor,
   @parity_necessary,
   @parity_path,
   @path_slots,
   @missed_block,
   @monomial_tables,
   @local_bound,
   @cost_identity,
   @drop_step,
   @start,
   @sweep_law,
   @certificate,
   @pure_avoid,
   @label_count,
   @independent,
   @pivot_kernel,
   @label_injection,
   @pivot_line,
   @mixed_counts,
   @densities,
   @region_one,
   @region_two,
   @region_three,
   @region_four,
   @covered,
   @prices,
   @equal_loss,
   @selected_pivots,
   @rectangle_lift,
   @cyclic_window,
   @vertex_label,
   @pivot_description,
   @pivot_surjective,
   @consecutive_labels,
   @selected_mem,
   @consecutive_row,
   @independent_projection,
   @least_frequent,
   @contracted,
   @restriction_words,
   @small_hole,
   @direct_restriction,
   @logarithmic_cut,
   @subfunction_floor,
   @block_floor,
   @addressed,
   @update_eval,
   @update_pos,
   @scalar_elim,
   @update_inverse,
   @positive_det,
   @inverse_block,
   @spin_norm,
   @signed_hit,
   @signed_avoid,
   @mixed_avoid,
   @gram_squares,
   @real_squares,
   @real_minimum,
   @four_sos,
   @affine_dependency,
   @signed_fiber,
   @signed_parity,
   @signed_marginal,
   @affine_fibers,
   @signed_gram,
   @inverse_matrix,
   @cut_count,
   @mask_injective,
   @effective_edges,
   @tree_lift,
   @quotient_cell,
   @branches,
   @internal_count,
   @tree_rank,
   @triangular_rank,
   @triangular_quotient,
   @omitted_triples,
   @centroid_hole⟩

end RhoFloor.Track96
