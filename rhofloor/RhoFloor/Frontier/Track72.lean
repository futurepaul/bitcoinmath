module

public import RhoFloor.Frontier.Track72Witness
public import RhoFloor.Frontier.Track72Limits
public import RhoFloor.Frontier.Track72Entropy
public import RhoFloor.Frontier.Track72Koszul

/-! The three barriers, including the exact hypotheses for the
permutation lower bound and the concrete counting witnesses. -/
@[expose] public section
namespace RhoFloor.Track72

theorem track72_master_capstone :
    (type_of% @geometric_dominates) ∧
    (type_of% @multiplicative_cap) ∧
    (type_of% @multiplicative_one) ∧
    (type_of% @composition_size) ∧
    (type_of% @composition_ceiling) ∧
    (type_of% @low_lt) ∧
    (type_of% @high_lt) ∧
    (type_of% @finish_cut) ∧
    (type_of% @merge_cut) ∧
    (type_of% @sort_cut) ∧
    (type_of% @sort_count) ∧
    (type_of% @seqProg) ∧
    (type_of% @Build.bind) ∧
    (type_of% @many) ∧
    (type_of% @Seen.up) ∧
    (type_of% @constant) ∧
    (type_of% @parallel) ∧
    (type_of% @code_lt) ∧
    (type_of% @code_inj) ∧
    (type_of% @ripple) ∧
    (type_of% @compare_seed) ∧
    (type_of% @compare_bits) ∧
    (type_of% @swap_bits) ∧
    (type_of% @Ready.up) ∧
    (type_of% @cas) ∧
    (type_of% @layer) ∧
    (type_of% @finish_pass) ∧
    (type_of% @debit_eq) ∧
    (type_of% @debit_same) ∧
    (type_of% @merge_pass) ∧
    (type_of% @sort_pass) ∧
    (type_of% @table_code) ∧
    (type_of% @packet_test) ∧
    (type_of% @leaf_test) ∧
    (type_of% @adjacent_cuts) ∧
    (type_of% @previous) ∧
    (type_of% @scan) ∧
    (type_of% @lookup) ∧
    (type_of% @perm_forward) ∧
    (type_of% @perm_reverse) ∧
    (type_of% @inputs_ready) ∧
    (type_of% @copies_cost) ∧
    (type_of% @batch_cost) ∧
    (type_of% @single_cost) ∧
    (type_of% @mc_spec) ∧
    (type_of% @mc_le) ∧
    (type_of% @square_mc) ∧
    (type_of% @clean_batch) ∧
    (type_of% @precomp) ∧
    (type_of% @map_aff) ∧
    (type_of% @replay) ∧
    (type_of% @copies_le) ∧
    (type_of% @identity_clean) ∧
    (type_of% @degree_spec) ∧
    (type_of% @product_mem) ∧
    (type_of% @output_seen) ∧
    (type_of% @affine_copies) ∧
    (type_of% @degree_lower) ∧
    (type_of% @zero_savings) ∧
    (type_of% @conjunction_degree) ∧
    (type_of% @chain) ∧
    (type_of% @conjunction_cost) ∧
    (type_of% @and_direct_sum) ∧
    (type_of% @exponent_obstruction) ∧
    (type_of% @uhlig_two) ∧
    (type_of% @mem_spaces) ∧
    (type_of% @choices_bound) ∧
    (type_of% @prefix_subset) ∧
    (type_of% @space_bound) ∧
    (type_of% @output_bound) ∧
    (type_of% @mem_outputs) ∧
    (type_of% @pad) ∧
    (type_of% @input_dim) ∧
    (type_of% @shannon) ∧
    (type_of% @covered) ∧
    (type_of% @cube_card) ∧
    (type_of% @hard_scalar) ∧
    (type_of% @hard_perm) ∧
    (type_of% @shear_mem) ∧
    (type_of% @shear_space) ∧
    (type_of% @shear_inj) ∧
    (type_of% @pair_space) ∧
    (type_of% @pair_inj) ∧
    (type_of% @normalized) ∧
    (type_of% @prefix_bound) ∧
    (type_of% @hard_normal) ∧
    (type_of% @normalized27) ∧
    (type_of% @normalized40) ∧
    (type_of% @next_count) ∧
    (type_of% @narrow_count) ∧
    (type_of% @transition) ∧
    (type_of% @path_cover) ∧
    (type_of% @trim) ∧
    (type_of% @compact_bound) ∧
    (type_of% @compress_or_small) ∧
    (type_of% @hard_clean) ∧
    (type_of% @exact_debit) ∧
    (type_of% @gates_scalar) ∧
    (type_of% @gates_perm) ∧
    (type_of% @factorial_floor) ∧
    (type_of% @scalar27) ∧
    (type_of% @scalar40) ∧
    (type_of% @clean28) ∧
    (type_of% @clean40) ∧
    (type_of% @bits_sq) ∧
    (type_of% @growth) ∧
    (type_of% @scalar_growth) ∧
    (type_of% @perm_growth) ∧
    (type_of% @vary_pull) ∧
    (type_of% @independent_copies) ∧
    (type_of% @clean_linear) ∧
    (type_of% @affine_square) ∧
    (type_of% @example_independent) ∧
    (type_of% @example_lower) ∧
    (type_of% @rate_le) ∧
    (type_of% @rate_lower) ∧
    (type_of% @rate_nat) ∧
    (type_of% @rate_zero) ∧
    (type_of% @poly_formula) ∧
    (type_of% @scalar_ceiling) ∧
    (type_of% @scalar_sandwich) ∧
    (type_of% @erased) ∧
    (type_of% @and_amort) ∧
    (type_of% @identity_amort) ∧
    (type_of% @clean_ceiling) ∧
    (type_of% @clean_sandwich) ∧
    (type_of% @additive_limit) ∧
    (type_of% @scalar_barrier) ∧
    (type_of% @clean_barrier) ∧
    (type_of% @scalar_gap) ∧
    (type_of% @clean_gap) ∧
    (type_of% @enlarge_path) ∧
    (type_of% @parallel_paths) ∧
    (type_of% @block_eval) ∧
    (type_of% @left_eval) ∧
    (type_of% @right_eval) ∧
    (type_of% @mc_subadd) ∧
    (type_of% @clean_pair) ∧
    (type_of% @copies_id) ∧
    (type_of% @clean_subadd) ∧
    (type_of% @rate_limit) ∧
    (type_of% @scalar_limit) ∧
    (type_of% @clean_limit) ∧
    (type_of% @one_clean) ∧
    (type_of% @clean_one) ∧
    (type_of% @clean_min) ∧
    (type_of% @composition_limit) ∧
    (type_of% @no_exp_subadditivity) ∧
    (type_of% @padded) ∧
    (type_of% @any_power) ∧
    (type_of% @clean_power) ∧
    (type_of% @simple_debit) ∧
    (type_of% @scalar_witness27) ∧
    (type_of% @scalar_witness40) ∧
    (type_of% @clean_witness28) ∧
    (type_of% @clean_witness40) ∧
    (type_of% @weight_sq) ∧
    (type_of% @weight_ne) ∧
    (type_of% @coeff_perm) ∧
    (type_of% @coeff_support) ∧
    (type_of% @coeff_action) ∧
    (type_of% @block_card) ∧
    (type_of% @reps) ∧
    (type_of% @matching) ∧
    (type_of% @reroute) ∧
    (type_of% @flatten_lower) ∧
    (type_of% @flatten_rank) ∧
    (type_of% @support_tie) ∧
    (type_of% @flatten_tie) ∧
    (type_of% @one_cut) ∧
    (type_of% @tight_support) ∧
    (type_of% @mass_eq) ∧
    (type_of% @agree_away) ∧
    (type_of% @trace_eq) ∧
    (type_of% @frequency_eq) ∧
    (type_of% @flat_mass) ∧
    (type_of% @maximally_mixed) ∧
    (type_of% @marginal_tie) ∧
    (type_of% @spectral_blindness) ∧
    (type_of% @entropy_term) ∧
    (type_of% @entropy_upper) ∧
    (type_of% @entropy_uniform) ∧
    (type_of% @saturation) ∧
    (type_of% @support_prob) ∧
    (type_of% @support_entropy) ∧
    (type_of% @marginal_entropy) ∧
    (type_of% @glynn_exact) ∧
    (type_of% @five_exact) ∧
    (type_of% @sl_restriction) ∧
    (type_of% @noncommuting) ∧
    (type_of% @sign_three) ∧
    (type_of% @three_coeff) ∧
    (type_of% @skew_bound) ∧
    (type_of% @simple_bound) ∧
    (type_of% @subadd_rank) ∧
    (type_of% @koszul_add) ∧
    (type_of% @koszul_bound) ∧
    (type_of% @det_inverse) ∧
    (type_of% @perm_inverse) ∧
    (type_of% @det_lower) ∧
    (type_of% @perm_lower) ∧
    (type_of% @integer_lift) ∧
    (type_of% @rank_inversion) :=
  ⟨@geometric_dominates, @multiplicative_cap, @multiplicative_one, @composition_size,
   @composition_ceiling, @low_lt, @high_lt, @finish_cut,
   @merge_cut, @sort_cut, @sort_count, @seqProg,
   @Build.bind, @many, @Seen.up, @constant,
   @parallel, @code_lt, @code_inj, @ripple,
   @compare_seed, @compare_bits, @swap_bits, @Ready.up,
   @cas, @layer, @finish_pass, @debit_eq,
   @debit_same, @merge_pass, @sort_pass, @table_code,
   @packet_test, @leaf_test, @adjacent_cuts, @previous,
   @scan, @lookup, @perm_forward, @perm_reverse,
   @inputs_ready, @copies_cost, @batch_cost, @single_cost,
   @mc_spec, @mc_le, @square_mc, @clean_batch,
   @precomp, @map_aff, @replay, @copies_le,
   @identity_clean, @degree_spec, @product_mem, @output_seen,
   @affine_copies, @degree_lower, @zero_savings, @conjunction_degree,
   @chain, @conjunction_cost, @and_direct_sum, @exponent_obstruction,
   @uhlig_two, @mem_spaces, @choices_bound, @prefix_subset,
   @space_bound, @output_bound, @mem_outputs, @pad,
   @input_dim, @shannon, @covered, @cube_card,
   @hard_scalar, @hard_perm, @shear_mem, @shear_space,
   @shear_inj, @pair_space, @pair_inj, @normalized,
   @prefix_bound, @hard_normal, @normalized27, @normalized40,
   @next_count, @narrow_count, @transition, @path_cover,
   @trim, @compact_bound, @compress_or_small, @hard_clean,
   @exact_debit, @gates_scalar, @gates_perm, @factorial_floor,
   @scalar27, @scalar40, @clean28, @clean40,
   @bits_sq, @growth, @scalar_growth, @perm_growth,
   @vary_pull, @independent_copies, @clean_linear, @affine_square,
   @example_independent, @example_lower, @rate_le, @rate_lower,
   @rate_nat, @rate_zero, @poly_formula, @scalar_ceiling,
   @scalar_sandwich, @erased, @and_amort, @identity_amort,
   @clean_ceiling, @clean_sandwich, @additive_limit, @scalar_barrier,
   @clean_barrier, @scalar_gap, @clean_gap, @enlarge_path,
   @parallel_paths, @block_eval, @left_eval, @right_eval,
   @mc_subadd, @clean_pair, @copies_id, @clean_subadd,
   @rate_limit, @scalar_limit, @clean_limit, @one_clean,
   @clean_one, @clean_min, @composition_limit, @no_exp_subadditivity,
   @padded, @any_power, @clean_power, @simple_debit,
   @scalar_witness27, @scalar_witness40, @clean_witness28, @clean_witness40,
   @weight_sq, @weight_ne, @coeff_perm, @coeff_support,
   @coeff_action, @block_card, @reps, @matching,
   @reroute, @flatten_lower, @flatten_rank, @support_tie,
   @flatten_tie, @one_cut, @tight_support, @mass_eq,
   @agree_away, @trace_eq, @frequency_eq, @flat_mass,
   @maximally_mixed, @marginal_tie, @spectral_blindness, @entropy_term,
   @entropy_upper, @entropy_uniform, @saturation, @support_prob,
   @support_entropy, @marginal_entropy, @glynn_exact, @five_exact,
   @sl_restriction, @noncommuting, @sign_three, @three_coeff,
   @skew_bound, @simple_bound, @subadd_rank, @koszul_add,
   @koszul_bound, @det_inverse, @perm_inverse, @det_lower,
   @perm_lower, @integer_lift, @rank_inversion⟩

end RhoFloor.Track72
