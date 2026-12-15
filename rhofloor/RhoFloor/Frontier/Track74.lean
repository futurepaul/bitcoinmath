module

public import RhoFloor.Frontier.Track74Radical
public import RhoFloor.Frontier.Track74Tax
public import RhoFloor.Frontier.Track74Avoid
public import RhoFloor.Frontier.Track74Oracle
public import RhoFloor.Frontier.Track74Consequences

@[expose] public section

namespace RhoFloor.Track74

/-- The finite results and the complexity transfers, with the hypotheses
of each component intact. Each group is one source module. -/
theorem track74_master_capstone :
    ((type_of% @bit) ∧
     (type_of% @twice) ∧
     (type_of% @cancel) ∧
     (type_of% @sign_zero) ∧
     (type_of% @sign_one) ∧
     (type_of% @sign_sq) ∧
     (type_of% @sign_add) ∧
     (type_of% @cube_size) ∧
     (type_of% @Deg.const) ∧
     (type_of% @Deg.mono) ∧
     (type_of% @Deg.add) ∧
     (type_of% @Deg.sum) ∧
     (type_of% @Deg.shift) ∧
     (type_of% @Deg.mul) ∧
     (type_of% @Deg.affine) ∧
     (type_of% @Deg.linear) ∧
     (type_of% @Deg.coord) ∧
     (type_of% @Deg.pre) ∧
     (type_of% @Layer.degree)) ∧
    ((type_of% @mem_cut) ∧
     (type_of% @undo) ∧
     (type_of% @Flat.direction) ∧
     (type_of% @Flat.cut) ∧
     (type_of% @toggle_of_ne) ∧
     (type_of% @toggle_eq) ∧
     (type_of% @bisect) ∧
     (type_of% @cut_partition) ∧
     (type_of% @half_card) ∧
     (type_of% @sum_split) ∧
     (type_of% @exact_sat)) ∧
    ((type_of% @Pivot.reverse) ∧
     (type_of% @Pivot.stable) ∧
     (type_of% @Pivot.size) ∧
     (type_of% @flip_sign) ∧
     (type_of% @Pivot.reduce) ∧
     (type_of% @balanced) ∧
     (type_of% @normal_exists) ∧
     (type_of% @Normal.formula) ∧
     (type_of% @dickson)) ∧
    ((type_of% @radical_iff) ∧
     (type_of% @polar_symm) ∧
     (type_of% @stable_up) ∧
     (type_of% @constant_up) ∧
     (type_of% @Pivot.radical_eq) ∧
     (type_of% @radical_full) ∧
     (type_of% @Normal.rank)) ∧
    ((type_of% @Deg.comp) ∧
     (type_of% @Aff.extend) ∧
     (type_of% @Solve.correct) ∧
     (type_of% @helper_sat)) ∧
    ((type_of% @tseitin) ∧
     (type_of% @mq_variables) ∧
     (type_of% @mq_cutoff) ∧
     (type_of% @mq_numbers) ∧
     (type_of% @Tree.capacity) ∧
     (type_of% @checkpoint) ∧
     (type_of% @verifier_gap)) ∧
    ((type_of% @dot_add) ∧
     (type_of% @dot_comm) ∧
     (type_of% @chi_add) ∧
     (type_of% @chi_zero) ∧
     (type_of% @shift_mean) ∧
     (type_of% @chi_orthogonal) ∧
     (type_of% @chi_kernel) ∧
     (type_of% @inversion) ∧
     (type_of% @parseval) ∧
     (type_of% @spectral_norm) ∧
     (type_of% @parity_degree) ∧
     (type_of% @expansion) ∧
     (type_of% @walsh_dickson)) ∧
    ((type_of% @Biased.base) ∧
     (type_of% @smooth_hat) ∧
     (type_of% @Biased.variance) ∧
     (type_of% @mean_pair) ∧
     (type_of% @diff_degree) ∧
     (type_of% @abs_mean) ∧
     (type_of% @Fools.pair) ∧
     (type_of% @smooth_mean) ∧
     (type_of% @uniform_smooth)) ∧
    ((type_of% @viola_square) ∧
     (type_of% @product_mean) ∧
     (type_of% @copies_succ) ∧
     (type_of% @root_step) ∧
     (type_of% @viola) ∧
     (type_of% @walsh_error) ∧
     (type_of% @viola_capp)) ∧
    ((type_of% @coordinates) ∧
     (type_of% @test_roots) ∧
     (type_of% @powering_mean) ∧
     (type_of% @powering_biased) ∧
     (type_of% @small_bias)) ∧
    ((type_of% @MC.pad) ∧
     (type_of% @gate_bits) ∧
     (type_of% @form_size) ∧
     (type_of% @description_size) ∧
     (type_of% @range_generator) ∧
     (type_of% @stretch_sq) ∧
     (type_of% @stretch) ∧
     (type_of% @missing) ∧
     (type_of% @unrestricted_avoid)) ∧
    ((type_of% @mon_insert) ∧
     (type_of% @mon_diff) ∧
     (type_of% @mon_exact) ∧
     (type_of% @formula_witness) ∧
     (type_of% @fan_step) ∧
     (type_of% @Fan.degree) ∧
     (type_of% @fan_witness) ∧
     (type_of% @parameter_degrees)) ∧
    ((type_of% @dot_left) ∧
     (type_of% @dot_unit) ∧
     (type_of% @dot_zero) ∧
     (type_of% @cross_term) ∧
     (type_of% @dense_parameter_upper) ∧
     (type_of% @dense_parameter_exact) ∧
     (type_of% @dense_layer) ∧
     (type_of% @dense_avoid) ∧
     (type_of% @mon_independent)) ∧
    ((type_of% @space_dimension) ∧
     (type_of% @small_count) ∧
     (type_of% @pair_mem) ∧
     (type_of% @dot_product_mem) ∧
     (type_of% @products_mem) ∧
     (type_of% @polar_cancel) ∧
     (type_of% @polar_space) ∧
     (type_of% @small_le) ∧
     (type_of% @affine_mem) ∧
     (type_of% @polar_plus_linear) ∧
     (type_of% @dense_mem) ∧
     (type_of% @polar_dimensions)) ∧
    ((type_of% @unique_output) ∧
     (type_of% @index_output) ∧
     (type_of% @s2e_avoid) ∧
     (type_of% @shannon_bridge) ∧
     (type_of% @games_realizable)) ∧
    ((type_of% @indicator_spec) ∧
     (type_of% @indicator_degree) ∧
     (type_of% @top_degree) ∧
     (type_of% @conjunction_hard) ∧
     (type_of% @one_saving) ∧
     (type_of% @deep_saving) ∧
     (type_of% @polynomial_sub) ∧
     (type_of% @direct_separation) ∧
     (type_of% @singleton_sparse)) ∧
    ((type_of% @Layer.routed) ∧
     (type_of% @three_queries) ∧
     (type_of% @dicksonMean_eq) ∧
     (type_of% @simulate_eq) ∧
     (type_of% @williams_transfer) ∧
     (type_of% @exact_accurate) ∧
     (type_of% @enp_bridge) ∧
     (type_of% @sample_accurate) ∧
     (type_of% @nexp_bridge)) ∧
    ((type_of% @bias_budget) ∧
     (type_of% @root_tolerance) ∧
     (type_of% @source_exists) ∧
     (type_of% @power_bits) ∧
     (type_of% @seed_saving) ∧
     (type_of% @seed_count) ∧
     (type_of% @nexp_powering)) ∧
    ((type_of% @shift_cancel) ∧
     (type_of% @student_affine) ∧
     (type_of% @branches) ∧
     (type_of% @recover) ∧
     (type_of% @open_exact) ∧
     (type_of% @zero_errors) ∧
     (type_of% @four_rounds)) ∧
    ((type_of% @oracle_perm) ∧
     (type_of% @displacement_iff) ∧
     (type_of% @oracle_coverage) ∧
     (type_of% @frequency_sum) ∧
     (type_of% @oracle_optimum) ∧
     (type_of% @excess) ∧
     (type_of% @opaque_resistance)) ∧
    ((type_of% @discount_iff) ∧
     (type_of% @guess_barrier) ∧
     (type_of% @sqrt_discount) ∧
     (type_of% @polynomial_barrier) ∧
     (type_of% @quasipoly_discount) ∧
     (type_of% @fourth_le_exp) ∧
     (type_of% @exponential_discount) ∧
     (type_of% @discount_examples)) ∧
    ((type_of% @OpenMap.affine) ∧
     (type_of% @OpenMap.recover) ∧
     (type_of% @OpenMap.cover) ∧
     (type_of% @branch_budget) ∧
     (type_of% @small_space_strict) ∧
     (type_of% @singleton_density) ∧
     (type_of% @singleton_useful) ∧
     (type_of% @membership_bridge)) :=
  ⟨⟨@bit,
     @twice,
     @cancel,
     @sign_zero,
     @sign_one,
     @sign_sq,
     @sign_add,
     @cube_size,
     @Deg.const,
     @Deg.mono,
     @Deg.add,
     @Deg.sum,
     @Deg.shift,
     @Deg.mul,
     @Deg.affine,
     @Deg.linear,
     @Deg.coord,
     @Deg.pre,
     @Layer.degree⟩,
   ⟨@mem_cut,
     @undo,
     @Flat.direction,
     @Flat.cut,
     @toggle_of_ne,
     @toggle_eq,
     @bisect,
     @cut_partition,
     @half_card,
     @sum_split,
     @exact_sat⟩,
   ⟨@Pivot.reverse,
     @Pivot.stable,
     @Pivot.size,
     @flip_sign,
     @Pivot.reduce,
     @balanced,
     @normal_exists,
     @Normal.formula,
     @dickson⟩,
   ⟨@radical_iff,
     @polar_symm,
     @stable_up,
     @constant_up,
     @Pivot.radical_eq,
     @radical_full,
     @Normal.rank⟩,
   ⟨@Deg.comp,
     @Aff.extend,
     @Solve.correct,
     @helper_sat⟩,
   ⟨@tseitin,
     @mq_variables,
     @mq_cutoff,
     @mq_numbers,
     @Tree.capacity,
     @checkpoint,
     @verifier_gap⟩,
   ⟨@dot_add,
     @dot_comm,
     @chi_add,
     @chi_zero,
     @shift_mean,
     @chi_orthogonal,
     @chi_kernel,
     @inversion,
     @parseval,
     @spectral_norm,
     @parity_degree,
     @expansion,
     @walsh_dickson⟩,
   ⟨@Biased.base,
     @smooth_hat,
     @Biased.variance,
     @mean_pair,
     @diff_degree,
     @abs_mean,
     @Fools.pair,
     @smooth_mean,
     @uniform_smooth⟩,
   ⟨@viola_square,
     @product_mean,
     @copies_succ,
     @root_step,
     @viola,
     @walsh_error,
     @viola_capp⟩,
   ⟨@coordinates,
     @test_roots,
     @powering_mean,
     @powering_biased,
     @small_bias⟩,
   ⟨@MC.pad,
     @gate_bits,
     @form_size,
     @description_size,
     @range_generator,
     @stretch_sq,
     @stretch,
     @missing,
     @unrestricted_avoid⟩,
   ⟨@mon_insert,
     @mon_diff,
     @mon_exact,
     @formula_witness,
     @fan_step,
     @Fan.degree,
     @fan_witness,
     @parameter_degrees⟩,
   ⟨@dot_left,
     @dot_unit,
     @dot_zero,
     @cross_term,
     @dense_parameter_upper,
     @dense_parameter_exact,
     @dense_layer,
     @dense_avoid,
     @mon_independent⟩,
   ⟨@space_dimension,
     @small_count,
     @pair_mem,
     @dot_product_mem,
     @products_mem,
     @polar_cancel,
     @polar_space,
     @small_le,
     @affine_mem,
     @polar_plus_linear,
     @dense_mem,
     @polar_dimensions⟩,
   ⟨@unique_output,
     @index_output,
     @s2e_avoid,
     @shannon_bridge,
     @games_realizable⟩,
   ⟨@indicator_spec,
     @indicator_degree,
     @top_degree,
     @conjunction_hard,
     @one_saving,
     @deep_saving,
     @polynomial_sub,
     @direct_separation,
     @singleton_sparse⟩,
   ⟨@Layer.routed,
     @three_queries,
     @dicksonMean_eq,
     @simulate_eq,
     @williams_transfer,
     @exact_accurate,
     @enp_bridge,
     @sample_accurate,
     @nexp_bridge⟩,
   ⟨@bias_budget,
     @root_tolerance,
     @source_exists,
     @power_bits,
     @seed_saving,
     @seed_count,
     @nexp_powering⟩,
   ⟨@shift_cancel,
     @student_affine,
     @branches,
     @recover,
     @open_exact,
     @zero_errors,
     @four_rounds⟩,
   ⟨@oracle_perm,
     @displacement_iff,
     @oracle_coverage,
     @frequency_sum,
     @oracle_optimum,
     @excess,
     @opaque_resistance⟩,
   ⟨@discount_iff,
     @guess_barrier,
     @sqrt_discount,
     @polynomial_barrier,
     @quasipoly_discount,
     @fourth_le_exp,
     @exponential_discount,
     @discount_examples⟩,
   ⟨@OpenMap.affine,
     @OpenMap.recover,
     @OpenMap.cover,
     @branch_budget,
     @small_space_strict,
     @singleton_density,
     @singleton_useful,
     @membership_bridge⟩⟩

end RhoFloor.Track74
