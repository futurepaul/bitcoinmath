module

public import RhoFloor.Frontier.Track66PureRatBSSLinearNC03Avoid
public import RhoFloor.Frontier.Track66GrassmannianAndDenseQuadAvoid
public import RhoFloor.Frontier.Track66Fourier

@[expose] public section
namespace RhoFloor.Track66

/-- The complete statements of all public component theorems. -/
theorem track66_master_capstone :
    (type_of% @qnn) ∧
    (type_of% @qpos) ∧
    (type_of% @solve) ∧
    (type_of% @move) ∧
    (type_of% @cross_mv) ∧
    (type_of% @cross_symm) ∧
    (type_of% @cov_q) ∧
    (type_of% @cov_trace) ∧
    (type_of% @regularized_cov_posDef) ∧
    (type_of% @gram_cs) ∧
    (type_of% @inverse_cs) ∧
    (type_of% @res_variational) ∧
    (type_of% @downdate_pd) ∧
    (type_of% @pivot_eq) ∧
    (type_of% @pd_iff_det2) ∧
    (type_of% @signed_cross) ∧
    (type_of% @rank2_posDef_iff) ∧
    (type_of% @trace_outer) ∧
    (type_of% @woodbury_core) ∧
    (type_of% @rank2_woodbury_resolvent_eq) ∧
    (type_of% @signedRank2_traceAvg_cauchySchwarz_le) ∧
    (type_of% @pivot_trace) ∧
    (type_of% @weighted_nonneg) ∧
    (type_of% @weighted_mono) ∧
    (type_of% @weighted_pos) ∧
    (type_of% @cov_le) ∧
    (type_of% @good_pd) ∧
    (type_of% @cross_square_le) ∧
    (type_of% @signedRank2_traceAvg_le) ∧
    (type_of% @mass_nn) ∧
    (type_of% @reg_dominates) ∧
    (type_of% @mass_le) ∧
    (type_of% @shift_decrease) ∧
    (type_of% @select_product) ∧
    (type_of% @signedRank2_bss_barrier_step_exists) ∧
    (type_of% @start_phi) ∧
    (type_of% @bss_schedule) ∧
    (type_of% @fixed_step_barrier) ∧
    (type_of% @z_cases) ∧
    (type_of% @z_sq) ∧
    (type_of% @z_add) ∧
    (type_of% @z_mul) ∧
    (type_of% @andXor_singleMatrix_factorization) ∧
    (type_of% @test_left) ∧
    (type_of% @test_right) ∧
    (type_of% @test_norm) ∧
    (type_of% @reg_energy) ∧
    (type_of% @sign_output) ∧
    (type_of% @certificate_avoid) ∧
    (type_of% @andXor_sharp_fixed_avoid) ∧
    (type_of% @andXor_trueLinear_pureRat_avoid) ∧
    (type_of% @telescope_step) ∧
    (type_of% @andXor_telescoping_avoid) ∧
    (type_of% @two_sided_certificate) ∧
    (type_of% @in_cube) ∧
    (type_of% @cover256) ∧
    (type_of% @gate_cases) ∧
    (type_of% @classify) ∧
    (type_of% @on_subset) ∧
    (type_of% @real_regularization) ∧
    (type_of% @real_test_energy) ∧
    (type_of% @all256_sharp_fixed_avoid) ∧
    (type_of% @all256_nc03_trueLinear_avoid) ∧
    (type_of% @enlarge) ∧
    (type_of% @lowRank_strip_iff_mem_grassmannian_union) ∧
    (type_of% @bases_quarter) ∧
    (type_of% @recover_space) ∧
    (type_of% @grassmannian_card_lt) ∧
    (type_of% @union_avoid) ∧
    (type_of% @strip_avoid) ∧
    (type_of% @grassmannian_strip_coset_avoid) ∧
    (type_of% @tiled_grassmannian_strip_rigidity_avoid) ∧
    (type_of% @gabidulin_unique_class) ∧
    (type_of% @gabidulin_quotient_unique_coset_avoid) ∧
    (type_of% @gabidulin_constant_rate_avoid) ∧
    (type_of% @quadratic_residual_span) ∧
    (type_of% @variableBranching) ∧
    (type_of% @denseQuadPrinter_variableBranching_avoid) ∧
    (type_of% @collision_floor) ∧
    (type_of% @sum_swap_pairs) ∧
    (type_of% @frame_floor) ∧
    (type_of% @moment_floor) ∧
    (type_of% @parity_rep) ∧
    (type_of% @parity_floor) ∧
    (type_of% @parity_product) ∧
    (type_of% @sign_sq) ∧
    (type_of% @boolean_welchRao_epsBiased2m_lb) ∧
    (type_of% @swappedSum_universal_floor) ∧
    (type_of% @swappedSum_universal_logSq_ceiling) ∧
    (type_of% @ker_avg) ∧
    (type_of% @add_zero_iff_bit) ∧
    (type_of% @uniform_pair) ∧
    (type_of% @dual_pair) ∧
    (type_of% @multiset_ballIndicator_dual_eq) ∧
    (type_of% @pair_self_floor) ∧
    (type_of% @pairProb_nonneg) ∧
    (type_of% @ballIndicator_ensemble_floor) ∧
    (type_of% @ballIndicator_twoSided_tautology_sandwich) ∧
    (type_of% @reversible_even_trace) ∧
    (type_of% @normalized_trace) ∧
    (type_of% @kikuchi_walk) ∧
    (type_of% @kikuchi_evenCoverGirth_trace_invariance_ge_one) ∧
    (type_of% @sign_add) ∧
    (type_of% @gold_restrict) ∧
    (type_of% @goldreich5_orthogonal) ∧
    (type_of% @goldreich5_no_deg3_ptf) ∧
    (type_of% @goldreich5_oneSided_sandwich_le) ∧
    (type_of% @goldreich5_middle_band) ∧
    (type_of% @subset_count) ∧
    (type_of% @welch_parameters) ∧
    (type_of% @walsh_delta) ∧
    (type_of% @column_syndrome) ∧
    (type_of% @ballIndicator_column_fourier) :=
  ⟨@qnn,
   @qpos,
   @solve,
   @move,
   @cross_mv,
   @cross_symm,
   @cov_q,
   @cov_trace,
   @regularized_cov_posDef,
   @gram_cs,
   @inverse_cs,
   @res_variational,
   @downdate_pd,
   @pivot_eq,
   @pd_iff_det2,
   @signed_cross,
   @rank2_posDef_iff,
   @trace_outer,
   @woodbury_core,
   @rank2_woodbury_resolvent_eq,
   @signedRank2_traceAvg_cauchySchwarz_le,
   @pivot_trace,
   @weighted_nonneg,
   @weighted_mono,
   @weighted_pos,
   @cov_le,
   @good_pd,
   @cross_square_le,
   @signedRank2_traceAvg_le,
   @mass_nn,
   @reg_dominates,
   @mass_le,
   @shift_decrease,
   @select_product,
   @signedRank2_bss_barrier_step_exists,
   @start_phi,
   @bss_schedule,
   @fixed_step_barrier,
   @z_cases,
   @z_sq,
   @z_add,
   @z_mul,
   @andXor_singleMatrix_factorization,
   @test_left,
   @test_right,
   @test_norm,
   @reg_energy,
   @sign_output,
   @certificate_avoid,
   @andXor_sharp_fixed_avoid,
   @andXor_trueLinear_pureRat_avoid,
   @telescope_step,
   @andXor_telescoping_avoid,
   @two_sided_certificate,
   @in_cube,
   @cover256,
   @gate_cases,
   @classify,
   @on_subset,
   @real_regularization,
   @real_test_energy,
   @all256_sharp_fixed_avoid,
   @all256_nc03_trueLinear_avoid,
   @enlarge,
   @lowRank_strip_iff_mem_grassmannian_union,
   @bases_quarter,
   @recover_space,
   @grassmannian_card_lt,
   @union_avoid,
   @strip_avoid,
   @grassmannian_strip_coset_avoid,
   @tiled_grassmannian_strip_rigidity_avoid,
   @gabidulin_unique_class,
   @gabidulin_quotient_unique_coset_avoid,
   @gabidulin_constant_rate_avoid,
   @quadratic_residual_span,
   @variableBranching,
   @denseQuadPrinter_variableBranching_avoid,
   @collision_floor,
   @sum_swap_pairs,
   @frame_floor,
   @moment_floor,
   @parity_rep,
   @parity_floor,
   @parity_product,
   @sign_sq,
   @boolean_welchRao_epsBiased2m_lb,
   @swappedSum_universal_floor,
   @swappedSum_universal_logSq_ceiling,
   @ker_avg,
   @add_zero_iff_bit,
   @uniform_pair,
   @dual_pair,
   @multiset_ballIndicator_dual_eq,
   @pair_self_floor,
   @pairProb_nonneg,
   @ballIndicator_ensemble_floor,
   @ballIndicator_twoSided_tautology_sandwich,
   @reversible_even_trace,
   @normalized_trace,
   @kikuchi_walk,
   @kikuchi_evenCoverGirth_trace_invariance_ge_one,
   @sign_add,
   @gold_restrict,
   @goldreich5_orthogonal,
   @goldreich5_no_deg3_ptf,
   @goldreich5_oneSided_sandwich_le,
   @goldreich5_middle_band,
   @subset_count,
   @welch_parameters,
   @walsh_delta,
   @column_syndrome,
   @ballIndicator_column_fourier⟩

end RhoFloor.Track66
