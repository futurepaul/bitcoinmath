module

public import RhoFloor.Frontier.Track78Littlewood
public import RhoFloor.Frontier.Track78Rank
public import RhoFloor.Frontier.Track78Complexity
public import RhoFloor.Frontier.Track78Calibration

@[expose] public section
namespace RhoFloor.Frontier.Track78

/-- All public component theorems, grouped by source module. -/
theorem track78_master_capstone :
    ((type_of% @ERHBridge.eqOn_compl_one) ∧
     (type_of% @ERHBridge.oai_iff_fc) ∧
     (type_of% @ERHBridge.fc_of_alpoge) ∧
     (type_of% @ERHBridge.fc_of_cm) ∧
     (type_of% @ERHBridge.fc_of_cm_totallyReal) ∧
     (type_of% @ERHBridge.fc_of_cm_cm) ∧
     (type_of% @ERHBridge.green93_of_fc)) ∧
    ((type_of% @order_discr) ∧
     (type_of% @fundamental_discr) ∧
     (type_of% @root_sq) ∧
     (type_of% @real_places) ∧
     (type_of% @complex_places) ∧
     (type_of% @regulator_one) ∧
     (type_of% @order_unit) ∧
     (type_of% @torsion_two) ∧
     (type_of% @field_discr) ∧
     (type_of% @residue_formula)) ∧
    ((type_of% @value_at_one) ∧
     (type_of% @erh_continuation) ∧
     (type_of% @p521_fundamental) ∧
     (type_of% @p521_invariants) ∧
     (type_of% @p521_continuation)) ∧
    ((type_of% @dilate_injective) ∧
     (type_of% @dilate_surjective) ∧
     (type_of% @dilate_mem) ∧
     (type_of% @digit_le) ∧
     (type_of% @dilate_bound) ∧
     (type_of% @finite_points) ∧
     (type_of% @points_sandwich)) ∧
    ((type_of% @mixed_inj) ∧
     (type_of% @mixed_norm) ∧
     (type_of% @omega_bound) ∧
     (type_of% @mixed_mem) ∧
     (type_of% @class_principal) ∧
     (type_of% @point_count)) ∧
    ((type_of% @sqrt_ge) ∧
     (type_of% @main_pos) ∧
     (type_of% @class_limit) ∧
     (type_of% @lattice_density) ∧
     (type_of% @small_ideal) ∧
     (type_of% @class_discrepancy)) ∧
    ((type_of% @transform_analytic) ∧
     (type_of% @transform_integrable) ∧
     (type_of% @transform_bound) ∧
     (type_of% @regular_eq)) ∧
    ((type_of% @coeffs_sum) ∧
     (type_of% @coeffs_bigO) ∧
     (type_of% @sum_classes) ∧
     (type_of% @norm_remainder) ∧
     (type_of% @zeta_series) ∧
     (type_of% @zeta_ge_one) ∧
     (type_of% @continuation_eq)) ∧
    ((type_of% @disc_log) ∧
     (type_of% @disc_growth) ∧
     (type_of% @height_bound) ∧
     (type_of% @sample_lower)) ∧
    ((type_of% @residue_lower) ∧
     (type_of% @class_lower) ∧
     (type_of% @p521_size) ∧
     (type_of% @p521_class_gt_247)) ∧
    ((type_of% @wt_sum) ∧
     (type_of% @wt_eq) ∧
     (type_of% @wt_mul) ∧
     (type_of% @sift_le) ∧
     (type_of% @euler_limit)) ∧
    ((type_of% @zero_U) ∧
     (type_of% @positive_tsum) ∧
     (type_of% @norm_prime) ∧
     (type_of% @wt_le) ∧
     (type_of% @positive_part) ∧
     (type_of% @major_sum) ∧
     (type_of% @part_le) ∧
     (type_of% @primeLog_le) ∧
     (type_of% @major_summable) ∧
     (type_of% @positive_eLog) ∧
     (type_of% @exp_eLog)) ∧
    ((type_of% @cauchy_average) ∧
     (type_of% @cauchy_upper) ∧
     (type_of% @coefficient_lower)) ∧
    ((type_of% @initial_bound) ∧
     (type_of% @taylor_lower)) ∧
    ((type_of% @residue_cutoff) ∧
     (type_of% @p521_log_bound) ∧
     (type_of% @p521_class_gt_254)) ∧
    ((type_of% @littlewood_residue) ∧
     (type_of% @littlewood_class) ∧
     (type_of% @littlewood_class_large) ∧
     (type_of% @p521_littlewood) ∧
     (type_of% @p521_crater_gt_254)) ∧
    ((type_of% @odd_det_rank) ∧
     (type_of% @invertible_minor) ∧
     (type_of% @modZ_rank)) ∧
    ((type_of% @rank01) ∧
     (type_of% @rank03) ∧
     (type_of% @rank02) ∧
     (type_of% @crossing_ranks) ∧
     (type_of% @crossingBits_iff)) ∧
    ((type_of% @depth_two) ∧
     (type_of% @crossing_upper) ∧
     (type_of% @firstHalf_card) ∧
     (type_of% @crossing_coefficient) ∧
     (type_of% @exact_mc)) ∧
    ((type_of% @abc_vacuous) ∧
     (type_of% @subfield_obstruction) ∧
     (type_of% @exponent_fails) ∧
     (type_of% @no_uniform_exponent) ∧
     (type_of% @nonzero_saturation) ∧
     (type_of% @scale_bound) ∧
     (type_of% @scale_equality) ∧
     (type_of% @prime_gap_calibration)) :=
  ⟨⟨@ERHBridge.eqOn_compl_one,
    @ERHBridge.oai_iff_fc,
    @ERHBridge.fc_of_alpoge,
    @ERHBridge.fc_of_cm,
    @ERHBridge.fc_of_cm_totallyReal,
    @ERHBridge.fc_of_cm_cm,
    @ERHBridge.green93_of_fc⟩,
   ⟨@order_discr,
    @fundamental_discr,
    @root_sq,
    @real_places,
    @complex_places,
    @regulator_one,
    @order_unit,
    @torsion_two,
    @field_discr,
    @residue_formula⟩,
   ⟨@value_at_one,
    @erh_continuation,
    @p521_fundamental,
    @p521_invariants,
    @p521_continuation⟩,
   ⟨@dilate_injective,
    @dilate_surjective,
    @dilate_mem,
    @digit_le,
    @dilate_bound,
    @finite_points,
    @points_sandwich⟩,
   ⟨@mixed_inj,
    @mixed_norm,
    @omega_bound,
    @mixed_mem,
    @class_principal,
    @point_count⟩,
   ⟨@sqrt_ge,
    @main_pos,
    @class_limit,
    @lattice_density,
    @small_ideal,
    @class_discrepancy⟩,
   ⟨@transform_analytic,
    @transform_integrable,
    @transform_bound,
    @regular_eq⟩,
   ⟨@coeffs_sum,
    @coeffs_bigO,
    @sum_classes,
    @norm_remainder,
    @zeta_series,
    @zeta_ge_one,
    @continuation_eq⟩,
   ⟨@disc_log,
    @disc_growth,
    @height_bound,
    @sample_lower⟩,
   ⟨@residue_lower,
    @class_lower,
    @p521_size,
    @p521_class_gt_247⟩,
   ⟨@wt_sum,
    @wt_eq,
    @wt_mul,
    @sift_le,
    @euler_limit⟩,
   ⟨@zero_U,
    @positive_tsum,
    @norm_prime,
    @wt_le,
    @positive_part,
    @major_sum,
    @part_le,
    @primeLog_le,
    @major_summable,
    @positive_eLog,
    @exp_eLog⟩,
   ⟨@cauchy_average,
    @cauchy_upper,
    @coefficient_lower⟩,
   ⟨@initial_bound,
    @taylor_lower⟩,
   ⟨@residue_cutoff,
    @p521_log_bound,
    @p521_class_gt_254⟩,
   ⟨@littlewood_residue,
    @littlewood_class,
    @littlewood_class_large,
    @p521_littlewood,
    @p521_crater_gt_254⟩,
   ⟨@odd_det_rank,
    @invertible_minor,
    @modZ_rank⟩,
   ⟨@rank01,
    @rank03,
    @rank02,
    @crossing_ranks,
    @crossingBits_iff⟩,
   ⟨@depth_two,
    @crossing_upper,
    @firstHalf_card,
    @crossing_coefficient,
    @exact_mc⟩,
   ⟨@abc_vacuous,
    @subfield_obstruction,
    @exponent_fails,
    @no_uniform_exponent,
    @nonzero_saturation,
    @scale_bound,
    @scale_equality,
    @prime_gap_calibration⟩⟩

end RhoFloor.Frontier.Track78
