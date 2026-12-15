module

public import RhoFloor.Frontier.Track70Sharp
public import RhoFloor.Frontier.Track70Geometry
public import RhoFloor.Frontier.Track70Popa
public import RhoFloor.Frontier.Track70Nerve
public import RhoFloor.Frontier.Track70Khovanov
public import RhoFloor.Frontier.Track70Rigidity

@[expose] public section

namespace RhoFloor.Track70

/-- All the finite-dimensional statements, including the circuit model,
the quotient formula, the sharp example and the hypotheses on the polar map. -/
theorem track70_master_capstone :
    ((type_of% @cancel₂) ∧
     (type_of% @swap₂) ∧
     (type_of% @bit_sq) ∧
     (type_of% @bit_sub) ∧
     (type_of% @sign_sq) ∧
     (type_of% @sign_mul) ∧
     (type_of% @sign_inj) ∧
     (type_of% @sign_le) ∧
     (type_of% @phase_zero) ∧
     (type_of% @phase_one) ∧
     (type_of% @mean_eq) ∧
     (type_of% @mean_add) ∧
     (type_of% @mean_left) ∧
     (type_of% @mean_prod) ∧
     (type_of% @mean_sum) ∧
     (type_of% @mean_strict) ∧
     (type_of% @corr_one) ∧
     (type_of% @corr_sq_one) ∧
     (type_of% @corr_sq_le) ∧
     (type_of% @diff_val) ∧
     (type_of% @diff_sym) ∧
     (type_of% @area_sym) ∧
     (type_of% @area_self) ∧
     (type_of% @area_zero) ∧
     (type_of% @area_add) ∧
     (type_of% @dual_card) ∧
     (type_of% @shift_mean) ∧
     (type_of% @orth) ∧
     (type_of% @fourier_inv) ∧
     (type_of% @correlation) ∧
     (type_of% @parseval) ∧
     (type_of% @mass_range) ∧
     (type_of% @mass_zero) ∧
     (type_of% @xi_walsh) ∧
     (type_of% @row_sum) ∧
     (type_of% @row_twist) ∧
     (type_of% @self_dual)) ∧
    ((type_of% @polar) ∧
     (type_of% @arf_vanish) ∧
     (type_of% @supported_arf) ∧
     (type_of% @triangle) ∧
     (type_of% @triangle_zero) ∧
     (type_of% @stab_iff) ∧
     (type_of% @mem_stab) ∧
     (type_of% @support_perp) ∧
     (type_of% @isotropic) ∧
     (type_of% @test_stab) ∧
     (type_of% @mass_coset) ∧
     (type_of% @radical_iff) ∧
     (type_of% @coset_iff) ∧
     (type_of% @reduced_nondegenerate) ∧
     (type_of% @affine_step) ∧
     (type_of% @slope_step) ∧
     (type_of% @graph_stab) ∧
     (type_of% @lagrangian_iff)) ∧
    ((type_of% @score_le) ∧
     (type_of% @pair_le) ∧
     (type_of% @peak_upper) ∧
     (type_of% @peak_nonneg) ∧
     (type_of% @peak_attain) ∧
     (type_of% @partner) ∧
     (type_of% @single_le) ∧
     (type_of% @pair_out) ∧
     (type_of% @peak_zero) ∧
     (type_of% @quad_zero) ∧
     (type_of% @plane_le) ∧
     (type_of% @mw_formula) ∧
     (type_of% @half_of_peak) ∧
     (type_of% @half_of_pair) ∧
     (type_of% @peak_transport) ∧
     (type_of% @capacity_equiv) ∧
     (type_of% @gl_invariance) ∧
     (type_of% @polar_sym) ∧
     (type_of% @shear_area) ∧
     (type_of% @quadratic_invariance) ∧
     (type_of% @linear_invariance)) ∧
    ((type_of% @split_point) ∧
     (type_of% @area_join) ∧
     (type_of% @tensor_mass) ∧
     (type_of% @tensor_peak) ∧
     (type_of% @product_law) ∧
     (type_of% @tensor_quad) ∧
     (type_of% @dummy)) ∧
    ((type_of% @reduced_alt) ∧
     (type_of% @reduced_sym) ∧
     (type_of% @reduced_add) ∧
     (type_of% @reduced_formula) ∧
     (type_of% @translate) ∧
     (type_of% @sign_pair) ∧
     (type_of% @signed_bound) ∧
     (type_of% @anti_norm) ∧
     (type_of% @peak_lt_one) ∧
     (type_of% @capacity_range) ∧
     (type_of% @zero_iff) ∧
     (type_of% @curvature_zero) ∧
     (type_of% @tensor_moment) ∧
     (type_of% @cylinder_identity)) ∧
    ((type_of% @supported_shift) ∧
     (type_of% @row_bound) ∧
     (type_of% @choose_spike) ∧
     (type_of% @anti_count) ∧
     (type_of% @twist_bound) ∧
     (type_of% @spike_ceiling) ∧
     (type_of% @ceiling) ∧
     (type_of% @bit_ceiling)) ∧
    ((type_of% @Bad.peak_lt) ∧
     (type_of% @Bad.single) ∧
     (type_of% @Bad.commute) ∧
     (type_of% @Bad.spike) ∧
     (type_of% @Bad.card) ∧
     (type_of% @split_sum) ∧
     (type_of% @half_grid) ∧
     (type_of% @test_period) ∧
     (type_of% @xi_grid) ∧
     (type_of% @xi_gap) ∧
     (type_of% @small_heavy) ∧
     (type_of% @small_wall)) ∧
    ((type_of% @fixed_mul) ∧
     (type_of% @const_cases) ∧
     (type_of% @fixed_step) ∧
     (type_of% @affine_fixed) ∧
     (type_of% @mul_low) ∧
     (type_of% @polar_step) ∧
     (type_of% @const_polar) ∧
     (type_of% @compress) ∧
     (type_of% @compress_steps) ∧
     (type_of% @toggle_corr) ∧
     (type_of% @mass_adjust) ∧
     (type_of% @gate_heavy) ∧
     (type_of% @branch_sum) ∧
     (type_of% @branch_heavy) ∧
     (type_of% @balanced_pair) ∧
     (type_of% @Bad.blind)) ∧
    ((type_of% @OneGate.low) ∧
     (type_of% @OneGate.controls) ∧
     (type_of% @controlled_wall) ∧
     (type_of% @translated_heavy) ∧
     (type_of% @exclusive_wall) ∧
     (type_of% @balanced_wall) ∧
     (type_of% @product_wall)) ∧
    ((type_of% @twice_fn) ∧
     (type_of% @fn_sq) ∧
     (type_of% @peel) ∧
     (type_of% @peel_product) ∧
     (type_of% @remove_feedback) ∧
     (type_of% @affine_one) ∧
     (type_of% @stage_one) ∧
     (type_of% @stage_low) ∧
     (type_of% @stage_split) ∧
     (type_of% @substitute_wire) ∧
     (type_of% @dressed_wall) ∧
     (type_of% @parallel_wall) ∧
     (type_of% @nested_wall) ∧
     (type_of% @final_stage) ∧
     (type_of% @three_gates) ∧
     (type_of% @pad) ∧
     (type_of% @fanout_wall)) ∧
    ((type_of% @three_bit_bound) ∧
     (type_of% @ccz_not_quad) ∧
     (type_of% @sharp_wall)) ∧
    ((type_of% @purity_avg) ∧
     (type_of% @hs_conditional) ∧
     (type_of% @popa_purity) ∧
     (type_of% @local_xi) ∧
     (type_of% @pauli_purity) ∧
     (type_of% @popa_entanglement) ∧
     (type_of% @purity_flip) ∧
     (type_of% @purity_diag) ∧
     (type_of% @purity_ceiling)) ∧
    ((type_of% @quad_third) ∧
     (type_of% @nerve_down) ∧
     (type_of% @flat_add) ∧
     (type_of% @nerve_quad) ∧
     (type_of% @nerve_linear) ∧
     (type_of% @third_pull) ∧
     (type_of% @flat_agl) ∧
     (type_of% @nerve_agl) ∧
     (type_of% @cone) ∧
     (type_of% @contractible)) ∧
    ((type_of% @Kh.linear_bit) ∧
     (type_of% @Kh.mono) ∧
     (type_of% @Kh.edge_eq) ∧
     (type_of% @Kh.merge_iso) ∧
     (type_of% @Kh.onto) ∧
     (type_of% @Kh.delta_project) ∧
     (type_of% @Kh.raw_square) ∧
     (type_of% @Kh.square_zero) ∧
     (type_of% @Kh.lower_project) ∧
     (type_of% @Kh.raw_contract) ∧
     (type_of% @Kh.contraction) ∧
     (type_of% @Kh.delta_degree) ∧
     (type_of% @Kh.lower_degree) ∧
     (type_of% @Kh.vanishing) ∧
     (type_of% @Kh.variable_vanishing)) ∧
    ((type_of% @floquet_kernel) ∧
     (type_of% @quadratic_gauss) ∧
     (type_of% @bent_norm) ∧
     (type_of% @uniform_walsh) ∧
     (type_of% @polar_shift) ∧
     (type_of% @entry) ∧
     (type_of% @exponent_sum) ∧
     (type_of% @floquet_square) ∧
     (type_of% @gauss_inv) ∧
     (type_of% @gauss_orth) ∧
     (type_of% @floquet_isometry) ∧
     (type_of% @floquet_cube)) ∧
    ((type_of% @gauss_translate) ∧
     (type_of% @bridge_translate) ∧
     (type_of% @bridge_cube) ∧
     (type_of% @floquet_rigid) ∧
     (type_of% @bent_floquet_iff)) :=
  ⟨⟨@cancel₂,
    @swap₂,
    @bit_sq,
    @bit_sub,
    @sign_sq,
    @sign_mul,
    @sign_inj,
    @sign_le,
    @phase_zero,
    @phase_one,
    @mean_eq,
    @mean_add,
    @mean_left,
    @mean_prod,
    @mean_sum,
    @mean_strict,
    @corr_one,
    @corr_sq_one,
    @corr_sq_le,
    @diff_val,
    @diff_sym,
    @area_sym,
    @area_self,
    @area_zero,
    @area_add,
    @dual_card,
    @shift_mean,
    @orth,
    @fourier_inv,
    @correlation,
    @parseval,
    @mass_range,
    @mass_zero,
    @xi_walsh,
    @row_sum,
    @row_twist,
    @self_dual⟩,
   ⟨@polar,
    @arf_vanish,
    @supported_arf,
    @triangle,
    @triangle_zero,
    @stab_iff,
    @mem_stab,
    @support_perp,
    @isotropic,
    @test_stab,
    @mass_coset,
    @radical_iff,
    @coset_iff,
    @reduced_nondegenerate,
    @affine_step,
    @slope_step,
    @graph_stab,
    @lagrangian_iff⟩,
   ⟨@score_le,
    @pair_le,
    @peak_upper,
    @peak_nonneg,
    @peak_attain,
    @partner,
    @single_le,
    @pair_out,
    @peak_zero,
    @quad_zero,
    @plane_le,
    @mw_formula,
    @half_of_peak,
    @half_of_pair,
    @peak_transport,
    @capacity_equiv,
    @gl_invariance,
    @polar_sym,
    @shear_area,
    @quadratic_invariance,
    @linear_invariance⟩,
   ⟨@split_point,
    @area_join,
    @tensor_mass,
    @tensor_peak,
    @product_law,
    @tensor_quad,
    @dummy⟩,
   ⟨@reduced_alt,
    @reduced_sym,
    @reduced_add,
    @reduced_formula,
    @translate,
    @sign_pair,
    @signed_bound,
    @anti_norm,
    @peak_lt_one,
    @capacity_range,
    @zero_iff,
    @curvature_zero,
    @tensor_moment,
    @cylinder_identity⟩,
   ⟨@supported_shift,
    @row_bound,
    @choose_spike,
    @anti_count,
    @twist_bound,
    @spike_ceiling,
    @ceiling,
    @bit_ceiling⟩,
   ⟨@Bad.peak_lt,
    @Bad.single,
    @Bad.commute,
    @Bad.spike,
    @Bad.card,
    @split_sum,
    @half_grid,
    @test_period,
    @xi_grid,
    @xi_gap,
    @small_heavy,
    @small_wall⟩,
   ⟨@fixed_mul,
    @const_cases,
    @fixed_step,
    @affine_fixed,
    @mul_low,
    @polar_step,
    @const_polar,
    @compress,
    @compress_steps,
    @toggle_corr,
    @mass_adjust,
    @gate_heavy,
    @branch_sum,
    @branch_heavy,
    @balanced_pair,
    @Bad.blind⟩,
   ⟨@OneGate.low,
    @OneGate.controls,
    @controlled_wall,
    @translated_heavy,
    @exclusive_wall,
    @balanced_wall,
    @product_wall⟩,
   ⟨@twice_fn,
    @fn_sq,
    @peel,
    @peel_product,
    @remove_feedback,
    @affine_one,
    @stage_one,
    @stage_low,
    @stage_split,
    @substitute_wire,
    @dressed_wall,
    @parallel_wall,
    @nested_wall,
    @final_stage,
    @three_gates,
    @pad,
    @fanout_wall⟩,
   ⟨@three_bit_bound,
    @ccz_not_quad,
    @sharp_wall⟩,
   ⟨@purity_avg,
    @hs_conditional,
    @popa_purity,
    @local_xi,
    @pauli_purity,
    @popa_entanglement,
    @purity_flip,
    @purity_diag,
    @purity_ceiling⟩,
   ⟨@quad_third,
    @nerve_down,
    @flat_add,
    @nerve_quad,
    @nerve_linear,
    @third_pull,
    @flat_agl,
    @nerve_agl,
    @cone,
    @contractible⟩,
   ⟨@Kh.linear_bit,
    @Kh.mono,
    @Kh.edge_eq,
    @Kh.merge_iso,
    @Kh.onto,
    @Kh.delta_project,
    @Kh.raw_square,
    @Kh.square_zero,
    @Kh.lower_project,
    @Kh.raw_contract,
    @Kh.contraction,
    @Kh.delta_degree,
    @Kh.lower_degree,
    @Kh.vanishing,
    @Kh.variable_vanishing⟩,
   ⟨@floquet_kernel,
    @quadratic_gauss,
    @bent_norm,
    @uniform_walsh,
    @polar_shift,
    @entry,
    @exponent_sum,
    @floquet_square,
    @gauss_inv,
    @gauss_orth,
    @floquet_isometry,
    @floquet_cube⟩,
   ⟨@gauss_translate,
    @bridge_translate,
    @bridge_cube,
    @floquet_rigid,
    @bent_floquet_iff⟩⟩

end RhoFloor.Track70
