module

public import RhoFloor.Frontier.Track84Balance
public import RhoFloor.Frontier.Track84Batch
public import RhoFloor.Frontier.Track84Bias
public import RhoFloor.Frontier.Track84Breaker
public import RhoFloor.Frontier.Track84Budget
public import RhoFloor.Frontier.Track84Ceilings
public import RhoFloor.Frontier.Track84Chi
public import RhoFloor.Frontier.Track84ChiRank
public import RhoFloor.Frontier.Track84Cliff
public import RhoFloor.Frontier.Track84CodeBias
public import RhoFloor.Frontier.Track84Core
public import RhoFloor.Frontier.Track84Cost
public import RhoFloor.Frontier.Track84Cyclic
public import RhoFloor.Frontier.Track84DAG
public import RhoFloor.Frontier.Track84Dispatch
public import RhoFloor.Frontier.Track84Faces
public import RhoFloor.Frontier.Track84Garbage
public import RhoFloor.Frontier.Track84Glue
public import RhoFloor.Frontier.Track84Gold
public import RhoFloor.Frontier.Track84GoldInverse
public import RhoFloor.Frontier.Track84Keccak
public import RhoFloor.Frontier.Track84MDS
public import RhoFloor.Frontier.Track84Masks
public import RhoFloor.Frontier.Track84Midpoint
public import RhoFloor.Frontier.Track84Pairs
public import RhoFloor.Frontier.Track84Parity
public import RhoFloor.Frontier.Track84Pieces
public import RhoFloor.Frontier.Track84Pivot
public import RhoFloor.Frontier.Track84Powers
public import RhoFloor.Frontier.Track84Prefixes
public import RhoFloor.Frontier.Track84Quartic
public import RhoFloor.Frontier.Track84Ranks
public import RhoFloor.Frontier.Track84SL2
public import RhoFloor.Frontier.Track84Scale
public import RhoFloor.Frontier.Track84Scan
public import RhoFloor.Frontier.Track84Search
public import RhoFloor.Frontier.Track84Slices
public import RhoFloor.Frontier.Track84Spacing
public import RhoFloor.Frontier.Track84Support
public import RhoFloor.Frontier.Track84Synthesis
public import RhoFloor.Frontier.Track84Truth
public import RhoFloor.Frontier.Track84Witness

@[expose] public section
namespace RhoFloor.Track84

theorem track84_master_capstone :
    (type_of% @balanced_split) ∧
    (type_of% @bounded_section) ∧
    (type_of% @bounded_cleanup) ∧
    (type_of% @repeated) ∧
    (type_of% @copies_cost) ∧
    (type_of% @copies_section) ∧
    (type_of% @route) ∧
    (type_of% @flat_tensor) ∧
    (type_of% @bias_floor) ∧
    (type_of% @bias_ceiling) ∧
    (type_of% @analytic_rank) ∧
    (type_of% @affine_RM) ∧
    (type_of% @program_circuit) ∧
    (type_of% @product_cost) ∧
    (type_of% @breaker_cost) ∧
    (type_of% @breaker_reset) ∧
    (type_of% @breaker_varies) ∧
    (type_of% @breaker_pin) ∧
    (type_of% @breaker_inverse) ∧
    (type_of% @broken_lower) ∧
    (type_of% @broken_bounds) ∧
    (type_of% @dirty_lower) ∧
    (type_of% @dirty_optimum) ∧
    (type_of% @saved_affine) ∧
    (type_of% @singleton_bound) ∧
    (type_of% @code_ceiling) ∧
    (type_of% @exterior_ceiling) ∧
    (type_of% @forced_code_ceiling) ∧
    (type_of% @polar_bias) ∧
    (type_of% @symplectic_ceiling) ∧
    (type_of% @full_turn) ∧
    (type_of% @rotate_chi) ∧
    (type_of% @chi_equation) ∧
    (type_of% @scan_chi) ∧
    (type_of% @row_cost) ∧
    (type_of% @segment_next) ∧
    (type_of% @segment_card) ∧
    (type_of% @segment_inj) ∧
    (type_of% @trail_back) ∧
    (type_of% @trail_top) ∧
    (type_of% @top_indicator) ∧
    (type_of% @extend_dim) ∧
    (type_of% @split_bank) ∧
    (type_of% @saved_move) ∧
    (type_of% @shuffle_span) ∧
    (type_of% @shuffle_cost) ∧
    (type_of% @one_bit_cliff) ∧
    (type_of% @cube_block) ∧
    (type_of% @block_bias) ∧
    (type_of% @track61_code_wall) ∧
    (type_of% @core_width) ∧
    (type_of% @factor_extract) ∧
    (type_of% @factor_cost) ∧
    (type_of% @factor_degree) ∧
    (type_of% @universal_core) ∧
    (type_of% @bijective_core) ∧
    (type_of% @chain) ∧
    (type_of% @pad) ∧
    (type_of% @series) ∧
    (type_of% @batch) ∧
    (type_of% @products) ∧
    (type_of% @precompose) ∧
    (type_of% @subst_aff) ∧
    (type_of% @restrict_power) ∧
    (type_of% @detector) ∧
    (type_of% @rectangles) ∧
    (type_of% @cycle_forward) ∧
    (type_of% @pin_aff) ∧
    (type_of% @cyclic_exact) ∧
    (type_of% @minors_iff) ∧
    (type_of% @masked_injective) ∧
    (type_of% @masked_inverse) ∧
    (type_of% @dag_characterization) ∧
    (type_of% @routed_parity) ∧
    (type_of% @routed_product) ∧
    (type_of% @parity_upper) ∧
    (type_of% @hole_sum) ∧
    (type_of% @vertex_forced) ∧
    (type_of% @third_low) ∧
    (type_of% @inv4_correct) ∧
    (type_of% @inv4_rank) ∧
    (type_of% @inv4_cost) ∧
    (type_of% @inv4_pair) ∧
    (type_of% @aux_span) ∧
    (type_of% @aux_start) ∧
    (type_of% @dirty_compile) ∧
    (type_of% @cost_subst) ∧
    (type_of% @dirty_trade) ∧
    (type_of% @order_three) ∧
    (type_of% @uniform_three) ∧
    (type_of% @flat_same) ∧
    (type_of% @observable_bound) ∧
    (type_of% @stitch) ∧
    (type_of% @lift_aff) ∧
    (type_of% @lift_code) ∧
    (type_of% @glue_core) ∧
    (type_of% @gold_derivative) ∧
    (type_of% @gold_quadratic) ∧
    (type_of% @gold_kernel) ∧
    (type_of% @gold_bias) ∧
    (type_of% @gold_bounds) ∧
    (type_of% @complement_exp) ∧
    (type_of% @inv_high) ∧
    (type_of% @gold_inverse_lower) ∧
    (type_of% @row_low) ∧
    (type_of% @row_identity) ∧
    (type_of% @row_exact) ∧
    (type_of% @chi_exact) ∧
    (type_of% @odd_keccak) ∧
    (type_of% @parity_many_forward) ∧
    (type_of% @test_square) ∧
    (type_of% @test_lane) ∧
    (type_of% @parity_many_lower) ∧
    (type_of% @parity_many_exact) ∧
    (type_of% @mask_drop) ∧
    (type_of% @mask_ceiling) ∧
    (type_of% @split_trace) ∧
    (type_of% @trace_degree) ∧
    (type_of% @trace_separates) ∧
    (type_of% @four_lower) ∧
    (type_of% @four_dirty) ∧
    (type_of% @four_clean) ∧
    (type_of% @duo_cost) ∧
    (type_of% @duo_exact) ∧
    (type_of% @chi5_pair) ∧
    (type_of% @cyclic_pair) ∧
    (type_of% @lane_sum) ∧
    (type_of% @agree_sum) ∧
    (type_of% @restore_lane) ∧
    (type_of% @lane_input) ∧
    (type_of% @parity_forward) ∧
    (type_of% @charge_mem) ∧
    (type_of% @supplied) ∧
    (type_of% @charge_at) ∧
    (type_of% @routes_exist) ∧
    (type_of% @affine_three) ∧
    (type_of% @pieces) ∧
    (type_of% @large_piece) ∧
    (type_of% @select_hit) ∧
    (type_of% @select_cost) ∧
    (type_of% @polar_diagonal) ∧
    (type_of% @flag_zero) ∧
    (type_of% @pivot_live) ∧
    (type_of% @pivot_dead) ∧
    (type_of% @exp_arith) ∧
    (type_of% @exp_inverse) ∧
    (type_of% @tr_outputs) ∧
    (type_of% @tr_step) ∧
    (type_of% @tr_pow_step) ∧
    (type_of% @tr_inv_degree) ∧
    (type_of% @plain_base) ∧
    (type_of% @one_low) ∧
    (type_of% @add_low) ∧
    (type_of% @two_low) ∧
    (type_of% @separated_prefix) ∧
    (type_of% @test_image) ∧
    (type_of% @forced_quartic) ∧
    (type_of% @no_cubic_section) ∧
    (type_of% @increment) ∧
    (type_of% @rank_witness) ∧
    (type_of% @constant_aff) ∧
    (type_of% @pure_left) ∧
    (type_of% @pure_right) ∧
    (type_of% @duo_lower) ∧
    (type_of% @sl2_table) ∧
    (type_of% @sl2_invariance) ∧
    (type_of% @flipped) ∧
    (type_of% @quadratic_low) ∧
    (type_of% @gate_low) ∧
    (type_of% @flip_factor) ∧
    (type_of% @second_low) ∧
    (type_of% @relabel_cost) ∧
    (type_of% @cliff_family) ∧
    (type_of% @cliff64) ∧
    (type_of% @cliff_limit) ∧
    (type_of% @uniform_batch_limit) ∧
    (type_of% @scan_cost) ∧
    (type_of% @scan_correct) ∧
    (type_of% @cycle_cost) ∧
    (type_of% @twoPass_left) ∧
    (type_of% @twoPass_section) ∧
    (type_of% @pivot_identity) ∧
    (type_of% @polar_shift) ∧
    (type_of% @recovery_correct) ∧
    (type_of% @pivot_program) ∧
    (type_of% @universal_search) ∧
    (type_of% @flip_regular) ∧
    (type_of% @slice_aff) ∧
    (type_of% @difference_aff) ∧
    (type_of% @affine_criterion) ∧
    (type_of% @quadratic_unmixed) ∧
    (type_of% @marks_size) ∧
    (type_of% @prev_mark) ∧
    (type_of% @dist_after) ∧
    (type_of% @dist_between) ∧
    (type_of% @exposed_size) ∧
    (type_of% @operand_space) ∧
    (type_of% @relative_complement) ∧
    (type_of% @retract_sum) ∧
    (type_of% @evaluate_aff) ∧
    (type_of% @encode_same) ∧
    (type_of% @full_code) ∧
    (type_of% @split_synthesis) ∧
    (type_of% @section_synthesis) ∧
    (type_of% @triangle_size) ∧
    (type_of% @inner_point) ∧
    (type_of% @inner_origin) ∧
    (type_of% @inner_add) ∧
    (type_of% @polar_expand) ∧
    (type_of% @symmetric_sum) ∧
    (type_of% @universal_upper) ∧
    (type_of% @read_at) ∧
    (type_of% @read_triangle) ∧
    (type_of% @universal_exact) ∧
    (type_of% @dist_zero) ∧
    (type_of% @dist_inj) ∧
    (type_of% @dist_next) ∧
    (type_of% @cycle_solve) ∧
    (type_of% @forced_eq) ∧
    (type_of% @cycle_witness) ∧
    (type_of% @cycle_lower) :=
  ⟨@balanced_split,
   @bounded_section,
   @bounded_cleanup,
   @repeated,
   @copies_cost,
   @copies_section,
   @route,
   @flat_tensor,
   @bias_floor,
   @bias_ceiling,
   @analytic_rank,
   @affine_RM,
   @program_circuit,
   @product_cost,
   @breaker_cost,
   @breaker_reset,
   @breaker_varies,
   @breaker_pin,
   @breaker_inverse,
   @broken_lower,
   @broken_bounds,
   @dirty_lower,
   @dirty_optimum,
   @saved_affine,
   @singleton_bound,
   @code_ceiling,
   @exterior_ceiling,
   @forced_code_ceiling,
   @polar_bias,
   @symplectic_ceiling,
   @full_turn,
   @rotate_chi,
   @chi_equation,
   @scan_chi,
   @row_cost,
   @segment_next,
   @segment_card,
   @segment_inj,
   @trail_back,
   @trail_top,
   @top_indicator,
   @extend_dim,
   @split_bank,
   @saved_move,
   @shuffle_span,
   @shuffle_cost,
   @one_bit_cliff,
   @cube_block,
   @block_bias,
   @track61_code_wall,
   @core_width,
   @factor_extract,
   @factor_cost,
   @factor_degree,
   @universal_core,
   @bijective_core,
   @chain,
   @pad,
   @series,
   @batch,
   @products,
   @precompose,
   @subst_aff,
   @restrict_power,
   @detector,
   @rectangles,
   @cycle_forward,
   @pin_aff,
   @cyclic_exact,
   @minors_iff,
   @masked_injective,
   @masked_inverse,
   @dag_characterization,
   @routed_parity,
   @routed_product,
   @parity_upper,
   @hole_sum,
   @vertex_forced,
   @third_low,
   @inv4_correct,
   @inv4_rank,
   @inv4_cost,
   @inv4_pair,
   @aux_span,
   @aux_start,
   @dirty_compile,
   @cost_subst,
   @dirty_trade,
   @order_three,
   @uniform_three,
   @flat_same,
   @observable_bound,
   @stitch,
   @lift_aff,
   @lift_code,
   @glue_core,
   @gold_derivative,
   @gold_quadratic,
   @gold_kernel,
   @gold_bias,
   @gold_bounds,
   @complement_exp,
   @inv_high,
   @gold_inverse_lower,
   @row_low,
   @row_identity,
   @row_exact,
   @chi_exact,
   @odd_keccak,
   @parity_many_forward,
   @test_square,
   @test_lane,
   @parity_many_lower,
   @parity_many_exact,
   @mask_drop,
   @mask_ceiling,
   @split_trace,
   @trace_degree,
   @trace_separates,
   @four_lower,
   @four_dirty,
   @four_clean,
   @duo_cost,
   @duo_exact,
   @chi5_pair,
   @cyclic_pair,
   @lane_sum,
   @agree_sum,
   @restore_lane,
   @lane_input,
   @parity_forward,
   @charge_mem,
   @supplied,
   @charge_at,
   @routes_exist,
   @affine_three,
   @pieces,
   @large_piece,
   @select_hit,
   @select_cost,
   @polar_diagonal,
   @flag_zero,
   @pivot_live,
   @pivot_dead,
   @exp_arith,
   @exp_inverse,
   @tr_outputs,
   @tr_step,
   @tr_pow_step,
   @tr_inv_degree,
   @plain_base,
   @one_low,
   @add_low,
   @two_low,
   @separated_prefix,
   @test_image,
   @forced_quartic,
   @no_cubic_section,
   @increment,
   @rank_witness,
   @constant_aff,
   @pure_left,
   @pure_right,
   @duo_lower,
   @sl2_table,
   @sl2_invariance,
   @flipped,
   @quadratic_low,
   @gate_low,
   @flip_factor,
   @second_low,
   @relabel_cost,
   @cliff_family,
   @cliff64,
   @cliff_limit,
   @uniform_batch_limit,
   @scan_cost,
   @scan_correct,
   @cycle_cost,
   @twoPass_left,
   @twoPass_section,
   @pivot_identity,
   @polar_shift,
   @recovery_correct,
   @pivot_program,
   @universal_search,
   @flip_regular,
   @slice_aff,
   @difference_aff,
   @affine_criterion,
   @quadratic_unmixed,
   @marks_size,
   @prev_mark,
   @dist_after,
   @dist_between,
   @exposed_size,
   @operand_space,
   @relative_complement,
   @retract_sum,
   @evaluate_aff,
   @encode_same,
   @full_code,
   @split_synthesis,
   @section_synthesis,
   @triangle_size,
   @inner_point,
   @inner_origin,
   @inner_add,
   @polar_expand,
   @symmetric_sum,
   @universal_upper,
   @read_at,
   @read_triangle,
   @universal_exact,
   @dist_zero,
   @dist_inj,
   @dist_next,
   @cycle_solve,
   @forced_eq,
   @cycle_witness,
   @cycle_lower⟩

end RhoFloor.Track84
