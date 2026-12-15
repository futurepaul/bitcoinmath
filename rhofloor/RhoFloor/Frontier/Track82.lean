module

public import RhoFloor.Frontier.Track82AffineProducts
public import RhoFloor.Frontier.Track82Asymmetric
public import RhoFloor.Frontier.Track82Batch
public import RhoFloor.Frontier.Track82Capacity
public import RhoFloor.Frontier.Track82Catalytic
public import RhoFloor.Frontier.Track82Chart
public import RhoFloor.Frontier.Track82Code
public import RhoFloor.Frontier.Track82Cubic
public import RhoFloor.Frontier.Track82Decoder
public import RhoFloor.Frontier.Track82Direct
public import RhoFloor.Frontier.Track82Dirty
public import RhoFloor.Frontier.Track82Duality
public import RhoFloor.Frontier.Track82Encoding
public import RhoFloor.Frontier.Track82Family
public import RhoFloor.Frontier.Track82Five
public import RhoFloor.Frontier.Track82Hops
public import RhoFloor.Frontier.Track82Idempotence
public import RhoFloor.Frontier.Track82Interpolate
public import RhoFloor.Frontier.Track82Kronecker
public import RhoFloor.Frontier.Track82Leading
public import RhoFloor.Frontier.Track82Mixed
public import RhoFloor.Frontier.Track82Moore
public import RhoFloor.Frontier.Track82Newton
public import RhoFloor.Frontier.Track82Parity
public import RhoFloor.Frontier.Track82Plane
public import RhoFloor.Frontier.Track82Plotkin
public import RhoFloor.Frontier.Track82Power
public import RhoFloor.Frontier.Track82Prescription
public import RhoFloor.Frontier.Track82Rates
public import RhoFloor.Frontier.Track82Raw
public import RhoFloor.Frontier.Track82Routing
public import RhoFloor.Frontier.Track82Savings
public import RhoFloor.Frontier.Track82Separation
public import RhoFloor.Frontier.Track82Shift
public import RhoFloor.Frontier.Track82Signals
public import RhoFloor.Frontier.Track82Swaps
public import RhoFloor.Frontier.Track82Tellegen
public import RhoFloor.Frontier.Track82Tree

@[expose] public section
noncomputable section
namespace RhoFloor.Track82

/-- Each leaf is the full statement and the named proof of a component result. -/
theorem track82_master_capstone :
    ((((((((type_of% @affine_plotkin ∧
    type_of% @affine_four) ∧
    (type_of% @affine_switch ∧
    type_of% @orbit)) ∧
    ((type_of% @orbit_count ∧
    type_of% @unbalanced) ∧
    (type_of% @ceiling_counterexample ∧
    type_of% @count_exact))) ∧
    (((type_of% @count_small ∧
    type_of% @multipoint) ∧
    (type_of% @binary_multiplier ∧
    type_of% @mu_model)) ∧
    ((type_of% @batch ∧
    type_of% @gv_seven) ∧
    (type_of% @gv_eight ∧
    type_of% @message_ball)))) ∧
    ((((type_of% @row_budget ∧
    type_of% @row_budget_first) ∧
    (type_of% @cm_identity ∧
    type_of% @multilinear)) ∧
    ((type_of% @cm_line ∧
    type_of% @restore_step) ∧
    (type_of% @restore_node ∧
    type_of% @chart))) ∧
    (((type_of% @complement ∧
    type_of% @rs_distance) ∧
    (type_of% @Slice.high ∧
    type_of% @Slice.rigid)) ∧
    ((type_of% @twice_flip ∧
    type_of% @controls) ∧
    (type_of% @endpoints ∧
    (type_of% @dirty_lower ∧
    type_of% @clean_iff_mixed)))))) ∧
    (((((type_of% @hierarchy ∧
    type_of% @clean_lower) ∧
    (type_of% @Plan.fits_point ∧
    type_of% @Plan.unique_tag)) ∧
    ((type_of% @Plan.unpack_scramble ∧
    type_of% @Plan.candidate_point) ∧
    (type_of% @Plan.decode_encode ∧
    type_of% @Plan.decode_outside))) ∧
    (((type_of% @Plan.local_correct ∧
    type_of% @affine_parity) ∧
    (type_of% @polar_direct ∧
    type_of% @asPoly_single)) ∧
    ((type_of% @convolution_floor ∧
    type_of% @convolution_upper) ∧
    (type_of% @mul_two_exact ∧
    type_of% @mul_two_amort)))) ∧
    ((((type_of% @diff_apply ∧
    type_of% @fixed_bank) ∧
    (type_of% @const_delta ∧
    type_of% @change_product)) ∧
    ((type_of% @exchange_extra ∧
    type_of% @middle_product) ∧
    (type_of% @first_shift ∧
    type_of% @dirty_four))) ∧
    (((type_of% @inv_read ∧
    type_of% @inv_power) ∧
    (type_of% @full_pow ∧
    type_of% @full_one)) ∧
    ((type_of% @pow_dual ∧
    type_of% @fpow_signal) ∧
    (type_of% @vanish_above ∧
    (type_of% @inverse_coeff ∧
    type_of% @reconstruct))))))) ∧
    ((((((type_of% @degree_spectrum ∧
    type_of% @dual_degree) ∧
    (type_of% @inverse_separation ∧
    type_of% @inverse_floor)) ∧
    ((type_of% @inverse_minimum ∧
    type_of% @Plan.left_size) ∧
    (type_of% @Plan.right_size ∧
    type_of% @Plan.patch_off))) ∧
    (((type_of% @Plan.face_size ∧
    type_of% @Plan.free) ∧
    (type_of% @Plan.at_zero ∧
    type_of% @Plan.read_payload)) ∧
    ((type_of% @Plan.read_header ∧
    type_of% @Plan.recover_tag) ∧
    (type_of% @Plan.recover_data ∧
    type_of% @Plan.disjoint)))) ∧
    ((((type_of% @strong_parameters ∧
    type_of% @first_parameters) ∧
    (type_of% @uniform_family ∧
    type_of% @endpoint)) ∧
    ((type_of% @raw_five ∧
    type_of% @Walk.join) ∧
    (type_of% @Walk.pad ∧
    type_of% @to_walk))) ∧
    (((type_of% @Hop.ends ∧
    type_of% @affine_quadratic) ∧
    (type_of% @Hop.quadratic ∧
    type_of% @one_extra)) ∧
    ((type_of% @last_hop ∧
    type_of% @clean_three) ∧
    (type_of% @term_mul ∧
    (type_of% @anf_wire ∧
    type_of% @anf_cons)))))) ∧
    (((((type_of% @anf_add ∧
    type_of% @anf_normal) ∧
    (type_of% @anf_mul ∧
    type_of% @leading_program)) ∧
    ((type_of% @five_program ∧
    type_of% @bank) ∧
    (type_of% @Signal.amap ∧
    type_of% @PolyWord.up))) ∧
    (((type_of% @PolyWord.atPoint ∧
    type_of% @PolyWord.transform) ∧
    (type_of% @PolyWord.add ∧
    type_of% @PolyWord.term)) ∧
    ((type_of% @interpolation ∧
    type_of% @interpolate_word) ∧
    (type_of% @poly_product ∧
    type_of% @unit_product)))) ∧
    ((((type_of% @transpose ∧
    type_of% @chunk_degree) ∧
    (type_of% @chunk_word ∧
    type_of% @expand_chunks)) ∧
    ((type_of% @pack_degree ∧
    type_of% @pack_word) ∧
    (type_of% @expand_one ∧
    type_of% @expand_product))) ∧
    (((type_of% @decode_word ∧
    type_of% @kw_raw) ∧
    (type_of% @blocks_spec ∧
    type_of% @kronecker_winograd)) ∧
    ((type_of% @masks_four ∧
    type_of% @masks_five) ∧
    (type_of% @four_failure ∧
    (type_of% @five_failure ∧
    type_of% @Plan.point_linear)))))))) ∧
    (((((((type_of% @Plan.without_salt ∧
    type_of% @Plan.block) ∧
    (type_of% @middle ∧
    type_of% @moore_ceiling)) ∧
    ((type_of% @support_ceiling ∧
    type_of% @moore_log) ∧
    (type_of% @cut_dvd ∧
    type_of% @cut_lt))) ∧
    (((type_of% @newton_step ∧
    type_of% @poly_square) ∧
    (type_of% @reciprocal ∧
    type_of% @geometric_read)) ∧
    ((type_of% @blind_coord ∧
    type_of% @pulse_perm) ∧
    (type_of% @pulse_even ∧
    type_of% @spare)))) ∧
    ((((type_of% @path_sign ∧
    type_of% @no_aux_even) ∧
    (type_of% @plane_cost ∧
    type_of% @plane_witness)) ∧
    ((type_of% @balanced_ceiling ∧
    type_of% @capped_budgets) ∧
    (type_of% @equal_budgets ∧
    type_of% @probe_add))) ∧
    (((type_of% @polar_read ∧
    type_of% @polar_weight) ∧
    (type_of% @half_active ∧
    type_of% @block_total)) ∧
    ((type_of% @plotkin ∧
    type_of% @f4_product) ∧
    (type_of% @quadratic_four ∧
    (type_of% @unpack_power ∧
    type_of% @unpack_eval)))))) ∧
    (((((type_of% @eval_unpack ∧
    type_of% @deg_unpack) ∧
    (type_of% @poly_of_linear ∧
    type_of% @PolyWord.evalAt)) ∧
    ((type_of% @raw_to_multiplier ∧
    type_of% @mu_le) ∧
    (type_of% @raw_bound ∧
    type_of% @Plan.triangular))) ∧
    (((type_of% @Plan.read_bit ∧
    type_of% @Plan.realizes) ∧
    (type_of% @Plan.detects ∧
    type_of% @height_growth)) ∧
    ((type_of% @logStar_spec ∧
    type_of% @kw_step) ∧
    (type_of% @elementary_mu ∧
    type_of% @mc_rate)))) ∧
    ((((type_of% @clean_rate ∧
    type_of% @scalar_improvement) ∧
    (type_of% @reversible_improvement ∧
    type_of% @elementary_rate)) ∧
    ((type_of% @linear_rate ∧
    type_of% @Raw.narrow) ∧
    (type_of% @bit_signal ∧
    type_of% @PolyWord.get))) ∧
    (((type_of% @raw_one ∧
    type_of% @PolyWord.fixed) ∧
    (type_of% @PolyWord.sub ∧
    type_of% @karatsuba)) ∧
    ((type_of% @raw_two ∧
    type_of% @raw_three) ∧
    (type_of% @raw_four ∧
    (type_of% @cyclic_raw ∧
    type_of% @linear_shift))))))) ∧
    ((((((type_of% @rank_step ∧
    type_of% @rank_growth) ∧
    (type_of% @stable ∧
    type_of% @split_range)) ∧
    ((type_of% @butterfly ∧
    type_of% @radix_work) ∧
    (type_of% @stations ∧
    type_of% @raw_six))) ∧
    (((type_of% @raw_seven ∧
    type_of% @raw_thirty) ∧
    (type_of% @raw_dyadic ∧
    type_of% @raw_range)) ∧
    ((type_of% @raw_tail ∧
    type_of% @tail_bound) ∧
    (type_of% @beats_mc ∧
    type_of% @beats_clean)))) ∧
    ((((type_of% @at_forty ∧
    type_of% @at_255) ∧
    (type_of% @path_clean4 ∧
    type_of% @path_clean5)) ∧
    ((type_of% @path_dirty4 ∧
    type_of% @path_dirty5) ∧
    (type_of% @cubic_swap ∧
    type_of% @no_aux_odd))) ∧
    (((type_of% @separation_four ∧
    type_of% @separation_five) ∧
    (type_of% @decode_cost ∧
    type_of% @pack_ready)) ∧
    ((type_of% @pack_small ∧
    type_of% @pack_coeff) ∧
    (type_of% @rotate_coeff ∧
    (type_of% @undo_shift ∧
    type_of% @rotate_cost)))))) ∧
    (((((type_of% @cyclic_cost ∧
    type_of% @rotate_floor) ∧
    (type_of% @Signal.up ∧
    type_of% @Signal.read)) ∧
    ((type_of% @sigConst ∧
    type_of% @sigZero) ∧
    (type_of% @sigSum ∧
    type_of% @Signal.map))) ∧
    (((type_of% @Signal.scale ∧
    type_of% @Signal.frob) ∧
    (type_of% @Signal.product ∧
    type_of% @sigBits)) ∧
    ((type_of% @Signal.vanish ∧
    type_of% @Plan.exchange_on) ∧
    (type_of% @Plan.exchange_off ∧
    type_of% @Plan.exchange_twice)))) ∧
    ((((type_of% @Plan.inverse_eq ∧
    type_of% @Plan.perm_on) ∧
    (type_of% @Plan.perm_off ∧
    type_of% @Plan.even)) ∧
    ((type_of% @Plan.change_sum ∧
    type_of% @two_leaves) ∧
    (type_of% @join_trees ∧
    type_of% @subproduct))) ∧
    (((type_of% @call_step ∧
    type_of% @call_floor) ∧
    (type_of% @tree_eval ∧
    type_of% @calls_eight)) ∧
    ((type_of% @disjoint_paths ∧
    type_of% @replay_tax) ∧
    (type_of% @witness_numbers ∧
    (type_of% @reverse_wall ∧
    type_of% @space_exponents))))))))) :=
    ⟨⟨⟨⟨⟨⟨⟨⟨@affine_plotkin,
    @affine_four⟩,
    ⟨@affine_switch,
    @orbit⟩⟩,
    ⟨⟨@orbit_count,
    @unbalanced⟩,
    ⟨@ceiling_counterexample,
    @count_exact⟩⟩⟩,
    ⟨⟨⟨@count_small,
    @multipoint⟩,
    ⟨@binary_multiplier,
    @mu_model⟩⟩,
    ⟨⟨@batch,
    @gv_seven⟩,
    ⟨@gv_eight,
    @message_ball⟩⟩⟩⟩,
    ⟨⟨⟨⟨@row_budget,
    @row_budget_first⟩,
    ⟨@cm_identity,
    @multilinear⟩⟩,
    ⟨⟨@cm_line,
    @restore_step⟩,
    ⟨@restore_node,
    @chart⟩⟩⟩,
    ⟨⟨⟨@complement,
    @rs_distance⟩,
    ⟨@Slice.high,
    @Slice.rigid⟩⟩,
    ⟨⟨@twice_flip,
    @controls⟩,
    ⟨@endpoints,
    ⟨@dirty_lower,
    @clean_iff_mixed⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨@hierarchy,
    @clean_lower⟩,
    ⟨@Plan.fits_point,
    @Plan.unique_tag⟩⟩,
    ⟨⟨@Plan.unpack_scramble,
    @Plan.candidate_point⟩,
    ⟨@Plan.decode_encode,
    @Plan.decode_outside⟩⟩⟩,
    ⟨⟨⟨@Plan.local_correct,
    @affine_parity⟩,
    ⟨@polar_direct,
    @asPoly_single⟩⟩,
    ⟨⟨@convolution_floor,
    @convolution_upper⟩,
    ⟨@mul_two_exact,
    @mul_two_amort⟩⟩⟩⟩,
    ⟨⟨⟨⟨@diff_apply,
    @fixed_bank⟩,
    ⟨@const_delta,
    @change_product⟩⟩,
    ⟨⟨@exchange_extra,
    @middle_product⟩,
    ⟨@first_shift,
    @dirty_four⟩⟩⟩,
    ⟨⟨⟨@inv_read,
    @inv_power⟩,
    ⟨@full_pow,
    @full_one⟩⟩,
    ⟨⟨@pow_dual,
    @fpow_signal⟩,
    ⟨@vanish_above,
    ⟨@inverse_coeff,
    @reconstruct⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨@degree_spectrum,
    @dual_degree⟩,
    ⟨@inverse_separation,
    @inverse_floor⟩⟩,
    ⟨⟨@inverse_minimum,
    @Plan.left_size⟩,
    ⟨@Plan.right_size,
    @Plan.patch_off⟩⟩⟩,
    ⟨⟨⟨@Plan.face_size,
    @Plan.free⟩,
    ⟨@Plan.at_zero,
    @Plan.read_payload⟩⟩,
    ⟨⟨@Plan.read_header,
    @Plan.recover_tag⟩,
    ⟨@Plan.recover_data,
    @Plan.disjoint⟩⟩⟩⟩,
    ⟨⟨⟨⟨@strong_parameters,
    @first_parameters⟩,
    ⟨@uniform_family,
    @endpoint⟩⟩,
    ⟨⟨@raw_five,
    @Walk.join⟩,
    ⟨@Walk.pad,
    @to_walk⟩⟩⟩,
    ⟨⟨⟨@Hop.ends,
    @affine_quadratic⟩,
    ⟨@Hop.quadratic,
    @one_extra⟩⟩,
    ⟨⟨@last_hop,
    @clean_three⟩,
    ⟨@term_mul,
    ⟨@anf_wire,
    @anf_cons⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨@anf_add,
    @anf_normal⟩,
    ⟨@anf_mul,
    @leading_program⟩⟩,
    ⟨⟨@five_program,
    @bank⟩,
    ⟨@Signal.amap,
    @PolyWord.up⟩⟩⟩,
    ⟨⟨⟨@PolyWord.atPoint,
    @PolyWord.transform⟩,
    ⟨@PolyWord.add,
    @PolyWord.term⟩⟩,
    ⟨⟨@interpolation,
    @interpolate_word⟩,
    ⟨@poly_product,
    @unit_product⟩⟩⟩⟩,
    ⟨⟨⟨⟨@transpose,
    @chunk_degree⟩,
    ⟨@chunk_word,
    @expand_chunks⟩⟩,
    ⟨⟨@pack_degree,
    @pack_word⟩,
    ⟨@expand_one,
    @expand_product⟩⟩⟩,
    ⟨⟨⟨@decode_word,
    @kw_raw⟩,
    ⟨@blocks_spec,
    @kronecker_winograd⟩⟩,
    ⟨⟨@masks_four,
    @masks_five⟩,
    ⟨@four_failure,
    ⟨@five_failure,
    @Plan.point_linear⟩⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨⟨@Plan.without_salt,
    @Plan.block⟩,
    ⟨@middle,
    @moore_ceiling⟩⟩,
    ⟨⟨@support_ceiling,
    @moore_log⟩,
    ⟨@cut_dvd,
    @cut_lt⟩⟩⟩,
    ⟨⟨⟨@newton_step,
    @poly_square⟩,
    ⟨@reciprocal,
    @geometric_read⟩⟩,
    ⟨⟨@blind_coord,
    @pulse_perm⟩,
    ⟨@pulse_even,
    @spare⟩⟩⟩⟩,
    ⟨⟨⟨⟨@path_sign,
    @no_aux_even⟩,
    ⟨@plane_cost,
    @plane_witness⟩⟩,
    ⟨⟨@balanced_ceiling,
    @capped_budgets⟩,
    ⟨@equal_budgets,
    @probe_add⟩⟩⟩,
    ⟨⟨⟨@polar_read,
    @polar_weight⟩,
    ⟨@half_active,
    @block_total⟩⟩,
    ⟨⟨@plotkin,
    @f4_product⟩,
    ⟨@quadratic_four,
    ⟨@unpack_power,
    @unpack_eval⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨@eval_unpack,
    @deg_unpack⟩,
    ⟨@poly_of_linear,
    @PolyWord.evalAt⟩⟩,
    ⟨⟨@raw_to_multiplier,
    @mu_le⟩,
    ⟨@raw_bound,
    @Plan.triangular⟩⟩⟩,
    ⟨⟨⟨@Plan.read_bit,
    @Plan.realizes⟩,
    ⟨@Plan.detects,
    @height_growth⟩⟩,
    ⟨⟨@logStar_spec,
    @kw_step⟩,
    ⟨@elementary_mu,
    @mc_rate⟩⟩⟩⟩,
    ⟨⟨⟨⟨@clean_rate,
    @scalar_improvement⟩,
    ⟨@reversible_improvement,
    @elementary_rate⟩⟩,
    ⟨⟨@linear_rate,
    @Raw.narrow⟩,
    ⟨@bit_signal,
    @PolyWord.get⟩⟩⟩,
    ⟨⟨⟨@raw_one,
    @PolyWord.fixed⟩,
    ⟨@PolyWord.sub,
    @karatsuba⟩⟩,
    ⟨⟨@raw_two,
    @raw_three⟩,
    ⟨@raw_four,
    ⟨@cyclic_raw,
    @linear_shift⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨@rank_step,
    @rank_growth⟩,
    ⟨@stable,
    @split_range⟩⟩,
    ⟨⟨@butterfly,
    @radix_work⟩,
    ⟨@stations,
    @raw_six⟩⟩⟩,
    ⟨⟨⟨@raw_seven,
    @raw_thirty⟩,
    ⟨@raw_dyadic,
    @raw_range⟩⟩,
    ⟨⟨@raw_tail,
    @tail_bound⟩,
    ⟨@beats_mc,
    @beats_clean⟩⟩⟩⟩,
    ⟨⟨⟨⟨@at_forty,
    @at_255⟩,
    ⟨@path_clean4,
    @path_clean5⟩⟩,
    ⟨⟨@path_dirty4,
    @path_dirty5⟩,
    ⟨@cubic_swap,
    @no_aux_odd⟩⟩⟩,
    ⟨⟨⟨@separation_four,
    @separation_five⟩,
    ⟨@decode_cost,
    @pack_ready⟩⟩,
    ⟨⟨@pack_small,
    @pack_coeff⟩,
    ⟨@rotate_coeff,
    ⟨@undo_shift,
    @rotate_cost⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨@cyclic_cost,
    @rotate_floor⟩,
    ⟨@Signal.up,
    @Signal.read⟩⟩,
    ⟨⟨@sigConst,
    @sigZero⟩,
    ⟨@sigSum,
    @Signal.map⟩⟩⟩,
    ⟨⟨⟨@Signal.scale,
    @Signal.frob⟩,
    ⟨@Signal.product,
    @sigBits⟩⟩,
    ⟨⟨@Signal.vanish,
    @Plan.exchange_on⟩,
    ⟨@Plan.exchange_off,
    @Plan.exchange_twice⟩⟩⟩⟩,
    ⟨⟨⟨⟨@Plan.inverse_eq,
    @Plan.perm_on⟩,
    ⟨@Plan.perm_off,
    @Plan.even⟩⟩,
    ⟨⟨@Plan.change_sum,
    @two_leaves⟩,
    ⟨@join_trees,
    @subproduct⟩⟩⟩,
    ⟨⟨⟨@call_step,
    @call_floor⟩,
    ⟨@tree_eval,
    @calls_eight⟩⟩,
    ⟨⟨@disjoint_paths,
    @replay_tax⟩,
    ⟨@witness_numbers,
    ⟨@reverse_wall,
    @space_exponents⟩⟩⟩⟩⟩⟩⟩⟩⟩

end RhoFloor.Track82
