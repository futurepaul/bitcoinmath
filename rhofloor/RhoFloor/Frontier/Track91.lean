module

public import RhoFloor.Frontier.Track91Blocks
public import RhoFloor.Frontier.Track91Borrow
public import RhoFloor.Frontier.Track91Budgets
public import RhoFloor.Frontier.Track91Copies
public import RhoFloor.Frontier.Track91Dual
public import RhoFloor.Frontier.Track91Fourier
public import RhoFloor.Frontier.Track91Gates
public import RhoFloor.Frontier.Track91History
public import RhoFloor.Frontier.Track91Masks
public import RhoFloor.Frontier.Track91Packing
public import RhoFloor.Frontier.Track91Plant
public import RhoFloor.Frontier.Track91Prices
public import RhoFloor.Frontier.Track91Rank
public import RhoFloor.Frontier.Track91SlotRank
public import RhoFloor.Frontier.Track91Spatial
public import RhoFloor.Frontier.Track91Substitution
public import RhoFloor.Frontier.Track91Trace
public import RhoFloor.Frontier.Track91Unequal

@[expose] public section
namespace RhoFloor.Track91

theorem track91_master_capstone :
    (type_of% @bank_le) ∧
    (type_of% @bank_mem) ∧
    (type_of% @unitA) ∧
    (type_of% @separate) ∧
    (type_of% @con) ∧
    (type_of% @unary) ∧
    (type_of% @project_bank) ∧
    (type_of% @clear_bank) ∧
    (type_of% @outside) ∧
    (type_of% @rectangle) ∧
    (type_of% @split_block) ∧
    (type_of% @cut_gate) ∧
    (type_of% @prefix_split) ∧
    (type_of% @next_diff) ∧
    (type_of% @borrow_identity) ∧
    (type_of% @borrow_clean) ∧
    (type_of% @independent_borrow) ∧
    (type_of% @borrowing_history) ∧
    (type_of% @borrowing_peak) ∧
    (type_of% @ordered_bits) ∧
    (type_of% @scan_cost) ∧
    (type_of% @charged_two) ∧
    (type_of% @charged_three) ∧
    (type_of% @fixed_budgets) ∧
    (type_of% @copy_program) ∧
    (type_of% @copies_exact) ∧
    (type_of% @inversion_copies) ∧
    (type_of% @inverse_chi_copies) ∧
    (type_of% @section_copies) ∧
    (type_of% @plane_spectrum) ∧
    (type_of% @axes) ∧
    (type_of% @spectral_sparsity) ∧
    (type_of% @translated_unique) ∧
    (type_of% @majority) ∧
    (type_of% @field_model) ∧
    (type_of% @in_nz) ∧
    (type_of% @phase_add) ∧
    (type_of% @phase_symm) ∧
    (type_of% @phase_prod) ∧
    (type_of% @delta) ∧
    (type_of% @orthogonality) ∧
    (type_of% @inversion) ∧
    (type_of% @slice_dft) ∧
    (type_of% @vanishing_size) ∧
    (type_of% @low_weight_sample) ∧
    (type_of% @sampling_sharp) ∧
    (type_of% @Build.le) ∧
    (type_of% @Build.thenAdd) ∧
    (type_of% @Build.union) ∧
    (type_of% @Build.replayOn) ∧
    (type_of% @batch_build) ∧
    (type_of% @xor_sum) ∧
    (type_of% @input_bits) ∧
    (type_of% @slots) ∧
    (type_of% @add_image) ∧
    (type_of% @margins) ∧
    (type_of% @project_all) ∧
    (type_of% @eliminate_mixed) ∧
    (type_of% @historical_bound) ∧
    (type_of% @saving) ∧
    (type_of% @pack_active) ∧
    (type_of% @pack_cons) ∧
    (type_of% @beta_add) ∧
    (type_of% @beta_swap) ∧
    (type_of% @beta_self) ∧
    (type_of% @beta_zero) ∧
    (type_of% @pair_step) ∧
    (type_of% @cross_terms) ∧
    (type_of% @mask_step) ∧
    (type_of% @odd_repair) ∧
    (type_of% @mask_two) ∧
    (type_of% @mask_three) ∧
    (type_of% @ball_two) ∧
    (type_of% @ball_three) ∧
    (type_of% @fourth_failure) ∧
    (type_of% @rectangle_collision) ∧
    (type_of% @no_marginal_repair) ∧
    (type_of% @peeling_union) ∧
    (type_of% @expander_exists) ∧
    (type_of% @unique_neighbor) ∧
    (type_of% @parallel_peeling) ∧
    (type_of% @consecutive) ∧
    (type_of% @aligned_distinct) ∧
    (type_of% @switch_safe) ∧
    (type_of% @cross_cost) ∧
    (type_of% @extend_proj) ∧
    (type_of% @direct_plant) ∧
    (type_of% @error_cost) ∧
    (type_of% @finish_plant) ∧
    (type_of% @conditional_repair) ∧
    (type_of% @cross_finish) ∧
    (type_of% @solver_min) ∧
    (type_of% @return_fare) ∧
    (type_of% @split_rank) ∧
    (type_of% @balance) ∧
    (type_of% @historical_rank) ∧
    (type_of% @unmixed_iff) ∧
    (type_of% @input_loss) ∧
    (type_of% @projection_gain) ∧
    (type_of% @survives) ∧
    (type_of% @restore) ∧
    (type_of% @local_replay) ∧
    (type_of% @local_charge) ∧
    (type_of% @unmixed_bound) ∧
    (type_of% @slot_rank) ∧
    (type_of% @mask_optimal) ∧
    (type_of% @slot_factorization) ∧
    (type_of% @error_formula) ∧
    (type_of% @error_support) ∧
    (type_of% @encode_pair) ∧
    (type_of% @unpack_encode) ∧
    (type_of% @encode_unpack) ∧
    (type_of% @spec_inverse) ∧
    (type_of% @L_injective) ∧
    (type_of% @L_add) ∧
    (type_of% @L_zero) ∧
    (type_of% @char_two) ∧
    (type_of% @spatial_repair) ∧
    (type_of% @half_product) ∧
    (type_of% @H_left) ∧
    (type_of% @H_right) ∧
    (type_of% @polarize) ∧
    (type_of% @row_atom) ∧
    (type_of% @col_atom) ∧
    (type_of% @single_outer) ∧
    (type_of% @single_correct) ∧
    (type_of% @first_exit) ∧
    (type_of% @varying) ∧
    (type_of% @fix_other) ∧
    (type_of% @change_bank) ∧
    (type_of% @replay) ∧
    (type_of% @kill_factor) ∧
    (type_of% @drop_mu) ∧
    (type_of% @mixed_charge) ∧
    (type_of% @trace_class) ∧
    (type_of% @trace_dimensions) ∧
    (type_of% @affine_elimination) ∧
    (type_of% @unequal_bound) :=
  ⟨@bank_le,
   @bank_mem,
   @unitA,
   @separate,
   @con,
   @unary,
   @project_bank,
   @clear_bank,
   @outside,
   @rectangle,
   @split_block,
   @cut_gate,
   @prefix_split,
   @next_diff,
   @borrow_identity,
   @borrow_clean,
   @independent_borrow,
   @borrowing_history,
   @borrowing_peak,
   @ordered_bits,
   @scan_cost,
   @charged_two,
   @charged_three,
   @fixed_budgets,
   @copy_program,
   @copies_exact,
   @inversion_copies,
   @inverse_chi_copies,
   @section_copies,
   @plane_spectrum,
   @axes,
   @spectral_sparsity,
   @translated_unique,
   @majority,
   @field_model,
   @in_nz,
   @phase_add,
   @phase_symm,
   @phase_prod,
   @delta,
   @orthogonality,
   @inversion,
   @slice_dft,
   @vanishing_size,
   @low_weight_sample,
   @sampling_sharp,
   @Build.le,
   @Build.thenAdd,
   @Build.union,
   @Build.replayOn,
   @batch_build,
   @xor_sum,
   @input_bits,
   @slots,
   @add_image,
   @margins,
   @project_all,
   @eliminate_mixed,
   @historical_bound,
   @saving,
   @pack_active,
   @pack_cons,
   @beta_add,
   @beta_swap,
   @beta_self,
   @beta_zero,
   @pair_step,
   @cross_terms,
   @mask_step,
   @odd_repair,
   @mask_two,
   @mask_three,
   @ball_two,
   @ball_three,
   @fourth_failure,
   @rectangle_collision,
   @no_marginal_repair,
   @peeling_union,
   @expander_exists,
   @unique_neighbor,
   @parallel_peeling,
   @consecutive,
   @aligned_distinct,
   @switch_safe,
   @cross_cost,
   @extend_proj,
   @direct_plant,
   @error_cost,
   @finish_plant,
   @conditional_repair,
   @cross_finish,
   @solver_min,
   @return_fare,
   @split_rank,
   @balance,
   @historical_rank,
   @unmixed_iff,
   @input_loss,
   @projection_gain,
   @survives,
   @restore,
   @local_replay,
   @local_charge,
   @unmixed_bound,
   @slot_rank,
   @mask_optimal,
   @slot_factorization,
   @error_formula,
   @error_support,
   @encode_pair,
   @unpack_encode,
   @encode_unpack,
   @spec_inverse,
   @L_injective,
   @L_add,
   @L_zero,
   @char_two,
   @spatial_repair,
   @half_product,
   @H_left,
   @H_right,
   @polarize,
   @row_atom,
   @col_atom,
   @single_outer,
   @single_correct,
   @first_exit,
   @varying,
   @fix_other,
   @change_bank,
   @replay,
   @kill_factor,
   @drop_mu,
   @mixed_charge,
   @trace_class,
   @trace_dimensions,
   @affine_elimination,
   @unequal_bound⟩

end RhoFloor.Track91
