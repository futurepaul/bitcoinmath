module

public import RhoFloor.Frontier.Track79Measures
public import RhoFloor.Frontier.Track79Bounds
public import RhoFloor.Frontier.Track79Kloosterman
public import RhoFloor.Frontier.Track79Sumcheck
public import RhoFloor.Frontier.Track79Boundary
public import RhoFloor.Frontier.Track79Arf
public import RhoFloor.Frontier.Track79Wedge
public import RhoFloor.Frontier.Track79Certificate

public section
namespace RhoFloor.Track79
universe u

/-- Each component retains its original quantifiers and hypotheses. -/
theorem track79_master_capstone :
    (type_of% @weyl_eq) ∧
    (type_of% @magic_gowers) ∧
    (type_of% @fourth_pos) ∧
    (type_of% @strict_normalization) ∧
    (type_of% @pauli_normalization) ∧
    (type_of% @pauli_derivative) ∧
    (type_of% @u3_eighth) ∧
    (type_of% @magic_log) ∧
    (type_of% @mean_bound) ∧
    (type_of% @sparse) ∧
    (type_of% @partition_quad) ∧
    (type_of% @vector_unit) ∧
    (type_of% @orthogonal) ∧
    (type_of% @reconstruct) ∧
    (type_of% @overlap) ∧
    (type_of% @stabilizer_bounds) ∧
    (type_of% @Quantum.stabilizer_unit) ∧
    (type_of% @Quantum.measures) ∧
    (type_of% @flat_magic) ∧
    (type_of% @mc_magic) ∧
    (type_of% @Jump.f3_exact) ∧
    (type_of% @strict_input_bound) ∧
    (type_of% @Jump.double_exact) ∧
    (type_of% @Jump.clifford_gap) ∧
    (type_of% @Jump.clifford_jump) ∧
    (type_of% @Jump.fourth_perm) ∧
    (type_of% @Jump.ccz_moment) ∧
    (type_of% @Jump.f3_moment) ∧
    (type_of% @BinaryField.artin_weight) ∧
    (type_of% @BinaryField.kloosterman_split) ∧
    (type_of% @Games.chsh_local) ∧
    (type_of% @Games.tsirelson_sos) ∧
    (type_of% @Games.tsirelson_bound) ∧
    (type_of% @Games.chsh_signal) ∧
    (type_of% @Games.chsh_cost) ∧
    (type_of% @Games.tsirelson_state) ∧
    (type_of% @Games.square_local) ∧
    (type_of% @Games.square_quantum) ∧
    (type_of% @Games.square_signal) ∧
    (type_of% @Games.square_cost) ∧
    (type_of% @sumcheck_completeness_probability.{u}) ∧
    (type_of% @sumcheck_soundness_card.{u}) ∧
    (type_of% @sumcheck_soundness.{u}) ∧
    (type_of% @Grass.grassmannian_upper) ∧
    (type_of% @Grass.grassmannian_lower) ∧
    (type_of% @Grass.gr2_degree) ∧
    (type_of% @Grass.membership) ∧
    (type_of% @Grass.mcsp_degree) ∧
    (type_of% @Grass.cubic_image) ∧
    (type_of% @Grass.serial_face) ∧
    (type_of% @Grass.Boundary.cubic_boundary) ∧
    (type_of% @degree_budget) ∧
    (type_of% @Grass.gr2_lower) ∧
    (type_of% @Grass.gr2_budget) ∧
    (type_of% @Grass.mcsp_lower) ∧
    (type_of% @Grass.mcsp_budget) ∧
    (type_of% @Grass.gr3_lower) ∧
    (type_of% @Grass.gr3_budget) ∧
    (type_of% @Grass.gr3_four) ∧
    (type_of% @one_iff) ∧
    (type_of% @Buddy.sizes) ∧
    (type_of% @Buddy.reduction) ∧
    (type_of% @Buddy.certificate) ∧
    (type_of% @Buddy.distinct) ∧
    (type_of% @Buddy.table_reduction) ∧
    (type_of% @both_children) ∧
    (type_of% @trapped) ∧
    (type_of% @delta_budget) ∧
    (type_of% @grassmannian_trap) ∧
    (type_of% @mcsp_trap) ∧
    (type_of% @Cubic.koszul) ∧
    (type_of% @Cubic.wedge_zero) ∧
    (type_of% @Cubic.cancellation) ∧
    (type_of% @Cubic.tan_four) ∧
    (type_of% @Cubic.tan_wedge_rank) ∧
    (type_of% @Cubic.ell_five) ∧
    (type_of% @Cubic.codes) ∧
    (type_of% @Cubic.support_shape) ∧
    (type_of% @Cubic.arf_split) :=
  ⟨@weyl_eq,
   @magic_gowers,
   @fourth_pos,
   @strict_normalization,
   @pauli_normalization,
   @pauli_derivative,
   @u3_eighth,
   @magic_log,
   @mean_bound,
   @sparse,
   @partition_quad,
   @vector_unit,
   @orthogonal,
   @reconstruct,
   @overlap,
   @stabilizer_bounds,
   @Quantum.stabilizer_unit,
   @Quantum.measures,
   @flat_magic,
   @mc_magic,
   @Jump.f3_exact,
   @strict_input_bound,
   @Jump.double_exact,
   @Jump.clifford_gap,
   @Jump.clifford_jump,
   @Jump.fourth_perm,
   @Jump.ccz_moment,
   @Jump.f3_moment,
   @BinaryField.artin_weight,
   @BinaryField.kloosterman_split,
   @Games.chsh_local,
   @Games.tsirelson_sos,
   @Games.tsirelson_bound,
   @Games.chsh_signal,
   @Games.chsh_cost,
   @Games.tsirelson_state,
   @Games.square_local,
   @Games.square_quantum,
   @Games.square_signal,
   @Games.square_cost,
   @sumcheck_completeness_probability.{u},
   @sumcheck_soundness_card.{u},
   @sumcheck_soundness.{u},
   @Grass.grassmannian_upper,
   @Grass.grassmannian_lower,
   @Grass.gr2_degree,
   @Grass.membership,
   @Grass.mcsp_degree,
   @Grass.cubic_image,
   @Grass.serial_face,
   @Grass.Boundary.cubic_boundary,
   @degree_budget,
   @Grass.gr2_lower,
   @Grass.gr2_budget,
   @Grass.mcsp_lower,
   @Grass.mcsp_budget,
   @Grass.gr3_lower,
   @Grass.gr3_budget,
   @Grass.gr3_four,
   @one_iff,
   @Buddy.sizes,
   @Buddy.reduction,
   @Buddy.certificate,
   @Buddy.distinct,
   @Buddy.table_reduction,
   @both_children,
   @trapped,
   @delta_budget,
   @grassmannian_trap,
   @mcsp_trap,
   @Cubic.koszul,
   @Cubic.wedge_zero,
   @Cubic.cancellation,
   @Cubic.tan_four,
   @Cubic.tan_wedge_rank,
   @Cubic.ell_five,
   @Cubic.codes,
   @Cubic.support_shape,
   @Cubic.arf_split⟩

end RhoFloor.Track79
