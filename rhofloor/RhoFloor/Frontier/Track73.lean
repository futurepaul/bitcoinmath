module

public import RhoFloor.Frontier.Track73Classification
public import RhoFloor.Frontier.Track73Optima
public import RhoFloor.Frontier.Track73Trades
public import RhoFloor.Frontier.Track73Density
public import RhoFloor.Frontier.Track73Codimension
public import RhoFloor.Frontier.Track73Structured
public import RhoFloor.Frontier.Track73Pfaffian
public import RhoFloor.Frontier.Track73Parity
public import RhoFloor.Frontier.Track73Capp

@[expose] public section
namespace RhoFloor.Track73

/-- Track 73. Every conjunct is the full type of the indicated theorem. -/
theorem track73_master_capstone :
    (type_of% @sandwich) ∧
    (type_of% @trace_product) ∧
    (type_of% @traceAvg_le) ∧
    (type_of% @select_product) ∧
    (type_of% @bss_barrier_step_exists) ∧
    (type_of% @bss_schedule) ∧
    (type_of% @schedule) ∧
    (type_of% @matrix_avoid) ∧
    (type_of% @atom_major) ∧
    (type_of% @realize) ∧
    (type_of% @gershgorin_avoid) ∧
    (type_of% @tightness) ∧
    (type_of% @xor_and_ptf) ∧
    (type_of% @xor_and_avoid) ∧
    (type_of% @constants) ∧
    (type_of% @half_flat) ∧
    (type_of% @pull_triple) ∧
    (type_of% @peel) ∧
    (type_of% @uac_avoid) ∧
    (type_of% @mixed_avoid) ∧
    (type_of% @Atlas.checks) ∧
    (type_of% @Atlas.exhaustive) ∧
    (type_of% @Atlas.census) ∧
    (type_of% @Atlas.all_tables) ∧
    (type_of% @Atlas.unique_hit) ∧
    (type_of% @Atlas.primal_sound) ∧
    (type_of% @Atlas.dual_sound) ∧
    (type_of% @Atlas.representative) ∧
    (type_of% @Atlas.threshold_to_ptf) ∧
    (type_of% @Atlas.certified_ptf) ∧
    (type_of% @Atlas.parity_obstruction) ∧
    (type_of% @Atlas.positive) ∧
    (type_of% @Atlas.negative) ∧
    (type_of% @Atlas.uac_exact) ∧
    (type_of% @Atlas.npn_uac) ∧
    (type_of% @Atlas.npn_ptf) ∧
    (type_of% @Atlas.coverage) ∧
    (type_of% @Atlas.exact_class) ∧
    (type_of% @Atlas.collapse) ∧
    (type_of% @Atlas.hard_cubic) ∧
    (type_of% @Atlas.sharp_norms) ∧
    (type_of% @bent_exception) ∧
    (type_of% @count_sets) ∧
    (type_of% @rm_mul) ∧
    (type_of% @pull_monomial) ∧
    (type_of% @minimal_witness) ∧
    (type_of% @annihilator) ∧
    (type_of% @threshold18) ∧
    (type_of% @volume_gap) ∧
    (type_of% @reciprocal_density) ∧
    (type_of% @epsilon_density) ∧
    (type_of% @rank_chart) ∧
    (type_of% @codimensions) ∧
    (type_of% @dickson_square) ∧
    (type_of% @dickson) ∧
    (type_of% @tail_codimension) ∧
    (type_of% @radical_linear) ∧
    (type_of% @good_tail) ∧
    (type_of% @feature_avoid) ∧
    (type_of% @toe_dimension) ∧
    (type_of% @hankel_dimension) ∧
    (type_of% @toe_avoid) ∧
    (type_of% @hankel_avoid) ∧
    (type_of% @band_avoid) ∧
    (type_of% @plucker) ∧
    (type_of% @pf_sum) ∧
    (type_of% @pf_vanish) ∧
    (type_of% @shrinking) ∧
    (type_of% @pencil_rank) ∧
    (type_of% @block_avoid) ∧
    (type_of% @Oracle.depth_exact) ∧
    (type_of% @Oracle.cover_exact) ∧
    (type_of% @Oracle.lower) ∧
    (type_of% @Oracle.hard_bent) ∧
    (type_of% @Oracle.cliff) ∧
    (type_of% @Oracle.no_eight) ∧
    (type_of% @Oracle.nine) ∧
    (type_of% @Oracle.parity_collapse) ∧
    (type_of% @Oracle.binary_floor) ∧
    (type_of% @Tree.agree) ∧
    (type_of% @capp) ∧
    (type_of% @unique_extension) ∧
    (type_of% @mle_degree) :=
  ⟨@sandwich,
   @trace_product,
   @traceAvg_le,
   @select_product,
   @bss_barrier_step_exists,
   @bss_schedule,
   @schedule,
   @matrix_avoid,
   @atom_major,
   @realize,
   @gershgorin_avoid,
   @tightness,
   @xor_and_ptf,
   @xor_and_avoid,
   @constants,
   @half_flat,
   @pull_triple,
   @peel,
   @uac_avoid,
   @mixed_avoid,
   @Atlas.checks,
   @Atlas.exhaustive,
   @Atlas.census,
   @Atlas.all_tables,
   @Atlas.unique_hit,
   @Atlas.primal_sound,
   @Atlas.dual_sound,
   @Atlas.representative,
   @Atlas.threshold_to_ptf,
   @Atlas.certified_ptf,
   @Atlas.parity_obstruction,
   @Atlas.positive,
   @Atlas.negative,
   @Atlas.uac_exact,
   @Atlas.npn_uac,
   @Atlas.npn_ptf,
   @Atlas.coverage,
   @Atlas.exact_class,
   @Atlas.collapse,
   @Atlas.hard_cubic,
   @Atlas.sharp_norms,
   @bent_exception,
   @count_sets,
   @rm_mul,
   @pull_monomial,
   @minimal_witness,
   @annihilator,
   @threshold18,
   @volume_gap,
   @reciprocal_density,
   @epsilon_density,
   @rank_chart,
   @codimensions,
   @dickson_square,
   @dickson,
   @tail_codimension,
   @radical_linear,
   @good_tail,
   @feature_avoid,
   @toe_dimension,
   @hankel_dimension,
   @toe_avoid,
   @hankel_avoid,
   @band_avoid,
   @plucker,
   @pf_sum,
   @pf_vanish,
   @shrinking,
   @pencil_rank,
   @block_avoid,
   @Oracle.depth_exact,
   @Oracle.cover_exact,
   @Oracle.lower,
   @Oracle.hard_bent,
   @Oracle.cliff,
   @Oracle.no_eight,
   @Oracle.nine,
   @Oracle.parity_collapse,
   @Oracle.binary_floor,
   @Tree.agree,
   @capp,
   @unique_extension,
   @mle_degree⟩

end RhoFloor.Track73
