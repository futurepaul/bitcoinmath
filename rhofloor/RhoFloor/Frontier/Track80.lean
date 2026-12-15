module

public import RhoFloor.Frontier.Track80Cayley
public import RhoFloor.Frontier.Track80Certificates
public import RhoFloor.Frontier.Track80Coils
public import RhoFloor.Frontier.Track80Consequences
public import RhoFloor.Frontier.Track80Counting
public import RhoFloor.Frontier.Track80Descriptions
public import RhoFloor.Frontier.Track80Distance
public import RhoFloor.Frontier.Track80Etale
public import RhoFloor.Frontier.Track80Fibers
public import RhoFloor.Frontier.Track80Koszul
public import RhoFloor.Frontier.Track80Massey
public import RhoFloor.Frontier.Track80Moments
public import RhoFloor.Frontier.Track80PathRing
public import RhoFloor.Frontier.Track80Pigeonhole
public import RhoFloor.Frontier.Track80Planes
public import RhoFloor.Frontier.Track80Projection
public import RhoFloor.Frontier.Track80Scrambler
public import RhoFloor.Frontier.Track80Strata
public import RhoFloor.Frontier.Track80Uniform
public import RhoFloor.Frontier.Track80Waist
public import RhoFloor.Frontier.Track80Walls
public import RhoFloor.Frontier.Track80Walsh
public import RhoFloor.Frontier.Track80Weighted
public import RhoFloor.Frontier.Track80Witnesses

@[expose] public section
namespace RhoFloor.Track80

/-- Every public component theorem, preserving its original quantifiers. -/
theorem track80_master_capstone :
    (type_of% @Cayley.generator_identity) ∧
    (type_of% @Cayley.gamma_zero) ∧
    (type_of% @Cayley.iter_identity) ∧
    (type_of% @Cayley.cube_card) ∧
    (type_of% @Cayley.square_sum) ∧
    (type_of% @Cayley.uniform_moments) ∧
    (type_of% @Scrambler.killer_linear) ∧
    (type_of% @Scrambler.killer_quadratic) ∧
    (type_of% @Scrambler.killer_exact) ∧
    (type_of% @Coil.hd_self) ∧
    (type_of% @Coil.hd_comm) ∧
    (type_of% @Coil.hd_put) ∧
    (type_of% @Coil.adjacent) ∧
    (type_of% @Coil.seed_ok) ∧
    (type_of% @Coil.doubling) ∧
    (type_of% @Coil.pad) ∧
    (type_of% @Coil.odd_coils) ∧
    (type_of% @Coil.all_coils) ∧
    (type_of% @minimum_projection) ∧
    (type_of% @both_fibers) ∧
    (type_of% @sr_factorization) ∧
    (type_of% @flag_link) ∧
    (type_of% @Counting.mem_words) ∧
    (type_of% @Counting.count_words) ∧
    (type_of% @Counting.quad_dim) ∧
    (type_of% @Counting.pool_step) ∧
    (type_of% @Counting.pool_bound) ∧
    (type_of% @Counting.reachable) ∧
    (type_of% @Counting.reach_bound) ∧
    (type_of% @Counting.triangular_count) ∧
    (type_of% @Counting.random_tail) ∧
    (type_of% @Strata.encode_weighted) ∧
    (type_of% @Strata.compress) ∧
    (type_of% @Strata.encode_partition) ∧
    (type_of% @Strata.partition_count) ∧
    (type_of% @Coil.ends) ∧
    (type_of% @Coil.walk_lower) ∧
    (type_of% @Coil.walk_exact) ∧
    (type_of% @Coil.defect_bound) ∧
    (type_of% @Coil.four_quarters) ∧
    (type_of% @Coil.exponential) ∧
    (type_of% @Coil.escape) ∧
    (type_of% @Boolean.indicator_eval) ∧
    (type_of% @Boolean.onto) ∧
    (type_of% @Boolean.boolean_le) ∧
    (type_of% @Boolean.etale_collapse) ∧
    (type_of% @Boolean.point_differential) ∧
    (type_of% @Boolean.zero_triple) ∧
    (type_of% @coordinate) ∧
    (type_of% @unitA) ∧
    (type_of% @aq) ∧
    (type_of% @prodQ) ∧
    (type_of% @const_mem) ∧
    (type_of% @same_one) ∧
    (type_of% @same_plus) ∧
    (type_of% @global_flat) ∧
    (type_of% @refine_flat) ∧
    (type_of% @raise_flat) ∧
    (type_of% @frozen) ∧
    (type_of% @flat_mul) ∧
    (type_of% @flat_prod) ∧
    (type_of% @flat_scale) ∧
    (type_of% @flat_one) ∧
    (type_of% @split_flat) ∧
    (type_of% @descend) ∧
    (type_of% @sr_affine) ∧
    (type_of% @sr_quad) ∧
    (type_of% @legal_affine) ∧
    (type_of% @legal_flat) ∧
    (type_of% @Tests.degree) ∧
    (type_of% @Tests.linear_degree) ∧
    (type_of% @Koszul.complex) ∧
    (type_of% @Koszul.associative) ∧
    (type_of% @Koszul.leibniz11) ∧
    (type_of% @Koszul.leibniz12) ∧
    (type_of% @Koszul.leibniz13) ∧
    (type_of% @Koszul.leibniz22) ∧
    (type_of% @Koszul.leibniz23) ∧
    (type_of% @Koszul.leibniz14) ∧
    (type_of% @Koszul.cycle) ∧
    (type_of% @Koszul.change_system) ∧
    (type_of% @Koszul.representatives) ∧
    (type_of% @PathRing.cycles) ∧
    (type_of% @PathRing.primitives) ∧
    (type_of% @PathRing.triple_value) ∧
    (type_of% @PathRing.excludes_zero) ∧
    (type_of% @PathRing.path_massey) ∧
    (type_of% @sumCube_eq) ∧
    (type_of% @dual_certificate) ∧
    (type_of% @rank_kernel) ∧
    (type_of% @radical_bound) ∧
    (type_of% @linear_radical) ∧
    (type_of% @isotropic_bound) ∧
    (type_of% @sr_six_lower) ∧
    (type_of% @PathRing.kill) ∧
    (type_of% @PathRing.artinian) ∧
    (type_of% @PathRing.vanishes) ∧
    (type_of% @PathRing.read_pair) ∧
    (type_of% @PathRing.separate) ∧
    (type_of% @drop_wire) ∧
    (type_of% @normalize_gate) ∧
    (type_of% @pigeonhole) ∧
    (type_of% @base_aff) ∧
    (type_of% @base_up) ∧
    (type_of% @lock) ∧
    (type_of% @freeze_prefix) ∧
    (type_of% @lock_triple) ∧
    (type_of% @first_gate) ∧
    (type_of% @second_gate) ∧
    (type_of% @finish_gate) ∧
    (type_of% @last_pair) ∧
    (type_of% @diff_add) ∧
    (type_of% @stable_add) ∧
    (type_of% @affine_stable) ∧
    (type_of% @quadratic_diff) ∧
    (type_of% @zero_link) ∧
    (type_of% @sections_eq) ∧
    (type_of% @glue_dimension) ∧
    (type_of% @glue_nonaffine) ∧
    (type_of% @pointMass_flat_iff) ∧
    (type_of% @pointMass_nonaffine) ∧
    (type_of% @pointMass_glue) ∧
    (type_of% @pointMass_vanishes) ∧
    (type_of% @pointMass_restriction) ∧
    (type_of% @pointMass_three) ∧
    (type_of% @affine_parts) ∧
    (type_of% @to_projection) ∧
    (type_of% @from_projection) ∧
    (type_of% @projection_iff) ∧
    (type_of% @and_degree) ∧
    (type_of% @and_separation) ∧
    (type_of% @and_mc_lower) ∧
    (type_of% @Scrambler.killer_program) ∧
    (type_of% @Scrambler.directions) ∧
    (type_of% @Scrambler.rank_resistant) ∧
    (type_of% @Scrambler.killer_lower) ∧
    (type_of% @Strata.initial) ∧
    (type_of% @Strata.representative) ∧
    (type_of% @Strata.refine_cover) ∧
    (type_of% @Strata.tri_cover) ∧
    (type_of% @Strata.affine_cover) ∧
    (type_of% @Strata.affine_partition) ∧
    (type_of% @Cayley.optimal) ∧
    (type_of% @Cayley.spike_data) ∧
    (type_of% @Cayley.cs) ∧
    (type_of% @Cayley.size_gt) ∧
    (type_of% @Cayley.uniform_sharp) ∧
    (type_of% @Cayley.bounded_dimension) ∧
    (type_of% @Cayley.complete_walk) ∧
    (type_of% @Cayley.loopless_walk) ∧
    (type_of% @dim_A) ∧
    (type_of% @grow) ∧
    (type_of% @generate) ∧
    (type_of% @Tests.bounds) ∧
    (type_of% @Tests.affine) ∧
    (type_of% @interpolate) ∧
    (type_of% @ceiling_fit) ∧
    (type_of% @waist_le) ∧
    (type_of% @waist_spec) ∧
    (type_of% @universal_ceiling) ∧
    (type_of% @hierarchy) ∧
    (type_of% @full_tests) ∧
    (type_of% @subst_of_coords) ∧
    (type_of% @pullQ) ∧
    (type_of% @pullFlat) ∧
    (type_of% @pull_waist) ∧
    (type_of% @retract_waist) ∧
    (type_of% @shift_quad) ∧
    (type_of% @shift_affine) ∧
    (type_of% @subst_linear) ∧
    (type_of% @change_basis) ∧
    (type_of% @translate) ∧
    (type_of% @stabilize) ∧
    (type_of% @budget) ∧
    (type_of% @mc_mono) ∧
    (type_of% @linear_one) ∧
    (type_of% @linear_two) ∧
    (type_of% @linear_three) ∧
    (type_of% @linear_tail) ∧
    (type_of% @linear_large) ∧
    (type_of% @linear_small) ∧
    (type_of% @single_aff) ∧
    (type_of% @single_prod) ∧
    (type_of% @single_flat) ∧
    (type_of% @sr_last) ∧
    (type_of% @sr_witness) ∧
    (type_of% @sr_wall) ∧
    (type_of% @sr_obstruction) ∧
    (type_of% @tri_prefix) ∧
    (type_of% @triangular_wall) ∧
    (type_of% @Walsh.baseline) ∧
    (type_of% @Walsh.correction) ∧
    (type_of% @Walsh.parity_lock) ∧
    (type_of% @Walsh.one_bit_failure) ∧
    (type_of% @Strata.expansion_from_cover) ∧
    (type_of% @Strata.weighted_wall) ∧
    (type_of% @Strata.dictionary_count) ∧
    (type_of% @maj_rank) ∧
    (type_of% @five_rank) ∧
    (type_of% @five_program) ∧
    (type_of% @sharp_five) ∧
    (type_of% @maj_linear_upper) ∧
    (type_of% @maj_graded) ∧
    (type_of% @maj_exact) :=
  ⟨@Cayley.generator_identity,
   @Cayley.gamma_zero,
   @Cayley.iter_identity,
   @Cayley.cube_card,
   @Cayley.square_sum,
   @Cayley.uniform_moments,
   @Scrambler.killer_linear,
   @Scrambler.killer_quadratic,
   @Scrambler.killer_exact,
   @Coil.hd_self,
   @Coil.hd_comm,
   @Coil.hd_put,
   @Coil.adjacent,
   @Coil.seed_ok,
   @Coil.doubling,
   @Coil.pad,
   @Coil.odd_coils,
   @Coil.all_coils,
   @minimum_projection,
   @both_fibers,
   @sr_factorization,
   @flag_link,
   @Counting.mem_words,
   @Counting.count_words,
   @Counting.quad_dim,
   @Counting.pool_step,
   @Counting.pool_bound,
   @Counting.reachable,
   @Counting.reach_bound,
   @Counting.triangular_count,
   @Counting.random_tail,
   @Strata.encode_weighted,
   @Strata.compress,
   @Strata.encode_partition,
   @Strata.partition_count,
   @Coil.ends,
   @Coil.walk_lower,
   @Coil.walk_exact,
   @Coil.defect_bound,
   @Coil.four_quarters,
   @Coil.exponential,
   @Coil.escape,
   @Boolean.indicator_eval,
   @Boolean.onto,
   @Boolean.boolean_le,
   @Boolean.etale_collapse,
   @Boolean.point_differential,
   @Boolean.zero_triple,
   @coordinate,
   @unitA,
   @aq,
   @prodQ,
   @const_mem,
   @same_one,
   @same_plus,
   @global_flat,
   @refine_flat,
   @raise_flat,
   @frozen,
   @flat_mul,
   @flat_prod,
   @flat_scale,
   @flat_one,
   @split_flat,
   @descend,
   @sr_affine,
   @sr_quad,
   @legal_affine,
   @legal_flat,
   @Tests.degree,
   @Tests.linear_degree,
   @Koszul.complex,
   @Koszul.associative,
   @Koszul.leibniz11,
   @Koszul.leibniz12,
   @Koszul.leibniz13,
   @Koszul.leibniz22,
   @Koszul.leibniz23,
   @Koszul.leibniz14,
   @Koszul.cycle,
   @Koszul.change_system,
   @Koszul.representatives,
   @PathRing.cycles,
   @PathRing.primitives,
   @PathRing.triple_value,
   @PathRing.excludes_zero,
   @PathRing.path_massey,
   @sumCube_eq,
   @dual_certificate,
   @rank_kernel,
   @radical_bound,
   @linear_radical,
   @isotropic_bound,
   @sr_six_lower,
   @PathRing.kill,
   @PathRing.artinian,
   @PathRing.vanishes,
   @PathRing.read_pair,
   @PathRing.separate,
   @drop_wire,
   @normalize_gate,
   @pigeonhole,
   @base_aff,
   @base_up,
   @lock,
   @freeze_prefix,
   @lock_triple,
   @first_gate,
   @second_gate,
   @finish_gate,
   @last_pair,
   @diff_add,
   @stable_add,
   @affine_stable,
   @quadratic_diff,
   @zero_link,
   @sections_eq,
   @glue_dimension,
   @glue_nonaffine,
   @pointMass_flat_iff,
   @pointMass_nonaffine,
   @pointMass_glue,
   @pointMass_vanishes,
   @pointMass_restriction,
   @pointMass_three,
   @affine_parts,
   @to_projection,
   @from_projection,
   @projection_iff,
   @and_degree,
   @and_separation,
   @and_mc_lower,
   @Scrambler.killer_program,
   @Scrambler.directions,
   @Scrambler.rank_resistant,
   @Scrambler.killer_lower,
   @Strata.initial,
   @Strata.representative,
   @Strata.refine_cover,
   @Strata.tri_cover,
   @Strata.affine_cover,
   @Strata.affine_partition,
   @Cayley.optimal,
   @Cayley.spike_data,
   @Cayley.cs,
   @Cayley.size_gt,
   @Cayley.uniform_sharp,
   @Cayley.bounded_dimension,
   @Cayley.complete_walk,
   @Cayley.loopless_walk,
   @dim_A,
   @grow,
   @generate,
   @Tests.bounds,
   @Tests.affine,
   @interpolate,
   @ceiling_fit,
   @waist_le,
   @waist_spec,
   @universal_ceiling,
   @hierarchy,
   @full_tests,
   @subst_of_coords,
   @pullQ,
   @pullFlat,
   @pull_waist,
   @retract_waist,
   @shift_quad,
   @shift_affine,
   @subst_linear,
   @change_basis,
   @translate,
   @stabilize,
   @budget,
   @mc_mono,
   @linear_one,
   @linear_two,
   @linear_three,
   @linear_tail,
   @linear_large,
   @linear_small,
   @single_aff,
   @single_prod,
   @single_flat,
   @sr_last,
   @sr_witness,
   @sr_wall,
   @sr_obstruction,
   @tri_prefix,
   @triangular_wall,
   @Walsh.baseline,
   @Walsh.correction,
   @Walsh.parity_lock,
   @Walsh.one_bit_failure,
   @Strata.expansion_from_cover,
   @Strata.weighted_wall,
   @Strata.dictionary_count,
   @maj_rank,
   @five_rank,
   @five_program,
   @sharp_five,
   @maj_linear_upper,
   @maj_graded,
   @maj_exact⟩

end RhoFloor.Track80
