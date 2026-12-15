module

public import RhoFloor.Frontier.Track76AFKL
public import RhoFloor.Frontier.Track76Attainment
public import RhoFloor.Frontier.Track76Boundary
public import RhoFloor.Frontier.Track76Cages
public import RhoFloor.Frontier.Track76Circulation
public import RhoFloor.Frontier.Track76Cuts
public import RhoFloor.Frontier.Track76Fano
public import RhoFloor.Frontier.Track76Finite
public import RhoFloor.Frontier.Track76Fourier
public import RhoFloor.Frontier.Track76Frontier
public import RhoFloor.Frontier.Track76Gluing
public import RhoFloor.Frontier.Track76Latency
public import RhoFloor.Frontier.Track76LinearCut
public import RhoFloor.Frontier.Track76Matus
public import RhoFloor.Frontier.Track76Mixer
public import RhoFloor.Frontier.Track76Network
public import RhoFloor.Frontier.Track76Optima
public import RhoFloor.Frontier.Track76Rank
public import RhoFloor.Frontier.Track76Rates
public import RhoFloor.Frontier.Track76Reversal
public import RhoFloor.Frontier.Track76Routing
public import RhoFloor.Frontier.Track76Shannon
public import RhoFloor.Frontier.Track76Spectral
public import RhoFloor.Frontier.Track76Subdivision
public import RhoFloor.Frontier.Track76Transfer
public import RhoFloor.Frontier.Track76Vamos

@[expose] public section
namespace RhoFloor.Track76

/-- One conjunction per module, retaining all hypotheses. -/
theorem track76_master_capstone :
    ((type_of% @Fourier.Circuit.acyclic) ∧
     (type_of% @Fourier.Circuit.local_gate) ∧
     (type_of% @Fourier.Circuit.scalar_shifts)) ∧
    ((type_of% @Matus.ray_poly) ∧
     (type_of% @Matus.ray_orders) ∧
     (type_of% @Matus.mix_info) ∧
     (type_of% @Matus.mix_poly) ∧
     (type_of% @Matus.order_minimum)) ∧
    ((type_of% @Obstruction.all_directed) ∧
     (type_of% @Obstruction.twisted) ∧
     (type_of% @Obstruction.determinant) ∧
     (type_of% @Obstruction.no_identity) ∧
     (type_of% @Obstruction.twisted_transfer) ∧
     (type_of% @Obstruction.obstruction) ∧
     (type_of% @Butterfly.geometry) ∧
     (type_of% @Butterfly.phase_collision) ∧
     (type_of% @Butterfly.mux_zero) ∧
     (type_of% @Butterfly.linear_eight)) ∧
    ((type_of% @Cages.heawood_geometry) ∧
     (type_of% @Cages.tutte_geometry) ∧
     (type_of% @Cages.tutte_cube) ∧
     (type_of% @Cages.tutte_demand) ∧
     (type_of% @Cages.tutte_extremizer) ∧
     (type_of% @Cages.heawood_load) ∧
     (type_of% @Cages.tutte_load) ∧
     (type_of% @Cages.cage_rates) ∧
     (type_of% @Cages.heawood_latency) ∧
     (type_of% @Cages.tutte_latency) ∧
     (type_of% @Cages.tutte_one_part)) ∧
    ((type_of% @Cuts.flux) ∧
     (type_of% @Cuts.hoffman)) ∧
    ((type_of% @Cuts.complement) ∧
     (type_of% @Cuts.cut_necessary) ∧
     (type_of% @Cuts.bcs_iff) ∧
     (type_of% @Cuts.mediant) ∧
     (type_of% @Cuts.cut_cone_min)) ∧
    ((type_of% @Fano.flag_audit) ∧
     (type_of% @Fano.edge_audit) ∧
     (type_of% @Fano.balanced) ∧
     (type_of% @Fano.fano_min) ∧
     (type_of% @Fano.fano_cut) ∧
     (type_of% @Fano.fano_tight)) ∧
    ((type_of% @Finite.potential) ∧
     (type_of% @Finite.petersen_primal) ∧
     (type_of% @Finite.petersen_dual) ∧
     (type_of% @Finite.petersen_cut) ∧
     (type_of% @Finite.planar_flow) ∧
     (type_of% @Finite.k23_flow) ∧
     (type_of% @Finite.missing_flow) ∧
     (type_of% @Finite.full_flow) ∧
     (type_of% @Finite.gaps)) ∧
    ((type_of% @Fourier.transitive) ∧
     (type_of% @Fourier.orthogonal) ∧
     (type_of% @Fourier.glue_identity) ∧
     (type_of% @Fourier.inverse) ∧
     (type_of% @Fourier.dft_shift) ∧
     (type_of% @Fourier.hadamard_shift)) ∧
    ((type_of% @Geometry.near) ∧
     (type_of% @Geometry.unique) ∧
     (type_of% @Code.quiet_shell) ∧
     (type_of% @Code.advance) ∧
     (type_of% @Code.finish) ∧
     (type_of% @Code.direct_sum)) ∧
    ((type_of% @Ports.Relation.hybrid) ∧
     (type_of% @Ports.Relation.hybrid_cut) ∧
     (type_of% @Ports.LinearND.vertex_gluing) ∧
     (type_of% @Ports.LinearND.zero_edges) ∧
     (type_of% @Ports.LinearND.test_injective) ∧
     (type_of% @Ports.LinearND.intra_part)) ∧
    ((type_of% @Code.hops) ∧
     (type_of% @Code.separate) ∧
     (type_of% @Code.overlap) ∧
     (type_of% @Code.congestion) ∧
     (type_of% @Code.Budget.total) ∧
     (type_of% @Code.shortest_path) ∧
     (type_of% @Code.parity_protected) ∧
     (type_of% @Code.sub_wraparound)) ∧
    ((type_of% @Ports.LinearND.linear_cut)) ∧
    ((type_of% @Matus.odd_master) ∧
     (type_of% @Matus.even_master) ∧
     (type_of% @Matus.odd_sub) ∧
     (type_of% @Matus.even_sub) ∧
     (type_of% @Matus.common_nonneg) ∧
     (type_of% @Matus.fixed) ∧
     (type_of% @Matus.odd_copy) ∧
     (type_of% @Matus.even_copy) ∧
     (type_of% @Matus.alternating) ∧
     (type_of% @Matus.all_s)) ∧
    ((type_of% @Reversal.partners_size) ∧
     (type_of% @Reversal.third_size) ∧
     (type_of% @Reversal.double_count) ∧
     (type_of% @Reversal.bypass_load) ∧
     (type_of% @Reversal.terminal_load) ∧
     (type_of% @Reversal.pair_cut)) ∧
    ((type_of% @Code.trace) ∧
     (type_of% @Code.punctured) ∧
     (type_of% @Code.masked) ∧
     (type_of% @Code.mask_agree) ∧
     (type_of% @Code.quiet_branch)) ∧
    ((type_of% @Matus.tight1) ∧
     (type_of% @Matus.tight3) ∧
     (type_of% @Matus.tight_test) ∧
     (type_of% @Matus.feasible) ∧
     (type_of% @Matus.attains_v1) ∧
     (type_of% @Matus.attains_v3)) ∧
    ((type_of% @Transcript.polymatroid) ∧
     (type_of% @Transcript.cut_markov) ∧
     (type_of% @Transcript.source_budget) ∧
     (type_of% @Transcript.violation)) ∧
    ((type_of% @Rates.metric_bound) ∧
     (type_of% @Rates.petersen_upper) ∧
     (type_of% @Rates.nd_rates)) ∧
    ((type_of% @Reversal.Node.reversals) ∧
     (type_of% @Reversal.Node.extra) ∧
     (type_of% @Reversal.Node.mixer_cut) ∧
     (type_of% @Reversal.isolated) ∧
     (type_of% @Reversal.mixer_improvement) ∧
     (type_of% @Reversal.mixer_upper) ∧
     (type_of% @Reversal.cascade) ∧
     (type_of% @Reversal.third) ∧
     (type_of% @Reversal.overload) ∧
     (type_of% @Reversal.cascade_limit) ∧
     (type_of% @Reversal.zigzag) ∧
     (type_of% @Reversal.square) ∧
     (type_of% @Reversal.join_squares) ∧
     (type_of% @Reversal.ladder_upper)) ∧
    ((type_of% @Routing.private_slots) ∧
     (type_of% @Routing.attainable)) ∧
    ((type_of% @Shannon.nine_terms) ∧
     (type_of% @Shannon.directional) ∧
     (type_of% @Shannon.planar_pde) ∧
     (type_of% @Shannon.pde_rows) ∧
     (type_of% @Shannon.pde_feasible) ∧
     (type_of% @Shannon.peel)) ∧
    ((type_of% @Spectral.projective) ∧
     (type_of% @Spectral.order_nine) ∧
     (type_of% @Spectral.centered) ∧
     (type_of% @Spectral.exact_spectrum) ∧
     (type_of% @Spectral.tutte_cut)) ∧
    ((type_of% @Subdivision.avoids_leaves) ∧
     (type_of% @Subdivision.padding) ∧
     (type_of% @Subdivision.whole_path) ∧
     (type_of% @Subdivision.scale_minimum) ∧
     (type_of% @Subdivision.ratio)) ∧
    ((type_of% @KM.schur) ∧
     (type_of% @KM.reverse) ∧
     (type_of% @KM.principal) ∧
     (type_of% @KM.algebraic_cut)) ∧
    ((type_of% @Matus.vamos_rows) ∧
     (type_of% @Matus.vamos_dual) ∧
     (type_of% @Matus.symmetric_upper) ∧
     (type_of% @Matus.asymmetric_upper) ∧
     (type_of% @Matus.ingleton_limits) ∧
     (type_of% @Matus.v1_sharp) ∧
     (type_of% @Matus.v3_decreasing) ∧
     (type_of% @Matus.v1_limit) ∧
     (type_of% @Matus.v3_limit)) :=
  ⟨⟨@Fourier.Circuit.acyclic,
    @Fourier.Circuit.local_gate,
    @Fourier.Circuit.scalar_shifts⟩,
   ⟨@Matus.ray_poly,
    @Matus.ray_orders,
    @Matus.mix_info,
    @Matus.mix_poly,
    @Matus.order_minimum⟩,
   ⟨@Obstruction.all_directed,
    @Obstruction.twisted,
    @Obstruction.determinant,
    @Obstruction.no_identity,
    @Obstruction.twisted_transfer,
    @Obstruction.obstruction,
    @Butterfly.geometry,
    @Butterfly.phase_collision,
    @Butterfly.mux_zero,
    @Butterfly.linear_eight⟩,
   ⟨@Cages.heawood_geometry,
    @Cages.tutte_geometry,
    @Cages.tutte_cube,
    @Cages.tutte_demand,
    @Cages.tutte_extremizer,
    @Cages.heawood_load,
    @Cages.tutte_load,
    @Cages.cage_rates,
    @Cages.heawood_latency,
    @Cages.tutte_latency,
    @Cages.tutte_one_part⟩,
   ⟨@Cuts.flux,
    @Cuts.hoffman⟩,
   ⟨@Cuts.complement,
    @Cuts.cut_necessary,
    @Cuts.bcs_iff,
    @Cuts.mediant,
    @Cuts.cut_cone_min⟩,
   ⟨@Fano.flag_audit,
    @Fano.edge_audit,
    @Fano.balanced,
    @Fano.fano_min,
    @Fano.fano_cut,
    @Fano.fano_tight⟩,
   ⟨@Finite.potential,
    @Finite.petersen_primal,
    @Finite.petersen_dual,
    @Finite.petersen_cut,
    @Finite.planar_flow,
    @Finite.k23_flow,
    @Finite.missing_flow,
    @Finite.full_flow,
    @Finite.gaps⟩,
   ⟨@Fourier.transitive,
    @Fourier.orthogonal,
    @Fourier.glue_identity,
    @Fourier.inverse,
    @Fourier.dft_shift,
    @Fourier.hadamard_shift⟩,
   ⟨@Geometry.near,
    @Geometry.unique,
    @Code.quiet_shell,
    @Code.advance,
    @Code.finish,
    @Code.direct_sum⟩,
   ⟨@Ports.Relation.hybrid,
    @Ports.Relation.hybrid_cut,
    @Ports.LinearND.vertex_gluing,
    @Ports.LinearND.zero_edges,
    @Ports.LinearND.test_injective,
    @Ports.LinearND.intra_part⟩,
   ⟨@Code.hops,
    @Code.separate,
    @Code.overlap,
    @Code.congestion,
    @Code.Budget.total,
    @Code.shortest_path,
    @Code.parity_protected,
    @Code.sub_wraparound⟩,
   @Ports.LinearND.linear_cut,
   ⟨@Matus.odd_master,
    @Matus.even_master,
    @Matus.odd_sub,
    @Matus.even_sub,
    @Matus.common_nonneg,
    @Matus.fixed,
    @Matus.odd_copy,
    @Matus.even_copy,
    @Matus.alternating,
    @Matus.all_s⟩,
   ⟨@Reversal.partners_size,
    @Reversal.third_size,
    @Reversal.double_count,
    @Reversal.bypass_load,
    @Reversal.terminal_load,
    @Reversal.pair_cut⟩,
   ⟨@Code.trace,
    @Code.punctured,
    @Code.masked,
    @Code.mask_agree,
    @Code.quiet_branch⟩,
   ⟨@Matus.tight1,
    @Matus.tight3,
    @Matus.tight_test,
    @Matus.feasible,
    @Matus.attains_v1,
    @Matus.attains_v3⟩,
   ⟨@Transcript.polymatroid,
    @Transcript.cut_markov,
    @Transcript.source_budget,
    @Transcript.violation⟩,
   ⟨@Rates.metric_bound,
    @Rates.petersen_upper,
    @Rates.nd_rates⟩,
   ⟨@Reversal.Node.reversals,
    @Reversal.Node.extra,
    @Reversal.Node.mixer_cut,
    @Reversal.isolated,
    @Reversal.mixer_improvement,
    @Reversal.mixer_upper,
    @Reversal.cascade,
    @Reversal.third,
    @Reversal.overload,
    @Reversal.cascade_limit,
    @Reversal.zigzag,
    @Reversal.square,
    @Reversal.join_squares,
    @Reversal.ladder_upper⟩,
   ⟨@Routing.private_slots,
    @Routing.attainable⟩,
   ⟨@Shannon.nine_terms,
    @Shannon.directional,
    @Shannon.planar_pde,
    @Shannon.pde_rows,
    @Shannon.pde_feasible,
    @Shannon.peel⟩,
   ⟨@Spectral.projective,
    @Spectral.order_nine,
    @Spectral.centered,
    @Spectral.exact_spectrum,
    @Spectral.tutte_cut⟩,
   ⟨@Subdivision.avoids_leaves,
    @Subdivision.padding,
    @Subdivision.whole_path,
    @Subdivision.scale_minimum,
    @Subdivision.ratio⟩,
   ⟨@KM.schur,
    @KM.reverse,
    @KM.principal,
    @KM.algebraic_cut⟩,
   ⟨@Matus.vamos_rows,
    @Matus.vamos_dual,
    @Matus.symmetric_upper,
    @Matus.asymmetric_upper,
    @Matus.ingleton_limits,
    @Matus.v1_sharp,
    @Matus.v3_decreasing,
    @Matus.v1_limit,
    @Matus.v3_limit⟩⟩

end RhoFloor.Track76
