module

public import RhoFloor.Frontier.Track85And
public import RhoFloor.Frontier.Track85Average
public import RhoFloor.Frontier.Track85Benchmarks
public import RhoFloor.Frontier.Track85Chromatic
public import RhoFloor.Frontier.Track85Cluster
public import RhoFloor.Frontier.Track85Contracted
public import RhoFloor.Frontier.Track85Crofton
public import RhoFloor.Frontier.Track85Cuts
public import RhoFloor.Frontier.Track85Cycle
public import RhoFloor.Frontier.Track85Deletion
public import RhoFloor.Frontier.Track85Duads
public import RhoFloor.Frontier.Track85Flow
public import RhoFloor.Frontier.Track85Heawood
public import RhoFloor.Frontier.Track85Incidence
public import RhoFloor.Frontier.Track85Kinser
public import RhoFloor.Frontier.Track85Markov
public import RhoFloor.Frontier.Track85Masks
public import RhoFloor.Frontier.Track85Matus
public import RhoFloor.Frontier.Track85Meet
public import RhoFloor.Frontier.Track85Partition
public import RhoFloor.Frontier.Track85Petersen
public import RhoFloor.Frontier.Track85Planar
public import RhoFloor.Frontier.Track85Plane
public import RhoFloor.Frontier.Track85Product
public import RhoFloor.Frontier.Track85Rates
public import RhoFloor.Frontier.Track85Routing
public import RhoFloor.Frontier.Track85Rows
public import RhoFloor.Frontier.Track85Tutte
public import RhoFloor.Frontier.Track85Window

@[expose] public section
namespace RhoFloor.Track85

/-- All public component statements with their own hypotheses. -/
theorem track85_master_capstone :
    (type_of% @Boolean.select_spec) ∧
    (type_of% @Boolean.select_ok) ∧
    (type_of% @Boolean.rows) ∧
    (type_of% @Boolean.unique) ∧
    (type_of% @Boolean.permutation) ∧
    (type_of% @Boolean.counts) ∧
    (type_of% @Boolean.shift_blocked) ∧
    (type_of% @Deletion.order_bound) ∧
    (type_of% @Deletion.expected) ∧
    (type_of% @Deletion.row_order) ∧
    (type_of% @Cuts.heawood_cut) ∧
    (type_of% @Cuts.plane_cut) ∧
    (type_of% @Cuts.tutte_cut) ∧
    (type_of% @Cuts.planar_cut) ∧
    (type_of% @Cuts.petersen_cut) ∧
    (type_of% @Cuts.contracted_cut) ∧
    (type_of% @Cuts.tripartite_cut) ∧
    (type_of% @chromatic) ∧
    (type_of% @tripartite_bound) ∧
    (type_of% @realizes) ∧
    (type_of% @trace_cut) ∧
    (type_of% @view_at) ∧
    (type_of% @splice) ∧
    (type_of% @selected_vgrn) ∧
    (type_of% @cluster_vgrn) ∧
    (type_of% @cluster_states) ∧
    (type_of% @contracted_bound) ∧
    (type_of% @Crofton.interval) ∧
    (type_of% @Crofton.threshold) ∧
    (type_of% @Crofton.nonnegative) ∧
    (type_of% @Crofton.hypergraph) ∧
    (type_of% @Crofton.pricing) ∧
    (type_of% @Crofton.rectangle) ∧
    (type_of% @Cuts.marked_add) ∧
    (type_of% @Cuts.size_add) ∧
    (type_of% @Cuts.complement) ∧
    (type_of% @Cuts.unchanged) ∧
    (type_of% @Cuts.fan_size) ∧
    (type_of% @Cuts.complete_size) ∧
    (type_of% @Cuts.clique_size) ∧
    (type_of% @Cuts.repeated) ∧
    (type_of% @Cuts.perm) ∧
    (type_of% @Cuts.decompose) ∧
    (type_of% @Deletion.dot_check) ∧
    (type_of% @Deletion.recover_unknown) ∧
    (type_of% @Deletion.binary_six) ∧
    (type_of% @Deletion.cycle_exact) ∧
    (type_of% @Deletion.rank_six) ∧
    (type_of% @Deletion.index_bound) ∧
    (type_of% @Deletion.deletion_index) ∧
    (type_of% @Deletion.deletion_mais) ∧
    (type_of% @Cuts.design_cut) ∧
    (type_of% @Bottleneck.amounts) ∧
    (type_of% @Bottleneck.flow) ∧
    (type_of% @Bottleneck.separation) ∧
    (type_of% @Bottleneck.column_only) ∧
    (type_of% @heawood_bound) ∧
    (type_of% @Cuts.incidence_cut) ∧
    (type_of% @Kinser.identity) ∧
    (type_of% @Kinser.saturation) ∧
    (type_of% @Kinser.ratio) ∧
    (type_of% @Kinser.polymatroid) ∧
    (type_of% @Kinser.decay) ∧
    (type_of% @Kinser.linear) ∧
    (type_of% @disagreement_kernel) ∧
    (type_of% @bundle_identity) ∧
    (type_of% @bundle_bound) ∧
    (type_of% @cut_markov) ∧
    (type_of% @full_rank) ∧
    (type_of% @Board.silent) ∧
    (type_of% @Board.lower) ∧
    (type_of% @Board.merge) ∧
    (type_of% @Board.independent) ∧
    (type_of% @Board.supply) ∧
    (type_of% @Wall.track76) ∧
    (type_of% @Wall.value_link) ∧
    (type_of% @Wall.fourteen) ∧
    (type_of% @Wall.universal) ∧
    (type_of% @Wall.ceiling) ∧
    (type_of% @Wall.ratio) ∧
    (type_of% @Wall.sharp) ∧
    (type_of% @Wall.decay) ∧
    (type_of% @Boolean.conjunctions) ∧
    (type_of% @Boolean.all_permutations) ∧
    (type_of% @Boolean.unrestricted_count) ∧
    (type_of% @Board.total) ∧
    (type_of% @Board.boundary_card) ∧
    (type_of% @Board.local_bound) ∧
    (type_of% @Board.partition) ∧
    (type_of% @petersen_bound) ∧
    (type_of% @planar_bound) ∧
    (type_of% @plane_bound) ∧
    (type_of% @Bottleneck.acyclic) ∧
    (type_of% @Bottleneck.one_pass) ∧
    (type_of% @Bottleneck.recover) ∧
    (type_of% @Bottleneck.directed_upper) ∧
    (type_of% @Bottleneck.directed_exact) ∧
    (type_of% @Bottleneck.undirected) ∧
    (type_of% @heawood_rate) ∧
    (type_of% @plane_rate) ∧
    (type_of% @tutte_rate) ∧
    (type_of% @petersen_rate) ∧
    (type_of% @contracted_rate) ∧
    (type_of% @planar_rate) ∧
    (type_of% @tripartite_rate) ∧
    (type_of% @chain) ∧
    (type_of% @tripartite_attains) ∧
    (type_of% @planar_attains) ∧
    (type_of% @petersen_attains) ∧
    (type_of% @contracted_attains) ∧
    (type_of% @Board.rows) ∧
    (type_of% @Board.common) ∧
    (type_of% @tutte_bound) ∧
    (type_of% @Window.circuit) ∧
    (type_of% @Window.global) ∧
    (type_of% @Window.ceiling) ∧
    (type_of% @Window.tensor) :=
  ⟨@Boolean.select_spec,
   @Boolean.select_ok,
   @Boolean.rows,
   @Boolean.unique,
   @Boolean.permutation,
   @Boolean.counts,
   @Boolean.shift_blocked,
   @Deletion.order_bound,
   @Deletion.expected,
   @Deletion.row_order,
   @Cuts.heawood_cut,
   @Cuts.plane_cut,
   @Cuts.tutte_cut,
   @Cuts.planar_cut,
   @Cuts.petersen_cut,
   @Cuts.contracted_cut,
   @Cuts.tripartite_cut,
   @chromatic,
   @tripartite_bound,
   @realizes,
   @trace_cut,
   @view_at,
   @splice,
   @selected_vgrn,
   @cluster_vgrn,
   @cluster_states,
   @contracted_bound,
   @Crofton.interval,
   @Crofton.threshold,
   @Crofton.nonnegative,
   @Crofton.hypergraph,
   @Crofton.pricing,
   @Crofton.rectangle,
   @Cuts.marked_add,
   @Cuts.size_add,
   @Cuts.complement,
   @Cuts.unchanged,
   @Cuts.fan_size,
   @Cuts.complete_size,
   @Cuts.clique_size,
   @Cuts.repeated,
   @Cuts.perm,
   @Cuts.decompose,
   @Deletion.dot_check,
   @Deletion.recover_unknown,
   @Deletion.binary_six,
   @Deletion.cycle_exact,
   @Deletion.rank_six,
   @Deletion.index_bound,
   @Deletion.deletion_index,
   @Deletion.deletion_mais,
   @Cuts.design_cut,
   @Bottleneck.amounts,
   @Bottleneck.flow,
   @Bottleneck.separation,
   @Bottleneck.column_only,
   @heawood_bound,
   @Cuts.incidence_cut,
   @Kinser.identity,
   @Kinser.saturation,
   @Kinser.ratio,
   @Kinser.polymatroid,
   @Kinser.decay,
   @Kinser.linear,
   @disagreement_kernel,
   @bundle_identity,
   @bundle_bound,
   @cut_markov,
   @full_rank,
   @Board.silent,
   @Board.lower,
   @Board.merge,
   @Board.independent,
   @Board.supply,
   @Wall.track76,
   @Wall.value_link,
   @Wall.fourteen,
   @Wall.universal,
   @Wall.ceiling,
   @Wall.ratio,
   @Wall.sharp,
   @Wall.decay,
   @Boolean.conjunctions,
   @Boolean.all_permutations,
   @Boolean.unrestricted_count,
   @Board.total,
   @Board.boundary_card,
   @Board.local_bound,
   @Board.partition,
   @petersen_bound,
   @planar_bound,
   @plane_bound,
   @Bottleneck.acyclic,
   @Bottleneck.one_pass,
   @Bottleneck.recover,
   @Bottleneck.directed_upper,
   @Bottleneck.directed_exact,
   @Bottleneck.undirected,
   @heawood_rate,
   @plane_rate,
   @tutte_rate,
   @petersen_rate,
   @contracted_rate,
   @planar_rate,
   @tripartite_rate,
   @chain,
   @tripartite_attains,
   @planar_attains,
   @petersen_attains,
   @contracted_attains,
   @Board.rows,
   @Board.common,
   @tutte_bound,
   @Window.circuit,
   @Window.global,
   @Window.ceiling,
   @Window.tensor⟩

end RhoFloor.Track85
