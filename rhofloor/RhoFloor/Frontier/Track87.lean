module

public import RhoFloor.Frontier.Track87Average
public import RhoFloor.Frontier.Track87Bias
public import RhoFloor.Frontier.Track87Blade
public import RhoFloor.Frontier.Track87Causal
public import RhoFloor.Frontier.Track87Covers
public import RhoFloor.Frontier.Track87Cuts
public import RhoFloor.Frontier.Track87Detection
public import RhoFloor.Frontier.Track87Family
public import RhoFloor.Frontier.Track87Feistel
public import RhoFloor.Frontier.Track87Fourier
public import RhoFloor.Frontier.Track87Heawood
public import RhoFloor.Frontier.Track87Incidence
public import RhoFloor.Frontier.Track87Indicator
public import RhoFloor.Frontier.Track87Inverse
public import RhoFloor.Frontier.Track87Kernel
public import RhoFloor.Frontier.Track87LP
public import RhoFloor.Frontier.Track87Labels
public import RhoFloor.Frontier.Track87Mode
public import RhoFloor.Frontier.Track87Orbit
public import RhoFloor.Frontier.Track87Pairing
public import RhoFloor.Frontier.Track87Phase
public import RhoFloor.Frontier.Track87Rate
public import RhoFloor.Frontier.Track87Sparsity
public import RhoFloor.Frontier.Track87Star
public import RhoFloor.Frontier.Track87Transmission
public import RhoFloor.Frontier.Track87Tree
public import RhoFloor.Frontier.Track87Vertex
public import RhoFloor.Frontier.Track87Weight
public import RhoFloor.Frontier.Track87Window
public import RhoFloor.Frontier.Track87Witness

@[expose] public section
noncomputable section
namespace RhoFloor.Track87

theorem track87_master_capstone :
    (((((((type_of% @sym_invariant ∧
    type_of% @sym_total) ∧
    (type_of% @sym_sub ∧
    type_of% @sym_common)) ∧
    ((type_of% @sym_partition ∧
    type_of% @alternating_floor) ∧
    (type_of% @inputs_rm ∧
    type_of% @boyar_find))) ∧
    (((type_of% @middle_arithmetic ∧
    type_of% @inverse_middle) ∧
    (type_of% @piece_degree ∧
    type_of% @root_blade)) ∧
    ((type_of% @no_closed_hyperplane ∧
    type_of% @rectangle) ∧
    (type_of% @info_mono ∧
    type_of% @determined)))) ∧
    ((((type_of% @forced_entropy ∧
    type_of% @total_entropy) ∧
    (type_of% @entropy_shannon ∧
    type_of% @cover_wall)) ∧
    ((type_of% @half_wall ∧
    type_of% @centered_wall) ∧
    (type_of% @degree_bound ∧
    type_of% @expander_wall))) ∧
    (((type_of% @separated_cut ∧
    type_of% @ends_forced) ∧
    (type_of% @touch_exact ∧
    type_of% @partition_cuts)) ∧
    ((type_of% @partition_touch ∧
    type_of% @partition_bound) ∧
    (type_of% @subset_bound ∧
    (type_of% @normalization ∧
    type_of% @detects_three)))))) ∧
    (((((type_of% @detection_endpoints ∧
    type_of% @near_three) ∧
    (type_of% @rows ∧
    type_of% @tags)) ∧
    ((type_of% @room ∧
    type_of% @ten_family) ∧
    (type_of% @endpoints ∧
    type_of% @chain_injective))) ∧
    (((type_of% @chain_cost ∧
    type_of% @chain_sharp) ∧
    (type_of% @cubic_weight ∧
    type_of% @fourier_count)) ∧
    ((type_of% @primal_feasible ∧
    type_of% @heawood_dual) ∧
    (type_of% @lp_ceiling ∧
    type_of% @heawood_optimum)))) ∧
    ((((type_of% @heawood_graph ∧
    type_of% @incidence_tables) ∧
    (type_of% @relabel_sym ∧
    type_of% @leaf_program)) ∧
    ((type_of% @product_cost ∧
    type_of% @indicator) ∧
    (type_of% @expansion ∧
    type_of% @inverse_degree))) ∧
    (((type_of% @inverse_joint_rank ∧
    type_of% @inverse_kernel) ∧
    (type_of% @primal_check ∧
    type_of% @label8350)) ∧
    ((type_of% @label8606 ∧
    type_of% @label9630) ∧
    (type_of% @label10142 ∧
    (type_of% @label286 ∧
    type_of% @label3998))))))) ∧
    ((((((type_of% @label12190 ∧
    type_of% @label10398) ∧
    (type_of% @label10654 ∧
    type_of% @label128)) ∧
    ((type_of% @label136 ∧
    type_of% @label8212) ∧
    (type_of% @label85 ∧
    type_of% @label1281))) ∧
    (((type_of% @label2066 ∧
    type_of% @label4672) ∧
    (type_of% @label8228 ∧
    type_of% @label2)) ∧
    ((type_of% @label4 ∧
    type_of% @label8) ∧
    (type_of% @label16 ∧
    type_of% @label32)))) ∧
    ((((type_of% @label64 ∧
    type_of% @label256) ∧
    (type_of% @label512 ∧
    type_of% @label1024)) ∧
    ((type_of% @label2048 ∧
    type_of% @label4096) ∧
    (type_of% @label8192 ∧
    type_of% @binomial_mode))) ∧
    (((type_of% @decay ∧
    type_of% @ones_injective) ∧
    (type_of% @orbit_bound ∧
    type_of% @avoid)) ∧
    ((type_of% @phase_lower ∧
    type_of% @balanced_lower) ∧
    (type_of% @separated_endpoints ∧
    (type_of% @sign_add ∧
    type_of% @paired_slice)))))) ∧
    (((((type_of% @slice_decay ∧
    type_of% @split_table) ∧
    (type_of% @phase_upper ∧
    type_of% @crash)) ∧
    ((type_of% @exponential_window ∧
    type_of% @heawood_rate) ∧
    (type_of% @heawood_cut ∧
    type_of% @tight_cut))) ∧
    (((type_of% @star_cut ∧
    type_of% @star_example) ∧
    (type_of% @partition_capacity ∧
    type_of% @deficit)) ∧
    ((type_of% @affine_tree ∧
    type_of% @cell_push) ∧
    (type_of% @tree_push ∧
    (type_of% @weights ∧
    type_of% @vertex_capacity))))) ∧
    ((((type_of% @vertex_rate ∧
    type_of% @ones_comp) ∧
    (type_of% @weight_floor ∧
    type_of% @weight_interval)) ∧
    ((type_of% @cheap_count ∧
    type_of% @pool_count) ∧
    (type_of% @pool_weight ∧
    type_of% @output_pull))) ∧
    (((type_of% @indicator_mc ∧
    type_of% @table_mc) ∧
    (type_of% @universal_ceiling ∧
    type_of% @all_widths)) ∧
    ((type_of% @two_full ∧
    type_of% @shared) ∧
    (type_of% @diamond ∧
    (type_of% @five_blocks ∧
    type_of% @singleton_blocks)))))))) :=
    ⟨⟨⟨⟨⟨⟨⟨@sym_invariant,
    @sym_total⟩,
    ⟨@sym_sub,
    @sym_common⟩⟩,
    ⟨⟨@sym_partition,
    @alternating_floor⟩,
    ⟨@inputs_rm,
    @boyar_find⟩⟩⟩,
    ⟨⟨⟨@middle_arithmetic,
    @inverse_middle⟩,
    ⟨@piece_degree,
    @root_blade⟩⟩,
    ⟨⟨@no_closed_hyperplane,
    @rectangle⟩,
    ⟨@info_mono,
    @determined⟩⟩⟩⟩,
    ⟨⟨⟨⟨@forced_entropy,
    @total_entropy⟩,
    ⟨@entropy_shannon,
    @cover_wall⟩⟩,
    ⟨⟨@half_wall,
    @centered_wall⟩,
    ⟨@degree_bound,
    @expander_wall⟩⟩⟩,
    ⟨⟨⟨@separated_cut,
    @ends_forced⟩,
    ⟨@touch_exact,
    @partition_cuts⟩⟩,
    ⟨⟨@partition_touch,
    @partition_bound⟩,
    ⟨@subset_bound,
    ⟨@normalization,
    @detects_three⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨@detection_endpoints,
    @near_three⟩,
    ⟨@rows,
    @tags⟩⟩,
    ⟨⟨@room,
    @ten_family⟩,
    ⟨@endpoints,
    @chain_injective⟩⟩⟩,
    ⟨⟨⟨@chain_cost,
    @chain_sharp⟩,
    ⟨@cubic_weight,
    @fourier_count⟩⟩,
    ⟨⟨@primal_feasible,
    @heawood_dual⟩,
    ⟨@lp_ceiling,
    @heawood_optimum⟩⟩⟩⟩,
    ⟨⟨⟨⟨@heawood_graph,
    @incidence_tables⟩,
    ⟨@relabel_sym,
    @leaf_program⟩⟩,
    ⟨⟨@product_cost,
    @indicator⟩,
    ⟨@expansion,
    @inverse_degree⟩⟩⟩,
    ⟨⟨⟨@inverse_joint_rank,
    @inverse_kernel⟩,
    ⟨@primal_check,
    @label8350⟩⟩,
    ⟨⟨@label8606,
    @label9630⟩,
    ⟨@label10142,
    ⟨@label286,
    @label3998⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨@label12190,
    @label10398⟩,
    ⟨@label10654,
    @label128⟩⟩,
    ⟨⟨@label136,
    @label8212⟩,
    ⟨@label85,
    @label1281⟩⟩⟩,
    ⟨⟨⟨@label2066,
    @label4672⟩,
    ⟨@label8228,
    @label2⟩⟩,
    ⟨⟨@label4,
    @label8⟩,
    ⟨@label16,
    @label32⟩⟩⟩⟩,
    ⟨⟨⟨⟨@label64,
    @label256⟩,
    ⟨@label512,
    @label1024⟩⟩,
    ⟨⟨@label2048,
    @label4096⟩,
    ⟨@label8192,
    @binomial_mode⟩⟩⟩,
    ⟨⟨⟨@decay,
    @ones_injective⟩,
    ⟨@orbit_bound,
    @avoid⟩⟩,
    ⟨⟨@phase_lower,
    @balanced_lower⟩,
    ⟨@separated_endpoints,
    ⟨@sign_add,
    @paired_slice⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨@slice_decay,
    @split_table⟩,
    ⟨@phase_upper,
    @crash⟩⟩,
    ⟨⟨@exponential_window,
    @heawood_rate⟩,
    ⟨@heawood_cut,
    @tight_cut⟩⟩⟩,
    ⟨⟨⟨@star_cut,
    @star_example⟩,
    ⟨@partition_capacity,
    @deficit⟩⟩,
    ⟨⟨@affine_tree,
    @cell_push⟩,
    ⟨@tree_push,
    ⟨@weights,
    @vertex_capacity⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨@vertex_rate,
    @ones_comp⟩,
    ⟨@weight_floor,
    @weight_interval⟩⟩,
    ⟨⟨@cheap_count,
    @pool_count⟩,
    ⟨@pool_weight,
    @output_pull⟩⟩⟩,
    ⟨⟨⟨@indicator_mc,
    @table_mc⟩,
    ⟨@universal_ceiling,
    @all_widths⟩⟩,
    ⟨⟨@two_full,
    @shared⟩,
    ⟨@diamond,
    ⟨@five_blocks,
    @singleton_blocks⟩⟩⟩⟩⟩⟩⟩⟩

end RhoFloor.Track87
