module

public import RhoFloor.Frontier.Track68Affine
public import RhoFloor.Frontier.Track68Anomaly
public import RhoFloor.Frontier.Track68Cocycle
public import RhoFloor.Frontier.Track68Counterexample
public import RhoFloor.Frontier.Track68Projectors
public import RhoFloor.Frontier.Track68Span
public import RhoFloor.Frontier.Track68Taxonomy
public import RhoFloor.Frontier.Track68Total

/-! Track 68. Exact upper bounds and the corrected cyclic rank statements. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68

theorem zero_loss {n m : ℕ} [NeZero m] (ρ : Action (Cyc m) n)
    (hm : Odd m) (f : Input n → Bit) (hf : Preserves ρ f) :
    rkKW f ≤ m * cyclicRank ρ hm f ∧ cyclicRank ρ hm f ≤ rkKW f ∧
    rkKW f ≤ formulaMC f + 1 :=
  ⟨(cyclic_sandwich ρ hm hf).1, (cyclic_sandwich ρ hm hf).2, formula_min f⟩

def split101 := AddChar.primitiveZModChar ⟨101,by decide⟩ Bit (by decide)

theorem regular_counterexample :
    ∃ f, Preserves (regular 101) f ∧ HasFixed (regular 101) f ∧
      ∀ P ∈ MKW f, ∃ a : ZMod 101, a ≠ 0 ∧ 2 <
        (block (regular 101) (algebraMap Bit (CyclotomicField (split101.n : ℕ) Bit))
          split101.char P a).rank := by
  obtain ⟨f,hf,hg,h⟩ := decoupling_fails
    (algebraMap Bit (CyclotomicField (split101.n : ℕ) Bit)) split101.char split101.prim
  refine ⟨f,hf,hg,fun P hp => ?_⟩
  have hn := h P hp
  unfold SmallNontrivial at hn
  push Not at hn
  exact hn

/-- The conjunction includes the refutation of the proposed all-prime collapse. -/
theorem track68_master_capstone :
    (type_of% @Net.run_fixed) ∧
    (type_of% @Net.unique) ∧
    (type_of% @schur) ∧
    (type_of% @Net.size) ∧
    (type_of% @Net.strictK) ∧
    (type_of% @Net.depth) ∧
    (type_of% @Net.separated) ∧
    (type_of% @Net.member) ∧
    (type_of% @cyclic_kw) ∧
    (type_of% @wall) ∧
    (type_of% @two_n_wall) ∧
    (type_of% @Net.formula_rank) ∧
    (type_of% @formula_min) ∧
    (type_of% @span_compilation) ∧
    (type_of% @Program.span_converse) ∧
    (type_of% @affine_separation) ∧
    (type_of% @orbit_criterion) ∧
    (type_of% @cocycle) ∧
    (type_of% @defect_homogeneous) ∧
    (type_of% @obstruction) ∧
    (type_of% @symmetric_obstruction) ∧
    (type_of% @and5_obstruction) ∧
    (type_of% @odd_fixed) ∧
    (type_of% @projectors) ∧
    (type_of% @projected_stack) ∧
    (type_of% @coupled_attained) ∧
    (type_of% @zero_loss) ∧
    (type_of% @regular_counterexample) ∧
    (type_of% @Net.diagonal) ∧
    (type_of% @Net.ghost_divides) ∧
    (type_of% @Net.ghost_jump) ∧
    (type_of% @jacobi) ∧
    (type_of% @Net.trace_tangent) ∧
    (type_of% @Net.zero_anomaly) :=
  ⟨@Net.run_fixed, @Net.unique, @schur, @Net.size, @Net.strictK, @Net.depth, @Net.separated,
    @Net.member, @cyclic_kw, @wall, @two_n_wall, @Net.formula_rank, @formula_min,
    @span_compilation, @Program.span_converse, @affine_separation, @orbit_criterion, @cocycle,
    @defect_homogeneous, @obstruction, @symmetric_obstruction, @and5_obstruction, @odd_fixed,
    @projectors, @projected_stack, @coupled_attained,
    @zero_loss, @regular_counterexample, @Net.diagonal, @Net.ghost_divides, @Net.ghost_jump,
    @jacobi, @Net.trace_tangent, @Net.zero_anomaly⟩

end RhoFloor.Track68
