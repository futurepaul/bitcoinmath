module

public import RhoFloor.Goldreich4DualLinearFloor

/-!
# Wave 26A: Non-Vacuous `(Ω(m), 11/4)` Stretching `Goldreich4` Closure Ideal-Invariance, All-Six-Pairs Peeling, Alekhnovich–Razborov `R`-Operator Engine, and Exact Atomic Reduction of Dream Paper Bounty `#4B`

This module advances **Smuggler #4 / Bounty `#4B`** (`bounty_goldreich4_dual_pseudoExp` →
`bounty_goldreich4_zmod2_syzygy_omega_m`) past Wave 25E's vacuous `(r, 7/2)` hypothesis into the
genuine stretching `N = m + 1` `(Ω(m), 23/8)` / `(Ω(m), 11/4)` regime, across four sections:

1. **Section 1 — All-Six-Pairs Two-Variable Ring-Homomorphism Peeling:**
   * Extends Wave 25E's linear-pivot substitution (`a₁` / `a₂`) with the quadratic-pair ring
     homomorphism `φ_{bc} = (substVar b 1).comp (substVar c (var a₁ + var a₂ + const c₀))`.
   * Proves `goldreich4_two_unique_vars_hom_exists`, `goldreich4_two_unique_vars_ideal_elim`, and
     `goldreich4_two_unique_vars_sat_extend`: ANY pin `i` with `≥ 2` variables outside
     `S ∪ varsUnion spec U` — covering ALL SIX 2-element subsets of `{a₁, a₂, b, c}` — peels
     cleanly with `I(insert i U) ∩ BoolPoly(S ∪ N(U)) = I(U) ∩ BoolPoly(S ∪ N(U))` and 100%
     satisfiability extension.
   * Proves inductive peeling (`goldreich4_peel_two_unique_ideal_elim`) under strict `> 5/2`
     exterior expansion `5 * |W'| < 2 * |N(W') \ S|`.

2. **Section 2 — Non-Vacuous `(Ω(m), 11/4)` Stretching `N = m + 1` `Goldreich4Spec` Closure
   Ideal-Invariance & Exact Impossibility of `(r ≥ 2, 7/2)` Expansion:**
   * Proves `seven_halves_forces_pairwise_disjoint_pins` and `no_stretching_seven_halves_goldreich4`:
     Wave 25E's `HasSevenHalvesExpansion spec r` (`7 * |U| < 2 * |N(U)|`) with `2 ≤ r` forces all
     pins to be pairwise disjoint (`4 * N ≤ m`), hence is IMPOSSIBLE on every stretching
     `N ≥ m + 1` `Goldreich4Spec`.
   * Defines `HasElevenQuartersExpansion spec r` (`11 * |U| < 4 * |N(U)|`) and proves every
     `AvoidPercolationFloor.IsGoldreich4BoundaryExpander spec s_max` (`23 * |U| ≤ 8 * |N(U)|`)
     satisfies it (`hasElevenQuarters_of_isGoldreich4BoundaryExpander`), yielding **stretching
     `N = m + 1` instances** for every `k ≥ 20` at `r = (2 * k) / 2 ^ 92` (non-trivial `r ≥ 2`
     separating from `no_stretching_seven_halves_goldreich4` for `k ≥ 2 ^ 92`, and non-empty
     `r / 8 ≥ 1` closure scaling as `Θ(m)` for `k ≥ 2 ^ 94`, including `Blueprint4`'s `k ≥ 2 ^ 100`!)
     (`exists_eleven_quarters_stretching_goldreich4`).
   * Builds the maximal `5/2`-boundary closure `expanderClosure114 spec r V` (`2 * |N(U) \ V| ≤ 5 * |U|`),
     proving `|Cl(V)| ≤ 4 * |V|` (and `3 * |Cl(V)| ≤ 8 * |V|`, `6 * |V ∪ N(Cl(V))| ≤ 46 * |V|`
     under `IsGoldreich4BoundaryExpander`), and proves **100% non-vacuous `Ω(m)` local
     satisfiability, active-pin support wall, and exact closure ideal-invariance**
     (`expanderClosure114_ideal_invariance`, `isClosedSet_ideal_invariance`,
     `exists_stretching_goldreich4_omega_m_closure_invariance`).

3. **Section 3 — Finite-Dimensional `ZMod 2` Farkas Duality, Canonical Graded-Lex `R_I` Operator,
   Exact `StrictDegDrop` 4-Point & `L² = L` 3-Point Peeling Identities, 2-Layer Peeling, Exact
   `|W| ≤ 4` Locality, Exact `5/2` Phase-Boundary Witness `W_star2`, and Exact End-to-End
   Reduction of Dream Paper Bounty `#4B`:**
   * Proves finite-dimensional `ZMod 2` Farkas equivalence
     `exists_dualLinear_iff_isEmpty_syzygyDegDCert`.
   * Constructs the canonical graded-lex remainder operator `idealRem I : BoolPoly m →ₗ[ZMod 2] BoolPoly m`
     and proves general Alekhnovich–Razborov `R`-operator soundness
     (`syzygyDegD_and_dualLinear_of_arOperator`).
   * Formalizes `StrictDegDrop` elimination maps (`irred_preserved_of_strictDegDrop`,
     `idealRem_eq_of_strictDegDrop`, `StrictDegDrop.comp`) and proves ALL FOUR `Goldreich4`
     `StrictDegDrop` peeling blocks:
     1. Disjoint satisfiable `W` (`strictDegDrop_disjoint_sat`);
     2. 3-unique constant elimination `{a₁, a₂, b}` / `{a₁, a₂, c}` (`strictDegDrop_three_unique_const`);
     3. 3-unique **4-point sum** `φ_{0,0}(h) + (x_a + c₀) ∑_{β,γ} φ_{β,γ}(h)` for `{a₁, b, c}` /
        `{a₂, b, c}` (`strictDegDrop_three_unique_fourPoint`, unifying to `strictDegDrop_of_three_unique`);
     4. 2-unique **`L² = L` 3-point sum** `φ₁(h) + φ₂(h) + φ₃(h)` for `{b, c}`
        (`strictDegDrop_quad_pair_threePoint`).
   * Proves unconditional **4-pin locality** (`goldreich4_boundaryExpander_locality_le_four`) and
     the **2-layer disjointness & `5/2`-peeling theorem** (`goldreich4_boundaryExpander_two_layer_peeling`)
     for arbitrary `W` on `IsGoldreich4BoundaryExpander`.
   * Proves the exact `5/2` phase-boundary counterexample witness `W_star2`
     (`goldreich4_wstar2_exact_boundary_leak`: `|W| = 4`, `|N(W) \ V₁| = 10 = (5/2) * 4`,
     `h = (x₁₂ + x₄ + x₅)(x₁₁ + x₆)(x₁₀ + x₈ + x₉) ∈ I(W_star2)` with `LM(h) = {10, 11, 12} ⊆ V₁`).
   * Proves the **unconditional `D = r / 32` AR `R`-operator lower bound under `HasSevenHalvesExpansion`**
     (`goldreich4_seven_halves_ar_syzygy_deg_lower`) AND the **complete end-to-end conditional
     discharge of Dream Paper Bounty `#4B`** (`bounty_goldreich4_dual_pseudoExp_of_closedExteriorLocality`
     and `bounty_goldreich4_zmod2_syzygy_omega_m_of_closedExteriorLocality`) at the exact
     `Blueprint4` degree `D = k / 2 ^ 99` (`k ≥ 2 ^ 100`) from the single atomic closed-exterior
     locality predicate `HasFiveHalvesClosedExteriorLocality`!

4. **Section 4 — Unified Master Capstone (`wave26a_goldreich4_omega_m_master`).**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Goldreich4OmegaMSyzygyFloor

open RhoFloor.BeamAvoidFloor
open RhoFloor.AvoidPercolationFloor
open RhoFloor.SyzygyAvoidFloor
open RhoFloor.Goldreich4DualLinearFloor
open scoped BigOperators

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Canonical ideal `Ideal.span (pinPoly spec.toPrinter y '' U)` in `BoolPoly m`. -/
def pinIdeal {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (U : Finset (Fin N)) : Ideal (BoolPoly m) :=
  Ideal.span (pinPoly spec.toPrinter y '' (U : Set (Fin N)))

theorem pinIdeal_mono {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    {U₁ U₂ : Finset (Fin N)} (h : U₁ ⊆ U₂) :
    pinIdeal spec y U₁ ≤ pinIdeal spec y U₂ :=
  Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr h))

/-! ## Section 1 — All-Six-Pairs Two-Variable Ring-Homomorphism Peeling -/

section Section1AllSixPairsPeeling

/-- Quadratic-pair ring homomorphism `x_b ↦ 1, x_c ↦ x_{a₁} + x_{a₂} + c₀` killing `pinPoly i`
while fixing every polynomial supported outside `{b i, c i}`! -/
def goldreich4QuadPairHom {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) : BoolPoly m →+* BoolPoly m :=
  (BoolPoly.substVar (spec.b i) 1).comp
    (BoolPoly.substVar (spec.c i)
      (BoolPoly.var (spec.a₁ i) + BoolPoly.var (spec.a₂ i) + BoolPoly.const (spec.constBit i + y i)))

theorem goldreich4QuadPairHom_kill {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) :
    goldreich4QuadPairHom spec y i (pinPoly spec.toPrinter y i) = 0 := by
  have hd := spec.hDistinct i
  rw [pinPoly_goldreich4_eq]
  apply BoolPoly.ext_eval
  intro x
  simp only [goldreich4QuadPairHom, RingHom.coe_comp, Function.comp_apply,
    BoolPoly.eval_substVar, BoolPoly.eval_zero, goldreich4PinPoly,
    BoolPoly.eval_add, BoolPoly.eval_var, BoolPoly.eval_mul, BoolPoly.eval_const,
    BoolPoly.eval_one, Function.update_self,
    Function.update_of_ne hd.2.1, Function.update_of_ne hd.2.2.1,
    Function.update_of_ne hd.2.2.2.1, Function.update_of_ne hd.2.2.2.2.1,
    Function.update_of_ne hd.2.2.2.2.2]
  have h1 : (1 : ZMod 2) * (x (spec.a₁ i) + x (spec.a₂ i) + (spec.constBit i + y i)) =
      x (spec.a₁ i) + x (spec.a₂ i) + (spec.constBit i + y i) := one_mul _
  rw [h1]
  set q := x (spec.a₁ i) + x (spec.a₂ i) + (spec.constBit i + y i)
  calc x (spec.a₁ i) + x (spec.a₂ i) + q + (spec.constBit i + y i)
      = q + q := by dsimp [q]; ring
    _ = 0 := f2_add_self q

theorem goldreich4QuadPairHom_fix {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) {W : Finset (Fin m)}
    (hbNot : spec.b i ∉ W) (hcNot : spec.c i ∉ W) {p : BoolPoly m} (hp : p.SupportedOn W) :
    goldreich4QuadPairHom spec y i p = p := by
  dsimp only [goldreich4QuadPairHom, RingHom.coe_comp, Function.comp_apply]
  rw [BoolPoly.substVar_eq_self_of_supportedOn hcNot _ hp,
      BoolPoly.substVar_eq_self_of_supportedOn hbNot _ hp]

/-- Linear-pivot ring homomorphism `x_a ↦ ...` for `a ∈ {spec.a₁ i, spec.a₂ i}`. -/
def goldreich4LinPivotHom {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) (useA1 : Bool) : BoolPoly m →+* BoolPoly m :=
  if useA1 then
    BoolPoly.substVar (spec.a₁ i)
      (BoolPoly.var (spec.a₂ i) + BoolPoly.var (spec.b i) * BoolPoly.var (spec.c i) +
        BoolPoly.const (spec.constBit i + y i))
  else
    BoolPoly.substVar (spec.a₂ i)
      (BoolPoly.var (spec.a₁ i) + BoolPoly.var (spec.b i) * BoolPoly.var (spec.c i) +
        BoolPoly.const (spec.constBit i + y i))

theorem goldreich4LinPivotHom_kill_true {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) :
    goldreich4LinPivotHom spec y i true (pinPoly spec.toPrinter y i) = 0 := by
  have hd := spec.hDistinct i
  rw [pinPoly_goldreich4_eq]
  apply BoolPoly.ext_eval
  intro x
  simp only [goldreich4LinPivotHom, ↓reduceIte, BoolPoly.eval_substVar, BoolPoly.eval_zero,
    goldreich4PinPoly, BoolPoly.eval_add, BoolPoly.eval_var, BoolPoly.eval_mul, BoolPoly.eval_const,
    Function.update_self, Function.update_of_ne hd.1.symm, Function.update_of_ne hd.2.1.symm,
    Function.update_of_ne hd.2.2.1.symm]
  set q := x (spec.a₂ i) + x (spec.b i) * x (spec.c i) + (spec.constBit i + y i)
  calc q + x (spec.a₂ i) + x (spec.b i) * x (spec.c i) + (spec.constBit i + y i)
      = q + q := by dsimp [q]; ring
    _ = 0 := f2_add_self q

theorem goldreich4LinPivotHom_kill_false {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) :
    goldreich4LinPivotHom spec y i false (pinPoly spec.toPrinter y i) = 0 := by
  have hd := spec.hDistinct i
  rw [pinPoly_goldreich4_eq]
  apply BoolPoly.ext_eval
  intro x
  simp only [goldreich4LinPivotHom, Bool.false_eq_true, ↓reduceIte, BoolPoly.eval_substVar,
    BoolPoly.eval_zero, goldreich4PinPoly, BoolPoly.eval_add, BoolPoly.eval_var, BoolPoly.eval_mul,
    BoolPoly.eval_const, Function.update_self, Function.update_of_ne hd.1,
    Function.update_of_ne hd.2.2.2.1.symm, Function.update_of_ne hd.2.2.2.2.1.symm]
  set q := x (spec.a₁ i) + x (spec.b i) * x (spec.c i) + (spec.constBit i + y i)
  calc x (spec.a₁ i) + q + x (spec.b i) * x (spec.c i) + (spec.constBit i + y i)
      = q + q := by dsimp [q]; ring
    _ = 0 := f2_add_self q

/-- **All-Six-Pairs Elimination Homomorphism (`goldreich4_two_unique_vars_hom_exists`):**
Whenever pin `i` has at least `2` variables outside `W` (`2 ≤ (spec.vars i \ W).card`),
covering ALL SIX 2-subsets `{a₁, a₂}, {a₁, b}, {a₁, c}, {a₂, b}, {a₂, c}, {b, c}`, there exists
a `BoolPoly m` ring homomorphism `φ` sending `pinPoly i ↦ 0` and fixing EVERY `p` supported on `W`! -/
theorem goldreich4_two_unique_vars_hom_exists {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2) (i : Fin N) (W : Finset (Fin m))
    (h2 : 2 ≤ (spec.vars i \ W).card) :
    ∃ φ : BoolPoly m →+* BoolPoly m,
      φ (pinPoly spec.toPrinter y i) = 0 ∧
      ∀ p : BoolPoly m, p.SupportedOn W → φ p = p := by
  by_cases ha1 : spec.a₁ i ∉ W
  · refine ⟨goldreich4LinPivotHom spec y i true, goldreich4LinPivotHom_kill_true spec y i,
      fun p hp => ?_⟩
    exact BoolPoly.substVar_eq_self_of_supportedOn ha1 _ hp
  · by_cases ha2 : spec.a₂ i ∉ W
    · refine ⟨goldreich4LinPivotHom spec y i false, goldreich4LinPivotHom_kill_false spec y i,
        fun p hp => ?_⟩
      exact BoolPoly.substVar_eq_self_of_supportedOn ha2 _ hp
    · push Not at ha1 ha2
      have hsub : spec.vars i \ W ⊆ ({spec.b i, spec.c i} : Finset (Fin m)) := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvi, hvW⟩
        simp only [Goldreich4Spec.vars, Finset.mem_insert, Finset.mem_singleton] at hvi ⊢
        rcases hvi with rfl | rfl | rfl | rfl
        · exact (hvW ha1).elim
        · exact (hvW ha2).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hEq : spec.vars i \ W = {spec.b i, spec.c i} :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair (spec.hDistinct i).2.2.2.2.2]; exact h2)
      have hbNot : spec.b i ∉ W := by
        have : spec.b i ∈ spec.vars i \ W := by rw [hEq]; simp
        exact (Finset.mem_sdiff.mp this).2
      have hcNot : spec.c i ∉ W := by
        have : spec.c i ∈ spec.vars i \ W := by rw [hEq]; simp
        exact (Finset.mem_sdiff.mp this).2
      exact ⟨goldreich4QuadPairHom spec y i, goldreich4QuadPairHom_kill spec y i,
        fun p hp => goldreich4QuadPairHom_fix spec y i hbNot hcNot hp⟩

/-- **All-Six-Pairs 4-Line Ideal Elimination (`goldreich4_two_unique_vars_ideal_elim`):**
If pin `i` has `≥ 2` variables outside `S ∪ varsUnion spec U`, then ANY polynomial `g` supported
on `S ∪ varsUnion spec U` that lies in `pinIdeal spec y (insert i U)` ALREADY lies in
`pinIdeal spec y U`! -/
theorem goldreich4_two_unique_vars_ideal_elim {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (U : Finset (Fin N)) (S : Finset (Fin m)) (i : Fin N)
    (h2 : 2 ≤ (spec.vars i \ (S ∪ varsUnion spec U)).card)
    {g : BoolPoly m} (hg_supp : g.SupportedOn (S ∪ varsUnion spec U))
    (hg_mem : g ∈ pinIdeal spec y (insert i U)) :
    g ∈ pinIdeal spec y U := by
  obtain ⟨φ, hφ_kill, hφ_fix⟩ :=
    goldreich4_two_unique_vars_hom_exists spec y i (S ∪ varsUnion spec U) h2
  rw [← hφ_fix g hg_supp]
  refine Submodule.span_induction
    (p := fun h _ => φ h ∈ pinIdeal spec y U) ?_ ?_ ?_ ?_ hg_mem
  · rintro _ ⟨j, hj, rfl⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hj
    rcases hj with rfl | hjU
    · rw [hφ_kill]; exact Ideal.zero_mem _
    · have hj_supp : (pinPoly spec.toPrinter y j).SupportedOn (S ∪ varsUnion spec U) :=
        BoolPoly.supportedOn_mono
          ((Finset.subset_biUnion_of_mem spec.vars hjU).trans Finset.subset_union_right)
          (pinPoly_goldreich4_supportedOn spec y j)
      rw [hφ_fix _ hj_supp]
      exact Ideal.subset_span ⟨j, hjU, rfl⟩
  · rw [map_zero]; exact Ideal.zero_mem _
  · intro x₁ x₂ _ _ hx₁ hx₂; rw [map_add]; exact Ideal.add_mem _ hx₁ hx₂
  · intro r x₁ _ hx₁; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx₁

/-- **All-Six-Pairs Satisfiability Extension (`goldreich4_two_unique_vars_sat_extend`):**
If pin `i` has `≥ 2` variables outside `S ∪ varsUnion spec U`, EVERY assignment `x` satisfying `U`
extends (agreeing identically on `S ∪ varsUnion spec U`!) to satisfy `insert i U`! -/
theorem goldreich4_two_unique_vars_sat_extend {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (U : Finset (Fin N)) (S : Finset (Fin m)) (i : Fin N)
    (h2 : 2 ≤ (spec.vars i \ (S ∪ varsUnion spec U)).card)
    (x : Fin m → ZMod 2) (hsat : ∀ j ∈ U, (pinPoly spec.toPrinter y j).eval x = 0) :
    ∃ x' : Fin m → ZMod 2,
      (∀ v ∈ S ∪ varsUnion spec U, x' v = x v) ∧
      (∀ j ∈ insert i U, (pinPoly spec.toPrinter y j).eval x' = 0) := by
  let F := spec.vars i \ (S ∪ varsUnion spec U)
  obtain ⟨x', hxOut, hxi⟩ :=
    goldreich4_satisfiable_of_two_free spec i F Finset.sdiff_subset h2 x (y i)
  refine ⟨x', ?_, ?_⟩
  · intro v hv
    exact hxOut v (fun hF => (Finset.mem_sdiff.mp hF).2 hv)
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjU
    · rw [eval_pinPoly, hxi, f2_add_self]
    · have hEq : (pinPoly spec.toPrinter y j).eval x' = (pinPoly spec.toPrinter y j).eval x := by
        refine BoolPoly.eval_eq_of_supportedOn (pinPoly_goldreich4_supportedOn spec y j) fun v hv => ?_
        have hvU : v ∈ S ∪ varsUnion spec U :=
          Finset.mem_union_right S (Finset.mem_biUnion.mpr ⟨j, hjU, hv⟩)
        exact hxOut v (fun hF => (Finset.mem_sdiff.mp hF).2 hvU)
      rw [hEq, hsat j hjU]

/-- **2-Unique-Variable Pigeonhole Lemma Under `> 5/2` Expansion (`goldreich4_two_unique_pigeonhole`):**
Whenever `5 * W.card < 2 * (varsUnion spec W \ S).card`, the unique-neighbor count outside `S`
strictly exceeds `W.card`, yielding a pin `i ∈ W` with `≥ 2` variables outside
`S ∪ varsUnion spec (W.erase i)`! -/
theorem goldreich4_two_unique_pigeonhole {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (S : Finset (Fin m)) (W : Finset (Fin N))
    (hWne : W.Nonempty) (hexp : 5 * W.card < 2 * (varsUnion spec W \ S).card) :
    W.card < (spec.uniqueVars W \ S).card ∧
    ∃ i ∈ W, 2 ≤ (spec.vars i \ (S ∪ varsUnion spec (W.erase i))).card := by
  have hdc := uniqueVars_sdiff_lower spec W S
  have huniq_gt : W.card < (spec.uniqueVars W \ S).card := by
    dsimp only [varsUnion] at hexp; omega
  refine ⟨huniq_gt, ?_⟩
  have hsum : (spec.uniqueVars W \ S).card =
      ∑ i ∈ W, ((spec.uniqueVars W \ S).filter fun v => v ∈ spec.vars i).card := by
    rw [Finset.card_eq_sum_ones]
    have heach : ∀ v ∈ spec.uniqueVars W \ S,
        (1 : ℕ) = ∑ i ∈ W, if v ∈ spec.vars i then 1 else 0 := by
      intro v hv
      have hvU : v ∈ spec.uniqueVars W := (Finset.mem_sdiff.mp hv).1
      have hc1 : (W.filter fun i => v ∈ spec.vars i).card = 1 := (Finset.mem_filter.mp hvU).2
      rw [← Finset.card_filter, hc1]
    rw [Finset.sum_congr rfl heach, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.card_filter]
  have hex_i : ∃ i ∈ W, 2 ≤ ((spec.uniqueVars W \ S).filter fun v => v ∈ spec.vars i).card := by
    by_contra hall
    push Not at hall
    have hle : (spec.uniqueVars W \ S).card ≤ W.card := by
      rw [hsum]
      calc (∑ i ∈ W, ((spec.uniqueVars W \ S).filter fun v => v ∈ spec.vars i).card)
          ≤ ∑ _ ∈ W, 1 := Finset.sum_le_sum fun i hi => Nat.le_of_lt_succ (hall i hi)
        _ = W.card := by simp
    omega
  obtain ⟨i, hiW, hi2⟩ := hex_i
  have hsub : (spec.uniqueVars W \ S).filter (fun v => v ∈ spec.vars i) ⊆
      spec.vars i \ (S ∪ varsUnion spec (W.erase i)) := by
    intro v hv
    have hvSdiff := (Finset.mem_filter.mp hv).1
    have hvUniq := (Finset.mem_sdiff.mp hvSdiff).1
    have hvNotS := (Finset.mem_sdiff.mp hvSdiff).2
    have hvVi := (Finset.mem_filter.mp hv).2
    refine Finset.mem_sdiff.mpr ⟨hvVi, fun hmem => ?_⟩
    rcases Finset.mem_union.mp hmem with hvS | hvNbr
    · exact hvNotS hvS
    · rcases Finset.mem_biUnion.mp hvNbr with ⟨j, hjErase, hvj⟩
      rcases Finset.mem_erase.mp hjErase with ⟨hji, hjW⟩
      have hc1 : (W.filter fun r => v ∈ spec.vars r).card = 1 := (Finset.mem_filter.mp hvUniq).2
      have hmem_j : j ∈ W.filter fun r => v ∈ spec.vars r := Finset.mem_filter.mpr ⟨hjW, hvj⟩
      have hmem_i : i ∈ W.filter fun r => v ∈ spec.vars r := Finset.mem_filter.mpr ⟨hiW, hvVi⟩
      exact hji (Finset.card_le_one.mp (le_of_eq hc1) j hmem_j i hmem_i)
  have _ := hWne
  exact ⟨i, hiW, le_trans hi2 (Finset.card_le_card hsub)⟩

/-- **Inductive Multi-Pin All-Six-Pairs Ideal Peeling (`goldreich4_peel_two_unique_ideal_elim`):**
If `W` is disjoint from `C`, `varsUnion spec C ⊆ S`, and every nonempty `W' ⊆ W` satisfies
`5 * W'.card < 2 * (varsUnion spec W' \ S).card`, then EVERY `g` supported on `S` lying in
`pinIdeal spec y (C ∪ W)` ALREADY lies in `pinIdeal spec y C`! -/
theorem goldreich4_peel_two_unique_ideal_elim {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (C : Finset (Fin N)) (S : Finset (Fin m)) (hCS : varsUnion spec C ⊆ S)
    (W : Finset (Fin N)) (hDisj : Disjoint W C)
    (hExpW : ∀ W' : Finset (Fin N), W' ⊆ W → W'.Nonempty →
      5 * W'.card < 2 * (varsUnion spec W' \ S).card)
    {g : BoolPoly m} (hg_supp : g.SupportedOn S)
    (hg_mem : g ∈ pinIdeal spec y (C ∪ W)) :
    g ∈ pinIdeal spec y C := by
  induction hsz : W.card using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    by_cases hemp : W = ∅
    · subst hemp; simpa using hg_mem
    · have hWne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨_, i, hiW, hi2⟩ :=
        goldreich4_two_unique_pigeonhole spec S W hWne (hExpW W (Finset.Subset.refl W) hWne)
      let U := C ∪ W.erase i
      have hsub : spec.vars i \ (S ∪ varsUnion spec (W.erase i)) ⊆
          spec.vars i \ (S ∪ varsUnion spec U) := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvi, hvNot⟩
        refine Finset.mem_sdiff.mpr ⟨hvi, fun hmem => hvNot ?_⟩
        rcases Finset.mem_union.mp hmem with hvS | hvU
        · exact Finset.mem_union_left _ hvS
        · have hbi : varsUnion spec U = varsUnion spec C ∪ varsUnion spec (W.erase i) :=
            Finset.union_biUnion
          rw [hbi] at hvU
          rcases Finset.mem_union.mp hvU with hvC | hvWe
          · exact Finset.mem_union_left _ (hCS hvC)
          · exact Finset.mem_union_right _ hvWe
      have hi2U : 2 ≤ (spec.vars i \ (S ∪ varsUnion spec U)).card :=
        le_trans hi2 (Finset.card_le_card hsub)
      have hCW_eq : C ∪ W = insert i U := by
        ext j
        simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (hjC | hjW)
          · exact Or.inr (Or.inl hjC)
          · by_cases hji : j = i
            · exact Or.inl hji
            · exact Or.inr (Or.inr ⟨hji, hjW⟩)
        · rintro (rfl | hjC | ⟨_, hjW⟩)
          · exact Or.inr hiW
          · exact Or.inl hjC
          · exact Or.inr hjW
      rw [hCW_eq] at hg_mem
      have hg_U : g ∈ pinIdeal spec y U :=
        goldreich4_two_unique_vars_ideal_elim spec y U S i hi2U
          (BoolPoly.supportedOn_mono Finset.subset_union_left hg_supp) hg_mem
      have herase_lt : (W.erase i).card < n := by
        rw [← hsz]; exact Finset.card_erase_lt_of_mem hiW
      exact ih (W.erase i).card herase_lt (W.erase i)
        (Finset.disjoint_of_subset_left (Finset.erase_subset i W) hDisj)
        (fun W' hW' hW'ne => hExpW W' (hW'.trans (Finset.erase_subset i W)) hW'ne)
        hg_U rfl

end Section1AllSixPairsPeeling

/-! ## Section 2 — Non-Vacuous `(Ω(m), 11/4)` Stretching `Goldreich4` Closure Ideal-Invariance & Impossibility of `(r ≥ 2, 7/2)` -/

section Section2ElevenQuartersClosure

/-- **Why Wave 25E's `7/2` Hypothesis Was Vacuous on Stretching `Goldreich4`
(`seven_halves_forces_pairwise_disjoint_pins`):**
If `HasSevenHalvesExpansion spec r` holds for ANY `r ≥ 2`, then EVERY pair of distinct pins must
be completely variable-disjoint (`4 * N ≤ m`) — because two pins sharing even 1 variable satisfy
`|(vars i ∪ vars j)| ≤ 7`, contradicting `7 * 2 < 2 * 7`! -/
theorem seven_halves_forces_pairwise_disjoint_pins {m N Δ_Q r : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hr : 2 ≤ r) (hExp : HasSevenHalvesExpansion spec r) :
    (∀ i j : Fin N, i ≠ j → Disjoint (spec.vars i) (spec.vars j)) ∧ 4 * N ≤ m := by
  have hdisj : ∀ i j : Fin N, i ≠ j → Disjoint (spec.vars i) (spec.vars j) := by
    intro i j hij
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hinter_pos : 1 ≤ (spec.vars i ∩ spec.vars j).card :=
      Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    let U : Finset (Fin N) := {i, j}
    have hUcard : U.card = 2 := Finset.card_pair hij
    have h72 := hExp U ⟨i, by simp [U]⟩ (by omega)
    have hnbr : varsUnion spec U = spec.vars i ∪ spec.vars j := by
      simp [varsUnion, Goldreich4Spec.nbrs, U]
    have hadd := Finset.card_union_add_card_inter (spec.vars i) (spec.vars j)
    rw [spec.card_vars i, spec.card_vars j] at hadd
    rw [hnbr, hUcard] at h72
    omega
  refine ⟨hdisj, ?_⟩
  have hcard_bi : (Finset.univ.biUnion spec.vars).card = ∑ i : Fin N, (spec.vars i).card :=
    Finset.card_biUnion fun i _ j _ hij => hdisj i j hij
  have hsum4 : (∑ i : Fin N, (spec.vars i).card) = 4 * N := by
    simp [Goldreich4Spec.card_vars, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle_m : (Finset.univ.biUnion spec.vars).card ≤ m := by
    calc (Finset.univ.biUnion spec.vars).card ≤ (Finset.univ : Finset (Fin m)).card :=
          Finset.card_le_univ _
      _ = m := by simp
  omega

/-- **Zero Stretching `Goldreich4Spec` Satisfies `HasSevenHalvesExpansion` at `r ≥ 2`:** -/
theorem no_stretching_seven_halves_goldreich4 {m N Δ_Q r : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hr : 2 ≤ r) (hStretch : m < N) :
    ¬ HasSevenHalvesExpansion spec r := by
  intro hExp
  have h4 := (seven_halves_forces_pairwise_disjoint_pins spec hr hExp).2
  omega

/-- **`(r, 11/4)` Variable Expansion (`HasElevenQuartersExpansion spec r`):**
Every nonempty subset `U` of at most `r` pins spans strictly more than `(11 / 4) |U|` variables
(`11 * |U| < 4 * |N(U)|`). Unlike `7/2`, this GENUINELY holds at `r = Ω(m)` on stretching
`N = m + 1` `Goldreich4Spec` expanders! -/
def HasElevenQuartersExpansion {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (r : ℕ) : Prop :=
  ∀ U : Finset (Fin N), U.Nonempty → U.card ≤ r → 11 * U.card < 4 * (varsUnion spec U).card

/-- Every `(s_max, 23/8)` `AvoidPercolationFloor.IsGoldreich4BoundaryExpander` strictly satisfies
`HasElevenQuartersExpansion spec s_max` (since `23 / 8 = 2.875 > 2.75 = 11 / 4`)! -/
theorem hasElevenQuarters_of_isGoldreich4BoundaryExpander {m N Δ_Q s_max : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max) :
    HasElevenQuartersExpansion spec s_max := by
  intro U hne hle
  have h1 : 1 ≤ U.card := Finset.one_le_card.mpr hne
  have h23 := hExp U h1 hle
  dsimp only [varsUnion]
  omega

/-- **Non-Vacuous Stretching `(Ω(m), 11/4)` `Goldreich4Spec` Existence
(`exists_eleven_quarters_stretching_goldreich4`):**
For EVERY `k ≥ 20` (`m = 2 * k`, `N = m + 1`), there EXISTS a genuine stretching 1-resilient
`Goldreich4Spec (2 * k) (2 * k + 1) 3` satisfying BOTH `IsGoldreich4BoundaryExpander` AND
`HasElevenQuartersExpansion` up to `r = (2 * k) / 2 ^ 92`, genuinely avoiding some target `y₀`! -/
theorem exists_eleven_quarters_stretching_goldreich4 (k : ℕ) (hk : 20 ≤ k) :
    ∃ spec : Goldreich4Spec (2 * k) (2 * k + 1) 3,
      IsGoldreich4BoundaryExpander spec ((2 * k) / 2 ^ 92) ∧
      HasElevenQuartersExpansion spec ((2 * k) / 2 ^ 92) ∧
      (∃ y₀ : Fin (2 * k + 1) → ZMod 2, spec.toPrinter.Avoids y₀) := by
  obtain ⟨spec, hExp⟩ := exists_expanding_goldreich4_spec k hk
  refine ⟨spec, hExp, hasElevenQuarters_of_isGoldreich4BoundaryExpander spec hExp, ?_⟩
  by_contra hno
  push Not at hno
  have hsurj : Function.Surjective spec.toPrinter.eval := fun y => by
    by_contra hnone; exact hno y (fun x hx => hnone ⟨x, hx⟩)
  have hle : Fintype.card (Fin (2 * k + 1) → ZMod 2) ≤ Fintype.card (Fin (2 * k) → ZMod 2) :=
    Fintype.card_le_of_surjective spec.toPrinter.eval hsurj
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hle
  have hlt : 2 ^ (2 * k) < 2 ^ (2 * k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

/-- **Unconditional `r`-Local Satisfiability & Active-Pin Wall Under `HasElevenQuartersExpansion`
(`goldreich4_eleven_quarters_local_sat`):** -/
theorem goldreich4_eleven_quarters_local_sat {m N Δ_Q r : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : HasElevenQuartersExpansion spec r)
    (y : Fin N → ZMod 2) :
    (∀ U : Finset (Fin N), U.card ≤ r →
      (∃ x : Fin m → ZMod 2, ∀ i ∈ U, (pinPoly spec.toPrinter y i).eval x = 0) ∧
      (1 : BoolPoly m) ∉ pinIdeal spec y U) ∧
    (∀ (D : ℕ) (cert : SyzygyDegDCert D spec.toPrinter y), r < cert.activePins.card) := by
  have hsat : ∀ U : Finset (Fin N), U.card ≤ r →
      ∃ x : Fin m → ZMod 2, ∀ i ∈ U, (pinPoly spec.toPrinter y i).eval x = 0 := by
    intro U
    induction hsz : U.card using Nat.strong_induction_on generalizing U with
    | ind n ih =>
      intro hUr
      by_cases hemp : U = ∅
      · subst hemp; exact ⟨fun _ => 0, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
      · have hne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        have h114 := hExp U hne (hsz ▸ hUr)
        have h52 : 5 * U.card < 2 * (varsUnion spec U \ ∅).card := by simp; omega
        obtain ⟨_, i, hiU, hi2⟩ := goldreich4_two_unique_pigeonhole spec ∅ U hne h52
        have herase_lt : (U.erase i).card < n := by
          rw [← hsz]; exact Finset.card_erase_lt_of_mem hiU
        obtain ⟨x₀, hx₀⟩ := ih (U.erase i).card herase_lt (U.erase i) rfl (by omega)
        obtain ⟨x, _, hx_sat⟩ := goldreich4_two_unique_vars_sat_extend spec y (U.erase i) ∅ i
          hi2 x₀ hx₀
        refine ⟨x, fun j hj => hx_sat j ?_⟩
        rwa [Finset.insert_erase hiU]
  have hnot1 : ∀ U : Finset (Fin N), U.card ≤ r → (1 : BoolPoly m) ∉ pinIdeal spec y U := by
    intro U hUr h1
    obtain ⟨x, hx⟩ := hsat U hUr
    have hev0 : ∀ h ∈ pinIdeal spec y U, h.eval x = 0 := by
      intro h hh
      refine Submodule.span_induction (p := fun p _ => p.eval x = 0) ?_ ?_ ?_ ?_ hh
      · rintro _ ⟨j, hj, rfl⟩; exact hx j hj
      · simp
      · intro p₁ p₂ _ _ h₁ h₂; rw [BoolPoly.eval_add, h₁, h₂, add_zero]
      · intro c p₁ _ hp₁; rw [smul_eq_mul, BoolPoly.eval_mul, hp₁, mul_zero]
    have h0 := hev0 1 h1
    rw [BoolPoly.eval_one] at h0
    exact absurd h0 (by decide)
  refine ⟨fun U hUr => ⟨hsat U hUr, hnot1 U hUr⟩, fun D cert => ?_⟩
  by_contra hle
  push Not at hle
  apply hnot1 cert.activePins hle
  have hsum_act : (1 : BoolPoly m) = ∑ i ∈ cert.activePins, cert.q i * pinPoly spec.toPrinter y i := by
    rw [← cert.hSum]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hnot => ?_
    have hq0 : cert.q i = 0 := by
      simp only [SyzygyDegDCert.activePins, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      exact hnot
    rw [hq0, zero_mul]
  rw [hsum_act]
  exact Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ (cert.q i) (Ideal.subset_span ⟨i, hi, rfl⟩)

/-- **`5/2`-Boundary Closed Set (`IsFiveHalvesClosed spec r V C`):**
A pin subset `C` of size `≤ r / 2` with `2 * |N(C) \ V| ≤ 5 * |C|` whose exterior satisfies
strict `> 5/2` expansion (`5 * |W| < 2 * |N(W) \ (V ∪ N(C))|`) for every disjoint nonempty `W`
of size `≤ r / 2`. -/
def IsFiveHalvesClosed {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (r : ℕ)
    (V : Finset (Fin m)) (C : Finset (Fin N)) : Prop :=
  C.card ≤ r / 2 ∧
  2 * (varsUnion spec C \ V).card ≤ 5 * C.card ∧
  ∀ W : Finset (Fin N), Disjoint W C → W.Nonempty → W.card ≤ r / 2 →
    5 * W.card < 2 * (varsUnion spec W \ (V ∪ varsUnion spec C)).card

/-- Eligible pin subsets for the maximal `5/2`-boundary closure under `(r, 11/4)` expansion. -/
def closureEligible114 {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (r : ℕ)
    (V : Finset (Fin m)) : Finset (Finset (Fin N)) :=
  Finset.univ.filter fun U => U.card ≤ r ∧ 2 * (varsUnion spec U \ V).card ≤ 5 * U.card

theorem closureEligible114_nonempty {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (r : ℕ) (V : Finset (Fin m)) : (closureEligible114 spec r V).Nonempty :=
  ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le r, by simp [varsUnion, Goldreich4Spec.nbrs]⟩⟩

/-- **Maximal `5/2`-Boundary Closure (`expanderClosure114 spec r V`):** -/
noncomputable def expanderClosure114 {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (r : ℕ)
    (V : Finset (Fin m)) : Finset (Fin N) :=
  (Finset.exists_max_image (closureEligible114 spec r V) Finset.card
    (closureEligible114_nonempty spec r V)).choose

private theorem expanderClosure114_spec {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (r : ℕ)
    (V : Finset (Fin m)) :
    expanderClosure114 spec r V ∈ closureEligible114 spec r V ∧
    ∀ U ∈ closureEligible114 spec r V, U.card ≤ (expanderClosure114 spec r V).card :=
  (Finset.exists_max_image (closureEligible114 spec r V) Finset.card
    (closureEligible114_nonempty spec r V)).choose_spec

/-- Size bound for `5/2`-eligible sets under `HasElevenQuartersExpansion`: `|U| ≤ 4 |V|`
(strictly `< 4 |V|` whenever `U.Nonempty` or `V.Nonempty`). -/
theorem closureEligible114_card_bounds {m N Δ_Q r : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (hExp : HasElevenQuartersExpansion spec r) (V : Finset (Fin m)) {U : Finset (Fin N)}
    (hU : U ∈ closureEligible114 spec r V) :
    U.card ≤ 4 * V.card ∧ (U.Nonempty → U.card < 4 * V.card) ∧ (V.Nonempty → U.card < 4 * V.card) := by
  obtain ⟨_, hUr, hbd⟩ := Finset.mem_filter.mp hU
  have hne_imp : U.Nonempty → U.card < 4 * V.card := by
    intro hne
    have h114 := hExp U hne hUr
    have hsplit : (varsUnion spec U).card ≤ (varsUnion spec U \ V).card + V.card := by
      have hsub : varsUnion spec U ⊆ (varsUnion spec U \ V) ∪ V := by
        intro v hv
        by_cases hvV : v ∈ V
        · exact Finset.mem_union_right _ hvV
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvV⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  refine ⟨?_, hne_imp, ?_⟩
  · by_cases hne : U.Nonempty
    · exact le_of_lt (hne_imp hne)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  · intro hVne
    by_cases hne : U.Nonempty
    · exact hne_imp hne
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      have hVpos : 0 < V.card := Finset.card_pos.mpr hVne
      simp; omega

/-- Sharper size & footprint bounds for `5/2`-eligible sets under `IsGoldreich4BoundaryExpander`
(`23/8` expansion): `3 * |C| ≤ 8 * |V|` AND `6 * |V ∪ N(C)| ≤ 46 * |V|`! -/
theorem fiveHalves_card_and_footprint_of_boundaryExpander {m N Δ_Q s_max : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (V : Finset (Fin m)) (C : Finset (Fin N))
    (hCle : C.card ≤ s_max) (hbd : 2 * (varsUnion spec C \ V).card ≤ 5 * C.card) :
    3 * C.card ≤ 8 * V.card ∧ 6 * (V ∪ varsUnion spec C).card ≤ 46 * V.card := by
  have hC3 : 3 * C.card ≤ 8 * V.card := by
    by_cases hC0 : C.card = 0
    · omega
    · have h23 := hExp C (by omega) hCle
      have hsplit : (varsUnion spec C).card ≤ (varsUnion spec C \ V).card + V.card := by
        have hsub : varsUnion spec C ⊆ (varsUnion spec C \ V) ∪ V := by
          intro v hv
          by_cases hvV : v ∈ V
          · exact Finset.mem_union_right _ hvV
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvV⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      dsimp only [varsUnion] at hsplit hbd
      omega
  have hfoot : (V ∪ varsUnion spec C).card ≤ V.card + (varsUnion spec C \ V).card := by
    have hEq : V ∪ varsUnion spec C = V ∪ (varsUnion spec C \ V) := by
      ext v; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [hEq]; exact Finset.card_union_le _ _
  exact ⟨hC3, by omega⟩

/-- **Closure Size Bound (`expanderClosure114_card_lt_four_mul`):** -/
theorem expanderClosure114_card_lt_four_mul {m N Δ_Q r : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (hExp : HasElevenQuartersExpansion spec r) :
    (∀ V : Finset (Fin m), (expanderClosure114 spec r V).card ≤ 4 * V.card) ∧
    (∀ V : Finset (Fin m), V.Nonempty → (expanderClosure114 spec r V).card < 4 * V.card) :=
  ⟨fun V => (closureEligible114_card_bounds spec hExp V (expanderClosure114_spec spec r V).1).1,
   fun V hV => (closureEligible114_card_bounds spec hExp V (expanderClosure114_spec spec r V).1).2.2 hV⟩

/-- Whenever `V.card ≤ r / 8`, `expanderClosure114 spec r V` is `IsFiveHalvesClosed spec r V`! -/
theorem expanderClosure114_isFiveHalvesClosed {m N Δ_Q r : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (hExp : HasElevenQuartersExpansion spec r) {V : Finset (Fin m)} (hV : V.card ≤ r / 8) :
    IsFiveHalvesClosed spec r V (expanderClosure114 spec r V) := by
  have hspec := expanderClosure114_spec spec r V
  obtain ⟨_, _, hCbd⟩ := Finset.mem_filter.mp hspec.1
  have hC4V := (closureEligible114_card_bounds spec hExp V hspec.1).1
  have hChalf : (expanderClosure114 spec r V).card ≤ r / 2 := by omega
  refine ⟨hChalf, hCbd, fun W hDisj hWne hWle => ?_⟩
  by_contra hnot
  push Not at hnot
  let C' := expanderClosure114 spec r V ∪ W
  have hC'card : C'.card = (expanderClosure114 spec r V).card + W.card :=
    Finset.card_union_of_disjoint hDisj.symm
  have hC'r : C'.card ≤ r := by omega
  have hNbr_eq : varsUnion spec C' \ V =
      (varsUnion spec (expanderClosure114 spec r V) \ V) ∪
      (varsUnion spec W \ (V ∪ varsUnion spec (expanderClosure114 spec r V))) := by
    have hbi : varsUnion spec C' = varsUnion spec (expanderClosure114 spec r V) ∪ varsUnion spec W :=
      Finset.union_biUnion
    rw [hbi]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have hC'bd : 2 * (varsUnion spec C' \ V).card ≤ 5 * C'.card := by
    have hu : (varsUnion spec C' \ V).card ≤
        (varsUnion spec (expanderClosure114 spec r V) \ V).card +
        (varsUnion spec W \ (V ∪ varsUnion spec (expanderClosure114 spec r V))).card := by
      rw [hNbr_eq]; exact Finset.card_union_le _ _
    omega
  have hC'el : C' ∈ closureEligible114 spec r V :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC'r, hC'bd⟩
  have hmax := hspec.2 C' hC'el
  have hWpos : 0 < W.card := Finset.card_pos.mpr hWne
  omega

/-- **Existence of `IsFiveHalvesClosed` Superset Under `IsGoldreich4BoundaryExpander`
(`exists_fiveHalvesClosed_superset`):**
Whenever `16 * V.card ≤ 3 * s_max` and `C₀` satisfies `C₀.card ≤ s_max / 2` and
`2 * (varsUnion spec C₀ \ V).card ≤ 5 * C₀.card`, there exists a `V`-closed `C ⊇ C₀`! -/
theorem exists_fiveHalvesClosed_superset {m N Δ_Q s_max : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (V : Finset (Fin m)) (hV : 16 * V.card ≤ 3 * s_max)
    (C₀ : Finset (Fin N)) (hC₀le : C₀.card ≤ s_max / 2)
    (hC₀bd : 2 * (varsUnion spec C₀ \ V).card ≤ 5 * C₀.card) :
    ∃ C : Finset (Fin N), C₀ ⊆ C ∧ IsFiveHalvesClosed spec s_max V C := by
  classical
  let elig : Finset (Finset (Fin N)) :=
    Finset.univ.filter fun C =>
      C₀ ⊆ C ∧ C.card ≤ s_max / 2 ∧ 2 * (varsUnion spec C \ V).card ≤ 5 * C.card
  have hne : elig.Nonempty :=
    ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, hC₀le, hC₀bd⟩⟩
  obtain ⟨C, hCel, hMax⟩ := Finset.exists_max_image elig Finset.card hne
  obtain ⟨_, hSub, hCle, hCbd⟩ := Finset.mem_filter.mp hCel
  refine ⟨C, hSub, hCle, hCbd, fun W hDisj hWne hWle => ?_⟩
  by_contra hnot
  push Not at hnot
  let C' := C ∪ W
  have hC'card : C'.card = C.card + W.card := Finset.card_union_of_disjoint hDisj.symm
  have hC'smax : C'.card ≤ s_max := by omega
  have hNbr_eq : varsUnion spec C' \ V =
      (varsUnion spec C \ V) ∪ (varsUnion spec W \ (V ∪ varsUnion spec C)) := by
    have hbi : varsUnion spec C' = varsUnion spec C ∪ varsUnion spec W := Finset.union_biUnion
    rw [hbi]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have hC'bd : 2 * (varsUnion spec C' \ V).card ≤ 5 * C'.card := by
    have hu : (varsUnion spec C' \ V).card ≤
        (varsUnion spec C \ V).card + (varsUnion spec W \ (V ∪ varsUnion spec C)).card := by
      rw [hNbr_eq]; exact Finset.card_union_le _ _
    omega
  have hC'3 := (fiveHalves_card_and_footprint_of_boundaryExpander spec hExp V C' hC'smax hC'bd).1
  have hC'half : C'.card ≤ s_max / 2 := by omega
  have hC'el : C' ∈ elig :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSub.trans Finset.subset_union_left, hC'half, hC'bd⟩
  have hleMax := hMax C' hC'el
  have hWpos : 0 < W.card := Finset.card_pos.mpr hWne
  omega

/-- Root `5/2`-closure at `V = ∅`: `C = ∅` is `IsFiveHalvesClosed spec s_max ∅ ∅`! -/
theorem empty_isFiveHalvesClosed {m N Δ_Q s_max : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (hExp : HasElevenQuartersExpansion spec s_max) :
    IsFiveHalvesClosed spec s_max ∅ ∅ := by
  refine ⟨Nat.zero_le _, by simp [varsUnion, Goldreich4Spec.nbrs], fun W _ hWne hWle => ?_⟩
  have h114 := hExp W hWne (by omega)
  simp only [varsUnion, Goldreich4Spec.nbrs, Finset.biUnion_empty, Finset.union_empty,
    Finset.sdiff_empty] at h114 ⊢
  omega

/-- **Exact Closure Ideal-Invariance Under `HasElevenQuartersExpansion` (`expanderClosure114_ideal_invariance`):**
For EVERY nested pair `V₁ ⊆ V₂` with `V₂.card ≤ r / 8`, EVERY target `y`, and EVERY polynomial `g`
supported on `V₁`:
`g ∈ pinIdeal spec y (expanderClosure114 spec r V₂) ↔ g ∈ pinIdeal spec y (expanderClosure114 spec r V₁)`! -/
theorem expanderClosure114_ideal_invariance {m N Δ_Q r : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : HasElevenQuartersExpansion spec r)
    (y : Fin N → ZMod 2)
    {V₁ V₂ : Finset (Fin m)} (hV12 : V₁ ⊆ V₂) (hV₂ : V₂.card ≤ r / 8)
    {g : BoolPoly m} (hg : g.SupportedOn V₁) :
    g ∈ pinIdeal spec y (expanderClosure114 spec r V₂) ↔
    g ∈ pinIdeal spec y (expanderClosure114 spec r V₁) := by
  have hV₁ : V₁.card ≤ r / 8 := le_trans (Finset.card_le_card hV12) hV₂
  set C₁ := expanderClosure114 spec r V₁
  set C₂ := expanderClosure114 spec r V₂
  have hcl₁ : IsFiveHalvesClosed spec r V₁ C₁ := expanderClosure114_isFiveHalvesClosed spec hExp hV₁
  have hcl₂ : IsFiveHalvesClosed spec r V₂ C₂ := expanderClosure114_isFiveHalvesClosed spec hExp hV₂
  constructor
  · intro hg₂
    have hsub : C₂ ⊆ C₁ ∪ (C₂ \ C₁) := fun j hj => by
      by_cases hj1 : j ∈ C₁
      · exact Finset.mem_union_left _ hj1
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, hj1⟩)
    have hg_u := pinIdeal_mono spec y hsub hg₂
    exact goldreich4_peel_two_unique_ideal_elim spec y C₁ (V₁ ∪ varsUnion spec C₁)
      Finset.subset_union_right (C₂ \ C₁) Finset.sdiff_disjoint
      (fun W' hW' hW'ne => hcl₁.2.2 W'
        (Finset.disjoint_of_subset_left hW' Finset.sdiff_disjoint) hW'ne
        (le_trans (Finset.card_le_card (hW'.trans Finset.sdiff_subset)) hcl₂.1))
      (BoolPoly.supportedOn_mono Finset.subset_union_left hg) hg_u
  · intro hg₁
    have hsub : C₁ ⊆ C₂ ∪ (C₁ \ C₂) := fun j hj => by
      by_cases hj2 : j ∈ C₂
      · exact Finset.mem_union_left _ hj2
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, hj2⟩)
    have hg_u := pinIdeal_mono spec y hsub hg₁
    exact goldreich4_peel_two_unique_ideal_elim spec y C₂ (V₂ ∪ varsUnion spec C₂)
      Finset.subset_union_right (C₁ \ C₂) Finset.sdiff_disjoint
      (fun W' hW' hW'ne => hcl₂.2.2 W'
        (Finset.disjoint_of_subset_left hW' Finset.sdiff_disjoint) hW'ne
        (le_trans (Finset.card_le_card (hW'.trans Finset.sdiff_subset)) hcl₁.1))
      (BoolPoly.supportedOn_mono (hV12.trans Finset.subset_union_left) hg) hg_u

/-- **Direct Ideal-Invariance for `AvoidPercolationFloor.IsClosedSet` (`isClosedSet_ideal_invariance`):**
Any two `IsClosedSet` closures `C₁` (for `V₁`) and `C₂` (for `V₂`) with `V₁ ⊆ V₂` agree identically
on `BoolPoly(V₁)`! -/
theorem isClosedSet_ideal_invariance {m N Δ_Q s_max : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    {V₁ V₂ : Finset (Fin m)} {C₁ C₂ : Finset (Fin N)}
    (hV12 : V₁ ⊆ V₂)
    (hcl₁ : IsClosedSet spec s_max V₁ C₁) (hcl₂ : IsClosedSet spec s_max V₂ C₂)
    {g : BoolPoly m} (hg : g.SupportedOn V₁) :
    g ∈ pinIdeal spec y C₂ ↔ g ∈ pinIdeal spec y C₁ := by
  constructor
  · intro hg₂
    have hsub : C₂ ⊆ C₁ ∪ (C₂ \ C₁) := fun j hj => by
      by_cases hj1 : j ∈ C₁
      · exact Finset.mem_union_left _ hj1
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, hj1⟩)
    refine goldreich4_peel_two_unique_ideal_elim spec y C₁ (V₁ ∪ varsUnion spec C₁)
      Finset.subset_union_right (C₂ \ C₁) Finset.sdiff_disjoint (fun W' hW' hW'ne => ?_)
      (BoolPoly.supportedOn_mono Finset.subset_union_left hg) (pinIdeal_mono spec y hsub hg₂)
    have h11 := hcl₁.2.2 W' (Finset.disjoint_of_subset_left hW' Finset.sdiff_disjoint)
      (Finset.one_le_card.mpr hW'ne) (le_trans (Finset.card_le_card (hW'.trans Finset.sdiff_subset)) hcl₂.1)
    dsimp only [varsUnion] at h11 ⊢; omega
  · intro hg₁
    have hsub : C₁ ⊆ C₂ ∪ (C₁ \ C₂) := fun j hj => by
      by_cases hj2 : j ∈ C₂
      · exact Finset.mem_union_left _ hj2
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, hj2⟩)
    refine goldreich4_peel_two_unique_ideal_elim spec y C₂ (V₂ ∪ varsUnion spec C₂)
      Finset.subset_union_right (C₁ \ C₂) Finset.sdiff_disjoint (fun W' hW' hW'ne => ?_)
      (BoolPoly.supportedOn_mono (hV12.trans Finset.subset_union_left) hg) (pinIdeal_mono spec y hsub hg₁)
    have h11 := hcl₂.2.2 W' (Finset.disjoint_of_subset_left hW' Finset.sdiff_disjoint)
      (Finset.one_le_card.mpr hW'ne) (le_trans (Finset.card_le_card (hW'.trans Finset.sdiff_subset)) hcl₁.1)
    dsimp only [varsUnion] at h11 ⊢; omega

/-- **NON-VACUOUS `Ω(m)` CLOSURE IDEAL-INVARIANCE & LOCAL SATISFIABILITY ON STRETCHING `N = m + 1`
1-RESILIENT `Goldreich4` EXPANDERS (`exists_stretching_goldreich4_omega_m_closure_invariance`):**
Constructs a stretching `N = 2k + 1` expander with avoided `y₀` for every `k ≥ 20`, with
`r = (2 * k) / 2 ^ 92` (non-trivial `r ≥ 2` for `k ≥ 2 ^ 92`, non-empty `r / 8 ≥ 1` closure
scaling as `Θ(m)` for `k ≥ 2 ^ 94`, including `Blueprint4`'s `k ≥ 2 ^ 100` regime). -/
theorem exists_stretching_goldreich4_omega_m_closure_invariance (k : ℕ) (hk : 20 ≤ k) :
    ∃ spec : Goldreich4Spec (2 * k) (2 * k + 1) 3,
      let r := (2 * k) / 2 ^ 92
      IsGoldreich4BoundaryExpander spec r ∧
      HasElevenQuartersExpansion spec r ∧
      (∃ y₀ : Fin (2 * k + 1) → ZMod 2, spec.toPrinter.Avoids y₀) ∧
      ∀ y : Fin (2 * k + 1) → ZMod 2,
        (∀ U : Finset (Fin (2 * k + 1)), U.card ≤ r →
          (∃ x : Fin (2 * k) → ZMod 2, ∀ i ∈ U, (pinPoly spec.toPrinter y i).eval x = 0) ∧
          (1 : BoolPoly (2 * k)) ∉ pinIdeal spec y U) ∧
        (∀ (D : ℕ) (cert : SyzygyDegDCert D spec.toPrinter y), r < cert.activePins.card) ∧
        (∀ V₁ V₂ : Finset (Fin (2 * k)), V₁ ⊆ V₂ → V₂.card ≤ r / 8 →
          ∀ g : BoolPoly (2 * k), g.SupportedOn V₁ →
            (g ∈ pinIdeal spec y (expanderClosure114 spec r V₂) ↔
             g ∈ pinIdeal spec y (expanderClosure114 spec r V₁))) := by
  obtain ⟨spec, hExp23, hExp114, hAv⟩ := exists_eleven_quarters_stretching_goldreich4 k hk
  refine ⟨spec, hExp23, hExp114, hAv, fun y => ?_⟩
  have hsat := goldreich4_eleven_quarters_local_sat spec hExp114 y
  exact ⟨hsat.1, hsat.2, fun V₁ V₂ h12 hV₂ g hg =>
    expanderClosure114_ideal_invariance spec hExp114 y h12 hV₂ hg⟩

end Section2ElevenQuartersClosure

/-! ## Section 3 — Farkas Duality, Canonical Graded-Lex `idealRem`, `StrictDegDrop` Peeling Engine, `|W| ≤ 4` & 2-Layer Theorems, `W_star2` Witness, and AR `R`-Operator Discharge of Bounty `#4B` -/

section Section3AROperatorAndBounty4B

/-! ### 3A. Finite-Dimensional `ZMod 2` Farkas Duality -/

/-- **Exact Finite-Dimensional `ZMod 2` Farkas Equivalence (`exists_dualLinear_iff_isEmpty_syzygyDegDCert`):**
A degree-`D` `ZMod 2` dual pseudo-expectation `E : DualLinear m` exists IF AND ONLY IF NO degree-`D`
Boolean-ring Macaulay syzygy certificate `SyzygyDegDCert D G y` exists! -/
theorem exists_dualLinear_iff_isEmpty_syzygyDegDCert {D m N : ℕ}
    (G : QuadPrinter m N) (y : Fin N → ZMod 2) :
    (∃ E : DualLinear m, E.evalMon ∅ = 1 ∧
      ∀ (i : Fin N) (S : Finset (Fin m)), S.card + 2 ≤ D →
        E.eval (BoolPoly.monomial S * pinPoly G y i) = 0) ↔
    IsEmpty (SyzygyDegDCert D G y) := by
  constructor
  · rintro ⟨E, hOne, hAnn⟩
    exact (syzygyDegD_impossible_of_pseudoExp E hOne hAnn).1
  · intro hEmpty
    classical
    have h1notM : (1 : BoolPoly m) ∉ macaulaySubspace D G y := by
      intro h1
      exact hEmpty.false ((exists_syzygyDegD_iff_one_mem_macaulaySpan G y).mpr h1).some
    let M : Submodule (ZMod 2) (BoolPoly m) := macaulaySubspace D G y
    let L : Submodule (ZMod 2) (BoolPoly m) := Submodule.span (ZMod 2) {(1 : BoolPoly m)}
    have h1ne0 : (1 : BoolPoly m) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : BoolPoly m => p.coeff ∅) h0
      simp at hc
    obtain ⟨Q, hComplQ⟩ := Submodule.exists_isCompl (M ⊔ L)
    let H : Submodule (ZMod 2) (BoolPoly m) := M ⊔ Q
    have h1notH : (1 : BoolPoly m) ∉ H := by
      intro h1H
      rcases Submodule.mem_sup.mp h1H with ⟨m₀, hm₀, q₀, hq₀, hsum⟩
      have hq_mem : q₀ ∈ (M ⊔ L) ⊓ Q := by
        refine ⟨?_, hq₀⟩
        have hq_eq : q₀ = (1 : BoolPoly m) - m₀ := eq_sub_of_add_eq' hsum
        rw [hq_eq]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
          (Submodule.mem_sup_left hm₀)
      rw [hComplQ.inf_eq_bot, Submodule.mem_bot] at hq_mem
      rw [hq_mem, add_zero] at hsum
      exact h1notM (hsum ▸ hm₀)
    have hcover : ∀ p : BoolPoly m, p ∈ H ∨ p + 1 ∈ H := by
      intro p
      have hpTop : p ∈ (M ⊔ L) ⊔ Q := by
        rw [hComplQ.sup_eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp hpTop with ⟨ml, hml, q₀, hq₀, hpEq⟩
      rcases Submodule.mem_sup.mp hml with ⟨m₀, hm₀, l₀, hl₀, hmlEq⟩
      rw [Submodule.mem_span_singleton] at hl₀
      obtain ⟨c, rfl⟩ := hl₀
      rcases f2_eq_zero_or_one c with rfl | rfl
      · left
        have : p = m₀ + q₀ := by rw [← hpEq, ← hmlEq]; simp
        rw [this]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hm₀) (Submodule.mem_sup_right hq₀)
      · right
        have : p + 1 = m₀ + q₀ := by
          rw [← hpEq, ← hmlEq, one_smul]
          calc m₀ + 1 + q₀ + 1 = m₀ + q₀ + (1 + 1) := by ring
            _ = m₀ + q₀ := by rw [BoolPoly.add_self, add_zero]
        rw [this]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hm₀) (Submodule.mem_sup_right hq₀)
    let f : BoolPoly m → ZMod 2 := fun p => if p ∈ H then 0 else 1
    have hf_add : ∀ p q : BoolPoly m, f (p + q) = f p + f q := by
      intro p q
      by_cases hp : p ∈ H <;> by_cases hq : q ∈ H
      · simp [f, hp, hq, Submodule.add_mem H hp hq]
      · have hpq : p + q ∉ H := fun h => hq (by
          have : q = (p + q) - p := by ring
          rw [this]; exact Submodule.sub_mem H h hp)
        simp [f, hp, hq, hpq]
      · have hpq : p + q ∉ H := fun h => hp (by
          have : p = (p + q) - q := by ring
          rw [this]; exact Submodule.sub_mem H h hq)
        simp [f, hp, hq, hpq]
      · have hp1 : p + 1 ∈ H := (hcover p).resolve_left hp
        have hq1 : q + 1 ∈ H := (hcover q).resolve_left hq
        have hpq : p + q ∈ H := by
          have : p + q = (p + 1) + (q + 1) := by
            calc p + q = p + q + (1 + 1) := by rw [BoolPoly.add_self, add_zero]
              _ = (p + 1) + (q + 1) := by ring
          rw [this]; exact Submodule.add_mem H hp1 hq1
        simp only [f, hp, hq, hpq, ↓reduceIte]
        decide
    have hf_sum : ∀ (s : Finset (Finset (Fin m))) (g : Finset (Fin m) → BoolPoly m),
        f (∑ S ∈ s, g S) = ∑ S ∈ s, f (g S) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [f]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hf_add, ih]
    let E : DualLinear m := ⟨fun S => f (BoolPoly.monomial S)⟩
    have hE_eq : ∀ p : BoolPoly m, E.eval p = f p := fun p => by
      unfold DualLinear.eval
      conv_rhs => rw [BoolPoly.eq_sum_monomial p, hf_sum]
    refine ⟨E, ?_, fun i S hSD => ?_⟩
    · simp only [E, BoolPoly.monomial_empty, f, h1notH, ↓reduceIte]
    · rw [hE_eq]
      have hmem : BoolPoly.monomial S * pinPoly G y i ∈ H :=
        Submodule.mem_sup_left (Submodule.subset_span ⟨i, S, hSD, rfl⟩)
      simp [f, hmem]

/-! ### 3B. Canonical Graded-Lex Order `monRank`, `substConstOutside`, `idealRem I`, and General AR `R`-Operator Soundness -/

/-- Exact graded-lex rank on Boolean monomials `S : Finset (Fin m)`:
`monRank S = S.card * 2 ^ m + ∑ v ∈ S, 2 ^ v.val`. Strictly ordered by degree first, then
reverse-lexicographically by highest variable index. -/
def monRank {m : ℕ} (S : Finset (Fin m)) : ℕ :=
  S.card * 2 ^ m + ∑ v ∈ S, 2 ^ v.val

private theorem sum_range_pow_two_lt (n : ℕ) : (∑ k ∈ Finset.range n, 2 ^ k) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem monRank_sum_lt {m : ℕ} (S : Finset (Fin m)) : (∑ v ∈ S, 2 ^ v.val) < 2 ^ m := by
  have hle : (∑ v ∈ S, 2 ^ v.val) ≤ ∑ v : Fin m, 2 ^ v.val :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have heq : (∑ v : Fin m, 2 ^ v.val) = ∑ k ∈ Finset.range m, 2 ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) m]
  have hlt := sum_range_pow_two_lt m
  omega

theorem monRank_lt_of_card_lt {m : ℕ} {S T : Finset (Fin m)} (h : S.card < T.card) :
    monRank S < monRank T := by
  unfold monRank
  have hS := monRank_sum_lt S
  have hpow : (S.card + 1) * 2 ^ m ≤ T.card * 2 ^ m := Nat.mul_le_mul_right _ h
  rw [add_mul, one_mul] at hpow
  omega

theorem monRank_card_le_of_le {m : ℕ} {S T : Finset (Fin m)} (h : monRank S ≤ monRank T) :
    S.card ≤ T.card := by
  by_contra hlt
  push Not at hlt
  have := monRank_lt_of_card_lt hlt
  omega

private theorem sum_pow_two_fin_injective {m : ℕ} {S T : Finset (Fin m)}
    (h : (∑ v ∈ S, 2 ^ v.val) = ∑ v ∈ T, 2 ^ v.val) : S = T := by
  by_contra hne
  let A := S \ T
  let B := T \ S
  have hSumEq : (∑ v ∈ A, 2 ^ v.val) = ∑ v ∈ B, 2 ^ v.val := by
    have hdisjA : Disjoint (S ∩ T) A := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp hv1).2
    have hdisjB : Disjoint (S ∩ T) B := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp hv1).1
    have hS : (∑ v ∈ S, 2 ^ v.val) = (∑ v ∈ S ∩ T, 2 ^ v.val) + ∑ v ∈ A, 2 ^ v.val := by
      rw [← Finset.sum_union hdisjA]
      congr 1; ext v; simp only [A, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hT : (∑ v ∈ T, 2 ^ v.val) = (∑ v ∈ S ∩ T, 2 ^ v.val) + ∑ v ∈ B, 2 ^ v.val := by
      rw [← Finset.sum_union hdisjB]
      congr 1; ext v; simp only [B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    omega
  have hABne : (A ∪ B).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hemp
    exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp.1)
      (Finset.sdiff_eq_empty_iff_subset.mp hemp.2))
  let v₀ := (A ∪ B).max' hABne
  have hv₀_mem : v₀ ∈ A ∪ B := Finset.max'_mem (A ∪ B) hABne
  have hv₀_le : ∀ w ∈ A ∪ B, w.val ≤ v₀.val := fun w hw => Finset.le_max' (A ∪ B) w hw
  have hbound : ∀ X : Finset (Fin m), (∀ w ∈ X, w.val < v₀.val) → (∑ w ∈ X, 2 ^ w.val) < 2 ^ v₀.val := by
    intro X hX
    have hmap : (∑ w ∈ X, 2 ^ w.val) = ∑ k ∈ X.image Fin.val, 2 ^ k := by
      rw [Finset.sum_image]
      intro a _ b _ hEq; exact Fin.ext hEq
    rw [hmap]
    have hsub : X.image Fin.val ⊆ Finset.range v₀.val := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
      exact Finset.mem_range.mpr (hX w hw)
    exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub) (sum_range_pow_two_lt v₀.val)
  rcases Finset.mem_union.mp hv₀_mem with hv₀A | hv₀B
  · have hge : 2 ^ v₀.val ≤ ∑ v ∈ A, 2 ^ v.val :=
      Finset.single_le_sum (f := fun v : Fin m => 2 ^ v.val) (fun _ _ => Nat.zero_le _) hv₀A
    have hlt : (∑ v ∈ B, 2 ^ v.val) < 2 ^ v₀.val := by
      refine hbound B fun w hw => ?_
      have hle := hv₀_le w (Finset.mem_union_right _ hw)
      have hne_w : w ≠ v₀ := fun hEq =>
        (Finset.mem_sdiff.mp hw).2 (hEq ▸ (Finset.mem_sdiff.mp hv₀A).1)
      exact lt_of_le_of_ne hle (fun hval => hne_w (Fin.ext hval))
    omega
  · have hge : 2 ^ v₀.val ≤ ∑ v ∈ B, 2 ^ v.val :=
      Finset.single_le_sum (f := fun v : Fin m => 2 ^ v.val) (fun _ _ => Nat.zero_le _) hv₀B
    have hlt : (∑ v ∈ A, 2 ^ v.val) < 2 ^ v₀.val := by
      refine hbound A fun w hw => ?_
      have hle := hv₀_le w (Finset.mem_union_left _ hw)
      have hne_w : w ≠ v₀ := fun hEq =>
        (Finset.mem_sdiff.mp hw).2 (hEq ▸ (Finset.mem_sdiff.mp hv₀B).1)
      exact lt_of_le_of_ne hle (fun hval => hne_w (Fin.ext hval))
    omega

theorem monRank_injective {m : ℕ} : Function.Injective (@monRank m) := by
  intro S T hEq
  have hS := monRank_sum_lt S
  have hT := monRank_sum_lt T
  have hcard : S.card = T.card := by
    have h1 := monRank_card_le_of_le (le_of_eq hEq)
    have h2 := monRank_card_le_of_le (le_of_eq hEq.symm)
    omega
  unfold monRank at hEq
  rw [hcard] at hEq
  exact sum_pow_two_fin_injective (Nat.add_left_cancel hEq)

@[simp] theorem monRank_empty {m : ℕ} : monRank (∅ : Finset (Fin m)) = 0 := by
  simp [monRank]

private theorem coeff_ne_zero_iff {m : ℕ} (p : BoolPoly m) (S : Finset (Fin m)) :
    p.coeff S ≠ 0 ↔ S ∈ p.supp :=
  (not_iff_not.mpr (BoolPoly.coeff_eq_zero_iff p S)).trans not_not

private theorem f2_mul_self (a : ZMod 2) : a * a = a := by
  rcases f2_eq_zero_or_one a with rfl | rfl <;> decide

private theorem boolPoly_const_zero {m : ℕ} : BoolPoly.const (0 : ZMod 2) = (0 : BoolPoly m) := rfl

private theorem boolPoly_const_one {m : ℕ} : BoolPoly.const (1 : ZMod 2) = (1 : BoolPoly m) := rfl

/-- Lift any `BoolPoly m` ring endomorphism to a `ZMod 2`-linear map. -/
def ringHomToLinearMap {m : ℕ} (φ : BoolPoly m →+* BoolPoly m) :
    BoolPoly m →ₗ[ZMod 2] BoolPoly m where
  toFun := φ
  map_add' := φ.map_add
  map_smul' c p := by
    simp only [RingHom.id_apply]
    rcases f2_eq_zero_or_one c with rfl | rfl
    · simp
    · simp

private theorem eval_substConstOutside_raw {m : ℕ} (V₁ : Finset (Fin m)) (x₀ : Fin m → ZMod 2)
    (r : BoolPoly m) (x : Fin m → ZMod 2) :
    (∑ S ∈ r.supp, (∏ v ∈ S \ V₁, x₀ v) • BoolPoly.monomial (S ∩ V₁)).eval x =
      r.eval (fun v => if v ∈ V₁ then x v else x₀ v) := by
  rw [BoolPoly.eval_sum]
  conv_rhs => unfold BoolPoly.eval
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [BoolPoly.smul_eq_const_mul, BoolPoly.eval_mul, BoolPoly.eval_const, BoolPoly.eval_monomial]
  have hdisj : Disjoint (S ∩ V₁) (S \ V₁) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp hv1).2
  have hsplit : (∏ v ∈ S, if v ∈ V₁ then x v else x₀ v) =
      (∏ v ∈ S ∩ V₁, if v ∈ V₁ then x v else x₀ v) *
      (∏ v ∈ S \ V₁, if v ∈ V₁ then x v else x₀ v) := by
    rw [← Finset.prod_union hdisj]
    congr 1; ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  rw [hsplit]
  rw [mul_comm (∏ v ∈ S \ V₁, x₀ v)]
  congr 1
  · refine Finset.prod_congr rfl fun v hv => by simp [(Finset.mem_inter.mp hv).2]
  · refine Finset.prod_congr rfl fun v hv => by simp [(Finset.mem_sdiff.mp hv).2]

/-- Constant-substitution ring homomorphism fixing all variables in `V₁` and substituting
`x_v ↦ x₀ v` for all `v ∉ V₁`. -/
def substConstOutside {m : ℕ} (V₁ : Finset (Fin m)) (x₀ : Fin m → ZMod 2) :
    BoolPoly m →+* BoolPoly m where
  toFun p := ∑ S ∈ p.supp, (∏ v ∈ S \ V₁, x₀ v) • BoolPoly.monomial (S ∩ V₁)
  map_one' := by simp
  map_zero' := by simp
  map_add' p q := by
    apply BoolPoly.ext_eval; intro x
    rw [BoolPoly.eval_add, eval_substConstOutside_raw, eval_substConstOutside_raw,
      eval_substConstOutside_raw, BoolPoly.eval_add]
  map_mul' p q := by
    apply BoolPoly.ext_eval; intro x
    rw [BoolPoly.eval_mul, eval_substConstOutside_raw, eval_substConstOutside_raw,
      eval_substConstOutside_raw, BoolPoly.eval_mul]

theorem eval_substConstOutside {m : ℕ} (V₁ : Finset (Fin m)) (x₀ : Fin m → ZMod 2)
    (p : BoolPoly m) (x : Fin m → ZMod 2) :
    (substConstOutside V₁ x₀ p).eval x = p.eval (fun v => if v ∈ V₁ then x v else x₀ v) :=
  eval_substConstOutside_raw V₁ x₀ p x

theorem substConstOutside_fix {m : ℕ} (V₁ : Finset (Fin m)) (x₀ : Fin m → ZMod 2)
    {p : BoolPoly m} (hp : p.SupportedOn V₁) :
    substConstOutside V₁ x₀ p = p := by
  apply BoolPoly.ext_eval
  intro x
  rw [eval_substConstOutside]
  exact BoolPoly.eval_eq_of_supportedOn hp fun v hv => by simp [hv]

theorem substConstOutside_monomial {m : ℕ} (V₁ : Finset (Fin m)) (x₀ : Fin m → ZMod 2)
    (S : Finset (Fin m)) :
    substConstOutside V₁ x₀ (BoolPoly.monomial S) =
      (∏ v ∈ S \ V₁, x₀ v) • BoolPoly.monomial (S ∩ V₁) := by
  simp [substConstOutside, BoolPoly.monomial]

theorem substConstOutside_supportedOn {m : ℕ} (V₁ : Finset (Fin m)) (x₀ : Fin m → ZMod 2)
    (p : BoolPoly m) : (substConstOutside V₁ x₀ p).SupportedOn V₁ := by
  intro T hT
  have hcoeff : (substConstOutside V₁ x₀ p).coeff T ≠ 0 := (coeff_ne_zero_iff _ _).mpr hT
  dsimp only [substConstOutside, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hcoeff
  rw [BoolPoly.coeff_sum] at hcoeff
  have hex : ∃ S ∈ p.supp, ((∏ v ∈ S \ V₁, x₀ v) • BoolPoly.monomial (S ∩ V₁)).coeff T ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hcoeff (Finset.sum_eq_zero hall)
  obtain ⟨S, _, hne⟩ := hex
  rw [BoolPoly.coeff_smul, BoolPoly.coeff_monomial] at hne
  split_ifs at hne with hEq
  · rw [hEq]; exact Finset.inter_subset_right
  · simp at hne

theorem substConstOutside_zero_monomial {m : ℕ} (V₁ : Finset (Fin m)) (S : Finset (Fin m)) :
    substConstOutside V₁ (fun _ => 0) (BoolPoly.monomial S) =
      if S ⊆ V₁ then BoolPoly.monomial S else 0 := by
  rw [substConstOutside_monomial]
  by_cases hsub : S ⊆ V₁
  · have hsd : S \ V₁ = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
    simp [hsub, hsd]
  · have hne : (S \ V₁).Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt Finset.sdiff_eq_empty_iff_subset.mp hsub)
    obtain ⟨v, hv⟩ := hne
    have hprod0 : (∏ _ ∈ S \ V₁, (0 : ZMod 2)) = 0 := Finset.prod_eq_zero hv rfl
    simp [hsub, hprod0]

theorem substConstOutside_zero_supp_subset {m : ℕ} (V₁ : Finset (Fin m)) (p : BoolPoly m) :
    (substConstOutside V₁ (fun _ => 0) p).supp ⊆ p.supp := by
  intro T hT
  have hcoeff : (substConstOutside V₁ (fun _ => 0) p).coeff T ≠ 0 := (coeff_ne_zero_iff _ _).mpr hT
  have heq : substConstOutside V₁ (fun _ => 0) p =
      ∑ S ∈ p.supp, if S ⊆ V₁ then BoolPoly.monomial S else 0 := by
    conv_lhs => rw [BoolPoly.eq_sum_monomial p, map_sum]
    exact Finset.sum_congr rfl fun S _ => substConstOutside_zero_monomial V₁ S
  rw [heq, BoolPoly.coeff_sum] at hcoeff
  by_contra hnot
  apply hcoeff
  refine Finset.sum_eq_zero fun S hS => ?_
  have hne : T ≠ S := fun h => hnot (h ▸ hS)
  split_ifs with hsub
  · simp [BoolPoly.coeff_monomial, hne]
  · simp

/-- Graded-lex ideal reducibility: monomial `S` is reducible modulo `I` iff `I` contains a
polynomial `h` whose graded-lex leading monomial is `S`. -/
def IsIdealReducible {m : ℕ} (I : Ideal (BoolPoly m)) (S : Finset (Fin m)) : Prop :=
  ∃ h ∈ I, S ∈ h.supp ∧ ∀ T ∈ h.supp, monRank T ≤ monRank S

theorem isIdealReducible_mono {m : ℕ} {I J : Ideal (BoolPoly m)} (hIJ : I ≤ J)
    {S : Finset (Fin m)} (h : IsIdealReducible I S) : IsIdealReducible J S := by
  obtain ⟨p, hpI, hpS, hpMax⟩ := h
  exact ⟨p, hIJ hpI, hpS, hpMax⟩

theorem not_isIdealReducible_empty_of_one_not_mem {m : ℕ} {I : Ideal (BoolPoly m)}
    (h1 : (1 : BoolPoly m) ∉ I) : ¬ IsIdealReducible I ∅ := by
  rintro ⟨h, hhI, h0mem, hmax⟩
  have hEq : h = 1 := by
    apply BoolPoly.ext_coeff
    intro T
    by_cases hT : T = ∅
    · subst hT
      have hc : h.coeff ∅ ≠ 0 := (coeff_ne_zero_iff h ∅).mpr h0mem
      rw [BoolPoly.coeff_one]; simp only [↓reduceIte]
      rcases f2_eq_zero_or_one (h.coeff ∅) with h0 | h1'
      · exact (hc h0).elim
      · exact h1'
    · rw [BoolPoly.coeff_one]; simp only [hT, ↓reduceIte]
      rw [BoolPoly.coeff_eq_zero_iff]
      intro hTmem
      have hle := hmax T hTmem
      rw [monRank_empty] at hle
      exact hT (monRank_injective (by rw [monRank_empty]; omega))
  exact h1 (hEq ▸ hhI)

/-- A polynomial `p` is graded-lex reduced modulo `I` iff none of its support monomials is
`IsIdealReducible I`. -/
def IsReduced {m : ℕ} (I : Ideal (BoolPoly m)) (p : BoolPoly m) : Prop :=
  ∀ S ∈ p.supp, ¬ IsIdealReducible I S

theorem isReduced_zero {m : ℕ} (I : Ideal (BoolPoly m)) : IsReduced I 0 := by
  intro S hS; simp at hS

theorem isReduced_add {m : ℕ} {I : Ideal (BoolPoly m)} {p q : BoolPoly m}
    (hp : IsReduced I p) (hq : IsReduced I q) : IsReduced I (p + q) := by
  intro S hS
  have hmem : S ∈ symmDiff p.supp q.supp := hS
  rw [Finset.mem_symmDiff] at hmem
  rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact hp S h1
  · exact hq S h2

theorem isReduced_sum {m : ℕ} {ι : Type*} {I : Ideal (BoolPoly m)}
    (s : Finset ι) (f : ι → BoolPoly m) (hf : ∀ i ∈ s, IsReduced I (f i)) :
    IsReduced I (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isReduced_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isReduced_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem exists_reduced_monomial {m : ℕ} (I : Ideal (BoolPoly m)) (S : Finset (Fin m)) :
    ∃ r : BoolPoly m,
      BoolPoly.monomial S + r ∈ I ∧
      IsReduced I r ∧
      ∀ T ∈ r.supp, monRank T ≤ monRank S := by
  induction hk : monRank S using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases hred : IsIdealReducible I S
    · obtain ⟨h, hhI, hSmem, hmax⟩ := hred
      let p' := BoolPoly.monomial S + h
      have hp'_lt : ∀ T ∈ p'.supp, monRank T < k := by
        intro T hT
        have hmem : T ∈ symmDiff (BoolPoly.monomial S).supp h.supp := hT
        rw [Finset.mem_symmDiff] at hmem
        rcases hmem with ⟨hT1, hT2⟩ | ⟨hT1, hT2⟩
        · have hTS : T = S := by simpa [BoolPoly.monomial] using hT1
          exact (hT2 (hTS ▸ hSmem)).elim
        · have hne : T ≠ S := fun hEq => hT2 (by simp [BoolPoly.monomial, hEq])
          have hle := hmax T hT1
          have hne_r : monRank T ≠ monRank S := fun hEq => hne (monRank_injective hEq)
          omega
      have hex : ∀ T ∈ p'.supp, ∃ r : BoolPoly m,
          BoolPoly.monomial T + r ∈ I ∧ IsReduced I r ∧ ∀ U ∈ r.supp, monRank U ≤ monRank T :=
        fun T hT => ih (monRank T) (hp'_lt T hT) T rfl
      choose r hr using hex
      let rSum := ∑ T ∈ p'.supp.attach, r T.1 T.2
      refine ⟨rSum, ?_, ?_, ?_⟩
      · have hdecomp : BoolPoly.monomial S + rSum =
            h + ∑ T ∈ p'.supp.attach, (BoolPoly.monomial T.1 + r T.1 T.2) := by
          rw [Finset.sum_add_distrib]
          have hp'_sum : (∑ T ∈ p'.supp.attach, BoolPoly.monomial T.1) = p' := by
            rw [Finset.sum_attach p'.supp (fun T => BoolPoly.monomial T)]
            exact (BoolPoly.eq_sum_monomial p').symm
          rw [hp'_sum]
          dsimp only [p']
          calc BoolPoly.monomial S + rSum
              = BoolPoly.monomial S + rSum + (h + h) := by rw [BoolPoly.add_self, add_zero]
            _ = h + (BoolPoly.monomial S + h + rSum) := by ring
        rw [hdecomp]
        exact Ideal.add_mem I hhI (Ideal.sum_mem I fun T _ => (hr T.1 T.2).1)
      · exact isReduced_sum _ _ fun T _ => (hr T.1 T.2).2.1
      · intro U hU
        have hcoeff : rSum.coeff U ≠ 0 := (coeff_ne_zero_iff _ _).mpr hU
        dsimp only [rSum] at hcoeff
        rw [BoolPoly.coeff_sum] at hcoeff
        have hexU : ∃ T ∈ p'.supp.attach, (r T.1 T.2).coeff U ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hcoeff (Finset.sum_eq_zero hall)
        obtain ⟨T, _, hUmem⟩ := hexU
        have hUT := (hr T.1 T.2).2.2 U ((coeff_ne_zero_iff _ _).mp hUmem)
        have hTk := hp'_lt T.1 T.2
        omega
    · refine ⟨BoolPoly.monomial S, ?_, ?_, ?_⟩
      · rw [BoolPoly.add_self]; exact Ideal.zero_mem I
      · intro T hT
        have hTS : T = S := by simpa [BoolPoly.monomial] using hT
        rwa [hTS]
      · intro T hT
        have hTS : T = S := by simpa [BoolPoly.monomial] using hT
        rw [hTS, hk]

theorem reduced_remainder_unique {m : ℕ} {I : Ideal (BoolPoly m)} {r₁ r₂ : BoolPoly m}
    (hmem : r₁ + r₂ ∈ I) (hr₁ : IsReduced I r₁) (hr₂ : IsReduced I r₂) : r₁ = r₂ := by
  by_contra hne
  have h0 : r₁ + r₂ ≠ 0 := fun h => hne (by
    have h2 := congrArg (· + r₂) h
    rw [add_assoc, BoolPoly.add_self, add_zero, zero_add] at h2
    exact h2)
  have hsupp_ne : (r₁ + r₂).supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply h0
    apply BoolPoly.ext_coeff
    intro S
    rw [BoolPoly.coeff_zero, BoolPoly.coeff_eq_zero_iff, hemp]
    exact Finset.notMem_empty S
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image (r₁ + r₂).supp monRank hsupp_ne
  have hred : IsIdealReducible I S := ⟨r₁ + r₂, hmem, hSmem, hSmax⟩
  have hsym : S ∈ symmDiff r₁.supp r₂.supp := hSmem
  rw [Finset.mem_symmDiff] at hsym
  rcases hsym with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact hr₁ S h1 hred
  · exact hr₂ S h2 hred

/-- Canonical graded-lex normal-form remainder on a single monomial modulo `I`. -/
noncomputable def idealRemMon {m : ℕ} (I : Ideal (BoolPoly m)) (S : Finset (Fin m)) : BoolPoly m :=
  (exists_reduced_monomial I S).choose

private theorem idealRemMon_spec {m : ℕ} (I : Ideal (BoolPoly m)) (S : Finset (Fin m)) :
    BoolPoly.monomial S + idealRemMon I S ∈ I ∧
    IsReduced I (idealRemMon I S) ∧
    ∀ T ∈ (idealRemMon I S).supp, monRank T ≤ monRank S :=
  (exists_reduced_monomial I S).choose_spec

/-- **Canonical Graded-Lex Remainder Linear Operator (`idealRem I`):**
Maps every `p : BoolPoly m` to its unique graded-lex reduced remainder modulo `I`. -/
noncomputable def idealRem {m : ℕ} (I : Ideal (BoolPoly m)) : BoolPoly m →ₗ[ZMod 2] BoolPoly m where
  toFun p := ∑ S : Finset (Fin m), p.coeff S • idealRemMon I S
  map_add' p q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by rw [BoolPoly.coeff_add, add_smul]
  map_smul' c p := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => by rw [BoolPoly.coeff_smul, smul_smul]

theorem idealRem_eq_sum_supp {m : ℕ} (I : Ideal (BoolPoly m)) (p : BoolPoly m) :
    idealRem I p = ∑ S ∈ p.supp, idealRemMon I S := by
  dsimp only [idealRem, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finset.sum_subset (Finset.subset_univ p.supp)]
  · refine Finset.sum_congr rfl fun S hS => by
      have h1 : p.coeff S = 1 := by
        rcases f2_eq_zero_or_one (p.coeff S) with h0 | h1
        · exact ((coeff_ne_zero_iff p S).mpr hS h0).elim
        · exact h1
      rw [h1, one_smul]
  · intro S _ hnot
    have h0 : p.coeff S = 0 := (BoolPoly.coeff_eq_zero_iff p S).mpr hnot
    rw [h0, zero_smul]

@[simp] theorem idealRem_monomial {m : ℕ} (I : Ideal (BoolPoly m)) (S : Finset (Fin m)) :
    idealRem I (BoolPoly.monomial S) = idealRemMon I S := by
  rw [idealRem_eq_sum_supp]; simp [BoolPoly.monomial]

theorem idealRem_sub_mem {m : ℕ} (I : Ideal (BoolPoly m)) (p : BoolPoly m) :
    p + idealRem I p ∈ I := by
  have hEq : p + idealRem I p = ∑ S ∈ p.supp, (BoolPoly.monomial S + idealRemMon I S) := by
    rw [idealRem_eq_sum_supp, Finset.sum_add_distrib, ← BoolPoly.eq_sum_monomial p]
  rw [hEq]
  exact Ideal.sum_mem I fun S _ => (idealRemMon_spec I S).1

theorem idealRem_isReduced {m : ℕ} (I : Ideal (BoolPoly m)) (p : BoolPoly m) :
    IsReduced I (idealRem I p) := by
  rw [idealRem_eq_sum_supp]
  exact isReduced_sum _ _ fun S _ => (idealRemMon_spec I S).2.1

theorem idealRem_eq_of_mem_and_isReduced {m : ℕ} {I : Ideal (BoolPoly m)} {p r : BoolPoly m}
    (hmem : p + r ∈ I) (hred : IsReduced I r) : idealRem I p = r := by
  refine reduced_remainder_unique ?_ (idealRem_isReduced I p) hred
  have h1 := idealRem_sub_mem I p
  have hsum : idealRem I p + r = (p + idealRem I p) + (p + r) := by
    calc idealRem I p + r = idealRem I p + r + (p + p) := by rw [BoolPoly.add_self, add_zero]
      _ = (p + idealRem I p) + (p + r) := by ring
  rw [hsum]
  exact Ideal.add_mem I h1 hmem

theorem idealRem_eq_zero_iff {m : ℕ} {I : Ideal (BoolPoly m)} {p : BoolPoly m} :
    idealRem I p = 0 ↔ p ∈ I := by
  constructor
  · intro h0
    have h := idealRem_sub_mem I p
    rwa [h0, add_zero] at h
  · intro hp
    exact idealRem_eq_of_mem_and_isReduced (by rwa [add_zero]) (isReduced_zero I)

theorem idealRem_deg_le {m : ℕ} (I : Ideal (BoolPoly m)) (p : BoolPoly m) :
    (idealRem I p).deg ≤ p.deg := by
  rw [idealRem_eq_sum_supp]
  refine BoolPoly.deg_sum_le _ _ p.deg fun S hS => ?_
  rw [BoolPoly.deg_le_iff]
  intro T hT
  have hrank := (idealRemMon_spec I S).2.2 T hT
  exact le_trans (monRank_card_le_of_le hrank) (BoolPoly.card_le_deg hS)

theorem idealRem_one_of_one_not_mem {m : ℕ} {I : Ideal (BoolPoly m)}
    (h1 : (1 : BoolPoly m) ∉ I) : idealRem I 1 = 1 := by
  refine idealRem_eq_of_mem_and_isReduced (by rw [BoolPoly.add_self]; exact Ideal.zero_mem I) ?_
  intro S hS
  have hS0 : S = ∅ := by simpa using hS
  rw [hS0]
  exact not_isIdealReducible_empty_of_one_not_mem h1

theorem idealRem_supportedOn {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (U : Finset (Fin N)) (V : Finset (Fin m))
    (hUV : varsUnion spec U ⊆ V) {p : BoolPoly m} (hp : p.SupportedOn V) :
    (idealRem (pinIdeal spec y U) p).SupportedOn V := by
  let φ := substConstOutside V (fun _ => 0)
  let r := idealRem (pinIdeal spec y U) p
  have hr_mem : p + φ r ∈ pinIdeal spec y U := by
    have h1 : φ (p + r) ∈ pinIdeal spec y U := by
      refine Submodule.span_induction (p := fun h _ => φ h ∈ pinIdeal spec y U)
        ?_ ?_ ?_ ?_ (idealRem_sub_mem (pinIdeal spec y U) p)
      · rintro _ ⟨j, hjU, rfl⟩
        have hjV : (pinPoly spec.toPrinter y j).SupportedOn V :=
          BoolPoly.supportedOn_mono
            ((Finset.subset_biUnion_of_mem spec.vars hjU).trans hUV)
            (pinPoly_goldreich4_supportedOn spec y j)
        rw [substConstOutside_fix V _ hjV]
        exact Ideal.subset_span ⟨j, hjU, rfl⟩
      · rw [map_zero]; exact Ideal.zero_mem _
      · intro a b _ _ ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb
      · intro c a _ ha; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha
    rwa [map_add, substConstOutside_fix V _ hp] at h1
  have hr_red : IsReduced (pinIdeal spec y U) (φ r) := fun S hS =>
    idealRem_isReduced (pinIdeal spec y U) p S (substConstOutside_zero_supp_subset V r hS)
  have hEq : r = φ r := idealRem_eq_of_mem_and_isReduced hr_mem hr_red
  change r.SupportedOn V
  rw [hEq]
  exact substConstOutside_supportedOn V (fun _ => 0) r

theorem idealRem_eq_of_irred_preserved {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) {U₁ U₂ : Finset (Fin N)} (hU12 : U₁ ⊆ U₂)
    (V : Finset (Fin m)) (hUV : varsUnion spec U₁ ⊆ V)
    (hPres : ∀ T : Finset (Fin m), T ⊆ V →
      IsIdealReducible (pinIdeal spec y U₂) T → IsIdealReducible (pinIdeal spec y U₁) T)
    {p : BoolPoly m} (hp : p.SupportedOn V) :
    idealRem (pinIdeal spec y U₂) p = idealRem (pinIdeal spec y U₁) p := by
  let r := idealRem (pinIdeal spec y U₁) p
  have hr_supp : r.SupportedOn V := idealRem_supportedOn spec y U₁ V hUV hp
  refine idealRem_eq_of_mem_and_isReduced
    (pinIdeal_mono spec y hU12 (idealRem_sub_mem (pinIdeal spec y U₁) p)) ?_
  intro T hT hred2
  exact idealRem_isReduced (pinIdeal spec y U₁) p T hT (hPres T (hr_supp T hT) hred2)

/-- **General Alekhnovich–Razborov `R`-Operator Soundness (`syzygyDegD_and_dualLinear_of_arOperator`):**
Any `ZMod 2`-linear operator `R : BoolPoly m →ₗ[ZMod 2] BoolPoly m` satisfying:
1. `R 1 = 1`;
2. `R (pinPoly G y i) = 0` for all `i` (when `2 ≤ D`);
3. `R (var v * p) = R (var v * R p)` for all `v` and all `p` with `p.deg + 1 ≤ D`;
immediately yields a `DualLinear m` pseudo-expectation `E(p) := (R p).coeff ∅` certifying
`IsEmpty (SyzygyDegDCert D G y)` AND both `SplitBranchTree` and `SplitBranchSyzygyTree` depth bounds! -/
theorem syzygyDegD_and_dualLinear_of_arOperator {D m N : ℕ}
    (G : QuadPrinter m N) (y : Fin N → ZMod 2)
    (R : BoolPoly m →ₗ[ZMod 2] BoolPoly m)
    (hOne : R 1 = 1)
    (hPin : 2 ≤ D → ∀ i : Fin N, R (pinPoly G y i) = 0)
    (hStep : ∀ (v : Fin m) (p : BoolPoly m), p.deg + 1 ≤ D →
      R (BoolPoly.var v * p) = R (BoolPoly.var v * R p)) :
    (∃ E : DualLinear m, E.evalMon ∅ = 1 ∧
      ∀ (i : Fin N) (S : Finset (Fin m)), S.card + 2 ≤ D →
        E.eval (BoolPoly.monomial S * pinPoly G y i) = 0) ∧
    IsEmpty (SyzygyDegDCert D G y) ∧
    (∀ t : SplitBranchTree G y, D < t.depth + 2) ∧
    (∀ (D₀ : ℕ) (t : SplitBranchSyzygyTree D₀ G y), D < D₀ + t.depth) := by
  have hAnnR : ∀ (i : Fin N) (S : Finset (Fin m)), S.card + 2 ≤ D →
      R (BoolPoly.monomial S * pinPoly G y i) = 0 := by
    intro i S
    induction S using Finset.induction_on with
    | empty =>
      intro hD
      simpa using hPin (by omega) i
    | @insert v S' hvNot ih =>
      intro hSD
      have hcard : (insert v S').card = S'.card + 1 := Finset.card_insert_of_notMem hvNot
      have hprod : BoolPoly.monomial (insert v S') * pinPoly G y i =
          BoolPoly.var v * (BoolPoly.monomial S' * pinPoly G y i) := by
        rw [← Finset.singleton_union, ← BoolPoly.monomial_mul_monomial, mul_assoc]; rfl
      have hdeg : (BoolPoly.monomial S' * pinPoly G y i).deg + 1 ≤ D := by
        have h1 := BoolPoly.deg_mul_le (BoolPoly.monomial S') (pinPoly G y i)
        have h2 := deg_pinPoly_le_two G y i
        rw [BoolPoly.deg_monomial] at h1
        omega
      rw [hprod, hStep v _ hdeg, ih (by omega), mul_zero, map_zero]
  let E : DualLinear m := ⟨fun S => (R (BoolPoly.monomial S)).coeff ∅⟩
  have hE_eval : ∀ p : BoolPoly m, E.eval p = (R p).coeff ∅ := fun p => by
    unfold DualLinear.eval
    conv_rhs => rw [BoolPoly.eq_sum_monomial p, map_sum, BoolPoly.coeff_sum]
  have hE1 : E.evalMon ∅ = 1 := by
    change (R (BoolPoly.monomial ∅)).coeff ∅ = 1
    rw [BoolPoly.monomial_empty, hOne]
    simp
  have hEann : ∀ (i : Fin N) (S : Finset (Fin m)), S.card + 2 ≤ D →
      E.eval (BoolPoly.monomial S * pinPoly G y i) = 0 := fun i S hSD => by
    rw [hE_eval, hAnnR i S hSD]
    simp
  have himp := syzygyDegD_impossible_of_pseudoExp E hE1 hEann
  exact ⟨⟨E, hE1, hEann⟩, himp.1, himp.2.1, himp.2.2⟩

/-! ### 3C. `StrictDegDrop` Peeling Engine + All Four Exact `Goldreich4` Peeling Blocks -/

/-- A `ZMod 2`-linear strict degree-dropping elimination map from `pinIdeal spec y U₂` to
`pinIdeal spec y U₁` over variable set `V₁`: fixes `BoolPoly(V₁)`, strictly drops the degree of
every monomial not supported on `V₁`, and maps `pinIdeal U₂` into `pinIdeal U₁`. -/
structure StrictDegDrop {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (U₁ U₂ : Finset (Fin N)) (V₁ : Finset (Fin m)) where
  toLinearMap : BoolPoly m →ₗ[ZMod 2] BoolPoly m
  hFix : ∀ p : BoolPoly m, p.SupportedOn V₁ → toLinearMap p = p
  hDrop : ∀ S : Finset (Fin m), ¬ S ⊆ V₁ → (toLinearMap (BoolPoly.monomial S)).deg < S.card
  hIdeal : ∀ h : BoolPoly m, h ∈ pinIdeal spec y U₂ → toLinearMap h ∈ pinIdeal spec y U₁

theorem StrictDegDrop.deg_le {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q} {y : Fin N → ZMod 2}
    {U₁ U₂ : Finset (Fin N)} {V₁ : Finset (Fin m)}
    (Ψ : StrictDegDrop spec y U₁ U₂ V₁) (p : BoolPoly m) :
    (Ψ.toLinearMap p).deg ≤ p.deg := by
  conv_lhs => rw [BoolPoly.eq_sum_monomial p, map_sum]
  refine BoolPoly.deg_sum_le _ _ p.deg fun S hS => ?_
  by_cases hsub : S ⊆ V₁
  · have hfix : Ψ.toLinearMap (BoolPoly.monomial S) = BoolPoly.monomial S :=
      Ψ.hFix _ (fun T hT => by
        have hTS : T = S := by simpa [BoolPoly.monomial] using hT
        rw [hTS]; exact hsub)
    rw [hfix, BoolPoly.deg_monomial]
    exact BoolPoly.card_le_deg hS
  · exact le_trans (le_of_lt (Ψ.hDrop S hsub)) (BoolPoly.card_le_deg hS)

/-- Canonical identity `StrictDegDrop` on `U = U` whenever `varsUnion spec U ⊆ V`, realized by
`substConstOutside V (fun _ => 0)`. -/
def StrictDegDrop.refl {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (U : Finset (Fin N)) (V : Finset (Fin m)) (hUV : varsUnion spec U ⊆ V) :
    StrictDegDrop spec y U U V where
  toLinearMap := ringHomToLinearMap (substConstOutside V (fun _ => 0))
  hFix _ hp := substConstOutside_fix V (fun _ => 0) hp
  hDrop S hNot := by
    change (substConstOutside V (fun _ => 0) (BoolPoly.monomial S)).deg < S.card
    rw [substConstOutside_zero_monomial]
    simp only [hNot, ↓reduceIte, BoolPoly.deg_zero]
    have hne : S.Nonempty := by
      by_contra hemp
      exact hNot (Finset.not_nonempty_iff_eq_empty.mp hemp ▸ Finset.empty_subset V)
    exact Finset.card_pos.mpr hne
  hIdeal h hh := by
    refine Submodule.span_induction (p := fun p _ => substConstOutside V (fun _ => 0) p ∈ pinIdeal spec y U)
      ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨j, hjU, rfl⟩
      have hjV : (pinPoly spec.toPrinter y j).SupportedOn V :=
        BoolPoly.supportedOn_mono ((Finset.subset_biUnion_of_mem spec.vars hjU).trans hUV)
          (pinPoly_goldreich4_supportedOn spec y j)
      rw [substConstOutside_fix V _ hjV]
      exact Ideal.subset_span ⟨j, hjU, rfl⟩
    · rw [map_zero]; exact Ideal.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb
    · intro c a _ ha; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha

/-- Composition of `StrictDegDrop` maps along nested variable supports `V₁ ⊆ V₂`. -/
def StrictDegDrop.comp {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q} {y : Fin N → ZMod 2}
    {U₁ U₂ U₃ : Finset (Fin N)} {V₁ V₂ : Finset (Fin m)}
    (hV : V₁ ⊆ V₂) (Ψ₁ : StrictDegDrop spec y U₁ U₂ V₁) (Ψ₂ : StrictDegDrop spec y U₂ U₃ V₂) :
    StrictDegDrop spec y U₁ U₃ V₁ where
  toLinearMap := Ψ₁.toLinearMap.comp Ψ₂.toLinearMap
  hFix p hp := by
    dsimp only [LinearMap.comp_apply]
    rw [Ψ₂.hFix p (BoolPoly.supportedOn_mono hV hp), Ψ₁.hFix p hp]
  hDrop S hNot1 := by
    dsimp only [LinearMap.comp_apply]
    by_cases hSub2 : S ⊆ V₂
    · have hfix2 : Ψ₂.toLinearMap (BoolPoly.monomial S) = BoolPoly.monomial S :=
        Ψ₂.hFix _ (fun T hT => by
          have hTS : T = S := by simpa [BoolPoly.monomial] using hT
          rw [hTS]; exact hSub2)
      rw [hfix2]
      exact Ψ₁.hDrop S hNot1
    · exact lt_of_le_of_lt (Ψ₁.deg_le _) (Ψ₂.hDrop S hSub2)
  hIdeal h hh := Ψ₁.hIdeal _ (Ψ₂.hIdeal h hh)

/-- **Core Locality Theorem for `StrictDegDrop` (`irred_preserved_of_strictDegDrop`):**
Every `StrictDegDrop spec y U₁ U₂ V₁` unconditionally preserves graded-lex irreducibility on ALL
monomials `T ⊆ V₁`! -/
theorem irred_preserved_of_strictDegDrop {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q}
    {y : Fin N → ZMod 2} {U₁ U₂ : Finset (Fin N)} {V₁ : Finset (Fin m)}
    (Ψ : StrictDegDrop spec y U₁ U₂ V₁)
    {T : Finset (Fin m)} (hTV : T ⊆ V₁)
    (hred : IsIdealReducible (pinIdeal spec y U₂) T) :
    IsIdealReducible (pinIdeal spec y U₁) T := by
  obtain ⟨h, hhI, hTmem, hTmax⟩ := hred
  let h' := Ψ.toLinearMap h
  have hh'I : h' ∈ pinIdeal spec y U₁ := Ψ.hIdeal h hhI
  have hterm_lt : ∀ A ∈ h.supp.erase T, ∀ B ∈ (Ψ.toLinearMap (BoolPoly.monomial A)).supp,
      monRank B < monRank T := by
    intro A hA B hB
    have hAne : A ≠ T := (Finset.mem_erase.mp hA).1
    have hAmem : A ∈ h.supp := (Finset.mem_erase.mp hA).2
    have hAle : monRank A ≤ monRank T := hTmax A hAmem
    have hAlt : monRank A < monRank T :=
      lt_of_le_of_ne hAle (fun hEq => hAne (monRank_injective hEq))
    by_cases hAV : A ⊆ V₁
    · have hfix : Ψ.toLinearMap (BoolPoly.monomial A) = BoolPoly.monomial A :=
        Ψ.hFix _ (fun U hU => by
          have hUA : U = A := by simpa [BoolPoly.monomial] using hU
          rw [hUA]; exact hAV)
      rw [hfix] at hB
      have hBA : B = A := by simpa [BoolPoly.monomial] using hB
      rwa [hBA]
    · have hdeg := Ψ.hDrop A hAV
      have hBcard : B.card < A.card := lt_of_le_of_lt (BoolPoly.card_le_deg hB) hdeg
      have hAcard : A.card ≤ T.card := monRank_card_le_of_le hAle
      exact monRank_lt_of_card_lt (lt_of_lt_of_le hBcard hAcard)
  have hdecomp : h' = BoolPoly.monomial T +
      ∑ A ∈ h.supp.erase T, Ψ.toLinearMap (BoolPoly.monomial A) := by
    dsimp only [h']
    conv_lhs => rw [BoolPoly.eq_sum_monomial h, map_sum, ← Finset.add_sum_erase _ _ hTmem]
    have hfixT : Ψ.toLinearMap (BoolPoly.monomial T) = BoolPoly.monomial T :=
      Ψ.hFix _ (fun U hU => by
        have hUT : U = T := by simpa [BoolPoly.monomial] using hU
        rw [hUT]; exact hTV)
    rw [hfixT]
  refine ⟨h', hh'I, ?_, ?_⟩
  · rw [← coeff_ne_zero_iff, hdecomp, BoolPoly.coeff_add, BoolPoly.coeff_monomial, BoolPoly.coeff_sum]
    simp only [↓reduceIte]
    have h0 : (∑ A ∈ h.supp.erase T, (Ψ.toLinearMap (BoolPoly.monomial A)).coeff T) = 0 := by
      refine Finset.sum_eq_zero fun A hA => ?_
      rw [BoolPoly.coeff_eq_zero_iff]
      intro hT_in
      have := hterm_lt A hA T hT_in
      omega
    rw [h0, add_zero]
    decide
  · intro B hB
    rw [hdecomp] at hB
    have hsym : B ∈ symmDiff (BoolPoly.monomial T).supp
        (∑ A ∈ h.supp.erase T, Ψ.toLinearMap (BoolPoly.monomial A)).supp := hB
    rw [Finset.mem_symmDiff] at hsym
    rcases hsym with ⟨hB1, _⟩ | ⟨hB2, _⟩
    · have hBT : B = T := by simpa [BoolPoly.monomial] using hB1
      rw [hBT]
    · have hcoeff := (coeff_ne_zero_iff _ _).mpr hB2
      rw [BoolPoly.coeff_sum] at hcoeff
      have hex : ∃ A ∈ h.supp.erase T, (Ψ.toLinearMap (BoolPoly.monomial A)).coeff B ≠ 0 := by
        by_contra hall; push Not at hall; exact hcoeff (Finset.sum_eq_zero hall)
      obtain ⟨A, hA, hAB⟩ := hex
      exact le_of_lt (hterm_lt A hA B ((coeff_ne_zero_iff _ _).mp hAB))

/-- Immediate corollary: any `StrictDegDrop spec y U₁ U₂ V₁` with `U₁ ⊆ U₂` and
`varsUnion spec U₁ ⊆ V₁` forces `idealRem (pinIdeal U₂) p = idealRem (pinIdeal U₁) p` for every
`p.SupportedOn V₁`! -/
theorem idealRem_eq_of_strictDegDrop {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q}
    {y : Fin N → ZMod 2} {U₁ U₂ : Finset (Fin N)} {V₁ : Finset (Fin m)}
    (hU12 : U₁ ⊆ U₂) (hU1V : varsUnion spec U₁ ⊆ V₁)
    (Ψ : StrictDegDrop spec y U₁ U₂ V₁)
    {p : BoolPoly m} (hp : p.SupportedOn V₁) :
    idealRem (pinIdeal spec y U₂) p = idealRem (pinIdeal spec y U₁) p :=
  idealRem_eq_of_irred_preserved spec y hU12 V₁ hU1V
    (fun _ hTV hred => irred_preserved_of_strictDegDrop Ψ hTV hred) hp

/-- **Block 1 (`strictDegDrop_disjoint_sat`):**
Any variable-disjoint satisfiable exterior batch `U₂ \ U₁` peels in ONE step via constant
substitution `substConstOutside V₁ x₀`! -/
def strictDegDrop_disjoint_sat {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) {U₁ U₂ : Finset (Fin N)} (_hU12 : U₁ ⊆ U₂)
    (V₁ : Finset (Fin m)) (hU1V : varsUnion spec U₁ ⊆ V₁)
    (hDisj : Disjoint (varsUnion spec (U₂ \ U₁)) V₁)
    (x₀ : Fin m → ZMod 2)
    (hsat : ∀ j ∈ U₂ \ U₁, (pinPoly spec.toPrinter y j).eval x₀ = 0) :
    StrictDegDrop spec y U₁ U₂ V₁ where
  toLinearMap := ringHomToLinearMap (substConstOutside V₁ x₀)
  hFix _ hp := substConstOutside_fix V₁ x₀ hp
  hDrop S hNot := by
    change (substConstOutside V₁ x₀ (BoolPoly.monomial S)).deg < S.card
    rw [substConstOutside_monomial, BoolPoly.smul_eq_const_mul]
    have hle : (BoolPoly.const (∏ v ∈ S \ V₁, x₀ v) * BoolPoly.monomial (S ∩ V₁)).deg ≤
        (S ∩ V₁).card := by
      have := BoolPoly.deg_mul_le (BoolPoly.const (∏ v ∈ S \ V₁, x₀ v)) (BoolPoly.monomial (S ∩ V₁))
      simp only [BoolPoly.deg_const, zero_add, BoolPoly.deg_monomial] at this
      exact this
    have hlt : (S ∩ V₁).card < S.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩)
      intro hEq
      exact hNot (hEq ▸ Finset.inter_subset_right)
    exact lt_of_le_of_lt hle hlt
  hIdeal h hh := by
    refine Submodule.span_induction
      (p := fun p _ => substConstOutside V₁ x₀ p ∈ pinIdeal spec y U₁) ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨j, hjU2, rfl⟩
      by_cases hj1 : j ∈ U₁
      · have hjV : (pinPoly spec.toPrinter y j).SupportedOn V₁ :=
          BoolPoly.supportedOn_mono ((Finset.subset_biUnion_of_mem spec.vars hj1).trans hU1V)
            (pinPoly_goldreich4_supportedOn spec y j)
        rw [substConstOutside_fix V₁ x₀ hjV]
        exact Ideal.subset_span ⟨j, hj1, rfl⟩
      · have hjDiff : j ∈ U₂ \ U₁ := Finset.mem_sdiff.mpr ⟨hjU2, hj1⟩
        have hkill : substConstOutside V₁ x₀ (pinPoly spec.toPrinter y j) = 0 := by
          apply BoolPoly.ext_eval
          intro x
          rw [eval_substConstOutside, BoolPoly.eval_zero]
          have heq : (pinPoly spec.toPrinter y j).eval (fun v => if v ∈ V₁ then x v else x₀ v) =
              (pinPoly spec.toPrinter y j).eval x₀ := by
            refine BoolPoly.eval_eq_of_supportedOn (pinPoly_goldreich4_supportedOn spec y j) fun v hv => ?_
            have hvNot : v ∉ V₁ := Finset.disjoint_left.mp hDisj
              (Finset.mem_biUnion.mpr ⟨j, hjDiff, hv⟩)
            simp [hvNot]
          rw [heq, hsat j hjDiff]
        rw [hkill]; exact Ideal.zero_mem _
    · rw [map_zero]; exact Ideal.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb
    · intro c a _ ha; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha

/-- **Block 2 (`strictDegDrop_three_unique_const`):**
Any pin `i` with `a₁ i, a₂ i ∉ V₁` and at least one of `b i, c i ∉ V₁` peels via constant
substitution `x_{a₁} ↦ c₀, x_v ↦ 0` (`v ∉ V₁, v ≠ a₁`)! -/
def strictDegDrop_three_unique_const {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (U₁ : Finset (Fin N)) (i : Fin N)
    (V₁ : Finset (Fin m)) (hU1V : varsUnion spec U₁ ⊆ V₁)
    (ha1 : spec.a₁ i ∉ V₁) (ha2 : spec.a₂ i ∉ V₁) (hbc : spec.b i ∉ V₁ ∨ spec.c i ∉ V₁) :
    StrictDegDrop spec y U₁ (insert i U₁) V₁ :=
  let x₀ : Fin m → ZMod 2 := Function.update (fun _ => 0) (spec.a₁ i) (spec.constBit i + y i)
  { toLinearMap := ringHomToLinearMap (substConstOutside V₁ x₀)
    hFix := fun _ hp => substConstOutside_fix V₁ x₀ hp
    hDrop := fun S hNot => by
      change (substConstOutside V₁ x₀ (BoolPoly.monomial S)).deg < S.card
      rw [substConstOutside_monomial, BoolPoly.smul_eq_const_mul]
      have hle : (BoolPoly.const (∏ v ∈ S \ V₁, x₀ v) * BoolPoly.monomial (S ∩ V₁)).deg ≤
          (S ∩ V₁).card := by
        have := BoolPoly.deg_mul_le (BoolPoly.const (∏ v ∈ S \ V₁, x₀ v)) (BoolPoly.monomial (S ∩ V₁))
        simp only [BoolPoly.deg_const, zero_add, BoolPoly.deg_monomial] at this
        exact this
      have hlt : (S ∩ V₁).card < S.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩)
        intro hEq; exact hNot (hEq ▸ Finset.inter_subset_right)
      exact lt_of_le_of_lt hle hlt
    hIdeal := fun h hh => by
      refine Submodule.span_induction
        (p := fun p _ => substConstOutside V₁ x₀ p ∈ pinIdeal spec y U₁) ?_ ?_ ?_ ?_ hh
      · rintro _ ⟨j, hj, rfl⟩
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hj
        rcases hj with hji | hj1
        · subst hji
          have hkill : substConstOutside V₁ x₀ (pinPoly spec.toPrinter y j) = 0 := by
            have hd := spec.hDistinct j
            rw [pinPoly_goldreich4_eq]
            apply BoolPoly.ext_eval
            intro x
            rw [eval_substConstOutside, BoolPoly.eval_zero]
            simp only [goldreich4PinPoly, BoolPoly.eval_add, BoolPoly.eval_var, BoolPoly.eval_mul,
              BoolPoly.eval_const, ha1, ha2, ↓reduceIte, x₀, Function.update_self,
              Function.update_of_ne hd.1.symm]
            have hbc0 : (if spec.b j ∈ V₁ then x (spec.b j) else Function.update (fun _ => (0 : ZMod 2)) (spec.a₁ j) (spec.constBit j + y j) (spec.b j)) *
                (if spec.c j ∈ V₁ then x (spec.c j) else Function.update (fun _ => (0 : ZMod 2)) (spec.a₁ j) (spec.constBit j + y j) (spec.c j)) = 0 := by
              rcases hbc with hb | hc
              · simp [hb, Function.update_of_ne hd.2.1.symm]
              · simp [hc, Function.update_of_ne hd.2.2.1.symm]
            rw [hbc0, add_zero, add_zero, f2_add_self]
          rw [hkill]; exact Ideal.zero_mem _
        · have hjV : (pinPoly spec.toPrinter y j).SupportedOn V₁ :=
            BoolPoly.supportedOn_mono ((Finset.subset_biUnion_of_mem spec.vars hj1).trans hU1V)
              (pinPoly_goldreich4_supportedOn spec y j)
          rw [substConstOutside_fix V₁ x₀ hjV]
          exact Ideal.subset_span ⟨j, hj1, rfl⟩
      · rw [map_zero]; exact Ideal.zero_mem _
      · intro a b _ _ ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb
      · intro c a _ ha; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha }

/-- **Block 3 (`strictDegDrop_three_unique_fourPoint`):**
The exact 4-point sum identity `Ψ(h) := φ_{0,0}(π h) + L * ∑_{β,γ ∈ {0,1}} φ_{β,γ}(π h)`
(`L = x_{a_keep} + c₀`, `L² = L`, `L(L+1) = 0`) peeling ANY pin `i` with `{a_free, b, c}` outside `V₁`
and `a_keep ∈ V₁`! -/
def strictDegDrop_three_unique_fourPoint {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (U₁ : Finset (Fin N)) (i : Fin N)
    (V₁ : Finset (Fin m)) (hU1V : varsUnion spec U₁ ⊆ V₁)
    (a_free a_keep : Fin m)
    (hLinPair : (a_free = spec.a₁ i ∧ a_keep = spec.a₂ i) ∨
                (a_free = spec.a₂ i ∧ a_keep = spec.a₁ i))
    (haFree : a_free ∉ V₁) (haKeep : a_keep ∈ V₁)
    (hb : spec.b i ∉ V₁) (hc : spec.c i ∉ V₁) :
    StrictDegDrop spec y U₁ (insert i U₁) V₁ :=
  let c₀ : ZMod 2 := spec.constBit i + y i
  let L : BoolPoly m := BoolPoly.var a_keep + BoolPoly.const c₀
  let π : BoolPoly m →+* BoolPoly m :=
    substConstOutside (V₁ ∪ {a_free, spec.b i, spec.c i}) (fun _ => 0)
  let φ : ZMod 2 → ZMod 2 → (BoolPoly m →+* BoolPoly m) := fun β γ =>
    (BoolPoly.substVar a_free (L + BoolPoly.const (β * γ))).comp
      ((BoolPoly.substVar (spec.b i) (BoolPoly.const β)).comp
        (BoolPoly.substVar (spec.c i) (BoolPoly.const γ)))
  let ψ : BoolPoly m →ₗ[ZMod 2] BoolPoly m :=
    (ringHomToLinearMap (φ 0 0)).comp (ringHomToLinearMap π) +
      (LinearMap.mulLeft (ZMod 2) L).comp
        (((ringHomToLinearMap (φ 0 0) + ringHomToLinearMap (φ 1 0) +
           ringHomToLinearMap (φ 0 1) + ringHomToLinearMap (φ 1 1))).comp
          (ringHomToLinearMap π))
  have hd_free_keep : a_free ≠ a_keep := by
    have hd := spec.hDistinct i
    rcases hLinPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd.1
    · exact hd.1.symm
  have hd_free_b : a_free ≠ spec.b i := by
    have hd := spec.hDistinct i
    rcases hLinPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd.2.1
    · exact hd.2.2.2.1
  have hd_free_c : a_free ≠ spec.c i := by
    have hd := spec.hDistinct i
    rcases hLinPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd.2.2.1
    · exact hd.2.2.2.2.1
  have hd_keep_b : a_keep ≠ spec.b i := by
    have hd := spec.hDistinct i
    rcases hLinPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd.2.2.2.1
    · exact hd.2.1
  have hd_keep_c : a_keep ≠ spec.c i := by
    have hd := spec.hDistinct i
    rcases hLinPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd.2.2.2.2.1
    · exact hd.2.2.1
  have hd_bc : spec.b i ≠ spec.c i := (spec.hDistinct i).2.2.2.2.2
  have hφ_fix : ∀ (β γ : ZMod 2) (p : BoolPoly m), p.SupportedOn V₁ → φ β γ p = p := by
    intro β γ p hp
    dsimp only [φ, RingHom.coe_comp, Function.comp_apply]
    rw [BoolPoly.substVar_eq_self_of_supportedOn hc _ hp,
        BoolPoly.substVar_eq_self_of_supportedOn hb _ hp,
        BoolPoly.substVar_eq_self_of_supportedOn haFree _ hp]
  have hφ_kill : ∀ β γ : ZMod 2, φ β γ (pinPoly spec.toPrinter y i) = 0 := by
    intro β γ
    have hpin_eq : pinPoly spec.toPrinter y i =
        BoolPoly.var a_free + BoolPoly.var a_keep +
          BoolPoly.var (spec.b i) * BoolPoly.var (spec.c i) + BoolPoly.const c₀ := by
      rw [pinPoly_goldreich4_eq]
      apply BoolPoly.ext_eval; intro z
      rcases hLinPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [goldreich4PinPoly, c₀]
      · simp only [goldreich4PinPoly, c₀, BoolPoly.eval_add, BoolPoly.eval_var, BoolPoly.eval_mul,
          BoolPoly.eval_const]; ring
    rw [hpin_eq]
    apply BoolPoly.ext_eval
    intro x
    dsimp only [φ, RingHom.coe_comp, Function.comp_apply]
    simp only [BoolPoly.eval_substVar, BoolPoly.eval_zero, BoolPoly.eval_add,
      BoolPoly.eval_var, BoolPoly.eval_mul, BoolPoly.eval_const, L,
      Function.update_self, Function.update_of_ne hd_free_c, Function.update_of_ne hd_free_b,
      Function.update_of_ne hd_free_keep.symm, Function.update_of_ne hd_keep_c,
      Function.update_of_ne hd_keep_b, Function.update_of_ne hd_bc]
    set q := x a_keep + c₀ + β * γ
    calc q + x a_keep + β * γ + c₀ = q + q := by dsimp [q]; ring
      _ = 0 := f2_add_self q
  have hφ_var_free : ∀ β γ : ZMod 2, φ β γ (BoolPoly.var a_free) = L + BoolPoly.const (β * γ) := by
    intro β γ
    apply BoolPoly.ext_eval; intro x
    dsimp only [φ, RingHom.coe_comp, Function.comp_apply]
    simp only [BoolPoly.eval_substVar, BoolPoly.eval_var, BoolPoly.eval_add, BoolPoly.eval_const,
      L, Function.update_self, Function.update_of_ne hd_free_c, Function.update_of_ne hd_free_b]
  have hφ_var_b : ∀ β γ : ZMod 2, φ β γ (BoolPoly.var (spec.b i)) = BoolPoly.const β := by
    intro β γ
    apply BoolPoly.ext_eval; intro x
    dsimp only [φ, RingHom.coe_comp, Function.comp_apply]
    simp only [BoolPoly.eval_substVar, BoolPoly.eval_var, BoolPoly.eval_const,
      Function.update_self, Function.update_of_ne hd_bc]
  have hφ_var_c : ∀ β γ : ZMod 2, φ β γ (BoolPoly.var (spec.c i)) = BoolPoly.const γ := by
    intro β γ
    apply BoolPoly.ext_eval; intro x
    dsimp only [φ, RingHom.coe_comp, Function.comp_apply]
    simp only [BoolPoly.eval_substVar, BoolPoly.eval_var, BoolPoly.eval_const, Function.update_self]
  have hL_deg : L.deg ≤ 1 :=
    le_trans (BoolPoly.deg_add_le _ _) (by simp)
  have hL_sq : L * L = L := BoolPoly.mul_self L
  have hL_kill : L * (L + 1) = 0 := by
    rw [mul_add, hL_sq, mul_one, BoolPoly.add_self]
  { toLinearMap := ψ
    hFix := fun p hp => by
      have hπp : π p = p := substConstOutside_fix _ _ (BoolPoly.supportedOn_mono Finset.subset_union_left hp)
      change φ 0 0 (π p) + L * (φ 0 0 (π p) + φ 1 0 (π p) + φ 0 1 (π p) + φ 1 1 (π p)) = p
      rw [hπp, hφ_fix 0 0 p hp, hφ_fix 1 0 p hp, hφ_fix 0 1 p hp, hφ_fix 1 1 p hp]
      have h4 : p + p + p + p = 0 := by
        calc p + p + p + p = (p + p) + (p + p) := by ring
          _ = 0 := by simp [BoolPoly.add_self]
      rw [h4, mul_zero, add_zero]
    hDrop := fun S hNotV1 => by
      change (φ 0 0 (π (BoolPoly.monomial S)) +
        L * (φ 0 0 (π (BoolPoly.monomial S)) + φ 1 0 (π (BoolPoly.monomial S)) +
             φ 0 1 (π (BoolPoly.monomial S)) + φ 1 1 (π (BoolPoly.monomial S)))).deg < S.card
      by_cases hSub : S ⊆ V₁ ∪ {a_free, spec.b i, spec.c i}
      · have hπS : π (BoolPoly.monomial S) = BoolPoly.monomial S := by
          dsimp only [π]; rw [substConstOutside_zero_monomial]; simp only [hSub, ↓reduceIte]
        rw [hπS]
        let F : Finset (Fin m) := {a_free, spec.b i, spec.c i}
        let R : Finset (Fin m) := S \ F
        let T : Finset (Fin m) := S ∩ F
        have hRV : R ⊆ V₁ := fun v hv => by
          rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvNotF⟩
          exact (Finset.mem_union.mp (hSub hvS)).resolve_right hvNotF
        have hS_eq : S = R ∪ T := by
          ext v; simp only [R, T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hRT_disj : Disjoint R T := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          exact (Finset.mem_sdiff.mp hv1).2 (Finset.mem_inter.mp hv2).2
        have hcard_eq : R.card + T.card = S.card := by
          rw [← Finset.card_union_of_disjoint hRT_disj, ← hS_eq]
        have hTne : T.Nonempty := by
          by_contra hemp
          have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
          have hSR : S = R := by rw [hS_eq, hTe, Finset.union_empty]
          exact hNotV1 (hSR ▸ hRV)
        have hmon_split : BoolPoly.monomial S = BoolPoly.monomial R * BoolPoly.monomial T := by
          rw [BoolPoly.monomial_mul_monomial, ← hS_eq]
        have hφR : ∀ β γ, φ β γ (BoolPoly.monomial R) = BoolPoly.monomial R := fun β γ =>
          hφ_fix β γ _ (fun A hA => by
            have hAR : A = R := by simpa [BoolPoly.monomial] using hA
            rw [hAR]; exact hRV)
        rw [hmon_split, map_mul, map_mul, map_mul, map_mul, hφR, hφR, hφR, hφR]
        have hfactor :
            BoolPoly.monomial R * φ 0 0 (BoolPoly.monomial T) +
              L * (BoolPoly.monomial R * φ 0 0 (BoolPoly.monomial T) +
                   BoolPoly.monomial R * φ 1 0 (BoolPoly.monomial T) +
                   BoolPoly.monomial R * φ 0 1 (BoolPoly.monomial T) +
                   BoolPoly.monomial R * φ 1 1 (BoolPoly.monomial T)) =
            BoolPoly.monomial R *
              (φ 0 0 (BoolPoly.monomial T) +
                L * (φ 0 0 (BoolPoly.monomial T) + φ 1 0 (BoolPoly.monomial T) +
                     φ 0 1 (BoolPoly.monomial T) + φ 1 1 (BoolPoly.monomial T))) := by ring
        rw [hfactor]
        -- Case split on the 7 nonempty subsets `T ⊆ {a_free, b, c}`.
        have hTdrop : (φ 0 0 (BoolPoly.monomial T) +
            L * (φ 0 0 (BoolPoly.monomial T) + φ 1 0 (BoolPoly.monomial T) +
                 φ 0 1 (BoolPoly.monomial T) + φ 1 1 (BoolPoly.monomial T))).deg < T.card := by
          have hTF : T ⊆ F := Finset.inter_subset_right
          by_cases h1 : a_free ∈ T <;> by_cases h2 : spec.b i ∈ T <;> by_cases h3 : spec.c i ∈ T
          · -- T = {a_free, b, c}
            have hTeq : T = {a_free, spec.b i, spec.c i} := by
              ext v; constructor
              · exact fun hv => hTF hv
              · intro hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> assumption
            have hTcard : T.card = 3 := by
              rw [hTeq, Finset.card_insert_of_notMem (by simp [hd_free_b, hd_free_c]),
                Finset.card_pair hd_bc]
            have hmT : BoolPoly.monomial T =
                BoolPoly.var a_free * BoolPoly.var (spec.b i) * BoolPoly.var (spec.c i) := by
              rw [hTeq]; unfold BoolPoly.var
              rw [BoolPoly.monomial_mul_monomial, BoolPoly.monomial_mul_monomial]
              congr 1; ext v; simp
            rw [hmT]
            simp only [map_mul, hφ_var_free, hφ_var_b, hφ_var_c, mul_zero, mul_one,
              boolPoly_const_zero, boolPoly_const_one, add_zero, zero_add, hL_kill,
              BoolPoly.deg_zero]
            omega
          · -- T = {a_free, b}
            have hTeq : T = {a_free, spec.b i} := by
              ext v; constructor
              · intro hv; have hvf := hTF hv
                simp only [F, Finset.mem_insert, Finset.mem_singleton] at hvf ⊢
                rcases hvf with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact (h3 hv).elim
              · intro hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl <;> assumption
            have hTcard : T.card = 2 := by rw [hTeq, Finset.card_pair hd_free_b]
            have hmT : BoolPoly.monomial T = BoolPoly.var a_free * BoolPoly.var (spec.b i) := by
              rw [hTeq]; unfold BoolPoly.var; rw [BoolPoly.monomial_mul_monomial]; congr 1
            rw [hmT]
            simp only [map_mul, hφ_var_free, hφ_var_b, mul_zero, mul_one,
              boolPoly_const_zero, boolPoly_const_one, add_zero, zero_add]
            have hsum1 : L + (L + 1) = 1 := by
              calc L + (L + 1) = (L + L) + 1 := by ring
                _ = 1 := by rw [BoolPoly.add_self, zero_add]
            rw [hsum1, mul_one]; omega
          · -- T = {a_free, c}
            have hTeq : T = {a_free, spec.c i} := by
              ext v; constructor
              · intro hv; have hvf := hTF hv
                simp only [F, Finset.mem_insert, Finset.mem_singleton] at hvf ⊢
                rcases hvf with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact (h2 hv).elim
                · exact Or.inr rfl
              · intro hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl <;> assumption
            have hTcard : T.card = 2 := by rw [hTeq, Finset.card_pair hd_free_c]
            have hmT : BoolPoly.monomial T = BoolPoly.var a_free * BoolPoly.var (spec.c i) := by
              rw [hTeq]; unfold BoolPoly.var; rw [BoolPoly.monomial_mul_monomial]; congr 1
            rw [hmT]
            simp only [map_mul, hφ_var_free, hφ_var_c, mul_zero, mul_one,
              boolPoly_const_zero, boolPoly_const_one, add_zero, zero_add]
            have hsum1 : L + (L + 1) = 1 := by
              calc L + (L + 1) = (L + L) + 1 := by ring
                _ = 1 := by rw [BoolPoly.add_self, zero_add]
            rw [hsum1, mul_one]; omega
          · -- T = {a_free}
            have hTeq : T = {a_free} := by
              ext v; constructor
              · intro hv; have hvf := hTF hv
                simp only [F, Finset.mem_insert, Finset.mem_singleton] at hvf ⊢
                rcases hvf with rfl | rfl | rfl
                · rfl
                · exact (h2 hv).elim
                · exact (h3 hv).elim
              · intro hv; rw [Finset.mem_singleton.mp hv]; exact h1
            have hTcard : T.card = 1 := by rw [hTeq, Finset.card_singleton]
            have hmT : BoolPoly.monomial T = BoolPoly.var a_free := by rw [hTeq]; rfl
            rw [hmT]
            simp only [hφ_var_free, mul_zero, mul_one, boolPoly_const_zero,
              boolPoly_const_one, add_zero]
            have hsum1 : L + L + L + (L + 1) = 1 := by
              calc L + L + L + (L + 1) = (L + L) + (L + L) + 1 := by ring
                _ = 1 := by simp [BoolPoly.add_self]
            rw [hsum1, mul_one, BoolPoly.add_self, BoolPoly.deg_zero]; omega
          · -- T = {b, c}
            have hTeq : T = {spec.b i, spec.c i} := by
              ext v; constructor
              · intro hv; have hvf := hTF hv
                simp only [F, Finset.mem_insert, Finset.mem_singleton] at hvf ⊢
                rcases hvf with rfl | rfl | rfl
                · exact (h1 hv).elim
                · exact Or.inl rfl
                · exact Or.inr rfl
              · intro hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl <;> assumption
            have hTcard : T.card = 2 := by rw [hTeq, Finset.card_pair hd_bc]
            have hmT : BoolPoly.monomial T = BoolPoly.var (spec.b i) * BoolPoly.var (spec.c i) := by
              rw [hTeq]; unfold BoolPoly.var; rw [BoolPoly.monomial_mul_monomial]; congr 1
            rw [hmT]
            simp only [map_mul, hφ_var_b, hφ_var_c, mul_zero, mul_one,
              boolPoly_const_zero, boolPoly_const_one, add_zero, zero_add]
            omega
          · -- T = {b}
            have hTeq : T = {spec.b i} := by
              ext v; constructor
              · intro hv; have hvf := hTF hv
                simp only [F, Finset.mem_insert, Finset.mem_singleton] at hvf ⊢
                rcases hvf with rfl | rfl | rfl
                · exact (h1 hv).elim
                · rfl
                · exact (h3 hv).elim
              · intro hv; rw [Finset.mem_singleton.mp hv]; exact h2
            have hTcard : T.card = 1 := by rw [hTeq, Finset.card_singleton]
            have hmT : BoolPoly.monomial T = BoolPoly.var (spec.b i) := by rw [hTeq]; rfl
            rw [hmT]
            simp only [hφ_var_b, boolPoly_const_zero, boolPoly_const_one, zero_add, add_zero,
              BoolPoly.add_self, mul_zero, BoolPoly.deg_zero]
            omega
          · -- T = {c}
            have hTeq : T = {spec.c i} := by
              ext v; constructor
              · intro hv; have hvf := hTF hv
                simp only [F, Finset.mem_insert, Finset.mem_singleton] at hvf ⊢
                rcases hvf with rfl | rfl | rfl
                · exact (h1 hv).elim
                · exact (h2 hv).elim
                · rfl
              · intro hv; rw [Finset.mem_singleton.mp hv]; exact h3
            have hTcard : T.card = 1 := by rw [hTeq, Finset.card_singleton]
            have hmT : BoolPoly.monomial T = BoolPoly.var (spec.c i) := by rw [hTeq]; rfl
            rw [hmT]
            simp only [hφ_var_c, boolPoly_const_zero, boolPoly_const_one, zero_add, add_zero,
              BoolPoly.add_self, mul_zero, BoolPoly.deg_zero]
            omega
          · -- Impossible: T = ∅ contradicts T.Nonempty
            exfalso
            obtain ⟨v, hv⟩ := hTne
            have hvf := hTF hv
            simp only [F, Finset.mem_insert, Finset.mem_singleton] at hvf
            rcases hvf with rfl | rfl | rfl
            · exact h1 hv
            · exact h2 hv
            · exact h3 hv
        have hmul := BoolPoly.deg_mul_le (BoolPoly.monomial R)
          (φ 0 0 (BoolPoly.monomial T) +
            L * (φ 0 0 (BoolPoly.monomial T) + φ 1 0 (BoolPoly.monomial T) +
                 φ 0 1 (BoolPoly.monomial T) + φ 1 1 (BoolPoly.monomial T)))
        rw [BoolPoly.deg_monomial] at hmul
        omega
      · have hπS : π (BoolPoly.monomial S) = 0 := by
          dsimp only [π]; rw [substConstOutside_zero_monomial]; simp only [hSub, ↓reduceIte]
        rw [hπS, map_zero, map_zero, map_zero, map_zero, add_zero, add_zero, add_zero, mul_zero,
          add_zero, BoolPoly.deg_zero]
        have hSne : S.Nonempty := by
          by_contra hemp
          exact hNotV1 (Finset.not_nonempty_iff_eq_empty.mp hemp ▸ Finset.empty_subset V₁)
        exact Finset.card_pos.mpr hSne
    hIdeal := fun h hh => by
      have hπh : π h ∈ pinIdeal spec y (insert i U₁) := by
        refine Submodule.span_induction
          (p := fun p _ => π p ∈ pinIdeal spec y (insert i U₁)) ?_ ?_ ?_ ?_ hh
        · rintro _ ⟨j, hj, rfl⟩
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hj
          rcases hj with hji | hj1
          · subst hji
            have hiSupp : (pinPoly spec.toPrinter y j).SupportedOn
                (V₁ ∪ {a_free, spec.b j, spec.c j}) := by
              refine BoolPoly.supportedOn_mono (fun v hv => ?_) (pinPoly_goldreich4_supportedOn spec y j)
              simp only [Goldreich4Spec.vars, Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hLinPair with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases hv with rfl | rfl | rfl | rfl
                · exact Finset.mem_union_right _ (by simp [h1])
                · exact Finset.mem_union_left _ (h2 ▸ haKeep)
                · exact Finset.mem_union_right _ (by simp)
                · exact Finset.mem_union_right _ (by simp)
              · rcases hv with rfl | rfl | rfl | rfl
                · exact Finset.mem_union_left _ (h2 ▸ haKeep)
                · exact Finset.mem_union_right _ (by simp [h1])
                · exact Finset.mem_union_right _ (by simp)
                · exact Finset.mem_union_right _ (by simp)
            rw [substConstOutside_fix _ _ hiSupp]
            exact Ideal.subset_span ⟨j, by simp, rfl⟩
          · have hjSupp : (pinPoly spec.toPrinter y j).SupportedOn
                (V₁ ∪ {a_free, spec.b i, spec.c i}) :=
              BoolPoly.supportedOn_mono
                (((Finset.subset_biUnion_of_mem spec.vars hj1).trans hU1V).trans Finset.subset_union_left)
                (pinPoly_goldreich4_supportedOn spec y j)
            rw [substConstOutside_fix _ _ hjSupp]
            exact Ideal.subset_span ⟨j, Finset.mem_insert_of_mem hj1, rfl⟩
        · rw [map_zero]; exact Ideal.zero_mem _
        · intro a b _ _ ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb
        · intro c a _ ha; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha
      have hφ_mem : ∀ β γ : ZMod 2, φ β γ (π h) ∈ pinIdeal spec y U₁ := fun β γ => by
        refine Submodule.span_induction
          (p := fun p _ => φ β γ p ∈ pinIdeal spec y U₁) ?_ ?_ ?_ ?_ hπh
        · rintro _ ⟨j, hj, rfl⟩
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hj
          rcases hj with rfl | hj1
          · rw [hφ_kill β γ]; exact Ideal.zero_mem _
          · have hjV : (pinPoly spec.toPrinter y j).SupportedOn V₁ :=
              BoolPoly.supportedOn_mono ((Finset.subset_biUnion_of_mem spec.vars hj1).trans hU1V)
                (pinPoly_goldreich4_supportedOn spec y j)
            rw [hφ_fix β γ _ hjV]
            exact Ideal.subset_span ⟨j, hj1, rfl⟩
        · rw [map_zero]; exact Ideal.zero_mem _
        · intro a b _ _ ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb
        · intro c a _ ha; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha
      change φ 0 0 (π h) + L * (φ 0 0 (π h) + φ 1 0 (π h) + φ 0 1 (π h) + φ 1 1 (π h)) ∈
        pinIdeal spec y U₁
      exact Ideal.add_mem _ (hφ_mem 0 0)
        (Ideal.mul_mem_left _ L (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
          (hφ_mem 0 0) (hφ_mem 1 0)) (hφ_mem 0 1)) (hφ_mem 1 1))) }

/-- **Unified 3-Unique-Variable `StrictDegDrop` (`strictDegDrop_of_three_unique`):**
ANY pin `i` with `≥ 3` variables outside `V₁` (covering ALL FOUR 3-subsets of `{a₁, a₂, b, c}`)
admits a `StrictDegDrop spec y U₁ (insert i U₁) V₁`! -/
noncomputable def strictDegDrop_of_three_unique {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (U₁ : Finset (Fin N)) (i : Fin N)
    (V₁ : Finset (Fin m)) (hU1V : varsUnion spec U₁ ⊆ V₁)
    (h3 : 3 ≤ (spec.vars i \ V₁).card) :
    StrictDegDrop spec y U₁ (insert i U₁) V₁ := by
  classical
  have hcard4 : (spec.vars i).card = 4 := spec.card_vars i
  have hinter_le : (spec.vars i ∩ V₁).card ≤ 1 := by
    have hsplit := Finset.card_sdiff_add_card_inter (spec.vars i) V₁
    omega
  by_cases ha1 : spec.a₁ i ∉ V₁
  · by_cases ha2 : spec.a₂ i ∉ V₁
    · have hbc : spec.b i ∉ V₁ ∨ spec.c i ∉ V₁ := by
        by_contra hboth
        push Not at hboth
        have hsub : ({spec.b i, spec.c i} : Finset (Fin m)) ⊆ spec.vars i ∩ V₁ := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨by simp [Goldreich4Spec.vars], hboth.1⟩
          · exact Finset.mem_inter.mpr ⟨by simp [Goldreich4Spec.vars], hboth.2⟩
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair (spec.hDistinct i).2.2.2.2.2] at h2
        omega
      exact strictDegDrop_three_unique_const spec y U₁ i V₁ hU1V ha1 ha2 hbc
    · push Not at ha2
      have hb : spec.b i ∉ V₁ := fun hbIn => by
        have hsub : ({spec.a₂ i, spec.b i} : Finset (Fin m)) ⊆ spec.vars i ∩ V₁ := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨by simp [Goldreich4Spec.vars], ha2⟩
          · exact Finset.mem_inter.mpr ⟨by simp [Goldreich4Spec.vars], hbIn⟩
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair (spec.hDistinct i).2.2.2.1] at h2
        omega
      have hc : spec.c i ∉ V₁ := fun hcIn => by
        have hsub : ({spec.a₂ i, spec.c i} : Finset (Fin m)) ⊆ spec.vars i ∩ V₁ := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨by simp [Goldreich4Spec.vars], ha2⟩
          · exact Finset.mem_inter.mpr ⟨by simp [Goldreich4Spec.vars], hcIn⟩
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair (spec.hDistinct i).2.2.2.2.1] at h2
        omega
      exact strictDegDrop_three_unique_fourPoint spec y U₁ i V₁ hU1V (spec.a₁ i) (spec.a₂ i)
        (Or.inl ⟨rfl, rfl⟩) ha1 ha2 hb hc
  · push Not at ha1
    have ha2 : spec.a₂ i ∉ V₁ := fun ha2In => by
      have hsub : ({spec.a₁ i, spec.a₂ i} : Finset (Fin m)) ⊆ spec.vars i ∩ V₁ := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨by simp [Goldreich4Spec.vars], ha1⟩
        · exact Finset.mem_inter.mpr ⟨by simp [Goldreich4Spec.vars], ha2In⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair (spec.hDistinct i).1] at h2
      omega
    have hb : spec.b i ∉ V₁ := fun hbIn => by
      have hsub : ({spec.a₁ i, spec.b i} : Finset (Fin m)) ⊆ spec.vars i ∩ V₁ := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨by simp [Goldreich4Spec.vars], ha1⟩
        · exact Finset.mem_inter.mpr ⟨by simp [Goldreich4Spec.vars], hbIn⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair (spec.hDistinct i).2.1] at h2
      omega
    have hc : spec.c i ∉ V₁ := fun hcIn => by
      have hsub : ({spec.a₁ i, spec.c i} : Finset (Fin m)) ⊆ spec.vars i ∩ V₁ := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨by simp [Goldreich4Spec.vars], ha1⟩
        · exact Finset.mem_inter.mpr ⟨by simp [Goldreich4Spec.vars], hcIn⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair (spec.hDistinct i).2.2.1] at h2
      omega
    exact strictDegDrop_three_unique_fourPoint spec y U₁ i V₁ hU1V (spec.a₂ i) (spec.a₁ i)
      (Or.inr ⟨rfl, rfl⟩) ha2 ha1 hb hc

/-- **Block 4 (`strictDegDrop_quad_pair_threePoint`):**
The exact `L² = L` 3-point sum identity `Ψ(h) := φ₁(π h) + φ₂(π h) + φ₃(π h)`
(`φ₁: (1, L), φ₂: (L, 1), φ₃: (L, L)`, `L = x_{a₁} + x_{a₂} + c₀`) peeling ANY pin `i` whose
quadratic pair `{b i, c i}` lies outside `V₁` while `a₁ i, a₂ i ∈ V₁`! -/
def strictDegDrop_quad_pair_threePoint {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (U₁ : Finset (Fin N)) (i : Fin N)
    (V₁ : Finset (Fin m)) (hU1V : varsUnion spec U₁ ⊆ V₁)
    (ha1 : spec.a₁ i ∈ V₁) (ha2 : spec.a₂ i ∈ V₁)
    (hb : spec.b i ∉ V₁) (hc : spec.c i ∉ V₁) :
    StrictDegDrop spec y U₁ (insert i U₁) V₁ :=
  let c₀ : ZMod 2 := spec.constBit i + y i
  let L : BoolPoly m := BoolPoly.var (spec.a₁ i) + BoolPoly.var (spec.a₂ i) + BoolPoly.const c₀
  let π : BoolPoly m →+* BoolPoly m :=
    substConstOutside (V₁ ∪ {spec.b i, spec.c i}) (fun _ => 0)
  let φ₁ : BoolPoly m →+* BoolPoly m :=
    (BoolPoly.substVar (spec.b i) 1).comp (BoolPoly.substVar (spec.c i) L)
  let φ₂ : BoolPoly m →+* BoolPoly m :=
    (BoolPoly.substVar (spec.b i) L).comp (BoolPoly.substVar (spec.c i) 1)
  let φ₃ : BoolPoly m →+* BoolPoly m :=
    (BoolPoly.substVar (spec.b i) L).comp (BoolPoly.substVar (spec.c i) L)
  let ψ : BoolPoly m →ₗ[ZMod 2] BoolPoly m :=
    (ringHomToLinearMap φ₁ + ringHomToLinearMap φ₂ + ringHomToLinearMap φ₃).comp
      (ringHomToLinearMap π)
  have hd := spec.hDistinct i
  have hL_deg : L.deg ≤ 1 :=
    le_trans (BoolPoly.deg_add_le _ _) (max_le (le_trans (BoolPoly.deg_add_le _ _) (by simp)) (by simp))
  have hL_sq : L * L = L := BoolPoly.mul_self L
  have hφ_fix : ∀ (φk : BoolPoly m →+* BoolPoly m),
      (φk = φ₁ ∨ φk = φ₂ ∨ φk = φ₃) → ∀ p : BoolPoly m, p.SupportedOn V₁ → φk p = p := by
    intro φk hk p hp
    rcases hk with rfl | rfl | rfl <;>
    · dsimp only [φ₁, φ₂, φ₃, RingHom.coe_comp, Function.comp_apply]
      rw [BoolPoly.substVar_eq_self_of_supportedOn hc _ hp,
          BoolPoly.substVar_eq_self_of_supportedOn hb _ hp]
  have hφ1_kill : φ₁ (pinPoly spec.toPrinter y i) = 0 := by
    rw [pinPoly_goldreich4_eq]; apply BoolPoly.ext_eval; intro x
    dsimp only [φ₁, RingHom.coe_comp, Function.comp_apply]
    simp only [BoolPoly.eval_substVar, BoolPoly.eval_zero, goldreich4PinPoly, BoolPoly.eval_add,
      BoolPoly.eval_var, BoolPoly.eval_mul, BoolPoly.eval_const, BoolPoly.eval_one, L, c₀,
      Function.update_self, Function.update_of_ne hd.2.1, Function.update_of_ne hd.2.2.1,
      Function.update_of_ne hd.2.2.2.1, Function.update_of_ne hd.2.2.2.2.1,
      Function.update_of_ne hd.2.2.2.2.2, one_mul]
    set q := x (spec.a₁ i) + x (spec.a₂ i) + (spec.constBit i + y i)
    calc x (spec.a₁ i) + x (spec.a₂ i) + q + (spec.constBit i + y i)
        = q + q := by dsimp [q]; ring
      _ = 0 := f2_add_self q
  have hφ2_kill : φ₂ (pinPoly spec.toPrinter y i) = 0 := by
    rw [pinPoly_goldreich4_eq]; apply BoolPoly.ext_eval; intro x
    dsimp only [φ₂, RingHom.coe_comp, Function.comp_apply]
    simp only [BoolPoly.eval_substVar, BoolPoly.eval_zero, goldreich4PinPoly, BoolPoly.eval_add,
      BoolPoly.eval_var, BoolPoly.eval_mul, BoolPoly.eval_const, BoolPoly.eval_one, L, c₀,
      Function.update_self, Function.update_of_ne hd.2.1, Function.update_of_ne hd.2.2.1,
      Function.update_of_ne hd.2.2.2.1, Function.update_of_ne hd.2.2.2.2.1,
      Function.update_of_ne hd.2.2.2.2.2, mul_one]
    set q := x (spec.a₁ i) + x (spec.a₂ i) + (spec.constBit i + y i)
    calc x (spec.a₁ i) + x (spec.a₂ i) + q + (spec.constBit i + y i)
        = q + q := by dsimp [q]; ring
      _ = 0 := f2_add_self q
  have hφ3_kill : φ₃ (pinPoly spec.toPrinter y i) = 0 := by
    rw [pinPoly_goldreich4_eq]; apply BoolPoly.ext_eval; intro x
    dsimp only [φ₃, RingHom.coe_comp, Function.comp_apply]
    simp only [BoolPoly.eval_substVar, BoolPoly.eval_zero, goldreich4PinPoly, BoolPoly.eval_add,
      BoolPoly.eval_var, BoolPoly.eval_mul, BoolPoly.eval_const, L, c₀,
      Function.update_self, Function.update_of_ne hd.2.1, Function.update_of_ne hd.2.2.1,
      Function.update_of_ne hd.2.2.2.1, Function.update_of_ne hd.2.2.2.2.1,
      Function.update_of_ne hd.2.2.2.2.2]
    set q := x (spec.a₁ i) + x (spec.a₂ i) + (spec.constBit i + y i)
    have hqq : q * q = q := f2_mul_self q
    rw [hqq]
    calc x (spec.a₁ i) + x (spec.a₂ i) + q + (spec.constBit i + y i)
        = q + q := by dsimp [q]; ring
      _ = 0 := f2_add_self q
  have hφ1_b : φ₁ (BoolPoly.var (spec.b i)) = 1 := by
    apply BoolPoly.ext_eval; intro x
    dsimp only [φ₁, RingHom.coe_comp, Function.comp_apply]
    simp [BoolPoly.eval_substVar, Function.update_of_ne hd.2.2.2.2.2]
  have hφ1_c : φ₁ (BoolPoly.var (spec.c i)) = L := by
    apply BoolPoly.ext_eval; intro x
    dsimp only [φ₁, RingHom.coe_comp, Function.comp_apply]
    simp [BoolPoly.eval_substVar, L, Function.update_of_ne hd.2.1, Function.update_of_ne hd.2.2.2.1]
  have hφ2_b : φ₂ (BoolPoly.var (spec.b i)) = L := by
    apply BoolPoly.ext_eval; intro x
    dsimp only [φ₂, RingHom.coe_comp, Function.comp_apply]
    simp [BoolPoly.eval_substVar, L, Function.update_of_ne hd.2.2.2.2.2]
  have hφ2_c : φ₂ (BoolPoly.var (spec.c i)) = 1 := by
    apply BoolPoly.ext_eval; intro x
    dsimp only [φ₂, RingHom.coe_comp, Function.comp_apply]
    simp
  have hφ3_b : φ₃ (BoolPoly.var (spec.b i)) = L := by
    apply BoolPoly.ext_eval; intro x
    dsimp only [φ₃, RingHom.coe_comp, Function.comp_apply]
    simp [BoolPoly.eval_substVar, L, Function.update_of_ne hd.2.2.2.2.2]
  have hφ3_c : φ₃ (BoolPoly.var (spec.c i)) = L := by
    apply BoolPoly.ext_eval; intro x
    dsimp only [φ₃, RingHom.coe_comp, Function.comp_apply]
    simp [BoolPoly.eval_substVar, L, Function.update_of_ne hd.2.1, Function.update_of_ne hd.2.2.2.1]
  { toLinearMap := ψ
    hFix := fun p hp => by
      have hπp : π p = p := substConstOutside_fix _ _ (BoolPoly.supportedOn_mono Finset.subset_union_left hp)
      change φ₁ (π p) + φ₂ (π p) + φ₃ (π p) = p
      rw [hπp, hφ_fix φ₁ (Or.inl rfl) p hp, hφ_fix φ₂ (Or.inr (Or.inl rfl)) p hp,
          hφ_fix φ₃ (Or.inr (Or.inr rfl)) p hp, BoolPoly.add_self, zero_add]
    hDrop := fun S hNotV1 => by
      change (φ₁ (π (BoolPoly.monomial S)) + φ₂ (π (BoolPoly.monomial S)) +
              φ₃ (π (BoolPoly.monomial S))).deg < S.card
      by_cases hSub : S ⊆ V₁ ∪ {spec.b i, spec.c i}
      · have hπS : π (BoolPoly.monomial S) = BoolPoly.monomial S := by
          dsimp only [π]; rw [substConstOutside_zero_monomial]; simp only [hSub, ↓reduceIte]
        rw [hπS]
        let F : Finset (Fin m) := {spec.b i, spec.c i}
        let R : Finset (Fin m) := S \ F
        let T : Finset (Fin m) := S ∩ F
        have hRV : R ⊆ V₁ := fun v hv => by
          rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvNotF⟩
          exact (Finset.mem_union.mp (hSub hvS)).resolve_right hvNotF
        have hS_eq : S = R ∪ T := by
          ext v; simp only [R, T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hRT_disj : Disjoint R T := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          exact (Finset.mem_sdiff.mp hv1).2 (Finset.mem_inter.mp hv2).2
        have hcard_eq : R.card + T.card = S.card := by
          rw [← Finset.card_union_of_disjoint hRT_disj, ← hS_eq]
        have hTne : T.Nonempty := by
          by_contra hemp
          have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
          have hSR : S = R := by rw [hS_eq, hTe, Finset.union_empty]
          exact hNotV1 (hSR ▸ hRV)
        have hmon_split : BoolPoly.monomial S = BoolPoly.monomial R * BoolPoly.monomial T := by
          rw [BoolPoly.monomial_mul_monomial, ← hS_eq]
        have hRsupp : (BoolPoly.monomial R).SupportedOn V₁ := fun A hA => by
          have hAR : A = R := by simpa [BoolPoly.monomial] using hA
          rw [hAR]; exact hRV
        rw [hmon_split, map_mul, map_mul, map_mul,
            hφ_fix φ₁ (Or.inl rfl) _ hRsupp, hφ_fix φ₂ (Or.inr (Or.inl rfl)) _ hRsupp,
            hφ_fix φ₃ (Or.inr (Or.inr rfl)) _ hRsupp]
        have hfac : BoolPoly.monomial R * φ₁ (BoolPoly.monomial T) +
            BoolPoly.monomial R * φ₂ (BoolPoly.monomial T) +
            BoolPoly.monomial R * φ₃ (BoolPoly.monomial T) =
            BoolPoly.monomial R * (φ₁ (BoolPoly.monomial T) + φ₂ (BoolPoly.monomial T) +
              φ₃ (BoolPoly.monomial T)) := by ring
        rw [hfac]
        have hTdrop : (φ₁ (BoolPoly.monomial T) + φ₂ (BoolPoly.monomial T) +
            φ₃ (BoolPoly.monomial T)).deg < T.card := by
          have hTF : T ⊆ F := Finset.inter_subset_right
          by_cases h1 : spec.b i ∈ T <;> by_cases h2 : spec.c i ∈ T
          · have hTeq : T = {spec.b i, spec.c i} := by
              ext v; constructor
              · exact fun hv => hTF hv
              · intro hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl <;> assumption
            have hTcard : T.card = 2 := by rw [hTeq, Finset.card_pair hd.2.2.2.2.2]
            have hmT : BoolPoly.monomial T = BoolPoly.var (spec.b i) * BoolPoly.var (spec.c i) := by
              rw [hTeq]; unfold BoolPoly.var; rw [BoolPoly.monomial_mul_monomial]; congr 1
            rw [hmT, map_mul, map_mul, map_mul, hφ1_b, hφ1_c, hφ2_b, hφ2_c, hφ3_b, hφ3_c,
              one_mul, mul_one, hL_sq, BoolPoly.add_self, zero_add]
            omega
          · have hTeq : T = {spec.b i} := by
              ext v; constructor
              · intro hv; have hvf := hTF hv
                simp only [F, Finset.mem_insert, Finset.mem_singleton] at hvf ⊢
                rcases hvf with rfl | rfl
                · rfl
                · exact (h2 hv).elim
              · intro hv; rw [Finset.mem_singleton.mp hv]; exact h1
            have hTcard : T.card = 1 := by rw [hTeq, Finset.card_singleton]
            have hmT : BoolPoly.monomial T = BoolPoly.var (spec.b i) := by rw [hTeq]; rfl
            rw [hmT, hφ1_b, hφ2_b, hφ3_b]
            have h1L : (1 : BoolPoly m) + L + L = 1 := by
              calc (1 : BoolPoly m) + L + L = 1 + (L + L) := by ring
                _ = 1 := by rw [BoolPoly.add_self, add_zero]
            rw [h1L, BoolPoly.deg_one]; omega
          · have hTeq : T = {spec.c i} := by
              ext v; constructor
              · intro hv; have hvf := hTF hv
                simp only [F, Finset.mem_insert, Finset.mem_singleton] at hvf ⊢
                rcases hvf with rfl | rfl
                · exact (h1 hv).elim
                · rfl
              · intro hv; rw [Finset.mem_singleton.mp hv]; exact h2
            have hTcard : T.card = 1 := by rw [hTeq, Finset.card_singleton]
            have hmT : BoolPoly.monomial T = BoolPoly.var (spec.c i) := by rw [hTeq]; rfl
            rw [hmT, hφ1_c, hφ2_c, hφ3_c]
            have h1L : L + 1 + L = 1 := by
              calc L + 1 + L = 1 + (L + L) := by ring
                _ = 1 := by rw [BoolPoly.add_self, add_zero]
            rw [h1L, BoolPoly.deg_one]; omega
          · exfalso
            obtain ⟨v, hv⟩ := hTne
            have hvf := hTF hv
            simp only [F, Finset.mem_insert, Finset.mem_singleton] at hvf
            rcases hvf with rfl | rfl
            · exact h1 hv
            · exact h2 hv
        have hmul := BoolPoly.deg_mul_le (BoolPoly.monomial R)
          (φ₁ (BoolPoly.monomial T) + φ₂ (BoolPoly.monomial T) + φ₃ (BoolPoly.monomial T))
        rw [BoolPoly.deg_monomial] at hmul
        omega
      · have hπS : π (BoolPoly.monomial S) = 0 := by
          dsimp only [π]; rw [substConstOutside_zero_monomial]; simp only [hSub, ↓reduceIte]
        rw [hπS, map_zero, map_zero, map_zero, add_zero, add_zero, BoolPoly.deg_zero]
        have hSne : S.Nonempty := by
          by_contra hemp
          exact hNotV1 (Finset.not_nonempty_iff_eq_empty.mp hemp ▸ Finset.empty_subset V₁)
        exact Finset.card_pos.mpr hSne
    hIdeal := fun h hh => by
      have hπh : π h ∈ pinIdeal spec y (insert i U₁) := by
        refine Submodule.span_induction
          (p := fun p _ => π p ∈ pinIdeal spec y (insert i U₁)) ?_ ?_ ?_ ?_ hh
        · rintro _ ⟨j, hj, rfl⟩
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hj
          rcases hj with hji | hj1
          · subst hji
            have hiSupp : (pinPoly spec.toPrinter y j).SupportedOn (V₁ ∪ {spec.b j, spec.c j}) := by
              refine BoolPoly.supportedOn_mono (fun v hv => ?_) (pinPoly_goldreich4_supportedOn spec y j)
              simp only [Goldreich4Spec.vars, Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · exact Finset.mem_union_left _ ha1
              · exact Finset.mem_union_left _ ha2
              · exact Finset.mem_union_right _ (by simp)
              · exact Finset.mem_union_right _ (by simp)
            rw [substConstOutside_fix _ _ hiSupp]
            exact Ideal.subset_span ⟨j, by simp, rfl⟩
          · have hjSupp : (pinPoly spec.toPrinter y j).SupportedOn (V₁ ∪ {spec.b i, spec.c i}) :=
              BoolPoly.supportedOn_mono
                (((Finset.subset_biUnion_of_mem spec.vars hj1).trans hU1V).trans Finset.subset_union_left)
                (pinPoly_goldreich4_supportedOn spec y j)
            rw [substConstOutside_fix _ _ hjSupp]
            exact Ideal.subset_span ⟨j, Finset.mem_insert_of_mem hj1, rfl⟩
        · rw [map_zero]; exact Ideal.zero_mem _
        · intro a b _ _ ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb
        · intro c a _ ha; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha
      have hφ_mem : ∀ (φk : BoolPoly m →+* BoolPoly m),
          (φk = φ₁ ∨ φk = φ₂ ∨ φk = φ₃) → φk (π h) ∈ pinIdeal spec y U₁ := fun φk hk => by
        refine Submodule.span_induction
          (p := fun p _ => φk p ∈ pinIdeal spec y U₁) ?_ ?_ ?_ ?_ hπh
        · rintro _ ⟨j, hj, rfl⟩
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hj
          rcases hj with rfl | hj1
          · rcases hk with rfl | rfl | rfl
            · rw [hφ1_kill]; exact Ideal.zero_mem _
            · rw [hφ2_kill]; exact Ideal.zero_mem _
            · rw [hφ3_kill]; exact Ideal.zero_mem _
          · have hjV : (pinPoly spec.toPrinter y j).SupportedOn V₁ :=
              BoolPoly.supportedOn_mono ((Finset.subset_biUnion_of_mem spec.vars hj1).trans hU1V)
                (pinPoly_goldreich4_supportedOn spec y j)
            rw [hφ_fix φk hk _ hjV]
            exact Ideal.subset_span ⟨j, hj1, rfl⟩
        · rw [map_zero]; exact Ideal.zero_mem _
        · intro a b _ _ ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb
        · intro c a _ ha; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha
      change φ₁ (π h) + φ₂ (π h) + φ₃ (π h) ∈ pinIdeal spec y U₁
      exact Ideal.add_mem _ (Ideal.add_mem _ (hφ_mem φ₁ (Or.inl rfl))
        (hφ_mem φ₂ (Or.inr (Or.inl rfl)))) (hφ_mem φ₃ (Or.inr (Or.inr rfl))) }

/-- **Unified Quadratic-Pair `StrictDegDrop` (`strictDegDrop_of_quad_pair`):**
ANY pin `i` with `{b i, c i}` disjoint from `V₁` admits a `StrictDegDrop spec y U₁ (insert i U₁) V₁`
(via Block 4 when `a₁, a₂ ∈ V₁`, or Blocks 2–3 when `≥ 3` vars lie outside `V₁`)! -/
noncomputable def strictDegDrop_of_quad_pair {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (U₁ : Finset (Fin N)) (i : Fin N)
    (V₁ : Finset (Fin m)) (hU1V : varsUnion spec U₁ ⊆ V₁)
    (hb : spec.b i ∉ V₁) (hc : spec.c i ∉ V₁) :
    StrictDegDrop spec y U₁ (insert i U₁) V₁ := by
  classical
  by_cases ha1 : spec.a₁ i ∈ V₁
  · by_cases ha2 : spec.a₂ i ∈ V₁
    · exact strictDegDrop_quad_pair_threePoint spec y U₁ i V₁ hU1V ha1 ha2 hb hc
    · exact strictDegDrop_three_unique_fourPoint spec y U₁ i V₁ hU1V (spec.a₂ i) (spec.a₁ i)
        (Or.inr ⟨rfl, rfl⟩) ha2 ha1 hb hc
  · by_cases ha2 : spec.a₂ i ∈ V₁
    · exact strictDegDrop_three_unique_fourPoint spec y U₁ i V₁ hU1V (spec.a₁ i) (spec.a₂ i)
        (Or.inl ⟨rfl, rfl⟩) ha1 ha2 hb hc
    · exact strictDegDrop_three_unique_const spec y U₁ i V₁ hU1V ha1 ha2 (Or.inl hb)

/-! ### 3D. Unconditional `|W| ≤ 4` Locality, 2-Layer Disjointness & `5/2`-Peeling Theorem, and Exact `5/2` Phase-Boundary Witness `W_star2` -/

/-- Exact double-counting lower bound with interior incidence `k_in = ∑ i ∈ W, |vars i ∩ V₁|`:
`2 * |N(W) \ V₁| + ∑ i ∈ W, |vars i ∩ V₁| ≤ 4 * |W| + |uniqueVars W \ V₁|`. -/
theorem uniqueVars_sdiff_k_in_lower {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (W : Finset (Fin N)) (V₁ : Finset (Fin m)) :
    2 * (varsUnion spec W \ V₁).card + (∑ i ∈ W, (spec.vars i ∩ V₁).card) ≤
      4 * W.card + (spec.uniqueVars W \ V₁).card := by
  let E : Finset (Fin m) := varsUnion spec W \ V₁
  let U₁ : Finset (Fin m) := spec.uniqueVars W \ V₁
  let U₂ : Finset (Fin m) := E \ U₁
  have hU1_sub : U₁ ⊆ E := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvUniq, hvNot⟩
    have hc1 : (W.filter fun i => v ∈ spec.vars i).card = 1 := (Finset.mem_filter.mp hvUniq).2
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (W.filter fun i => v ∈ spec.vars i).card)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩, hvNot⟩
  have hE_split : U₂.card + U₁.card = E.card := Finset.card_sdiff_add_card_eq_card hU1_sub
  have hInc_eq : (∑ i ∈ W, (spec.vars i \ V₁).card) + (∑ i ∈ W, (spec.vars i ∩ V₁).card) = 4 * W.card := by
    rw [← Finset.sum_add_distrib]
    have heach : ∀ i ∈ W, (spec.vars i \ V₁).card + (spec.vars i ∩ V₁).card = 4 := fun i _ => by
      rw [Finset.card_sdiff_add_card_inter, spec.card_vars i]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  have hDouble : (∑ i ∈ W, (spec.vars i \ V₁).card) =
      ∑ v ∈ E, (W.filter fun i => v ∈ spec.vars i).card := by
    have h1 : ∀ i ∈ W, (spec.vars i \ V₁).card = ∑ v ∈ E, if v ∈ spec.vars i then 1 else 0 := by
      intro i hi
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp only [E, varsUnion, Goldreich4Spec.nbrs, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hvi, hvNot⟩; exact ⟨⟨⟨i, hi, hvi⟩, hvNot⟩, hvi⟩
      · rintro ⟨⟨_, hvNot⟩, hvi⟩; exact ⟨hvi, hvNot⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
  have hDisjU : Disjoint U₁ U₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.mp hv2).2 hv1
  have hE_eq : E = U₁ ∪ U₂ := by
    ext v; simp only [U₂, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hv; by_cases h1 : v ∈ U₁; exact Or.inl h1; exact Or.inr ⟨hv, h1⟩
    · rintro (h1 | ⟨hv, _⟩); exact hU1_sub h1; exact hv
  have hLow : U₁.card + 2 * U₂.card ≤ ∑ v ∈ E, (W.filter fun i => v ∈ spec.vars i).card := by
    rw [hE_eq, Finset.sum_union hDisjU]
    have h1 : U₁.card = ∑ v ∈ U₁, (W.filter fun i => v ∈ spec.vars i).card := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun v hv => ?_
      exact ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2).symm
    have h2 : 2 * U₂.card ≤ ∑ v ∈ U₂, (W.filter fun i => v ∈ spec.vars i).card := by
      calc 2 * U₂.card = ∑ _ ∈ U₂, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ U₂, (W.filter fun i => v ∈ spec.vars i).card := by
          refine Finset.sum_le_sum fun v hv => ?_
          rcases Finset.mem_sdiff.mp hv with ⟨hvE, hvNotU1⟩
          rcases Finset.mem_sdiff.mp hvE with ⟨hvNbr, hvNotV1⟩
          rcases Finset.mem_biUnion.mp hvNbr with ⟨i, hiW, hvi⟩
          have hpos : 1 ≤ (W.filter fun j => v ∈ spec.vars j).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiW, hvi⟩⟩
          have hne1 : (W.filter fun j => v ∈ spec.vars j).card ≠ 1 := by
            intro hEq
            apply hvNotU1
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvNbr, hEq⟩, hvNotV1⟩
          omega
    omega
  dsimp only [E, U₁] at hE_split hDouble hLow
  omega

/-- 3-unique-variable pigeonhole: whenever `2 * W.card < (spec.uniqueVars W \ S).card`, some
pin `i ∈ W` has `≥ 3` variables outside `S ∪ varsUnion spec (W.erase i)`. -/
theorem goldreich4_three_unique_pigeonhole {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (S : Finset (Fin m)) (W : Finset (Fin N))
    (hgt : 2 * W.card < (spec.uniqueVars W \ S).card) :
    ∃ i ∈ W, 3 ≤ (spec.vars i \ (S ∪ varsUnion spec (W.erase i))).card := by
  have hsum : (spec.uniqueVars W \ S).card =
      ∑ i ∈ W, ((spec.uniqueVars W \ S).filter fun v => v ∈ spec.vars i).card := by
    rw [Finset.card_eq_sum_ones]
    have heach : ∀ v ∈ spec.uniqueVars W \ S,
        (1 : ℕ) = ∑ i ∈ W, if v ∈ spec.vars i then 1 else 0 := by
      intro v hv
      have hc1 : (W.filter fun i => v ∈ spec.vars i).card = 1 :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
      rw [← Finset.card_filter, hc1]
    rw [Finset.sum_congr rfl heach, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.card_filter]
  have hex_i : ∃ i ∈ W, 3 ≤ ((spec.uniqueVars W \ S).filter fun v => v ∈ spec.vars i).card := by
    by_contra hall
    push Not at hall
    have hle : (spec.uniqueVars W \ S).card ≤ 2 * W.card := by
      rw [hsum]
      calc (∑ i ∈ W, ((spec.uniqueVars W \ S).filter fun v => v ∈ spec.vars i).card)
          ≤ ∑ _ ∈ W, 2 := Finset.sum_le_sum fun i hi => Nat.le_of_lt_succ (hall i hi)
        _ = 2 * W.card := by simp [mul_comm]
    omega
  obtain ⟨i, hiW, hi3⟩ := hex_i
  have hsub : (spec.uniqueVars W \ S).filter (fun v => v ∈ spec.vars i) ⊆
      spec.vars i \ (S ∪ varsUnion spec (W.erase i)) := by
    intro v hv
    have hvSdiff := (Finset.mem_filter.mp hv).1
    have hvUniq := (Finset.mem_sdiff.mp hvSdiff).1
    have hvNotS := (Finset.mem_sdiff.mp hvSdiff).2
    have hvVi := (Finset.mem_filter.mp hv).2
    refine Finset.mem_sdiff.mpr ⟨hvVi, fun hmem => ?_⟩
    rcases Finset.mem_union.mp hmem with hvS | hvNbr
    · exact hvNotS hvS
    · rcases Finset.mem_biUnion.mp hvNbr with ⟨j, hjErase, hvj⟩
      rcases Finset.mem_erase.mp hjErase with ⟨hji, hjW⟩
      have hc1 : (W.filter fun r => v ∈ spec.vars r).card = 1 := (Finset.mem_filter.mp hvUniq).2
      have hmem_j : j ∈ W.filter fun r => v ∈ spec.vars r := Finset.mem_filter.mpr ⟨hjW, hvj⟩
      have hmem_i : i ∈ W.filter fun r => v ∈ spec.vars r := Finset.mem_filter.mpr ⟨hiW, hvVi⟩
      exact hji (Finset.card_le_one.mp (le_of_eq hc1) j hmem_j i hmem_i)
  exact ⟨i, hiW, le_trans hi3 (Finset.card_le_card hsub)⟩

/-- **Unconditional `> 3`-Exterior `StrictDegDrop` Peeling (`goldreich4_three_unique_peel_strictDegDrop`):**
Whenever every nonempty `W' ⊆ W` satisfies `3 * W'.card < (varsUnion spec W' \ V₁).card`,
there exists a composed `StrictDegDrop spec y C (C ∪ W) V₁` (using Blocks 2–3 inductively)! -/
theorem goldreich4_three_unique_peel_strictDegDrop {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (C : Finset (Fin N)) (V₁ : Finset (Fin m)) (hCV₁ : varsUnion spec C ⊆ V₁)
    (W : Finset (Fin N)) (hDisj : Disjoint W C)
    (hExpW : ∀ W' : Finset (Fin N), W' ⊆ W → W'.Nonempty → 3 * W'.card < (varsUnion spec W' \ V₁).card) :
    Nonempty (StrictDegDrop spec y C (C ∪ W) V₁) := by
  induction hsz : W.card using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    by_cases hemp : W = ∅
    · subst hemp; simpa using (⟨StrictDegDrop.refl spec y C V₁ hCV₁⟩ : Nonempty _)
    · have hWne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      have h3 := hExpW W (Finset.Subset.refl W) hWne
      have hdc := uniqueVars_sdiff_lower spec W V₁
      have h2gt : 2 * W.card < (spec.uniqueVars W \ V₁).card := by
        dsimp only [varsUnion] at h3; omega
      obtain ⟨i, hiW, hi3⟩ := goldreich4_three_unique_pigeonhole spec V₁ W h2gt
      let U := C ∪ W.erase i
      let V₂ := V₁ ∪ varsUnion spec (W.erase i)
      have hUV₂ : varsUnion spec U ⊆ V₂ := by
        intro v hv
        have hbi : varsUnion spec U = varsUnion spec C ∪ varsUnion spec (W.erase i) := Finset.union_biUnion
        rw [hbi] at hv
        rcases Finset.mem_union.mp hv with hvC | hvWe
        · exact Finset.mem_union_left _ (hCV₁ hvC)
        · exact Finset.mem_union_right _ hvWe
      have hCW_eq : C ∪ W = insert i U := by
        ext j
        simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (hjC | hjW)
          · exact Or.inr (Or.inl hjC)
          · by_cases hji : j = i
            · exact Or.inl hji
            · exact Or.inr (Or.inr ⟨hji, hjW⟩)
        · rintro (rfl | hjC | ⟨_, hjW⟩)
          · exact Or.inr hiW
          · exact Or.inl hjC
          · exact Or.inr hjW
      have Ψ₂ : StrictDegDrop spec y U (C ∪ W) V₂ :=
        hCW_eq ▸ strictDegDrop_of_three_unique spec y U i V₂ hUV₂ hi3
      have herase_lt : (W.erase i).card < n := by
        rw [← hsz]; exact Finset.card_erase_lt_of_mem hiW
      obtain ⟨Ψ₁⟩ := ih (W.erase i).card herase_lt (W.erase i)
        (Finset.disjoint_of_subset_left (Finset.erase_subset i W) hDisj)
        (fun W' hW' hW'ne => hExpW W' (hW'.trans (Finset.erase_subset i W)) hW'ne) rfl
      exact ⟨Ψ₁.comp Finset.subset_union_left Ψ₂⟩

/-- **UNCONDITIONAL 4-PIN LOCALITY UNDER `11/4` EXTERIOR EXPANSION (`goldreich4_boundaryExpander_locality_le_four`):**
For EVERY exterior batch `W` of size `≤ 4` disjoint from `C` with `11 * |W'| < 4 * |N(W') \ V₁|`
for all nonempty `W' ⊆ W`:
1. There exists a `StrictDegDrop spec y C (C ∪ W) V₁` (via Block 1 when `k_in = 0`, Blocks 2–3 when `k_in ≥ 1`);
2. Graded-lex irreducibility on ALL `T ⊆ V₁` is preserved (`IsIdealReducible I(C ∪ W) T → IsIdealReducible I(C) T`);
3. `idealRem (pinIdeal spec y (C ∪ W)) p = idealRem (pinIdeal spec y C) p` for EVERY `p.SupportedOn V₁`! -/
theorem goldreich4_boundaryExpander_locality_le_four {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (C : Finset (Fin N)) (V₁ : Finset (Fin m)) (hCV₁ : varsUnion spec C ⊆ V₁)
    (W : Finset (Fin N)) (hDisj : Disjoint W C) (hW4 : W.card ≤ 4)
    (hExpW : ∀ W' : Finset (Fin N), W' ⊆ W → W'.Nonempty → 11 * W'.card < 4 * (varsUnion spec W' \ V₁).card) :
    Nonempty (StrictDegDrop spec y C (C ∪ W) V₁) ∧
    (∀ T : Finset (Fin m), T ⊆ V₁ →
      IsIdealReducible (pinIdeal spec y (C ∪ W)) T → IsIdealReducible (pinIdeal spec y C) T) ∧
    (∀ p : BoolPoly m, p.SupportedOn V₁ →
      idealRem (pinIdeal spec y (C ∪ W)) p = idealRem (pinIdeal spec y C) p) := by
  have hDrop : Nonempty (StrictDegDrop spec y C (C ∪ W) V₁) := by
    induction hsz : W.card using Nat.strong_induction_on generalizing W with
    | ind n ih =>
      by_cases hemp : W = ∅
      · subst hemp; simpa using (⟨StrictDegDrop.refl spec y C V₁ hCV₁⟩ : Nonempty _)
      · have hWne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        by_cases hDisjV : Disjoint (varsUnion spec W) V₁
        · -- Block 1: `W` is disjoint from `V₁` and satisfiable under `11/4 > 5/2` expansion!
          have hsatW : ∀ W₀ : Finset (Fin N), W₀ ⊆ W →
              ∃ x₀ : Fin m → ZMod 2, ∀ j ∈ W₀, (pinPoly spec.toPrinter y j).eval x₀ = 0 := by
            intro W₀
            induction hsz0 : W₀.card using Nat.strong_induction_on generalizing W₀ with
            | ind k ih0 =>
              intro hW₀sub
              by_cases he0 : W₀ = ∅
              · subst he0; exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim⟩
              · have hW₀ne : W₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr he0
                have h11 := hExpW W₀ hW₀sub hW₀ne
                have hsubV : varsUnion spec W₀ \ V₁ ⊆ varsUnion spec W₀ \ ∅ := fun v hv =>
                  Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, Finset.notMem_empty v⟩
                have hle := Finset.card_le_card hsubV
                have h52 : 5 * W₀.card < 2 * (varsUnion spec W₀ \ ∅).card := by omega
                obtain ⟨_, i, hiW₀, hi2⟩ := goldreich4_two_unique_pigeonhole spec ∅ W₀ hW₀ne h52
                have hlt : (W₀.erase i).card < k := by rw [← hsz0]; exact Finset.card_erase_lt_of_mem hiW₀
                obtain ⟨x₀, hx₀⟩ := ih0 (W₀.erase i).card hlt (W₀.erase i) rfl
                  ((Finset.erase_subset i W₀).trans hW₀sub)
                obtain ⟨x', _, hx'⟩ := goldreich4_two_unique_vars_sat_extend spec y (W₀.erase i) ∅ i hi2 x₀ hx₀
                exact ⟨x', fun j hj => hx' j (by rwa [Finset.insert_erase hiW₀])⟩
          obtain ⟨x₀, hx₀⟩ := hsatW W (Finset.Subset.refl W)
          have hDiffEq : (C ∪ W) \ C = W := by
            ext j; simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hjC | hjW, hnotC⟩; exact (hnotC hjC).elim; exact hjW
            · intro hjW; exact ⟨Or.inr hjW, Finset.disjoint_left.mp hDisj hjW⟩
          have hDisjDiff : Disjoint (varsUnion spec ((C ∪ W) \ C)) V₁ := by rwa [hDiffEq]
          exact ⟨strictDegDrop_disjoint_sat spec y Finset.subset_union_left V₁ hCV₁
            hDisjDiff x₀ (fun j hj => hx₀ j (by rwa [hDiffEq] at hj))⟩
        · -- `k_in ≥ 1`: double counting forces `n₁ > 2 |W|` for `1 ≤ |W| ≤ 4`!
          rw [Finset.not_disjoint_iff] at hDisjV
          obtain ⟨v₀, hv₀Nbr, hv₀V1⟩ := hDisjV
          obtain ⟨i₀, hi₀W, hv₀i₀⟩ := Finset.mem_biUnion.mp hv₀Nbr
          have hkin_pos : 1 ≤ ∑ i ∈ W, (spec.vars i ∩ V₁).card := by
            have h1 : 1 ≤ (spec.vars i₀ ∩ V₁).card :=
              Finset.card_pos.mpr ⟨v₀, Finset.mem_inter.mpr ⟨hv₀i₀, hv₀V1⟩⟩
            have hle := Finset.single_le_sum (f := fun i => (spec.vars i ∩ V₁).card)
              (fun _ _ => Nat.zero_le _) hi₀W
            omega
          have hdc := uniqueVars_sdiff_k_in_lower spec W V₁
          have h11 := hExpW W (Finset.Subset.refl W) hWne
          have hWpos : 1 ≤ W.card := Finset.card_pos.mpr hWne
          have h2gt : 2 * W.card < (spec.uniqueVars W \ V₁).card := by omega
          obtain ⟨i, hiW, hi3⟩ := goldreich4_three_unique_pigeonhole spec V₁ W h2gt
          let U := C ∪ W.erase i
          let V₂ := V₁ ∪ varsUnion spec (W.erase i)
          have hUV₂ : varsUnion spec U ⊆ V₂ := by
            intro v hv
            have hbi : varsUnion spec U = varsUnion spec C ∪ varsUnion spec (W.erase i) := Finset.union_biUnion
            rw [hbi] at hv
            rcases Finset.mem_union.mp hv with hvC | hvWe
            · exact Finset.mem_union_left _ (hCV₁ hvC)
            · exact Finset.mem_union_right _ hvWe
          have hCW_eq : C ∪ W = insert i U := by
            ext j
            simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (hjC | hjW)
              · exact Or.inr (Or.inl hjC)
              · by_cases hji : j = i
                · exact Or.inl hji
                · exact Or.inr (Or.inr ⟨hji, hjW⟩)
            · rintro (rfl | hjC | ⟨_, hjW⟩)
              · exact Or.inr hiW
              · exact Or.inl hjC
              · exact Or.inr hjW
          have Ψ₂ : StrictDegDrop spec y U (C ∪ W) V₂ :=
            hCW_eq ▸ strictDegDrop_of_three_unique spec y U i V₂ hUV₂ hi3
          have herase_lt : (W.erase i).card < n := by
            rw [← hsz]; exact Finset.card_erase_lt_of_mem hiW
          obtain ⟨Ψ₁⟩ := ih (W.erase i).card herase_lt (W.erase i)
            (Finset.disjoint_of_subset_left (Finset.erase_subset i W) hDisj) (by omega)
            (fun W' hW' hW'ne => hExpW W' (hW'.trans (Finset.erase_subset i W)) hW'ne) rfl
          exact ⟨Ψ₁.comp Finset.subset_union_left Ψ₂⟩
  obtain ⟨Ψ⟩ := hDrop
  have hPres : ∀ T : Finset (Fin m), T ⊆ V₁ →
      IsIdealReducible (pinIdeal spec y (C ∪ W)) T → IsIdealReducible (pinIdeal spec y C) T :=
    fun T hTV hred => irred_preserved_of_strictDegDrop Ψ hTV hred
  exact ⟨⟨Ψ⟩, hPres, fun p hp =>
    idealRem_eq_of_irred_preserved spec y Finset.subset_union_left V₁ hCV₁ hPres hp⟩

private theorem card_varsUnion_le_three_mul_add_one_of_connected {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (S : Finset (Fin N)) (hSne : S.Nonempty)
    (hConn : ∀ A : Finset (Fin N), A ⊂ S → A.Nonempty →
      ¬ Disjoint (varsUnion spec A) (varsUnion spec (S \ A))) :
    (varsUnion spec S).card ≤ 3 * S.card + 1 := by
  have hgrow : ∀ k : ℕ, ∀ A : Finset (Fin N),
      A ⊆ S → A.Nonempty → (S \ A).card = k → (varsUnion spec A).card ≤ 3 * A.card + 1 →
      (varsUnion spec S).card ≤ 3 * S.card + 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro A hAS hAne hk hAbnd
      by_cases hEq : A = S
      · rwa [hEq] at hAbnd
      · have hss : A ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hAS, hEq⟩
        have hnd := hConn A hss hAne
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨v, hvA, hvRest⟩ := hnd
        obtain ⟨s, hsRest, hvs⟩ := Finset.mem_biUnion.mp hvRest
        rcases Finset.mem_sdiff.mp hsRest with ⟨hsS, hsNotA⟩
        let A' := insert s A
        have hA'S : A' ⊆ S := Finset.insert_subset hsS hAS
        have hA'card : A'.card = A.card + 1 := Finset.card_insert_of_notMem hsNotA
        have hvars_A' : varsUnion spec A' = spec.vars s ∪ varsUnion spec A := by
          dsimp only [A', varsUnion, Goldreich4Spec.nbrs]; exact Finset.biUnion_insert
        have hinter_pos : 1 ≤ (spec.vars s ∩ varsUnion spec A).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvs, hvA⟩⟩
        have hadd := Finset.card_union_add_card_inter (spec.vars s) (varsUnion spec A)
        rw [spec.card_vars s, ← hvars_A'] at hadd
        have hA'bnd : (varsUnion spec A').card ≤ 3 * A'.card + 1 := by omega
        have hlt : (S \ A').card < k := by
          rw [← hk]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro x hx
            rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxNot⟩
            exact Finset.mem_sdiff.mpr ⟨hxS, fun hxA => hxNot (Finset.mem_insert_of_mem hxA)⟩
          · intro hEqDiff
            have hsIn : s ∈ S \ A := hsRest
            rw [← hEqDiff] at hsIn
            exact (Finset.mem_sdiff.mp hsIn).2 (Finset.mem_insert_self s A)
        exact ih (S \ A').card hlt A' hA'S ⟨s, Finset.mem_insert_self s A⟩ rfl hA'bnd
  obtain ⟨s₀, hs₀⟩ := hSne
  refine hgrow (S \ {s₀}).card {s₀} (Finset.singleton_subset_iff.mpr hs₀) ⟨s₀, by simp⟩ rfl ?_
  have h1 : varsUnion spec ({s₀} : Finset (Fin N)) = spec.vars s₀ := by
    simp [varsUnion, Goldreich4Spec.nbrs]
  rw [h1, spec.card_vars s₀, Finset.card_singleton]

/-- **UNCONDITIONAL 2-LAYER DISJOINTNESS & `5/2`-PEELING THEOREM (`goldreich4_boundaryExpander_two_layer_peeling`):**
For ANY exterior batch `W` of ARBITRARY size disjoint from `C` satisfying `11 * |W'| < 4 * |N(W') \ V₁|`
for all nonempty `W' ⊆ W`, splitting `W = U₁ ⊔ U₀` into boundary-touching pins `U₁` and interior-disjoint
pins `U₀`:
1. Every `i ∈ U₁` has EXACTLY `3` exterior variables (`|vars i \ V₁| = 3`, `|vars i ∩ V₁| = 1`);
2. The 3-element exterior fibers `{vars i \ V₁ : i ∈ U₁}` are PAIRWISE DISJOINT;
3. Every nonempty `S ⊆ U₀` satisfies strict `> 5/2` expansion outside `V₁ ∪ N(U₁)`:
   `5 * |S| < 2 * |N(S) \ (V₁ ∪ N(U₁))|`;
4. Consequently, `U₀` peels completely by all-six-pairs elimination: for every `g.SupportedOn (V₁ ∪ N(U₁))`,
   `g ∈ pinIdeal (C ∪ W) ↔ g ∈ pinIdeal (C ∪ U₁)`! -/
theorem goldreich4_boundaryExpander_two_layer_peeling {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (C : Finset (Fin N)) (V₁ : Finset (Fin m)) (hCV₁ : varsUnion spec C ⊆ V₁)
    (W : Finset (Fin N)) (hDisj : Disjoint W C)
    (hExpW : ∀ W' : Finset (Fin N), W' ⊆ W → W'.Nonempty → 11 * W'.card < 4 * (varsUnion spec W' \ V₁).card) :
    let U₁ := W.filter fun i => ¬ Disjoint (spec.vars i) V₁
    let U₀ := W.filter fun i => Disjoint (spec.vars i) V₁
    (W = U₁ ∪ U₀ ∧ Disjoint U₁ U₀) ∧
    (∀ i ∈ U₁, (spec.vars i \ V₁).card = 3 ∧ (spec.vars i ∩ V₁).card = 1) ∧
    (∀ i ∈ U₁, ∀ j ∈ U₁, i ≠ j → Disjoint (spec.vars i \ V₁) (spec.vars j \ V₁)) ∧
    (∀ S : Finset (Fin N), S ⊆ U₀ → S.Nonempty →
      5 * S.card < 2 * (varsUnion spec S \ (V₁ ∪ varsUnion spec U₁)).card) ∧
    (∀ g : BoolPoly m, g.SupportedOn (V₁ ∪ varsUnion spec U₁) →
      (g ∈ pinIdeal spec y (C ∪ W) ↔ g ∈ pinIdeal spec y (C ∪ U₁))) := by
  classical
  intro U₁ U₀
  have hPart : W = U₁ ∪ U₀ ∧ Disjoint U₁ U₀ := by
    refine ⟨?_, ?_⟩
    · ext i; simp only [U₁, U₀, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro i h1 h0
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
  have hU1_sub : U₁ ⊆ W := Finset.filter_subset _ W
  have hU0_sub : U₀ ⊆ W := Finset.filter_subset _ W
  have hFib3 : ∀ i ∈ U₁, (spec.vars i \ V₁).card = 3 ∧ (spec.vars i ∩ V₁).card = 1 := by
    intro i hi
    have hiW : i ∈ W := hU1_sub hi
    have hnd : ¬ Disjoint (spec.vars i) V₁ := (Finset.mem_filter.mp hi).2
    have h11 := hExpW {i} (Finset.singleton_subset_iff.mpr hiW) ⟨i, by simp⟩
    have hnbr : varsUnion spec ({i} : Finset (Fin N)) = spec.vars i := by simp [varsUnion, Goldreich4Spec.nbrs]
    rw [hnbr, Finset.card_singleton] at h11
    have hinter_pos : 1 ≤ (spec.vars i ∩ V₁).card := by
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨v, hv1, hv2⟩ := hnd
      exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv1, hv2⟩⟩
    have hsplit := Finset.card_sdiff_add_card_inter (spec.vars i) V₁
    rw [spec.card_vars i] at hsplit
    omega
  have hFibDisj : ∀ i ∈ U₁, ∀ j ∈ U₁, i ≠ j → Disjoint (spec.vars i \ V₁) (spec.vars j \ V₁) := by
    intro i hi j hj hij
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hinter_pos : 1 ≤ ((spec.vars i \ V₁) ∩ (spec.vars j \ V₁)).card :=
      Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hsub : ({i, j} : Finset (Fin N)) ⊆ W := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hU1_sub hi
      · exact hU1_sub hj
    have h11 := hExpW {i, j} hsub ⟨i, by simp⟩
    have hnbr : varsUnion spec ({i, j} : Finset (Fin N)) \ V₁ =
        (spec.vars i \ V₁) ∪ (spec.vars j \ V₁) := by
      have hbi : varsUnion spec ({i, j} : Finset (Fin N)) = spec.vars i ∪ spec.vars j := by
        simp [varsUnion, Goldreich4Spec.nbrs]
      rw [hbi]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    rw [hnbr, Finset.card_pair hij] at h11
    have hadd := Finset.card_union_add_card_inter (spec.vars i \ V₁) (spec.vars j \ V₁)
    rw [(hFib3 i hi).1, (hFib3 j hj).1] at hadd
    omega
  have hU0_exp : ∀ S : Finset (Fin N), S ⊆ U₀ → S.Nonempty →
      5 * S.card < 2 * (varsUnion spec S \ (V₁ ∪ varsUnion spec U₁)).card := by
    by_contra hbad
    push Not at hbad
    let bads : Finset (Finset (Fin N)) :=
      U₀.powerset.filter fun S =>
        S.Nonempty ∧ 2 * (varsUnion spec S \ (V₁ ∪ varsUnion spec U₁)).card ≤ 5 * S.card
    have hbne : bads.Nonempty := by
      obtain ⟨S, hSU0, hSne, hle⟩ := hbad
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSU0, hSne, hle⟩⟩
    obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image bads Finset.card hbne
    obtain ⟨hSpow, hSne, hSle⟩ := Finset.mem_filter.mp hSmem
    have hSU0 : S ⊆ U₀ := Finset.mem_powerset.mp hSpow
    -- Prove `S` is connected in the pin-variable incidence graph by minimality!
    have hConn : ∀ A : Finset (Fin N), A ⊂ S → A.Nonempty →
        ¬ Disjoint (varsUnion spec A) (varsUnion spec (S \ A)) := by
      intro A hAss hAne hDisjA
      let B := S \ A
      have hAS : A ⊆ S := hAss.1
      have hBS : B ⊆ S := Finset.sdiff_subset
      have hBne : B.Nonempty := by
        by_contra hemp
        have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
        exact hAss.2 (Finset.sdiff_eq_empty_iff_subset.mp hBe)
      have hAlt : A.card < S.card := Finset.card_lt_card hAss
      have hBlt : B.card < S.card := by
        have hEq := Finset.card_sdiff_add_card_eq_card hAS
        have hApos : 0 < A.card := Finset.card_pos.mpr hAne
        dsimp only [B]; omega
      have hAgt : 5 * A.card < 2 * (varsUnion spec A \ (V₁ ∪ varsUnion spec U₁)).card := by
        by_contra hnot; push Not at hnot
        have hAmem : A ∈ bads := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hAS.trans hSU0), hAne, hnot⟩
        have := hSmin A hAmem; omega
      have hBgt : 5 * B.card < 2 * (varsUnion spec B \ (V₁ ∪ varsUnion spec U₁)).card := by
        by_contra hnot; push Not at hnot
        have hBmem : B ∈ bads := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hBS.trans hSU0), hBne, hnot⟩
        have := hSmin B hBmem; omega
      have hS_eq : S = A ∪ B := by
        ext x; simp only [B, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · intro hx; by_cases hA : x ∈ A; exact Or.inl hA; exact Or.inr ⟨hx, hA⟩
        · rintro (hA | ⟨hx, _⟩); exact hAS hA; exact hx
      have hDisjAB_pins : Disjoint A B := Finset.disjoint_sdiff
      have hScard : S.card = A.card + B.card := by rw [hS_eq, Finset.card_union_of_disjoint hDisjAB_pins]
      have hDisjDiff : Disjoint (varsUnion spec A \ (V₁ ∪ varsUnion spec U₁))
          (varsUnion spec B \ (V₁ ∪ varsUnion spec U₁)) :=
        Finset.disjoint_of_subset_left Finset.sdiff_subset
          (Finset.disjoint_of_subset_right Finset.sdiff_subset hDisjA)
      have hDiffEq : varsUnion spec S \ (V₁ ∪ varsUnion spec U₁) =
          (varsUnion spec A \ (V₁ ∪ varsUnion spec U₁)) ∪ (varsUnion spec B \ (V₁ ∪ varsUnion spec U₁)) := by
        have hbi : varsUnion spec S = varsUnion spec A ∪ varsUnion spec B := by
          rw [hS_eq]; exact Finset.union_biUnion
        rw [hbi]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      have hDiffCard : (varsUnion spec S \ (V₁ ∪ varsUnion spec U₁)).card =
          (varsUnion spec A \ (V₁ ∪ varsUnion spec U₁)).card +
          (varsUnion spec B \ (V₁ ∪ varsUnion spec U₁)).card := by
        rw [hDiffEq, Finset.card_union_of_disjoint hDisjDiff]
      omega
    have hS31 : (varsUnion spec S).card ≤ 3 * S.card + 1 :=
      card_varsUnion_le_three_mul_add_one_of_connected spec S hSne hConn
    let T : Finset (Fin N) := U₁.filter fun i => ¬ Disjoint (spec.vars i \ V₁) (varsUnion spec S)
    have hTU1 : T ⊆ U₁ := Finset.filter_subset _ U₁
    -- Every `i ∈ T` owns a distinct variable inside `varsUnion spec S ∩ varsUnion spec U₁`.
    have hT_le_inter : T.card ≤ (varsUnion spec S ∩ varsUnion spec U₁).card := by
      have hex : ∀ i ∈ T, ∃ v ∈ varsUnion spec S ∩ varsUnion spec U₁, v ∈ spec.vars i \ V₁ := by
        intro i hi
        have hnd := (Finset.mem_filter.mp hi).2
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨v, hvi, hvS⟩ := hnd
        exact ⟨v, Finset.mem_inter.mpr ⟨hvS, Finset.mem_biUnion.mpr ⟨i, hTU1 hi, (Finset.mem_sdiff.mp hvi).1⟩⟩, hvi⟩
      choose f hf using hex
      have hinj : Set.InjOn (fun i : {i // i ∈ T} => f i.1 i.2) Set.univ := by
        intro a _ b _ hEq
        by_contra hne
        have hne1 : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
        have hd := hFibDisj a.1 (hTU1 a.2) b.1 (hTU1 b.2) hne1
        have hfa := (hf a.1 a.2).2
        have hfb := (hf b.1 b.2).2
        dsimp only at hEq
        rw [hEq] at hfa
        exact Finset.disjoint_left.mp hd hfa hfb
      have hsub : (T.attach.image fun i => f i.1 i.2) ⊆ varsUnion spec S ∩ varsUnion spec U₁ := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩
        exact (hf a.1 a.2).1
      calc T.card = T.attach.card := (Finset.card_attach).symm
        _ = (T.attach.image fun i => f i.1 i.2).card := (Finset.card_image_of_injOn (fun a _ b _ h => hinj (Set.mem_univ a) (Set.mem_univ b) h)).symm
        _ ≤ (varsUnion spec S ∩ varsUnion spec U₁).card := Finset.card_le_card hsub
    -- Since `S ⊆ U₀`, `varsUnion spec S` is disjoint from `V₁`.
    have hSV1_disj : Disjoint (varsUnion spec S) V₁ := by
      rw [Finset.disjoint_left]
      intro v hvS hvV1
      obtain ⟨j, hjS, hvj⟩ := Finset.mem_biUnion.mp hvS
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp (hSU0 hjS)).2 hvj hvV1
    have hS_part : (varsUnion spec S).card =
        (varsUnion spec S \ (V₁ ∪ varsUnion spec U₁)).card + (varsUnion spec S ∩ varsUnion spec U₁).card := by
      have hEq : varsUnion spec S \ (V₁ ∪ varsUnion spec U₁) = varsUnion spec S \ varsUnion spec U₁ := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun hu => h2 (Or.inr hu)⟩
        · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
          rintro (hv1 | hu)
          · exact Finset.disjoint_left.mp hSV1_disj h1 hv1
          · exact h2 hu
      rw [hEq, Finset.card_sdiff_add_card_inter]
    -- Exact disjoint decomposition of `varsUnion spec (S ∪ T) \ V₁`!
    have hST_sub : S ∪ T ⊆ W := Finset.union_subset (hSU0.trans hU0_sub) (hTU1.trans hU1_sub)
    have hST_disj : Disjoint S T :=
      Finset.disjoint_of_subset_left hSU0 (Finset.disjoint_of_subset_right hTU1 hPart.2.symm)
    have hST_card : (S ∪ T).card = S.card + T.card := Finset.card_union_of_disjoint hST_disj
    have hT_nbr_card : (varsUnion spec T \ V₁).card = 3 * T.card := by
      have hbi : varsUnion spec T \ V₁ = T.biUnion (fun i => spec.vars i \ V₁) := by
        ext v; simp only [varsUnion, Goldreich4Spec.nbrs, Finset.mem_sdiff, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨i, hi, hvi⟩, hvNot⟩; exact ⟨i, hi, hvi, hvNot⟩
        · rintro ⟨i, hi, hvi, hvNot⟩; exact ⟨⟨i, hi, hvi⟩, hvNot⟩
      rw [hbi, Finset.card_biUnion (fun i hi j hj hij => hFibDisj i (hTU1 hi) j (hTU1 hj) hij)]
      have heach : ∀ i ∈ T, (spec.vars i \ V₁).card = 3 := fun i hi => (hFib3 i (hTU1 hi)).1
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
    have hST_nbr_eq : varsUnion spec (S ∪ T) \ V₁ =
        (varsUnion spec S \ (V₁ ∪ varsUnion spec U₁)) ∪ (varsUnion spec T \ V₁) := by
      have hbi : varsUnion spec (S ∪ T) = varsUnion spec S ∪ varsUnion spec T := Finset.union_biUnion
      rw [hbi]
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hvS | hvT, hvNotV1⟩
        · by_cases hvU1 : v ∈ varsUnion spec U₁
          · obtain ⟨i, hiU1, hvi⟩ := Finset.mem_biUnion.mp hvU1
            have hiT : i ∈ T := Finset.mem_filter.mpr ⟨hiU1,
              Finset.not_disjoint_iff.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hvi, hvNotV1⟩, hvS⟩⟩
            exact Or.inr ⟨Finset.mem_biUnion.mpr ⟨i, hiT, hvi⟩, hvNotV1⟩
          · exact Or.inl ⟨hvS, fun h => by rcases h with h1 | h2; exact hvNotV1 h1; exact hvU1 h2⟩
        · exact Or.inr ⟨hvT, hvNotV1⟩
      · rintro (⟨hvS, hvNot⟩ | ⟨hvT, hvNotV1⟩)
        · exact ⟨Or.inl hvS, fun hv1 => hvNot (Or.inl hv1)⟩
        · exact ⟨Or.inr hvT, hvNotV1⟩
    have hST_nbr_disj : Disjoint (varsUnion spec S \ (V₁ ∪ varsUnion spec U₁)) (varsUnion spec T \ V₁) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have hvNot := (Finset.mem_sdiff.mp h1).2
      have hvT := (Finset.mem_sdiff.mp h2).1
      obtain ⟨i, hiT, hvi⟩ := Finset.mem_biUnion.mp hvT
      exact hvNot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hTU1 hiT, hvi⟩))
    have hST_nbr_card : (varsUnion spec (S ∪ T) \ V₁).card =
        (varsUnion spec S \ (V₁ ∪ varsUnion spec U₁)).card + 3 * T.card := by
      rw [hST_nbr_eq, Finset.card_union_of_disjoint hST_nbr_disj, hT_nbr_card]
    have h11 := hExpW (S ∪ T) hST_sub (hSne.mono Finset.subset_union_left)
    rw [hST_card, hST_nbr_card] at h11
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    omega
  refine ⟨hPart, hFib3, hFibDisj, hU0_exp, fun g hg => ?_⟩
  constructor
  · intro hgW
    have hEq : C ∪ W = (C ∪ U₁) ∪ U₀ := by rw [hPart.1, Finset.union_assoc]
    rw [hEq] at hgW
    have hCU1_sub : varsUnion spec (C ∪ U₁) ⊆ V₁ ∪ varsUnion spec U₁ := by
      have hbi : varsUnion spec (C ∪ U₁) = varsUnion spec C ∪ varsUnion spec U₁ := Finset.union_biUnion
      rw [hbi]; exact Finset.union_subset_union_left hCV₁
    have hDisj0 : Disjoint U₀ (C ∪ U₁) :=
      Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_left hU0_sub hDisj, hPart.2.symm⟩
    exact goldreich4_peel_two_unique_ideal_elim spec y (C ∪ U₁) (V₁ ∪ varsUnion spec U₁)
      hCU1_sub U₀ hDisj0 hU0_exp hg hgW
  · intro hgU1
    exact pinIdeal_mono spec y (Finset.union_subset_union_right hU1_sub) hgU1

/-- Explicit 4-pin `Goldreich4Spec 13 4 2` witness `W_star2` right at the sharp `5/2` boundary:
- Pin 0: `x₁₂ + x₄ + x₅ x₀`
- Pin 1: `x₁₁ + x₆ + x₇ x₁`
- Pin 2: `x₁₀ + x₈ + x₉ x₂`
- Pin 3: `x₀ + x₁ + x₂ x₃`. -/
def wstar2Spec : Goldreich4Spec 13 4 2 where
  constBit := ![0, 0, 0, 0]
  a₁ := ![12, 11, 10, 0]
  a₂ := ![4, 6, 8, 1]
  b := ![5, 7, 9, 2]
  c := ![0, 1, 2, 3]
  hDistinct := by decide
  hQuadDistinct := by decide
  hQuadDeg := by decide

/-- Interior variable set `V₁ = {10, 11, 12}` for `W_star2`. -/
def wstar2V1 : Finset (Fin 13) := {10, 11, 12}

/-- Explicit degree-3 ideal witness `h = (x₁₂ + x₄ + x₅)(x₁₁ + x₆)(x₁₀ + x₈ + x₉) ∈ pinIdeal wstar2Spec 0 univ`
whose graded-lex leading monomial is `{10, 11, 12} ⊆ V₁`! -/
def wstar2H : BoolPoly 13 :=
  (BoolPoly.var 12 + BoolPoly.var 4 + BoolPoly.var 5) *
  (BoolPoly.var 11 + BoolPoly.var 6) *
  (BoolPoly.var 10 + BoolPoly.var 8 + BoolPoly.var 9)

/-- **SHARP `5/2` PHASE-BOUNDARY COUNTEREXAMPLE WITNESS (`goldreich4_wstar2_exact_boundary_leak`):**
At exact `5/2` boundary (`|W| = 4`, `|N(W) \ V₁| = 10 = (5/2) * 4`, with EVERY nonempty proper
subset strictly `> 5/2`), graded-lex locality GENUINELY FAILS:
`wstar2H ∈ pinIdeal wstar2Spec 0 Finset.univ` has graded-lex leading monomial `{10, 11, 12} ⊆ V₁`,
hence `IsIdealReducible (pinIdeal wstar2Spec 0 Finset.univ) wstar2V1` while
`¬ IsIdealReducible (pinIdeal wstar2Spec 0 ∅) wstar2V1` and
`idealRem (pinIdeal wstar2Spec 0 Finset.univ) (monomial wstar2V1) ≠ idealRem (pinIdeal wstar2Spec 0 ∅) (monomial wstar2V1)`! -/
theorem goldreich4_wstar2_exact_boundary_leak :
    2 * (varsUnion wstar2Spec Finset.univ \ wstar2V1).card = 5 * (Finset.univ : Finset (Fin 4)).card ∧
    (∀ W' : Finset (Fin 4), W'.Nonempty → W' ≠ Finset.univ →
      5 * W'.card < 2 * (varsUnion wstar2Spec W' \ wstar2V1).card) ∧
    wstar2H ∈ pinIdeal wstar2Spec 0 Finset.univ ∧
    IsIdealReducible (pinIdeal wstar2Spec 0 Finset.univ) wstar2V1 ∧
    ¬ IsIdealReducible (pinIdeal wstar2Spec 0 ∅) wstar2V1 ∧
    idealRem (pinIdeal wstar2Spec 0 Finset.univ) (BoolPoly.monomial wstar2V1) ≠
      idealRem (pinIdeal wstar2Spec 0 ∅) (BoolPoly.monomial wstar2V1) := by
  have hExact : 2 * (varsUnion wstar2Spec Finset.univ \ wstar2V1).card =
      5 * (Finset.univ : Finset (Fin 4)).card := by decide
  have hProper : ∀ W' : Finset (Fin 4), W'.Nonempty → W' ≠ Finset.univ →
      5 * W'.card < 2 * (varsUnion wstar2Spec W' \ wstar2V1).card := by decide
  have hMem : wstar2H ∈ pinIdeal wstar2Spec 0 Finset.univ := by
    let A₀ : BoolPoly 13 := BoolPoly.var 12 + BoolPoly.var 4 + BoolPoly.var 5
    let A₁ : BoolPoly 13 := BoolPoly.var 11 + BoolPoly.var 6
    let A₂ : BoolPoly 13 := BoolPoly.var 10 + BoolPoly.var 8 + BoolPoly.var 9
    let q₀ : BoolPoly 13 := A₁ * A₂ * BoolPoly.var 0
    let q₁ : BoolPoly 13 := A₀ * A₂ * (1 + BoolPoly.var 0) * (1 + BoolPoly.var 1)
    let q₂ : BoolPoly 13 := A₀ * A₁ * (1 + BoolPoly.var 0) * BoolPoly.var 1 * BoolPoly.var 2
    let q₃ : BoolPoly 13 := A₀ * A₁ * A₂ * (1 + BoolPoly.var 0) * (1 + BoolPoly.var 2)
    have hId : wstar2H =
        q₀ * pinPoly wstar2Spec.toPrinter 0 0 +
        q₁ * pinPoly wstar2Spec.toPrinter 0 1 +
        q₂ * pinPoly wstar2Spec.toPrinter 0 2 +
        q₃ * pinPoly wstar2Spec.toPrinter 0 3 := by
      rw [pinPoly_goldreich4_eq, pinPoly_goldreich4_eq, pinPoly_goldreich4_eq, pinPoly_goldreich4_eq]
      apply BoolPoly.ext_eval
      intro x
      simp only [wstar2H, q₀, q₁, q₂, q₃, A₀, A₁, A₂, goldreich4PinPoly, wstar2Spec,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.zero_apply, add_zero, boolPoly_const_zero,
        BoolPoly.eval_add, BoolPoly.eval_mul, BoolPoly.eval_var, BoolPoly.eval_one]
      rcases f2_eq_zero_or_one (x 0) with h0 | h0 <;>
      rcases f2_eq_zero_or_one (x 1) with h1 | h1 <;>
      rcases f2_eq_zero_or_one (x 2) with h2 | h2 <;>
      simp only [h0, h1, h2, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one,
        show (1 : ZMod 2) + 1 = 0 by decide] <;>
      ring
    rw [hId]
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_
    · exact Ideal.mul_mem_left _ q₀ (Ideal.subset_span ⟨0, by simp, rfl⟩)
    · exact Ideal.mul_mem_left _ q₁ (Ideal.subset_span ⟨1, by simp, rfl⟩)
    · exact Ideal.mul_mem_left _ q₂ (Ideal.subset_span ⟨2, by simp, rfl⟩)
    · exact Ideal.mul_mem_left _ q₃ (Ideal.subset_span ⟨3, by simp, rfl⟩)
  -- Expand `wstar2H` explicitly as the disjoint sum of 18 degree-3 monomials!
  have hExpand : wstar2H =
      ∑ u ∈ ({12, 4, 5} : Finset (Fin 13)),
        ∑ v ∈ ({11, 6} : Finset (Fin 13)),
          ∑ w ∈ ({10, 8, 9} : Finset (Fin 13)),
            BoolPoly.monomial ({u, v, w} : Finset (Fin 13)) := by
    have hL1 : BoolPoly.var (12 : Fin 13) + BoolPoly.var 4 + BoolPoly.var 5 =
        ∑ u ∈ ({12, 4, 5} : Finset (Fin 13)), BoolPoly.var u := by
      simp [Finset.sum_insert, Finset.sum_singleton]; ring
    have hL2 : BoolPoly.var (11 : Fin 13) + BoolPoly.var 6 =
        ∑ v ∈ ({11, 6} : Finset (Fin 13)), BoolPoly.var v := by
      simp [Finset.sum_insert, Finset.sum_singleton]
    have hL3 : BoolPoly.var (10 : Fin 13) + BoolPoly.var 8 + BoolPoly.var 9 =
        ∑ w ∈ ({10, 8, 9} : Finset (Fin 13)), BoolPoly.var w := by
      simp [Finset.sum_insert, Finset.sum_singleton]; ring
    have h12 : (∑ u ∈ ({12, 4, 5} : Finset (Fin 13)), BoolPoly.var u) *
        (∑ v ∈ ({11, 6} : Finset (Fin 13)), BoolPoly.var v) =
        ∑ u ∈ ({12, 4, 5} : Finset (Fin 13)), ∑ v ∈ ({11, 6} : Finset (Fin 13)),
          BoolPoly.var u * BoolPoly.var v := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
    unfold wstar2H
    rw [hL1, hL2, hL3, h12, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold BoolPoly.var
    rw [BoolPoly.monomial_mul_monomial, BoolPoly.monomial_mul_monomial]
    congr 1; ext z; simp
  have hV1mem : wstar2V1 ∈ wstar2H.supp := by
    rw [← coeff_ne_zero_iff, hExpand, BoolPoly.coeff_sum]
    simp_rw [BoolPoly.coeff_sum, BoolPoly.coeff_monomial]
    decide
  have hV1max : ∀ T ∈ wstar2H.supp, monRank T ≤ monRank wstar2V1 := by
    intro T hT
    have hcoeff := (coeff_ne_zero_iff _ _).mpr hT
    rw [hExpand, BoolPoly.coeff_sum] at hcoeff
    have hex1 : ∃ u ∈ ({12, 4, 5} : Finset (Fin 13)),
        (∑ v ∈ ({11, 6} : Finset (Fin 13)),
          ∑ w ∈ ({10, 8, 9} : Finset (Fin 13)), BoolPoly.monomial ({u, v, w} : Finset (Fin 13))).coeff T ≠ 0 := by
      by_contra hall; push Not at hall; exact hcoeff (Finset.sum_eq_zero hall)
    obtain ⟨u, hu, hcoeff2⟩ := hex1
    rw [BoolPoly.coeff_sum] at hcoeff2
    have hex2 : ∃ v ∈ ({11, 6} : Finset (Fin 13)),
        (∑ w ∈ ({10, 8, 9} : Finset (Fin 13)), BoolPoly.monomial ({u, v, w} : Finset (Fin 13))).coeff T ≠ 0 := by
      by_contra hall; push Not at hall; exact hcoeff2 (Finset.sum_eq_zero hall)
    obtain ⟨v, hv, hcoeff3⟩ := hex2
    rw [BoolPoly.coeff_sum] at hcoeff3
    have hex3 : ∃ w ∈ ({10, 8, 9} : Finset (Fin 13)),
        (BoolPoly.monomial ({u, v, w} : Finset (Fin 13))).coeff T ≠ 0 := by
      by_contra hall; push Not at hall; exact hcoeff3 (Finset.sum_eq_zero hall)
    obtain ⟨w, hw, hne⟩ := hex3
    rw [BoolPoly.coeff_monomial] at hne
    have hTeq : T = {u, v, w} := by
      by_contra hnot; simp [hnot] at hne
    rw [hTeq]
    have hbound : ∀ u' ∈ ({12, 4, 5} : Finset (Fin 13)),
        ∀ v' ∈ ({11, 6} : Finset (Fin 13)),
        ∀ w' ∈ ({10, 8, 9} : Finset (Fin 13)),
          monRank ({u', v', w'} : Finset (Fin 13)) ≤ monRank wstar2V1 := by decide
    exact hbound u hu v hv w hw
  have hRedUniv : IsIdealReducible (pinIdeal wstar2Spec 0 Finset.univ) wstar2V1 :=
    ⟨wstar2H, hMem, hV1mem, hV1max⟩
  have hNotRedEmp : ¬ IsIdealReducible (pinIdeal wstar2Spec 0 ∅) wstar2V1 := by
    rintro ⟨h, hhI, hmem, _⟩
    have hbot : pinIdeal wstar2Spec 0 ∅ = ⊥ := by simp [pinIdeal]
    rw [hbot, Submodule.mem_bot] at hhI
    subst hhI
    simp at hmem
  have hRemNe : idealRem (pinIdeal wstar2Spec 0 Finset.univ) (BoolPoly.monomial wstar2V1) ≠
      idealRem (pinIdeal wstar2Spec 0 ∅) (BoolPoly.monomial wstar2V1) := by
    intro hEq
    have hEmpId : idealRem (pinIdeal wstar2Spec 0 ∅) (BoolPoly.monomial wstar2V1) =
        BoolPoly.monomial wstar2V1 := by
      refine idealRem_eq_of_mem_and_isReduced (by rw [BoolPoly.add_self]; exact Ideal.zero_mem _) ?_
      intro S hS
      have hSEq : S = wstar2V1 := by simpa [BoolPoly.monomial] using hS
      rwa [hSEq]
    rw [hEmpId] at hEq
    have hred := idealRem_isReduced (pinIdeal wstar2Spec 0 Finset.univ) (BoolPoly.monomial wstar2V1)
    rw [hEq] at hred
    exact hred wstar2V1 (by simp [BoolPoly.monomial]) hRedUniv
  exact ⟨hExact, hProper, hMem, hRedUniv, hNotRedEmp, hRemNe⟩

/-! ### 3E. Unconditional `HasSevenHalvesExpansion` AR `R`-Operator Lower Bound & Complete End-to-End Reduction of Dream Paper Bounty `#4B` -/

/-- Existence of a `3`-closed superset `C ⊇ C₀` under `HasSevenHalvesExpansion spec r`. -/
theorem exists_threeClosed_superset {m N Δ_Q r : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (hExp : HasSevenHalvesExpansion spec r)
    (V : Finset (Fin m)) (hV : V.card ≤ r / 4)
    (C₀ : Finset (Fin N)) (hC₀le : C₀.card ≤ r / 2)
    (hC₀bd : (varsUnion spec C₀ \ V).card ≤ 3 * C₀.card) :
    ∃ C : Finset (Fin N), C₀ ⊆ C ∧ C.card ≤ r / 2 ∧ IsThreeClosed spec r V C := by
  classical
  let elig : Finset (Finset (Fin N)) :=
    Finset.univ.filter fun C =>
      C₀ ⊆ C ∧ C.card ≤ r / 2 ∧ (varsUnion spec C \ V).card ≤ 3 * C.card
  have hne : elig.Nonempty :=
    ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, hC₀le, hC₀bd⟩⟩
  obtain ⟨C, hCel, hMax⟩ := Finset.exists_max_image elig Finset.card hne
  obtain ⟨_, hSub, hCle, hCbd⟩ := Finset.mem_filter.mp hCel
  refine ⟨C, hSub, hCle, by omega, hCbd, fun W hDisj hWne hWle => ?_⟩
  by_contra hnot
  push Not at hnot
  let C' := C ∪ W
  have hC'card : C'.card = C.card + W.card := Finset.card_union_of_disjoint hDisj.symm
  have hC'r : C'.card ≤ r := by omega
  have hNbr_eq : varsUnion spec C' \ V =
      (varsUnion spec C \ V) ∪ (varsUnion spec W \ (V ∪ varsUnion spec C)) := by
    have hbi : varsUnion spec C' = varsUnion spec C ∪ varsUnion spec W := Finset.union_biUnion
    rw [hbi]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have hC'bd : (varsUnion spec C' \ V).card ≤ 3 * C'.card := by
    have hu : (varsUnion spec C' \ V).card ≤
        (varsUnion spec C \ V).card + (varsUnion spec W \ (V ∪ varsUnion spec C)).card := by
      rw [hNbr_eq]; exact Finset.card_union_le _ _
    omega
  have hC'el_orig : C' ∈ closureEligible spec r V :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC'r, hC'bd⟩
  have hC'2V := (closureEligible_card_bounds spec hExp V hC'el_orig).1
  have hC'half : C'.card ≤ r / 2 := by omega
  have hC'el : C' ∈ elig :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSub.trans Finset.subset_union_left, hC'half, hC'bd⟩
  have hleMax := hMax C' hC'el
  have hWpos : 0 < W.card := Finset.card_pos.mpr hWne
  omega

/-- **UNCONDITIONAL `HasSevenHalvesExpansion` AR `R`-OPERATOR SYZYGY LOWER BOUND (`goldreich4_seven_halves_ar_syzygy_deg_lower`):**
Validates our ENTIRE canonical graded-lex `idealRem` + `StrictDegDrop` (Blocks 2–3) + AR `R`-operator
soundness pipeline 100% UNCONDITIONALLY at degree `D = r / 32`! -/
theorem goldreich4_seven_halves_ar_syzygy_deg_lower {m N Δ_Q r : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : HasSevenHalvesExpansion spec r)
    (y : Fin N → ZMod 2) :
    (∃ E : DualLinear m, E.evalMon ∅ = 1 ∧
      ∀ (i : Fin N) (S : Finset (Fin m)), S.card + 2 ≤ r / 32 →
        E.eval (BoolPoly.monomial S * pinPoly spec.toPrinter y i) = 0) ∧
    IsEmpty (SyzygyDegDCert (r / 32) spec.toPrinter y) ∧
    (∀ t : SplitBranchTree spec.toPrinter y, r / 32 < t.depth + 2) ∧
    (∀ (D₀ : ℕ) (t : SplitBranchSyzygyTree D₀ spec.toPrinter y), r / 32 < D₀ + t.depth) := by
  by_cases hD2 : 2 ≤ r / 32
  · let D := r / 32
    let RMon : Finset (Fin m) → BoolPoly m := fun S =>
      idealRem (pinIdeal spec y (expanderClosure spec r S)) (BoolPoly.monomial S)
    let R : BoolPoly m →ₗ[ZMod 2] BoolPoly m :=
      { toFun := fun p => ∑ S : Finset (Fin m), p.coeff S • RMon S
        map_add' := fun p q => by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun S _ => by rw [BoolPoly.coeff_add, add_smul]
        map_smul' := fun c p => by
          simp only [RingHom.id_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun S _ => by rw [BoolPoly.coeff_smul, smul_smul] }
    have hR_sum : ∀ p : BoolPoly m, R p = ∑ S ∈ p.supp, RMon S := fun p => by
      dsimp only [R, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Finset.sum_subset (Finset.subset_univ p.supp)]
      · refine Finset.sum_congr rfl fun S hS => by
          have h1 : p.coeff S = 1 := by
            rcases f2_eq_zero_or_one (p.coeff S) with h0 | h1
            · exact ((coeff_ne_zero_iff p S).mpr hS h0).elim
            · exact h1
          rw [h1, one_smul]
      · intro S _ hnot
        have h0 : p.coeff S = 0 := (BoolPoly.coeff_eq_zero_iff p S).mpr hnot
        rw [h0, zero_smul]
    have hR_mon : ∀ S : Finset (Fin m), R (BoolPoly.monomial S) = RMon S := fun S => by
      rw [hR_sum]; simp [BoolPoly.monomial]
    -- Core locality helper for `IsThreeClosed` sets via `goldreich4_three_unique_peel_strictDegDrop`.
    have hLoc3 : ∀ (V : Finset (Fin m)) (C W : Finset (Fin N)),
        IsThreeClosed spec r V C → Disjoint W C → W.card ≤ r / 2 →
        ∀ p : BoolPoly m, p.SupportedOn (V ∪ varsUnion spec C) →
          idealRem (pinIdeal spec y (C ∪ W)) p = idealRem (pinIdeal spec y C) p := by
      intro V C W hcl hDisjW hWle p hp
      obtain ⟨Ψ⟩ := goldreich4_three_unique_peel_strictDegDrop spec y C (V ∪ varsUnion spec C)
        Finset.subset_union_right W hDisjW (fun W' hW' hW'ne =>
          hcl.2.2 W' (Finset.disjoint_of_subset_left hW' hDisjW) hW'ne
            (le_trans (Finset.card_le_card hW') hWle))
      exact idealRem_eq_of_irred_preserved spec y Finset.subset_union_left (V ∪ varsUnion spec C)
        Finset.subset_union_right (fun T hTV hred => irred_preserved_of_strictDegDrop Ψ hTV hred) hp
    -- Comparison lemma: for any `A ⊆ V_big` with `A.card ≤ D` and any `3`-closed `C_big` for `V_big`
    -- (`C_big.card ≤ r / 2`), `RMon A = idealRem (pinIdeal spec y C_big) (monomial A)`!
    have hAgree : ∀ (V_big : Finset (Fin m)) (C_big : Finset (Fin N)),
        C_big.card ≤ r / 2 → IsThreeClosed spec r V_big C_big →
        ∀ A : Finset (Fin m), A ⊆ V_big → A.card ≤ D →
          RMon A = idealRem (pinIdeal spec y C_big) (BoolPoly.monomial A) := by
      intro V_big C_big hCbig_le hclBig A hAV hAD
      let CA := expanderClosure spec r A
      have hA4 : A.card ≤ r / 4 := by dsimp only [D] at hAD; omega
      have hclA : IsThreeClosed spec r A CA := expanderClosure_isThreeClosed spec hExp hA4
      have hCA_le : CA.card ≤ r / 2 := by
        have := (expanderClosure_card_lt_two_mul spec hExp).1 A
        dsimp only [CA, D] at *; omega
      have hEq1 : CA ∪ (C_big \ CA) = CA ∪ C_big := by
        ext j; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      have hEq2 : C_big ∪ (CA \ C_big) = CA ∪ C_big := by
        ext j; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      have hmA : (BoolPoly.monomial A).SupportedOn (A ∪ varsUnion spec CA) := fun T hT => by
        have hTA : T = A := by simpa [BoolPoly.monomial] using hT
        rw [hTA]; exact Finset.subset_union_left
      have hmBig : (BoolPoly.monomial A).SupportedOn (V_big ∪ varsUnion spec C_big) := fun T hT => by
        have hTA : T = A := by simpa [BoolPoly.monomial] using hT
        rw [hTA]; exact hAV.trans Finset.subset_union_left
      have h1 := hLoc3 A CA (C_big \ CA) hclA Finset.sdiff_disjoint
        (le_trans (Finset.card_le_card Finset.sdiff_subset) hCbig_le) (BoolPoly.monomial A) hmA
      have h2 := hLoc3 V_big C_big (CA \ C_big) hclBig Finset.sdiff_disjoint
        (le_trans (Finset.card_le_card Finset.sdiff_subset) hCA_le) (BoolPoly.monomial A) hmBig
      rw [hEq1] at h1; rw [hEq2] at h2
      dsimp only [RMon]
      exact h1.symm.trans h2
    refine syzygyDegD_and_dualLinear_of_arOperator spec.toPrinter y R ?_ ?_ ?_
    · -- `R 1 = 1`
      rw [← BoolPoly.monomial_empty, hR_mon]
      dsimp only [RMon]
      have hCl0 : expanderClosure spec r ∅ = ∅ := by
        have := (expanderClosure_card_lt_two_mul spec hExp).1 ∅
        simpa using this
      rw [hCl0]
      have hnot1 : (1 : BoolPoly m) ∉ pinIdeal spec y ∅ := by
        have hbot : pinIdeal spec y ∅ = ⊥ := by simp [pinIdeal]
        rw [hbot, Submodule.mem_bot]
        intro h0
        have hc := congrArg (fun p : BoolPoly m => p.coeff ∅) h0
        simp at hc
      exact idealRem_one_of_one_not_mem hnot1
    · -- `R (pinPoly i) = 0`
      intro _ i
      let Vi := spec.vars i
      have hVi4 : Vi.card ≤ r / 4 := by
        dsimp only [Vi]; rw [spec.card_vars i]; omega
      have hi1 : ({i} : Finset (Fin N)).card ≤ r / 2 := by rw [Finset.card_singleton]; omega
      have hibd : (varsUnion spec ({i} : Finset (Fin N)) \ Vi).card ≤ 3 * ({i} : Finset (Fin N)).card := by
        have hEq : varsUnion spec ({i} : Finset (Fin N)) = Vi := by simp [Vi, varsUnion, Goldreich4Spec.nbrs]
        rw [hEq, Finset.sdiff_self, Finset.card_empty]; exact Nat.zero_le _
      obtain ⟨Ci, hiSub, hCi_le, hclCi⟩ := exists_threeClosed_superset spec hExp Vi hVi4 {i} hi1 hibd
      have hsum_eq : R (pinPoly spec.toPrinter y i) =
          idealRem (pinIdeal spec y Ci) (pinPoly spec.toPrinter y i) := by
        rw [hR_sum]
        conv_rhs => rw [BoolPoly.eq_sum_monomial (pinPoly spec.toPrinter y i), map_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTVi : T ⊆ Vi := pinPoly_goldreich4_supportedOn spec y i T hT
        have hTD : T.card ≤ D := le_trans (le_trans (BoolPoly.card_le_deg hT) (deg_pinPoly_le_two _ _ i)) hD2
        exact hAgree Vi Ci hCi_le hclCi T hTVi hTD
      rw [hsum_eq, idealRem_eq_zero_iff]
      exact Ideal.subset_span ⟨i, hiSub (by simp), rfl⟩
    · -- `R (var v * p) = R (var v * R p)` for `p.deg + 1 ≤ D`
      intro v p hpDeg
      have hmonStep : ∀ S : Finset (Fin m), S.card + 1 ≤ D →
          R (BoolPoly.var v * BoolPoly.monomial S) =
            R (BoolPoly.var v * R (BoolPoly.monomial S)) := by
        intro S hSD
        let CS := expanderClosure spec r S
        let q := RMon S
        let Vbig := insert v (S ∪ varsUnion spec CS)
        have hS4 : S.card ≤ r / 4 := by dsimp only [D] at hSD; omega
        have hclS : IsThreeClosed spec r S CS := expanderClosure_isThreeClosed spec hExp hS4
        have hCS2S : CS.card ≤ 2 * S.card := (expanderClosure_card_lt_two_mul spec hExp).1 S
        have hVbig_card : Vbig.card ≤ r / 4 := by
          have h1 : Vbig.card ≤ 1 + (S ∪ varsUnion spec CS).card := by
            dsimp only [Vbig]; have := Finset.card_insert_le v (S ∪ varsUnion spec CS); omega
          have h2 : (S ∪ varsUnion spec CS).card ≤ S.card + (varsUnion spec CS \ S).card := by
            have hEq : S ∪ varsUnion spec CS = S ∪ (varsUnion spec CS \ S) := by
              ext w; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
            rw [hEq]; exact Finset.card_union_le _ _
          have h3 := hclS.2.1
          dsimp only [D] at hSD
          omega
        have hCS_le : CS.card ≤ r / 2 := by dsimp only [D] at hSD; omega
        have hCS_bd : (varsUnion spec CS \ Vbig).card ≤ 3 * CS.card := by
          have hsub : varsUnion spec CS ⊆ Vbig :=
            Finset.subset_union_right.trans (Finset.subset_insert v _)
          rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty]; exact Nat.zero_le _
        obtain ⟨Cbig, hCSsub, hCbig_le, hclBig⟩ :=
          exists_threeClosed_superset spec hExp Vbig hVbig_card CS hCS_le hCS_bd
        have hLHS : R (BoolPoly.var v * BoolPoly.monomial S) =
            idealRem (pinIdeal spec y Cbig) (BoolPoly.var v * BoolPoly.monomial S) := by
          have hvm : BoolPoly.var v * BoolPoly.monomial S = BoolPoly.monomial (insert v S) := by
            unfold BoolPoly.var; rw [BoolPoly.monomial_mul_monomial, Finset.singleton_union]
          rw [hvm, hR_mon]
          refine hAgree Vbig Cbig hCbig_le hclBig (insert v S) ?_ ?_
          · exact Finset.insert_subset_insert v Finset.subset_union_left
          · have := Finset.card_insert_le v S; omega
        have hRHS : R (BoolPoly.var v * R (BoolPoly.monomial S)) =
            idealRem (pinIdeal spec y Cbig) (BoolPoly.var v * q) := by
          rw [hR_mon]
          change R (BoolPoly.var v * q) = idealRem (pinIdeal spec y Cbig) (BoolPoly.var v * q)
          conv_lhs => rw [BoolPoly.eq_sum_monomial q, Finset.mul_sum, map_sum]
          conv_rhs => rw [BoolPoly.eq_sum_monomial q, Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          have hvm : BoolPoly.var v * BoolPoly.monomial T = BoolPoly.monomial (insert v T) := by
            unfold BoolPoly.var; rw [BoolPoly.monomial_mul_monomial, Finset.singleton_union]
          rw [hvm, hR_mon]
          have hqSupp : q.SupportedOn (S ∪ varsUnion spec CS) :=
            idealRem_supportedOn spec y CS (S ∪ varsUnion spec CS) Finset.subset_union_right
              (fun A hA => by have hAS : A = S := by simpa [BoolPoly.monomial] using hA
                              rw [hAS]; exact Finset.subset_union_left)
          have hqDeg : q.deg ≤ S.card := by
            have := idealRem_deg_le (pinIdeal spec y CS) (BoolPoly.monomial S)
            simpa [q, RMon] using this
          refine hAgree Vbig Cbig hCbig_le hclBig (insert v T) ?_ ?_
          · exact Finset.insert_subset_insert v (hqSupp T hT)
          · have hTc := le_trans (BoolPoly.card_le_deg hT) hqDeg
            have := Finset.card_insert_le v T; omega
        rw [hLHS, hRHS]
        have hdiff : BoolPoly.var v * BoolPoly.monomial S + BoolPoly.var v * q ∈ pinIdeal spec y Cbig := by
          rw [← mul_add]
          exact Ideal.mul_mem_left _ (BoolPoly.var v)
            (pinIdeal_mono spec y hCSsub (idealRem_sub_mem (pinIdeal spec y CS) (BoolPoly.monomial S)))
        have hrem0 : idealRem (pinIdeal spec y Cbig)
            (BoolPoly.var v * BoolPoly.monomial S + BoolPoly.var v * q) = 0 :=
          idealRem_eq_zero_iff.mpr hdiff
        rw [map_add] at hrem0
        have h2 := congrArg (· + idealRem (pinIdeal spec y Cbig) (BoolPoly.var v * q)) hrem0
        rw [add_assoc, BoolPoly.add_self, add_zero, zero_add] at h2
        exact h2
      conv_lhs => rw [BoolPoly.eq_sum_monomial p, Finset.mul_sum, map_sum]
      conv_rhs => rw [BoolPoly.eq_sum_monomial p, map_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      exact hmonStep S (by have := BoolPoly.card_le_deg hS; omega)
  · -- Degenerate small `r < 64` (`r / 32 ≤ 1`): trivial `E(∅) = 1`, `S.card + 2 ≤ r / 32` vacuous!
    let E : DualLinear m := ⟨fun S => if S = ∅ then 1 else 0⟩
    have hE1 : E.evalMon ∅ = 1 := by simp [E]
    have hEann : ∀ (i : Fin N) (S : Finset (Fin m)), S.card + 2 ≤ r / 32 →
        E.eval (BoolPoly.monomial S * pinPoly spec.toPrinter y i) = 0 := fun _ _ hle => by omega
    have himp := syzygyDegD_impossible_of_pseudoExp E hE1 hEann
    exact ⟨⟨E, hE1, hEann⟩, himp.1, himp.2.1, himp.2.2⟩

/-- **ATOMIC FRONTIER PREDICATE FOR DREAM PAPER BOUNTY `#4B` (`HasFiveHalvesClosedExteriorLocality`):**
Adding any exterior pin batch `W` (disjoint from a `5/2`-closed set `C` for `V`, with `|W| ≤ s_max / 2`,
hence satisfying strict `> 5/2` exterior expansion `5 * |W'| < 2 * |N(W') \ (V ∪ N(C))|` for all
nonempty `W' ⊆ W`) creates NO new graded-lex leading-monomial reductions inside `V ∪ N(C)`.

Wave 26A proves this predicate unconditionally for:
* all `|W| ≤ 4` under `11/4` exterior (`goldreich4_boundaryExpander_locality_le_four`);
* all `W` under `> 3` exterior (`goldreich4_three_unique_peel_strictDegDrop`);
* exact ideal membership `g ∈ I(C ∪ W) ↔ g ∈ I(C)` for all `W` (`expanderClosure114_ideal_invariance`);
and shows the `5/2` threshold is sharp (`goldreich4_wstar2_exact_boundary_leak`).
Discharging `HasFiveHalvesClosedExteriorLocality` (covering the `(|W|, |E|) = (3, 8), (4, 11)`
sub-`11/4` cases and `|W| ≥ 5` Case-4 batches—or upgrading closure from `5/2` to `11/4` so `|W| ≤ 4`
is already covered and only `|W| ≥ 5` remains) discharges Dream Paper Bounty `#4B` unconditionally! -/
def HasFiveHalvesClosedExteriorLocality {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (s_max : ℕ) : Prop :=
  ∀ (V : Finset (Fin m)) (C W : Finset (Fin N)),
    IsFiveHalvesClosed spec s_max V C →
    Disjoint W C → W.card ≤ s_max / 2 →
    ∀ T : Finset (Fin m), T ⊆ V ∪ varsUnion spec C →
      IsIdealReducible (pinIdeal spec y (C ∪ W)) T →
      IsIdealReducible (pinIdeal spec y C) T

/-- **END-TO-END AR `R`-OPERATOR SYZYGY FLOOR ON `IsGoldreich4BoundaryExpander` (`goldreich4_boundaryExpander_ar_syzygy_deg_lower`):**
For ANY `Goldreich4Spec m N Δ_Q` satisfying `IsGoldreich4BoundaryExpander spec s_max`, ANY target `y`
satisfying `HasFiveHalvesClosedExteriorLocality spec y s_max`, and ANY degree `D` with `41 * D ≤ s_max`:
constructs a `DualLinear m` pseudo-expectation `E` annihilating EVERY degree-`≤ D` Macaulay shift,
ruling out ALL degree-`D` `SyzygyDegDCert`, `SplitBranchTree`, and `SplitBranchSyzygyTree` refutations! -/
theorem goldreich4_boundaryExpander_ar_syzygy_deg_lower {m N Δ_Q s_max D : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (y : Fin N → ZMod 2) (hLoc : HasFiveHalvesClosedExteriorLocality spec y s_max)
    (hD : 41 * D ≤ s_max) :
    (∃ E : DualLinear m, E.evalMon ∅ = 1 ∧
      ∀ (i : Fin N) (S : Finset (Fin m)), S.card + 2 ≤ D →
        E.eval (BoolPoly.monomial S * pinPoly spec.toPrinter y i) = 0) ∧
    IsEmpty (SyzygyDegDCert D spec.toPrinter y) ∧
    (∀ t : SplitBranchTree spec.toPrinter y, D < t.depth + 2) ∧
    (∀ (D₀ : ℕ) (t : SplitBranchSyzygyTree D₀ spec.toPrinter y), D < D₀ + t.depth) := by
  by_cases hD2 : 2 ≤ D
  · have hExp114 : HasElevenQuartersExpansion spec s_max :=
      hasElevenQuarters_of_isGoldreich4BoundaryExpander spec hExp
    let RMon : Finset (Fin m) → BoolPoly m := fun S =>
      idealRem (pinIdeal spec y (expanderClosure114 spec s_max S)) (BoolPoly.monomial S)
    let R : BoolPoly m →ₗ[ZMod 2] BoolPoly m :=
      { toFun := fun p => ∑ S : Finset (Fin m), p.coeff S • RMon S
        map_add' := fun p q => by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun S _ => by rw [BoolPoly.coeff_add, add_smul]
        map_smul' := fun c p => by
          simp only [RingHom.id_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun S _ => by rw [BoolPoly.coeff_smul, smul_smul] }
    have hR_sum : ∀ p : BoolPoly m, R p = ∑ S ∈ p.supp, RMon S := fun p => by
      dsimp only [R, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Finset.sum_subset (Finset.subset_univ p.supp)]
      · refine Finset.sum_congr rfl fun S hS => by
          have h1 : p.coeff S = 1 := by
            rcases f2_eq_zero_or_one (p.coeff S) with h0 | h1
            · exact ((coeff_ne_zero_iff p S).mpr hS h0).elim
            · exact h1
          rw [h1, one_smul]
      · intro S _ hnot
        have h0 : p.coeff S = 0 := (BoolPoly.coeff_eq_zero_iff p S).mpr hnot
        rw [h0, zero_smul]
    have hR_mon : ∀ S : Finset (Fin m), R (BoolPoly.monomial S) = RMon S := fun S => by
      rw [hR_sum]; simp [BoolPoly.monomial]
    have hAgree : ∀ (V_big : Finset (Fin m)) (C_big : Finset (Fin N)),
        IsFiveHalvesClosed spec s_max V_big C_big →
        ∀ A : Finset (Fin m), A ⊆ V_big → A.card ≤ D →
          RMon A = idealRem (pinIdeal spec y C_big) (BoolPoly.monomial A) := by
      intro V_big C_big hclBig A hAV hAD
      let CA := expanderClosure114 spec s_max A
      have hA8 : A.card ≤ s_max / 8 := by omega
      have hclA : IsFiveHalvesClosed spec s_max A CA :=
        expanderClosure114_isFiveHalvesClosed spec hExp114 hA8
      have hEq1 : CA ∪ (C_big \ CA) = CA ∪ C_big := by
        ext j; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      have hEq2 : C_big ∪ (CA \ C_big) = CA ∪ C_big := by
        ext j; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      have hmA : (BoolPoly.monomial A).SupportedOn (A ∪ varsUnion spec CA) := fun T hT => by
        have hTA : T = A := by simpa [BoolPoly.monomial] using hT
        rw [hTA]; exact Finset.subset_union_left
      have hmBig : (BoolPoly.monomial A).SupportedOn (V_big ∪ varsUnion spec C_big) := fun T hT => by
        have hTA : T = A := by simpa [BoolPoly.monomial] using hT
        rw [hTA]; exact hAV.trans Finset.subset_union_left
      have h1 := idealRem_eq_of_irred_preserved spec y Finset.subset_union_left
        (A ∪ varsUnion spec CA) Finset.subset_union_right
        (hLoc A CA (C_big \ CA) hclA Finset.sdiff_disjoint
          (le_trans (Finset.card_le_card Finset.sdiff_subset) hclBig.1)) hmA
      have h2 := idealRem_eq_of_irred_preserved spec y Finset.subset_union_left
        (V_big ∪ varsUnion spec C_big) Finset.subset_union_right
        (hLoc V_big C_big (CA \ C_big) hclBig Finset.sdiff_disjoint
          (le_trans (Finset.card_le_card Finset.sdiff_subset) hclA.1)) hmBig
      rw [hEq1] at h1; rw [hEq2] at h2
      dsimp only [RMon]
      exact h1.symm.trans h2
    refine syzygyDegD_and_dualLinear_of_arOperator spec.toPrinter y R ?_ ?_ ?_
    · -- `R 1 = 1`
      rw [← BoolPoly.monomial_empty, hR_mon]
      dsimp only [RMon]
      have hCl0 : expanderClosure114 spec s_max ∅ = ∅ := by
        have := (expanderClosure114_card_lt_four_mul spec hExp114).1 ∅
        simpa using this
      rw [hCl0]
      have hnot1 : (1 : BoolPoly m) ∉ pinIdeal spec y ∅ := by
        have hbot : pinIdeal spec y ∅ = ⊥ := by simp [pinIdeal]
        rw [hbot, Submodule.mem_bot]
        intro h0
        have hc := congrArg (fun p : BoolPoly m => p.coeff ∅) h0
        simp at hc
      exact idealRem_one_of_one_not_mem hnot1
    · -- `R (pinPoly i) = 0`
      intro _ i
      let Vi := spec.vars i
      have hVi16 : 16 * Vi.card ≤ 3 * s_max := by
        dsimp only [Vi]; rw [spec.card_vars i]; omega
      have hi1 : ({i} : Finset (Fin N)).card ≤ s_max / 2 := by rw [Finset.card_singleton]; omega
      have hibd : 2 * (varsUnion spec ({i} : Finset (Fin N)) \ Vi).card ≤ 5 * ({i} : Finset (Fin N)).card := by
        have hEq : varsUnion spec ({i} : Finset (Fin N)) = Vi := by simp [Vi, varsUnion, Goldreich4Spec.nbrs]
        rw [hEq, Finset.sdiff_self, Finset.card_empty]; exact Nat.zero_le _
      obtain ⟨Ci, hiSub, hclCi⟩ := exists_fiveHalvesClosed_superset spec hExp Vi hVi16 {i} hi1 hibd
      have hsum_eq : R (pinPoly spec.toPrinter y i) =
          idealRem (pinIdeal spec y Ci) (pinPoly spec.toPrinter y i) := by
        rw [hR_sum]
        conv_rhs => rw [BoolPoly.eq_sum_monomial (pinPoly spec.toPrinter y i), map_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTVi : T ⊆ Vi := pinPoly_goldreich4_supportedOn spec y i T hT
        have hTD : T.card ≤ D := le_trans (le_trans (BoolPoly.card_le_deg hT) (deg_pinPoly_le_two _ _ i)) hD2
        exact hAgree Vi Ci hclCi T hTVi hTD
      rw [hsum_eq, idealRem_eq_zero_iff]
      exact Ideal.subset_span ⟨i, hiSub (by simp), rfl⟩
    · -- `R (var v * p) = R (var v * R p)` for `p.deg + 1 ≤ D`
      intro v p hpDeg
      have hmonStep : ∀ S : Finset (Fin m), S.card + 1 ≤ D →
          R (BoolPoly.var v * BoolPoly.monomial S) =
            R (BoolPoly.var v * R (BoolPoly.monomial S)) := by
        intro S hSD
        let CS := expanderClosure114 spec s_max S
        let q := RMon S
        let Vbig := insert v (S ∪ varsUnion spec CS)
        have hS8 : S.card ≤ s_max / 8 := by omega
        have hclS : IsFiveHalvesClosed spec s_max S CS :=
          expanderClosure114_isFiveHalvesClosed spec hExp114 hS8
        have hFoot := (fiveHalves_card_and_footprint_of_boundaryExpander spec hExp S CS
          (by have := hclS.1; omega) hclS.2.1).2
        have hVbig16 : 16 * Vbig.card ≤ 3 * s_max := by
          have h1 : Vbig.card ≤ 1 + (S ∪ varsUnion spec CS).card := by
            dsimp only [Vbig]; have := Finset.card_insert_le v (S ∪ varsUnion spec CS); omega
          omega
        have hCS_bd : 2 * (varsUnion spec CS \ Vbig).card ≤ 5 * CS.card := by
          have hsub : varsUnion spec CS ⊆ Vbig :=
            Finset.subset_union_right.trans (Finset.subset_insert v _)
          rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty]; exact Nat.zero_le _
        obtain ⟨Cbig, hCSsub, hclBig⟩ :=
          exists_fiveHalvesClosed_superset spec hExp Vbig hVbig16 CS hclS.1 hCS_bd
        have hLHS : R (BoolPoly.var v * BoolPoly.monomial S) =
            idealRem (pinIdeal spec y Cbig) (BoolPoly.var v * BoolPoly.monomial S) := by
          have hvm : BoolPoly.var v * BoolPoly.monomial S = BoolPoly.monomial (insert v S) := by
            unfold BoolPoly.var; rw [BoolPoly.monomial_mul_monomial, Finset.singleton_union]
          rw [hvm, hR_mon]
          refine hAgree Vbig Cbig hclBig (insert v S) ?_ ?_
          · exact Finset.insert_subset_insert v Finset.subset_union_left
          · have := Finset.card_insert_le v S; omega
        have hRHS : R (BoolPoly.var v * R (BoolPoly.monomial S)) =
            idealRem (pinIdeal spec y Cbig) (BoolPoly.var v * q) := by
          rw [hR_mon]
          change R (BoolPoly.var v * q) = idealRem (pinIdeal spec y Cbig) (BoolPoly.var v * q)
          conv_lhs => rw [BoolPoly.eq_sum_monomial q, Finset.mul_sum, map_sum]
          conv_rhs => rw [BoolPoly.eq_sum_monomial q, Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          have hvm : BoolPoly.var v * BoolPoly.monomial T = BoolPoly.monomial (insert v T) := by
            unfold BoolPoly.var; rw [BoolPoly.monomial_mul_monomial, Finset.singleton_union]
          rw [hvm, hR_mon]
          have hqSupp : q.SupportedOn (S ∪ varsUnion spec CS) :=
            idealRem_supportedOn spec y CS (S ∪ varsUnion spec CS) Finset.subset_union_right
              (fun A hA => by have hAS : A = S := by simpa [BoolPoly.monomial] using hA
                              rw [hAS]; exact Finset.subset_union_left)
          have hqDeg : q.deg ≤ S.card := by
            have := idealRem_deg_le (pinIdeal spec y CS) (BoolPoly.monomial S)
            simpa [q, RMon] using this
          refine hAgree Vbig Cbig hclBig (insert v T) ?_ ?_
          · exact Finset.insert_subset_insert v (hqSupp T hT)
          · have hTc := le_trans (BoolPoly.card_le_deg hT) hqDeg
            have := Finset.card_insert_le v T; omega
        rw [hLHS, hRHS]
        have hdiff : BoolPoly.var v * BoolPoly.monomial S + BoolPoly.var v * q ∈ pinIdeal spec y Cbig := by
          rw [← mul_add]
          exact Ideal.mul_mem_left _ (BoolPoly.var v)
            (pinIdeal_mono spec y hCSsub (idealRem_sub_mem (pinIdeal spec y CS) (BoolPoly.monomial S)))
        have hrem0 : idealRem (pinIdeal spec y Cbig)
            (BoolPoly.var v * BoolPoly.monomial S + BoolPoly.var v * q) = 0 :=
          idealRem_eq_zero_iff.mpr hdiff
        rw [map_add] at hrem0
        have h2 := congrArg (· + idealRem (pinIdeal spec y Cbig) (BoolPoly.var v * q)) hrem0
        rw [add_assoc, BoolPoly.add_self, add_zero, zero_add] at h2
        exact h2
      conv_lhs => rw [BoolPoly.eq_sum_monomial p, Finset.mul_sum, map_sum]
      conv_rhs => rw [BoolPoly.eq_sum_monomial p, map_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      exact hmonStep S (by have := BoolPoly.card_le_deg hS; omega)
  · let E : DualLinear m := ⟨fun S => if S = ∅ then 1 else 0⟩
    have hE1 : E.evalMon ∅ = 1 := by simp [E]
    have hEann : ∀ (i : Fin N) (S : Finset (Fin m)), S.card + 2 ≤ D →
        E.eval (BoolPoly.monomial S * pinPoly spec.toPrinter y i) = 0 := fun _ _ hle => by omega
    have himp := syzygyDegD_impossible_of_pseudoExp E hE1 hEann
    exact ⟨⟨E, hE1, hEann⟩, himp.1, himp.2.1, himp.2.2⟩

/-- **COMPLETE END-TO-END REDUCTION OF DREAM PAPER BOUNTY `#4B` (LEAF) AT EXACT `Blueprint4` PARAMETERS
(`bounty_goldreich4_dual_pseudoExp_of_closedExteriorLocality`):**
Matches `Blueprint4_AvoidToCircuitLB.bounty_goldreich4_dual_pseudoExp` (`k ≥ 2 ^ 100`,
`s_max = (2 * k) / 2 ^ 92`, `D = k / 2 ^ 99`) character-for-character from the single atomic
closed-exterior locality predicate `HasFiveHalvesClosedExteriorLocality`! -/
theorem bounty_goldreich4_dual_pseudoExp_of_closedExteriorLocality (k : ℕ) (_hk : 2 ^ 100 ≤ k)
    (spec : Goldreich4Spec (2 * k) (2 * k + 1) 3)
    (hExp : IsGoldreich4BoundaryExpander spec (2 * k / 2 ^ 92))
    (y : Fin (2 * k + 1) → ZMod 2)
    (hLoc : HasFiveHalvesClosedExteriorLocality spec y (2 * k / 2 ^ 92)) :
    ∃ E : DualLinear (2 * k),
      E.evalMon ∅ = 1 ∧
      ∀ (i : Fin (2 * k + 1)) (S : Finset (Fin (2 * k))),
        S.card + 2 ≤ k / 2 ^ 99 →
        E.eval (BoolPoly.monomial S * pinPoly spec.toPrinter y i) = 0 := by
  have h41 : 41 * (k / 2 ^ 99) ≤ (2 * k) / 2 ^ 92 := by
    have h256 : 256 * (k / 2 ^ 99) ≤ (2 * k) / 2 ^ 92 := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have hdiv := Nat.div_mul_le_self k (2 ^ 99)
      have hpow : 2 ^ 99 = 128 * 2 ^ 92 := by norm_num
      nlinarith
    omega
  exact (goldreich4_boundaryExpander_ar_syzygy_deg_lower spec hExp y hLoc h41).1

/-- **COMPLETE END-TO-END REDUCTION OF DREAM PAPER BOUNTY `#4B` (TOP-LEVEL) AT EXACT `Blueprint4` PARAMETERS
(`bounty_goldreich4_zmod2_syzygy_omega_m_of_closedExteriorLocality`):**
Directly discharges `Blueprint4_AvoidToCircuitLB.bounty_goldreich4_zmod2_syzygy_omega_m` at exact
linear degree `D = k / 2 ^ 99` (`k ≥ 2 ^ 100`) on genuine stretching `N = m + 1` 1-resilient
`Goldreich4Spec` expanders from `HasFiveHalvesClosedExteriorLocality`! -/
theorem bounty_goldreich4_zmod2_syzygy_omega_m_of_closedExteriorLocality (k : ℕ) (hk : 2 ^ 100 ≤ k)
    (hLocAll : ∀ (spec : Goldreich4Spec (2 * k) (2 * k + 1) 3),
      IsGoldreich4BoundaryExpander spec (2 * k / 2 ^ 92) →
      ∀ y : Fin (2 * k + 1) → ZMod 2,
        HasFiveHalvesClosedExteriorLocality spec y (2 * k / 2 ^ 92)) :
    ∃ (spec : Goldreich4Spec (2 * k) (2 * k + 1) 3) (y : Fin (2 * k + 1) → ZMod 2),
      spec.toPrinter.Avoids y ∧
      IsEmpty (SyzygyDegDCert (k / 2 ^ 99) spec.toPrinter y) ∧
      (∀ t : SplitBranchTree spec.toPrinter y, k / 2 ^ 99 < t.depth + 2) ∧
      (∀ (D₀ : ℕ) (t : SplitBranchSyzygyTree D₀ spec.toPrinter y),
        k / 2 ^ 99 < D₀ + t.depth) := by
  obtain ⟨spec, hExp, _, y, hAvoid⟩ := exists_eleven_quarters_stretching_goldreich4 k (by
    have h20 : 20 ≤ 2 ^ 100 := by norm_num
    omega)
  obtain ⟨E, hOne, hAnn⟩ :=
    bounty_goldreich4_dual_pseudoExp_of_closedExteriorLocality k hk spec hExp y (hLocAll spec hExp y)
  have himp := syzygyDegD_impossible_of_pseudoExp E hOne hAnn
  exact ⟨spec, y, hAvoid, himp.1, himp.2.1, himp.2.2⟩

end Section3AROperatorAndBounty4B

/-! ## Section 4 — Wave 26A Unified Master Capstone -/

section Section4MasterCapstone

/-- **WAVE 26A UNIFIED MASTER CAPSTONE (`wave26a_goldreich4_omega_m_master`):**
Unites all four components of `RhoFloor.Goldreich4OmegaMSyzygyFloor`:
1. **Non-Vacuity & Exact `(Ω(m), 11/4)` Stretching Closure Invariance:**
   Wave 25E's `HasSevenHalvesExpansion` (`r ≥ 2`) is impossible on every stretching `N > m`
   `Goldreich4Spec`, whereas for EVERY `k ≥ 20` there exists a genuine stretching `N = m + 1`
   1-resilient `Goldreich4Spec (2 * k) (2 * k + 1) 3` with `Ω(m)` local satisfiability, active-pin
   wall `r < cert.activePins.card`, and exact `5/2`-closure ideal invariance;
2. **Unconditional `|W| ≤ 4` Locality, 2-Layer Disjointness & `5/2`-Peeling, and Exact `W_star2`
   Boundary Witness:**
   Every `|W| ≤ 4` batch under `11/4` exterior admits a `StrictDegDrop` map preserving `idealRem`;
   every arbitrary-size `W = U₁ ⊔ U₀` under `11/4` exterior splits into pairwise-disjoint 3-var
   boundary fibers `U₁` plus a `> 5/2`-expanding layer `U₀` that peels cleanly; and `W_star2`
   witnesses exact failure of locality right on the `5/2` boundary;
3. **Finite-Dimensional `ZMod 2` Farkas Duality & Unconditional `HasSevenHalvesExpansion` AR
   `R`-Operator Lower Bound (`D = r / 32`);**
4. **Complete End-to-End Conditional Discharge of Dream Paper Bounty `#4B`** at exact `Blueprint4`
   parameters (`k ≥ 2 ^ 100`, `D = k / 2 ^ 99`) from the single atomic closed-exterior locality
   predicate `HasFiveHalvesClosedExteriorLocality`! -/
theorem wave26a_goldreich4_omega_m_master :
    -- (1) Impossibility of (r ≥ 2, 7/2) on stretching Goldreich4 vs. non-vacuous Ω(m) 11/4 stretching invariance
    ((∀ {m N Δ_Q r : ℕ} (spec : Goldreich4Spec m N Δ_Q), 2 ≤ r → m < N →
        ¬ HasSevenHalvesExpansion spec r) ∧
     (∀ k : ℕ, 20 ≤ k →
        ∃ spec : Goldreich4Spec (2 * k) (2 * k + 1) 3,
          let r := (2 * k) / 2 ^ 92
          IsGoldreich4BoundaryExpander spec r ∧
          HasElevenQuartersExpansion spec r ∧
          (∃ y₀ : Fin (2 * k + 1) → ZMod 2, spec.toPrinter.Avoids y₀) ∧
          ∀ y : Fin (2 * k + 1) → ZMod 2,
            (∀ U : Finset (Fin (2 * k + 1)), U.card ≤ r → (1 : BoolPoly (2 * k)) ∉ pinIdeal spec y U) ∧
            (∀ (D : ℕ) (cert : SyzygyDegDCert D spec.toPrinter y), r < cert.activePins.card) ∧
            (∀ V₁ V₂ : Finset (Fin (2 * k)), V₁ ⊆ V₂ → V₂.card ≤ r / 8 →
              ∀ g : BoolPoly (2 * k), g.SupportedOn V₁ →
                (g ∈ pinIdeal spec y (expanderClosure114 spec r V₂) ↔
                 g ∈ pinIdeal spec y (expanderClosure114 spec r V₁))))) ∧
    -- (2) Unconditional |W| ≤ 4 locality + exact 5/2 boundary witness W_star2
    ((∀ {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
        (C : Finset (Fin N)) (V₁ : Finset (Fin m)), varsUnion spec C ⊆ V₁ →
        ∀ W : Finset (Fin N), Disjoint W C → W.card ≤ 4 →
          (∀ W' : Finset (Fin N), W' ⊆ W → W'.Nonempty → 11 * W'.card < 4 * (varsUnion spec W' \ V₁).card) →
          ∀ p : BoolPoly m, p.SupportedOn V₁ →
            idealRem (pinIdeal spec y (C ∪ W)) p = idealRem (pinIdeal spec y C) p) ∧
     (2 * (varsUnion wstar2Spec Finset.univ \ wstar2V1).card = 5 * (Finset.univ : Finset (Fin 4)).card ∧
      IsIdealReducible (pinIdeal wstar2Spec 0 Finset.univ) wstar2V1 ∧
      idealRem (pinIdeal wstar2Spec 0 Finset.univ) (BoolPoly.monomial wstar2V1) ≠
        idealRem (pinIdeal wstar2Spec 0 ∅) (BoolPoly.monomial wstar2V1))) ∧
    -- (3) Finite-dimensional ZMod 2 Farkas duality + unconditional HasSevenHalvesExpansion AR lower bound
    ((∀ {D m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2),
        (∃ E : DualLinear m, E.evalMon ∅ = 1 ∧
          ∀ (i : Fin N) (S : Finset (Fin m)), S.card + 2 ≤ D →
            E.eval (BoolPoly.monomial S * pinPoly G y i) = 0) ↔
        IsEmpty (SyzygyDegDCert D G y)) ∧
     (∀ {m N Δ_Q r : ℕ} (spec : Goldreich4Spec m N Δ_Q), HasSevenHalvesExpansion spec r →
        ∀ y : Fin N → ZMod 2, IsEmpty (SyzygyDegDCert (r / 32) spec.toPrinter y))) ∧
    -- (4) Exact end-to-end conditional discharge of Dream Paper Bounty #4B at D = k / 2^99
    (∀ k : ℕ, 2 ^ 100 ≤ k →
      (∀ (spec : Goldreich4Spec (2 * k) (2 * k + 1) 3),
        IsGoldreich4BoundaryExpander spec (2 * k / 2 ^ 92) →
        ∀ y : Fin (2 * k + 1) → ZMod 2,
          HasFiveHalvesClosedExteriorLocality spec y (2 * k / 2 ^ 92)) →
      ∃ (spec : Goldreich4Spec (2 * k) (2 * k + 1) 3) (y : Fin (2 * k + 1) → ZMod 2),
        spec.toPrinter.Avoids y ∧
        IsEmpty (SyzygyDegDCert (k / 2 ^ 99) spec.toPrinter y) ∧
        (∀ t : SplitBranchTree spec.toPrinter y, k / 2 ^ 99 < t.depth + 2) ∧
        (∀ (D₀ : ℕ) (t : SplitBranchSyzygyTree D₀ spec.toPrinter y),
          k / 2 ^ 99 < D₀ + t.depth)) := by
  refine ⟨⟨fun spec hr hS => no_stretching_seven_halves_goldreich4 spec hr hS, fun k hk => ?_⟩,
    ⟨fun spec y C V₁ hCV₁ W hD hW4 hE p hp =>
      (goldreich4_boundaryExpander_locality_le_four spec y C V₁ hCV₁ W hD hW4 hE).2.2 p hp,
     ⟨goldreich4_wstar2_exact_boundary_leak.1, goldreich4_wstar2_exact_boundary_leak.2.2.2.1,
      goldreich4_wstar2_exact_boundary_leak.2.2.2.2.2⟩⟩,
    ⟨fun G y => exists_dualLinear_iff_isEmpty_syzygyDegDCert G y,
     fun spec hExp y => (goldreich4_seven_halves_ar_syzygy_deg_lower spec hExp y).2.1⟩,
    fun k hk hLoc => bounty_goldreich4_zmod2_syzygy_omega_m_of_closedExteriorLocality k hk hLoc⟩
  obtain ⟨spec, h23, h114, hav, hall⟩ := exists_stretching_goldreich4_omega_m_closure_invariance k hk
  exact ⟨spec, h23, h114, hav, fun y => ⟨fun U hU => ((hall y).1 U hU).2, (hall y).2.1, (hall y).2.2⟩⟩

end Section4MasterCapstone

end RhoFloor.Goldreich4OmegaMSyzygyFloor
