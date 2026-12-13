module

public import RhoFloor.SyzygyAvoidFloor

/-!
# Wave 25E: Closed-Form `D = 3` `DualLinear` Impossibility on Stretching `Goldreich4` Hypergraphs & Linear-Pivot `(r, 7/2)` Expander Closure Ideal-Invariance Engine

This module promotes **Sketch 17 Experiment 3** (`sketches/17-three-bounty-eraser-workbench.md`,
`sketches/three-bounty-workbench-results.md`, `exp3d_dual_closure_diagnostics.py`) into a
zero-warning Lean 4 formalization attacking **Smuggler #4 / Bounty `#4B`** across four sections:

1. **Section 1 — Exact Single-Pin `Goldreich4` Ideal Structure & Wedge Anatomy:**
   * Defines variable-subset support `BoolPoly.SupportedOn V p` and proves its exact evaluation
     characterization `BoolPoly.supportedOn_iff_eval_indep`.
   * Proves the exact `x² = x` quadratic wedge identities (`goldreich4_pin_wedge_identities`):
     `var b * p_i = var b * (var a₁ + var a₂ + var c + const c₀)` (degree `≤ 2`),
     `var c * p_i = var c * (var a₁ + var a₂ + var b + const c₀)` (degree `≤ 2`), and the
     exact quadratic annihilators `(var b + 1) * p_i = (var b + 1) * (var a₁ + var a₂ + const c₀)`
     (eliminating `c`) and `(var c + 1) * p_i = (var c + 1) * (var a₁ + var a₂ + const c₀)`
     (eliminating `b`).
   * Proves the exact **Proper-Subset Leak Classification (`goldreich4_pin_proper_subset_leak_iff`)**
     across all `15` proper subsets `A ⊂ {a₁, a₂, b, c}`: a nonzero multiple `q * p_i` lies in
     `BoolPoly(A)` if and only if `A = {a₁, a₂, b}` or `A = {a₁, a₂, c}` (whereas missing either
     linear pivot `a₁` or `a₂`, or missing both quadratic wires `{b, c}`, forces `q * p_i = 0`),
     plus exact algebraic immunity `2 ≤ (q * p_i).deg` (`goldreich4_pin_alg_immunity_two`).

2. **Section 2 — Closed-Form Explicit `D = 3` `DualLinear` Functional & All-`m` Stretching
   `SyzygyDeg3` Impossibility:**
   * Defines `Goldreich4Spec.activePairs spec k := {{b k, c k}, {b k, a₁ k}, {c k, a₁ k}}` and
     `Goldreich4Spec.IsWedgeTriangleFree spec` (`linear` + `no_wedge_tri`).
   * Constructs the explicit closed-form `DualLinear m` functional
     `goldreich4ClosedFormDeg3Dual spec y` and proves `E.evalMon ∅ = 1`,
     `E.eval (pinPoly spec.toPrinter y i) = 0`, and
     `E.eval (BoolPoly.var v * pinPoly spec.toPrinter y i) = 0` for all pins `i` and variables `v`.
   * Wires directly into `SyzygyAvoidFloor.syzygyDegD_impossible_of_pseudoExp` to prove
     `goldreich4_wedgeTriangleFree_syzygyDeg3_impossible`: for EVERY `IsWedgeTriangleFree`
     `Goldreich4Spec` and EVERY target `y : Fin N → ZMod 2`, `SyzygyDegDCert 3` and
     `SyzygyDegDCert 2` are `IsEmpty`, every `SplitBranchTree` has `2 ≤ t.depth`, and every
     hybrid `SplitBranchSyzygyTree D₀` satisfies `3 < D₀ + t.depth`.
   * Establishes **non-vacuity across infinitely many stretching (`N = m + 1`) instances**:
     kernel-checks an explicit `m = 24, N = 25, Δ_Q = 3` `IsWedgeTriangleFree` witness
     (`wtf24Spec`), proves `IsWedgeTriangleFree` is preserved under disjoint union, variable
     padding, and pin deletion, and deduces exact stretching `N = m + 1` witnesses for EVERY
     `m = 24 * t` (`t ≥ 1`) AND EVERY `m ≥ 576` (`exists_stretching_wedgeTriangleFree_goldreich4_mul24`,
     `exists_stretching_wedgeTriangleFree_goldreich4_all_large`,
     `exists_infinitely_many_stretching_wedgeTriangleFree_goldreich4`).

3. **Section 3 — Linear-Pivot Ring-Homomorphism Peeling & `(r, 7/2)` Expander Closure
   Ideal-Invariance Engine (Toward Full `Ω(m)` Bounty `#4B`):**
   * Formalizes the `BoolPoly m` ring homomorphism `BoolPoly.substVar a q : BoolPoly m →+* BoolPoly m`
     and proves both `goldreich4_linear_pivot_sat_extend` and the 4-line ideal elimination lemma
     `goldreich4_linear_pivot_ideal_elim` (`g ∈ Ideal.span (pinPoly '' (insert i U)) → g ∈ Ideal.span (pinPoly '' U)`
     whenever linear pivot `a ∈ {a₁ i, a₂ i}` avoids `V ∪ N(U)`).
   * Proves `goldreich4_expander_unique_linear_pivot`: whenever `3 * |W| < |N(W) \ S|`, the
     unique-neighbor count outside `S` exceeds `2 * |W|`, yielding a pin `i ∈ W` with `≥ 3` unique
     neighbors outside `S`, which automatically includes a fresh linear pivot `a ∈ {a₁ i, a₂ i}`
     avoiding `S ∪ N(W.erase i)`.
   * Under `(r, 7/2)` expansion `HasSevenHalvesExpansion spec r`, proves unconditional `r`-local
     satisfiability (`1 ∉ Ideal.span (pinPoly '' U)`, `r < cert.activePins.card` for every
     `SyzygyDegDCert D`), constructs the maximal closure `expanderClosure spec r V`, proves
     `expanderClosure_card_lt_two_mul`, and proves exact **Closure Ideal-Invariance**
     (`expanderClosure_ideal_invariance`): for EVERY `V₁ ⊆ V₂` with `|V₂| ≤ r / 4` and EVERY
     `g` supported on `V₁`, `g ∈ Ideal.span (pinPoly '' Cl(V₂)) ↔ g ∈ Ideal.span (pinPoly '' Cl(V₁))`!

4. **Section 4 — Exact Semi-Regular `Goldreich4` Hilbert Slope & Unified Capstone:**
   * Proves exact saddle-point maximality, quadratic identity `4 c² - 20 c + 1 = 0`, and tight
     bounds `1 / 20 < 505 / 10000 < (5 - 2 * √6) / 2 < 506 / 10000 < 51 / 1000` for Sketch 17's
     semi-regular `Goldreich4` Hilbert slope, strictly below the generic quadratic BFS slope.
   * Unites Sections 1–4 in `wave25e_goldreich4_dual_linear_master`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Goldreich4DualLinearFloor

open RhoFloor.BeamAvoidFloor
open RhoFloor.AvoidPercolationFloor
open RhoFloor.SyzygyAvoidFloor
open scoped BigOperators

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1 — Exact Single-Pin `Goldreich4` Ideal Structure & Wedge Anatomy -/

section Section1SinglePinIdeal

/-- A polynomial `p : BoolPoly m` is supported on variable set `V : Finset (Fin m)`
(`p ∈ BoolPoly(V)`) iff every monomial in its canonical support `p.supp` is a subset of `V`. -/
def _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.SupportedOn {m : ℕ} (V : Finset (Fin m))
    (p : BoolPoly m) : Prop :=
  ∀ S ∈ p.supp, S ⊆ V

theorem _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.supportedOn_mono {m : ℕ}
    {V W : Finset (Fin m)} {p : BoolPoly m}
    (hVW : V ⊆ W) (hp : p.SupportedOn V) : p.SupportedOn W :=
  fun S hS => (hp S hS).trans hVW

@[simp] theorem _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.supportedOn_zero {m : ℕ}
    (V : Finset (Fin m)) :
    (0 : BoolPoly m).SupportedOn V := by
  intro S hS; simp at hS

@[simp] theorem _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.supportedOn_one {m : ℕ}
    (V : Finset (Fin m)) :
    (1 : BoolPoly m).SupportedOn V := by
  intro S hS
  have hEq : S = ∅ := by simpa using hS
  subst hEq; exact Finset.empty_subset V

@[simp] theorem _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.supportedOn_const {m : ℕ}
    (V : Finset (Fin m)) (c : ZMod 2) :
    (BoolPoly.const c).SupportedOn V := by
  unfold BoolPoly.const
  split_ifs
  · exact BoolPoly.supportedOn_zero V
  · exact BoolPoly.supportedOn_one V

@[simp] theorem _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.supportedOn_monomial {m : ℕ}
    (V S : Finset (Fin m)) :
    (BoolPoly.monomial S).SupportedOn V ↔ S ⊆ V := by
  simp [BoolPoly.SupportedOn, BoolPoly.monomial]

@[simp] theorem _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.supportedOn_var {m : ℕ}
    (V : Finset (Fin m)) (a : Fin m) :
    (BoolPoly.var a).SupportedOn V ↔ a ∈ V := by
  simp [BoolPoly.var]

theorem _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.supportedOn_add {m : ℕ}
    {V : Finset (Fin m)} {p q : BoolPoly m}
    (hp : p.SupportedOn V) (hq : q.SupportedOn V) : (p + q).SupportedOn V := by
  intro S hS
  have hmem : S ∈ symmDiff p.supp q.supp := hS
  rw [Finset.mem_symmDiff] at hmem
  rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact hp S h1
  · exact hq S h2

theorem _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.supportedOn_mul {m : ℕ}
    {V : Finset (Fin m)} {p q : BoolPoly m}
    (hp : p.SupportedOn V) (hq : q.SupportedOn V) : (p * q).SupportedOn V := by
  intro S hS
  have hmem := (Finset.mem_filter.mp hS).1
  rcases Finset.mem_biUnion.mp hmem with ⟨A, hA, hImg⟩
  rcases Finset.mem_image.mp hImg with ⟨B, hB, rfl⟩
  exact Finset.union_subset (hp A hA) (hq B hB)

theorem _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.supportedOn_sum {m : ℕ} {ι : Type*}
    (V : Finset (Fin m)) (s : Finset ι)
    (f : ι → BoolPoly m) (hf : ∀ i ∈ s, (f i).SupportedOn V) :
    (∑ i ∈ s, f i).SupportedOn V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact BoolPoly.supportedOn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Evaluation of a polynomial supported on `V` depends only on coordinates in `V`. -/
theorem _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.eval_eq_of_supportedOn {m : ℕ}
    {V : Finset (Fin m)} {p : BoolPoly m}
    (hp : p.SupportedOn V) {x x' : Fin m → ZMod 2} (hEq : ∀ v ∈ V, x v = x' v) :
    p.eval x = p.eval x' := by
  unfold BoolPoly.eval
  refine Finset.sum_congr rfl fun S hS => Finset.prod_congr rfl fun v hv => hEq v (hp S hS hv)

private theorem notMem_of_mem_subst_zero {m : ℕ} (a : Fin m) (p : BoolPoly m)
    {T : Finset (Fin m)} (hT : T ∈ (p.subst a 0).supp) : a ∉ T := by
  intro haT
  have h1 : (p.subst a 0).coeff T = 1 := (BoolPoly.coeff_eq_one_iff _ _).mpr hT
  have h0 : (p.subst a 0).coeff T = 0 := by
    unfold BoolPoly.subst
    rw [BoolPoly.coeff_sum]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases haS : a ∈ S
    · simp [haS]
    · have hne : T ≠ S := fun h => haS (h ▸ haT)
      simp [haS, hne]
  rw [h0] at h1
  exact absurd h1 (by decide)

private theorem eval_subst_zero_eq_update {m : ℕ} (a : Fin m) (p : BoolPoly m)
    (x : Fin m → ZMod 2) :
    (p.subst a 0).eval x = p.eval (Function.update x a 0) := by
  let x' : Fin m → ZMod 2 := Function.update x a 0
  have hx'a : x' a = 0 := by simp [x']
  have h1 : (p.subst a 0).eval x = (p.subst a 0).eval x' := by
    unfold BoolPoly.eval
    refine Finset.sum_congr rfl fun T hT => Finset.prod_congr rfl fun v hv => ?_
    have hne : v ≠ a := fun h => notMem_of_mem_subst_zero a p hT (h ▸ hv)
    simp [x', Function.update_of_ne hne]
  rw [h1, BoolPoly.eval_subst a 0 p x' hx'a]

/-- **Exact Evaluation Characterization of Variable Support (`BoolPoly.supportedOn_iff_eval_indep`):**
`p ∈ BoolPoly(V)` if and only if `p.eval` depends solely on coordinates inside `V`. -/
theorem _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.supportedOn_iff_eval_indep {m : ℕ}
    (V : Finset (Fin m)) (p : BoolPoly m) :
    p.SupportedOn V ↔ ∀ x x' : Fin m → ZMod 2, (∀ v ∈ V, x v = x' v) → p.eval x = p.eval x' := by
  constructor
  · intro hp x x' hEq
    exact BoolPoly.eval_eq_of_supportedOn hp hEq
  · intro hindep S hS a haS
    by_contra haV
    have hEq : p = p.subst a 0 := by
      apply BoolPoly.ext_eval
      intro x
      rw [eval_subst_zero_eq_update]
      refine hindep x (Function.update x a 0) fun v hv => ?_
      have hne : v ≠ a := fun h => haV (h ▸ hv)
      simp [Function.update_of_ne hne]
    rw [hEq] at hS
    exact notMem_of_mem_subst_zero a p hS haS

/-- Canonical single-pin `Goldreich4` polynomial `x_{a₁} + x_{a₂} + x_b x_c + c₀ ∈ BoolPoly m`. -/
def goldreich4PinPoly {m : ℕ} (a₁ a₂ b c : Fin m) (c₀ : ZMod 2) : BoolPoly m :=
  BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.var b * BoolPoly.var c + BoolPoly.const c₀

/-- Exact identification of `pinPoly spec.toPrinter y i` with `goldreich4PinPoly`. -/
theorem pinPoly_goldreich4_eq {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) :
    pinPoly spec.toPrinter y i =
      goldreich4PinPoly (spec.a₁ i) (spec.a₂ i) (spec.b i) (spec.c i) (spec.constBit i + y i) := by
  apply BoolPoly.ext_eval
  intro x
  rw [eval_pinPoly, spec.eval_eq]
  simp only [goldreich4PinPoly, BoolPoly.eval_add, BoolPoly.eval_var, BoolPoly.eval_mul,
    BoolPoly.eval_const]
  ring

theorem pinPoly_goldreich4_supportedOn {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) :
    (pinPoly spec.toPrinter y i).SupportedOn (spec.vars i) := by
  rw [pinPoly_goldreich4_eq]
  unfold goldreich4PinPoly
  refine BoolPoly.supportedOn_add (BoolPoly.supportedOn_add (BoolPoly.supportedOn_add ?_ ?_) ?_) ?_
  · simp [Goldreich4Spec.vars]
  · simp [Goldreich4Spec.vars]
  · exact BoolPoly.supportedOn_mul (by simp [Goldreich4Spec.vars]) (by simp [Goldreich4Spec.vars])
  · exact BoolPoly.supportedOn_const _ _

/-- **Exact `x² = x` Quadratic Wedge Generators & Annihilators (`goldreich4_pin_wedge_identities`):**
For any `Goldreich4` pin `p = x_{a₁} + x_{a₂} + x_b x_c + c₀`:
1. `x_b * p = x_b * (x_{a₁} + x_{a₂} + x_c + c₀)` (degree `≤ 2`, zero degree-3 leakage!);
2. `x_c * p = x_c * (x_{a₁} + x_{a₂} + x_b + c₀)` (degree `≤ 2`, zero degree-3 leakage!);
3. `(x_b + 1) * p = (x_b + 1) * (x_{a₁} + x_{a₂} + c₀)` (degree `≤ 2`, eliminates `c` completely!);
4. `(x_c + 1) * p = (x_c + 1) * (x_{a₁} + x_{a₂} + c₀)` (degree `≤ 2`, eliminates `b` completely!). -/
theorem goldreich4_pin_wedge_identities {m : ℕ} (a₁ a₂ b c : Fin m) (c₀ : ZMod 2) :
    let p := goldreich4PinPoly a₁ a₂ b c c₀
    BoolPoly.var b * p =
      BoolPoly.var b * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.var c + BoolPoly.const c₀) ∧
    (BoolPoly.var b * p).deg ≤ 2 ∧
    BoolPoly.var c * p =
      BoolPoly.var c * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.var b + BoolPoly.const c₀) ∧
    (BoolPoly.var c * p).deg ≤ 2 ∧
    (BoolPoly.var b + 1) * p =
      (BoolPoly.var b + 1) * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.const c₀) ∧
    ((BoolPoly.var b + 1) * p).deg ≤ 2 ∧
    (BoolPoly.var c + 1) * p =
      (BoolPoly.var c + 1) * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.const c₀) ∧
    ((BoolPoly.var c + 1) * p).deg ≤ 2 := by
  intro p
  have hb_eq : BoolPoly.var b * p =
      BoolPoly.var b * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.var c + BoolPoly.const c₀) := by
    dsimp [p, goldreich4PinPoly]
    calc BoolPoly.var b * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.var b * BoolPoly.var c + BoolPoly.const c₀)
        = BoolPoly.var b * BoolPoly.var a₁ + BoolPoly.var b * BoolPoly.var a₂ +
          (BoolPoly.var b * BoolPoly.var b) * BoolPoly.var c + BoolPoly.var b * BoolPoly.const c₀ := by ring
      _ = BoolPoly.var b * BoolPoly.var a₁ + BoolPoly.var b * BoolPoly.var a₂ +
          BoolPoly.var b * BoolPoly.var c + BoolPoly.var b * BoolPoly.const c₀ := by rw [BoolPoly.var_mul_self]
      _ = BoolPoly.var b * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.var c + BoolPoly.const c₀) := by ring
  have hc_eq : BoolPoly.var c * p =
      BoolPoly.var c * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.var b + BoolPoly.const c₀) := by
    dsimp [p, goldreich4PinPoly]
    calc BoolPoly.var c * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.var b * BoolPoly.var c + BoolPoly.const c₀)
        = BoolPoly.var c * BoolPoly.var a₁ + BoolPoly.var c * BoolPoly.var a₂ +
          BoolPoly.var b * (BoolPoly.var c * BoolPoly.var c) + BoolPoly.var c * BoolPoly.const c₀ := by ring
      _ = BoolPoly.var c * BoolPoly.var a₁ + BoolPoly.var c * BoolPoly.var a₂ +
          BoolPoly.var b * BoolPoly.var c + BoolPoly.var c * BoolPoly.const c₀ := by rw [BoolPoly.var_mul_self]
      _ = BoolPoly.var c * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.var b + BoolPoly.const c₀) := by ring
  have hb1_eq : (BoolPoly.var b + 1) * p =
      (BoolPoly.var b + 1) * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.const c₀) := by
    dsimp [p, goldreich4PinPoly]
    have hkill : (BoolPoly.var b + 1) * (BoolPoly.var b * BoolPoly.var c) = 0 := by
      calc (BoolPoly.var b + 1) * (BoolPoly.var b * BoolPoly.var c)
          = (BoolPoly.var b * BoolPoly.var b + BoolPoly.var b) * BoolPoly.var c := by ring
        _ = (BoolPoly.var b + BoolPoly.var b) * BoolPoly.var c := by rw [BoolPoly.var_mul_self]
        _ = 0 := by rw [BoolPoly.add_self, zero_mul]
    calc (BoolPoly.var b + 1) * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.var b * BoolPoly.var c + BoolPoly.const c₀)
        = (BoolPoly.var b + 1) * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.const c₀) +
          (BoolPoly.var b + 1) * (BoolPoly.var b * BoolPoly.var c) := by ring
      _ = (BoolPoly.var b + 1) * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.const c₀) := by
          rw [hkill, add_zero]
  have hc1_eq : (BoolPoly.var c + 1) * p =
      (BoolPoly.var c + 1) * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.const c₀) := by
    dsimp [p, goldreich4PinPoly]
    have hkill : (BoolPoly.var c + 1) * (BoolPoly.var b * BoolPoly.var c) = 0 := by
      calc (BoolPoly.var c + 1) * (BoolPoly.var b * BoolPoly.var c)
          = BoolPoly.var b * (BoolPoly.var c * BoolPoly.var c + BoolPoly.var c) := by ring
        _ = BoolPoly.var b * (BoolPoly.var c + BoolPoly.var c) := by rw [BoolPoly.var_mul_self]
        _ = 0 := by rw [BoolPoly.add_self, mul_zero]
    calc (BoolPoly.var c + 1) * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.var b * BoolPoly.var c + BoolPoly.const c₀)
        = (BoolPoly.var c + 1) * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.const c₀) +
          (BoolPoly.var c + 1) * (BoolPoly.var b * BoolPoly.var c) := by ring
      _ = (BoolPoly.var c + 1) * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.const c₀) := by
          rw [hkill, add_zero]
  have hdeg_lin3 : ∀ u v w : Fin m, (BoolPoly.var u + BoolPoly.var v + BoolPoly.var w + BoolPoly.const c₀).deg ≤ 1 := by
    intro u v w
    refine le_trans (BoolPoly.deg_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (BoolPoly.deg_add_le _ _) (max_le ?_ (by simp))
    exact le_trans (BoolPoly.deg_add_le _ _) (by simp)
  have hdeg_lin2 : (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.const c₀).deg ≤ 1 := by
    refine le_trans (BoolPoly.deg_add_le _ _) (max_le ?_ (by simp))
    exact le_trans (BoolPoly.deg_add_le _ _) (by simp)
  have hdeg_v1 : ∀ u : Fin m, (BoolPoly.var u + 1).deg ≤ 1 := fun u =>
    le_trans (BoolPoly.deg_add_le _ _) (by simp)
  refine ⟨hb_eq, ?_, hc_eq, ?_, hb1_eq, ?_, hc1_eq, ?_⟩
  · rw [hb_eq]
    have h1 := BoolPoly.deg_mul_le (BoolPoly.var b)
      (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.var c + BoolPoly.const c₀)
    have h2 := hdeg_lin3 a₁ a₂ c
    simp only [BoolPoly.deg_var] at h1; omega
  · rw [hc_eq]
    have h1 := BoolPoly.deg_mul_le (BoolPoly.var c)
      (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.var b + BoolPoly.const c₀)
    have h2 := hdeg_lin3 a₁ a₂ b
    simp only [BoolPoly.deg_var] at h1; omega
  · rw [hb1_eq]
    have h1 := BoolPoly.deg_mul_le (BoolPoly.var b + 1)
      (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.const c₀)
    have h2 := hdeg_v1 b; omega
  · rw [hc1_eq]
    have h1 := BoolPoly.deg_mul_le (BoolPoly.var c + 1)
      (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.const c₀)
    have h2 := hdeg_v1 c; omega

/-- **No-Leak Theorem Under Missing Linear Pivot or Missing Quadratic Pair
(`goldreich4_pin_no_leak_of_missing_linear_or_both_quad`):**
If `a₁, a₂, b, c` are pairwise distinct and `A : Finset (Fin m)` omits `a₁`, omits `a₂`, OR
omits BOTH `b` and `c`, then NO nonzero multiple `q * p` is supported on `A`. -/
theorem goldreich4_pin_no_leak_of_missing_linear_or_both_quad {m : ℕ}
    {a₁ a₂ b c : Fin m}
    (hdist : a₁ ≠ a₂ ∧ a₁ ≠ b ∧ a₁ ≠ c ∧ a₂ ≠ b ∧ a₂ ≠ c ∧ b ≠ c)
    (c₀ : ZMod 2) {A : Finset (Fin m)}
    (hmiss : a₁ ∉ A ∨ a₂ ∉ A ∨ (b ∉ A ∧ c ∉ A))
    (q : BoolPoly m) (hsupp : (q * goldreich4PinPoly a₁ a₂ b c c₀).SupportedOn A) :
    q * goldreich4PinPoly a₁ a₂ b c c₀ = 0 := by
  let p := goldreich4PinPoly a₁ a₂ b c c₀
  apply BoolPoly.ext_eval
  intro x
  rw [BoolPoly.eval_zero]
  rcases hmiss with ha1 | ha2 | ⟨hbA, hcA⟩
  · let x' := Function.update x a₁ (x a₂ + x b * x c + c₀)
    have hAgree : ∀ v ∈ A, x v = x' v := fun v hv => by
      have hne : v ≠ a₁ := fun h => ha1 (h ▸ hv)
      simp [x', Function.update_of_ne hne]
    have hp0 : p.eval x' = 0 := by
      simp only [p, goldreich4PinPoly, BoolPoly.eval_add, BoolPoly.eval_var, BoolPoly.eval_mul,
        BoolPoly.eval_const, x', Function.update_self, Function.update_of_ne hdist.1.symm,
        Function.update_of_ne hdist.2.1.symm, Function.update_of_ne hdist.2.2.1.symm]
      calc x a₂ + x b * x c + c₀ + x a₂ + x b * x c + c₀
          = (x a₂ + x a₂) + (x b * x c + x b * x c) + (c₀ + c₀) := by ring
        _ = 0 := by simp [f2_add_self]
    rw [BoolPoly.eval_eq_of_supportedOn hsupp hAgree, BoolPoly.eval_mul, hp0, mul_zero]
  · let x' := Function.update x a₂ (x a₁ + x b * x c + c₀)
    have hAgree : ∀ v ∈ A, x v = x' v := fun v hv => by
      have hne : v ≠ a₂ := fun h => ha2 (h ▸ hv)
      simp [x', Function.update_of_ne hne]
    have hp0 : p.eval x' = 0 := by
      simp only [p, goldreich4PinPoly, BoolPoly.eval_add, BoolPoly.eval_var, BoolPoly.eval_mul,
        BoolPoly.eval_const, x', Function.update_self, Function.update_of_ne hdist.1,
        Function.update_of_ne hdist.2.2.2.1.symm, Function.update_of_ne hdist.2.2.2.2.1.symm]
      calc x a₁ + (x a₁ + x b * x c + c₀) + x b * x c + c₀
          = (x a₁ + x a₁) + (x b * x c + x b * x c) + (c₀ + c₀) := by ring
        _ = 0 := by simp [f2_add_self]
    rw [BoolPoly.eval_eq_of_supportedOn hsupp hAgree, BoolPoly.eval_mul, hp0, mul_zero]
  · let val : ZMod 2 := x a₁ + x a₂ + c₀
    let x' := Function.update (Function.update x b val) c val
    have hAgree : ∀ v ∈ A, x v = x' v := fun v hv => by
      have hvb : v ≠ b := fun h => hbA (h ▸ hv)
      have hvc : v ≠ c := fun h => hcA (h ▸ hv)
      simp [x', Function.update_of_ne hvc, Function.update_of_ne hvb]
    have hsq : val * val = val := by rcases f2_eq_zero_or_one val with h | h <;> simp [h]
    have hp0 : p.eval x' = 0 := by
      simp only [p, goldreich4PinPoly, BoolPoly.eval_add, BoolPoly.eval_var, BoolPoly.eval_mul,
        BoolPoly.eval_const, x', Function.update_self, Function.update_of_ne hdist.2.1,
        Function.update_of_ne hdist.2.2.1, Function.update_of_ne hdist.2.2.2.1,
        Function.update_of_ne hdist.2.2.2.2.1, Function.update_of_ne hdist.2.2.2.2.2]
      rw [hsq]
      dsimp [val]
      calc x a₁ + x a₂ + (x a₁ + x a₂ + c₀) + c₀
          = (x a₁ + x a₁) + (x a₂ + x a₂) + (c₀ + c₀) := by ring
        _ = 0 := by simp [f2_add_self]
    rw [BoolPoly.eval_eq_of_supportedOn hsupp hAgree, BoolPoly.eval_mul, hp0, mul_zero]

/-- Both quadratic annihilators `(var b + 1) * p` and `(var c + 1) * p` are nonzero degree-2
elements supported purely on `{a₁, a₂, b}` and `{a₁, a₂, c}` respectively! -/
theorem goldreich4_pin_quad_annihilator_leaks {m : ℕ}
    {a₁ a₂ b c : Fin m}
    (hdist : a₁ ≠ a₂ ∧ a₁ ≠ b ∧ a₁ ≠ c ∧ a₂ ≠ b ∧ a₂ ≠ c ∧ b ≠ c)
    (c₀ : ZMod 2) :
    let p := goldreich4PinPoly a₁ a₂ b c c₀
    ((BoolPoly.var b + 1) * p ≠ 0 ∧
      ((BoolPoly.var b + 1) * p).SupportedOn {a₁, a₂, b} ∧
      ((BoolPoly.var b + 1) * p).deg = 2) ∧
    ((BoolPoly.var c + 1) * p ≠ 0 ∧
      ((BoolPoly.var c + 1) * p).SupportedOn {a₁, a₂, c} ∧
      ((BoolPoly.var c + 1) * p).deg = 2) := by
  intro p
  have hw := goldreich4_pin_wedge_identities a₁ a₂ b c c₀
  have hcheck : ∀ u : Fin m, a₁ ≠ u → a₂ ≠ u →
      let q := (BoolPoly.var u + 1) * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.const c₀)
      q ≠ 0 ∧ q.SupportedOn {a₁, a₂, u} ∧ q.deg = 2 := by
    intro u ha1u ha2u q
    have hsupp : q.SupportedOn {a₁, a₂, u} := by
      refine BoolPoly.supportedOn_mul
        (BoolPoly.supportedOn_add (by simp) (BoolPoly.supportedOn_one _))
        (BoolPoly.supportedOn_add (BoolPoly.supportedOn_add (by simp) (by simp))
          (BoolPoly.supportedOn_const _ _))
    have hcoeff : q.coeff {u, a₁} = 1 := by
      have hq_exp : q = BoolPoly.monomial {u, a₁} + BoolPoly.monomial {u, a₂} +
          BoolPoly.const c₀ * BoolPoly.var u + BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.const c₀ := by
        dsimp [q]
        have hm1 : BoolPoly.var u * BoolPoly.var a₁ = BoolPoly.monomial {u, a₁} := by
          unfold BoolPoly.var; rw [BoolPoly.monomial_mul_monomial]; rfl
        have hm2 : BoolPoly.var u * BoolPoly.var a₂ = BoolPoly.monomial {u, a₂} := by
          unfold BoolPoly.var; rw [BoolPoly.monomial_mul_monomial]; rfl
        calc (BoolPoly.var u + 1) * (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.const c₀)
            = BoolPoly.var u * BoolPoly.var a₁ + BoolPoly.var u * BoolPoly.var a₂ +
              BoolPoly.const c₀ * BoolPoly.var u + BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.const c₀ := by ring
          _ = _ := by rw [hm1, hm2]
      rw [hq_exp]
      have hne_ua1_ua2 : ({u, a₁} : Finset (Fin m)) ≠ {u, a₂} := by
        intro hEq
        have hmem : a₁ ∈ ({u, a₂} : Finset (Fin m)) := hEq ▸ (by simp)
        simp [ha1u, hdist.1] at hmem
      have hcard2 : ({u, a₁} : Finset (Fin m)).card = 2 := Finset.card_pair ha1u.symm
      have hne_emp : ({u, a₁} : Finset (Fin m)) ≠ ∅ := by
        intro h; rw [h] at hcard2; simp at hcard2
      have hne_s : ∀ v : Fin m, ({u, a₁} : Finset (Fin m)) ≠ {v} := fun v h => by
        rw [h, Finset.card_singleton] at hcard2; omega
      rw [BoolPoly.coeff_add, BoolPoly.coeff_add, BoolPoly.coeff_add, BoolPoly.coeff_add,
        BoolPoly.coeff_add, ← BoolPoly.smul_eq_const_mul, BoolPoly.coeff_smul]
      simp [BoolPoly.var, hne_ua1_ua2, hne_emp, hne_s]
    have hmem : ({u, a₁} : Finset (Fin m)) ∈ q.supp := (BoolPoly.coeff_eq_one_iff q _).mp hcoeff
    have hne0 : q ≠ 0 := fun h0 => by rw [h0] at hmem; simp at hmem
    have hdeg_ge : 2 ≤ q.deg := by
      have := BoolPoly.card_le_deg hmem
      rwa [Finset.card_pair ha1u.symm] at this
    have hdeg_le : q.deg ≤ 2 := by
      dsimp only [q]
      have h1 := BoolPoly.deg_mul_le (BoolPoly.var u + 1)
        (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.const c₀)
      have hv1 : (BoolPoly.var u + 1).deg ≤ 1 := le_trans (BoolPoly.deg_add_le _ _) (by simp)
      have hl : (BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.const c₀).deg ≤ 1 :=
        le_trans (BoolPoly.deg_add_le _ _) (max_le (le_trans (BoolPoly.deg_add_le _ _) (by simp)) (by simp))
      omega
    exact ⟨hne0, hsupp, le_antisymm hdeg_le hdeg_ge⟩
  have hb := hcheck b hdist.2.1 hdist.2.2.2.1
  have hc := hcheck c hdist.2.2.1 hdist.2.2.2.2.1
  rw [← hw.2.2.2.2.1] at hb
  rw [← hw.2.2.2.2.2.2.1] at hc
  exact ⟨hb, hc⟩

/-- **Exact Proper-Subset Leak Classification (`goldreich4_pin_proper_subset_leak_iff`):**
For any `Goldreich4` pin `p = x_{a₁} + x_{a₂} + x_b x_c + c₀` with pairwise distinct wires
`{a₁, a₂, b, c}` and ANY proper subset `A ⊂ {a₁, a₂, b, c}`:
there exists a nonzero multiple `q * p` supported on `A` IF AND ONLY IF `A = {a₁, a₂, b}` or
`A = {a₁, a₂, c}`! -/
theorem goldreich4_pin_proper_subset_leak_iff {m : ℕ}
    {a₁ a₂ b c : Fin m}
    (hdist : a₁ ≠ a₂ ∧ a₁ ≠ b ∧ a₁ ≠ c ∧ a₂ ≠ b ∧ a₂ ≠ c ∧ b ≠ c)
    (c₀ : ZMod 2) {A : Finset (Fin m)}
    (hproper : A ⊂ ({a₁, a₂, b, c} : Finset (Fin m))) :
    (∃ q : BoolPoly m, q * goldreich4PinPoly a₁ a₂ b c c₀ ≠ 0 ∧
      (q * goldreich4PinPoly a₁ a₂ b c c₀).SupportedOn A) ↔
    (A = {a₁, a₂, b} ∨ A = {a₁, a₂, c}) := by
  have hsub : A ⊆ {a₁, a₂, b, c} := hproper.subset
  have hne : A ≠ {a₁, a₂, b, c} := hproper.ne
  constructor
  · rintro ⟨q, hqne, hqsupp⟩
    by_cases ha1 : a₁ ∈ A
    · by_cases ha2 : a₂ ∈ A
      · by_cases hb : b ∈ A
        · by_cases hc : c ∈ A
          · exfalso
            apply hne
            apply Finset.Subset.antisymm hsub
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl <;> assumption
          · left
            ext v
            constructor
            · intro hv
              have hvm := hsub hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hvm ⊢
              rcases hvm with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact (hc hv).elim
            · intro hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> assumption
        · by_cases hc : c ∈ A
          · right
            ext v
            constructor
            · intro hv
              have hvm := hsub hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hvm ⊢
              rcases hvm with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact (hb hv).elim
              · exact Or.inr (Or.inr rfl)
            · intro hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> assumption
          · exact (hqne (goldreich4_pin_no_leak_of_missing_linear_or_both_quad hdist c₀
              (Or.inr (Or.inr ⟨hb, hc⟩)) q hqsupp)).elim
      · exact (hqne (goldreich4_pin_no_leak_of_missing_linear_or_both_quad hdist c₀
          (Or.inr (Or.inl ha2)) q hqsupp)).elim
    · exact (hqne (goldreich4_pin_no_leak_of_missing_linear_or_both_quad hdist c₀
        (Or.inl ha1) q hqsupp)).elim
  · intro hA
    have hleaks := goldreich4_pin_quad_annihilator_leaks hdist c₀
    rcases hA with rfl | rfl
    · exact ⟨BoolPoly.var b + 1, hleaks.1.1, hleaks.1.2.1⟩
    · exact ⟨BoolPoly.var c + 1, hleaks.2.1, hleaks.2.2.1⟩

/-- **Exact Single-Pin Algebraic Immunity (`goldreich4_pin_alg_immunity_two`):**
Every nonzero multiple `q * p` of a `Goldreich4` pin polynomial has degree `≥ 2` (`Imm(p) = 2`). -/
theorem goldreich4_pin_alg_immunity_two {m : ℕ}
    {a₁ a₂ b c : Fin m}
    (hdist : a₁ ≠ a₂ ∧ a₁ ≠ b ∧ a₁ ≠ c ∧ a₂ ≠ b ∧ a₂ ≠ c ∧ b ≠ c)
    (c₀ : ZMod 2) (q : BoolPoly m) (hne : q * goldreich4PinPoly a₁ a₂ b c c₀ ≠ 0) :
    2 ≤ (q * goldreich4PinPoly a₁ a₂ b c c₀).deg := by
  by_contra hlt
  have hle1 : (q * goldreich4PinPoly a₁ a₂ b c c₀).deg ≤ 1 := by omega
  let g := q * goldreich4PinPoly a₁ a₂ b c c₀
  have hg_lin : ∀ x : Fin m → ZMod 2,
      g.eval x = g.coeff ∅ + ∑ v : Fin m, g.coeff {v} * x v := by
    intro x
    rw [BoolPoly.eval_eq_univ_sum]
    let T : Finset (Finset (Fin m)) :=
      insert ∅ (Finset.univ.image fun v : Fin m => ({v} : Finset (Fin m)))
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · have hnot : (∅ : Finset (Fin m)) ∉ Finset.univ.image fun v : Fin m => ({v} : Finset (Fin m)) := by
        simp
      rw [Finset.sum_insert hnot]
      simp only [Finset.prod_empty, mul_one]
      congr 1
      rw [Finset.sum_image (fun u _ v _ h => Finset.singleton_injective h)]
      refine Finset.sum_congr rfl fun v _ => by simp
    · intro S _ hS
      have hS0 : S ≠ ∅ := fun h => hS (by simp [T, h])
      have hS1 : ∀ v : Fin m, S ≠ {v} := fun v hv => hS (by simp [T, hv])
      have hgt1 : 1 < S.card := by
        have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
        by_contra hle
        have hc1 : S.card = 1 := by omega
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc1
        exact hS1 v hv
      have hc0 : g.coeff S = 0 := by
        rw [BoolPoly.coeff_eq_zero_iff]
        intro hmem
        have := le_trans (BoolPoly.card_le_deg hmem) hle1
        omega
      rw [hc0, zero_mul]
  -- Evaluate `g` on the 4-point cube `(x b, x c) ∈ {0,1}²` solving `p = 0` via `a₁`.
  let mkPt : ZMod 2 → ZMod 2 → (Fin m → ZMod 2) := fun xb xc =>
    Function.update (Function.update (Function.update (fun _ => 0) b xb) c xc) a₁ (xb * xc + c₀)
  have hmk_sol : ∀ xb xc : ZMod 2, (goldreich4PinPoly a₁ a₂ b c c₀).eval (mkPt xb xc) = 0 := by
    intro xb xc
    simp only [goldreich4PinPoly, BoolPoly.eval_add, BoolPoly.eval_var, BoolPoly.eval_mul,
      BoolPoly.eval_const, mkPt, Function.update_self, Function.update_of_ne hdist.1.symm,
      Function.update_of_ne hdist.2.1.symm, Function.update_of_ne hdist.2.2.1.symm,
      Function.update_of_ne hdist.2.2.2.1, Function.update_of_ne hdist.2.2.2.2.1,
      Function.update_of_ne hdist.2.2.2.2.2]
    calc xb * xc + c₀ + 0 + xb * xc + c₀
        = (xb * xc + xb * xc) + (c₀ + c₀) := by ring
      _ = 0 := by simp [f2_add_self]
  have hg_zero : ∀ xb xc : ZMod 2, g.eval (mkPt xb xc) = 0 := fun xb xc => by
    dsimp [g]; rw [BoolPoly.eval_mul, hmk_sol xb xc, mul_zero]
  -- Taking the 2D discrete derivative `g(0,0) + g(1,0) + g(0,1) + g(1,1)` extracts `g.coeff {a₁}`!
  have hsum4 : g.eval (mkPt 0 0) + g.eval (mkPt 1 0) + g.eval (mkPt 0 1) + g.eval (mkPt 1 1) =
      g.coeff {a₁} := by
    simp_rw [hg_lin]
    have h4 : ∀ z : ZMod 2, z + z + z + z = 0 := fun z => by
      calc z + z + z + z = (z + z) + (z + z) := by ring
        _ = 0 := by simp [f2_add_self]
    have hcol : ∀ v : Fin m,
        g.coeff {v} * (mkPt 0 0 v + mkPt 1 0 v + mkPt 0 1 v + mkPt 1 1 v) =
          if v = a₁ then g.coeff {a₁} else 0 := by
      intro v
      by_cases hva1 : v = a₁
      · subst hva1
        simp only [mkPt, Function.update_self, ↓reduceIte]
        have h1 : (0 * 0 + c₀) + (1 * 0 + c₀) + (0 * 1 + c₀) + (1 * 1 + c₀) = (1 : ZMod 2) := by
          calc (0 * 0 + c₀) + (1 * 0 + c₀) + (0 * 1 + c₀) + (1 * 1 + c₀)
              = 1 + (c₀ + c₀ + c₀ + c₀) := by ring
            _ = 1 := by rw [h4, add_zero]
        rw [h1, mul_one]
      · simp only [hva1, ↓reduceIte]
        by_cases hvc : v = c
        · subst hvc
          simp [mkPt, hva1, f2_add_self]
        · by_cases hvb : v = b
          · subst hvb
            simp [mkPt, hva1, hvc, f2_add_self]
          · simp [mkPt, hva1, hvc, hvb]
    calc (g.coeff ∅ + ∑ v : Fin m, g.coeff {v} * mkPt 0 0 v) +
          (g.coeff ∅ + ∑ v : Fin m, g.coeff {v} * mkPt 1 0 v) +
          (g.coeff ∅ + ∑ v : Fin m, g.coeff {v} * mkPt 0 1 v) +
          (g.coeff ∅ + ∑ v : Fin m, g.coeff {v} * mkPt 1 1 v)
        = (g.coeff ∅ + g.coeff ∅ + g.coeff ∅ + g.coeff ∅) +
          ∑ v : Fin m, g.coeff {v} * (mkPt 0 0 v + mkPt 1 0 v + mkPt 0 1 v + mkPt 1 1 v) := by
          simp only [mul_add, Finset.sum_add_distrib]; ring
      _ = ∑ v : Fin m, if v = a₁ then g.coeff {a₁} else 0 := by
          rw [h4, zero_add]; exact Finset.sum_congr rfl fun v _ => hcol v
      _ = g.coeff {a₁} := by simp
  have ha1_zero : g.coeff {a₁} = 0 := by
    rw [← hsum4, hg_zero 0 0, hg_zero 1 0, hg_zero 0 1, hg_zero 1 1]
    simp
  -- Since `g.deg ≤ 1` and `g.coeff {a₁} = 0`, `g` is supported on `Finset.univ.erase a₁`!
  have hg_supp : g.SupportedOn (Finset.univ.erase a₁) := by
    intro S hS
    have hcard : S.card ≤ 1 := le_trans (BoolPoly.card_le_deg hS) hle1
    intro v hv
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
    intro hva1
    subst v
    have hSeq : S = {a₁} := by
      have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨a₁, hv⟩
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (le_antisymm hcard h1)
      have : a₁ = w := Finset.mem_singleton.mp (hw ▸ hv)
      exact hw.trans (by rw [this])
    rw [hSeq] at hS
    exact absurd ((BoolPoly.coeff_eq_one_iff g {a₁}).mpr hS) (by rw [ha1_zero]; decide)
  exact hne (goldreich4_pin_no_leak_of_missing_linear_or_both_quad hdist c₀
    (Or.inl (Finset.notMem_erase a₁ _)) q hg_supp)

/-- Specialization of the exact proper-subset leak classification to any pin `i` of a
`Goldreich4Spec m N Δ_Q`. -/
theorem goldreich4Spec_pin_proper_subset_leak_iff {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2) (i : Fin N)
    {A : Finset (Fin m)} (hproper : A ⊂ spec.vars i) :
    (∃ q : BoolPoly m, q * pinPoly spec.toPrinter y i ≠ 0 ∧
      (q * pinPoly spec.toPrinter y i).SupportedOn A) ↔
    (A = {spec.a₁ i, spec.a₂ i, spec.b i} ∨ A = {spec.a₁ i, spec.a₂ i, spec.c i}) := by
  rw [pinPoly_goldreich4_eq]
  exact goldreich4_pin_proper_subset_leak_iff (spec.hDistinct i) (spec.constBit i + y i) hproper

end Section1SinglePinIdeal

/-! ## Section 2 — Closed-Form Explicit `D = 3` `DualLinear` Functional & All-`m` Stretching `SyzygyDeg3` Impossibility -/

section Section2ClosedFormDeg3Dual

/-- Active degree-2 pair set of pin `k` in our closed-form `D = 3` dual functional:
`A(k) = {{b k, c k}, {b k, a₁ k}, {c k, a₁ k}}`. -/
def _root_.RhoFloor.AvoidPercolationFloor.Goldreich4Spec.activePairs {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (k : Fin N) :
    Finset (Finset (Fin m)) :=
  {{spec.b k, spec.c k}, {spec.b k, spec.a₁ k}, {spec.c k, spec.a₁ k}}

theorem _root_.RhoFloor.AvoidPercolationFloor.Goldreich4Spec.card_and_subset_of_mem_activePairs
    {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) {k : Fin N} {P : Finset (Fin m)}
    (hP : P ∈ spec.activePairs k) :
    P.card = 2 ∧ P ⊆ spec.vars k := by
  have hd := spec.hDistinct k
  simp only [Goldreich4Spec.activePairs, Finset.mem_insert, Finset.mem_singleton] at hP
  rcases hP with rfl | rfl | rfl
  · refine ⟨Finset.card_pair hd.2.2.2.2.2, ?_⟩
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [Goldreich4Spec.vars]
  · refine ⟨Finset.card_pair hd.2.1.symm, ?_⟩
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [Goldreich4Spec.vars]
  · refine ⟨Finset.card_pair hd.2.2.1.symm, ?_⟩
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [Goldreich4Spec.vars]

/-- A `Goldreich4Spec` is **Linear & Wedge-Triangle-Free** iff:
1. `linear`: `(spec.vars i ∩ spec.vars j).card ≤ 1` for all `i ≠ j` (linear hypergraph);
2. `no_wedge_tri`: whenever distinct pins `i ≠ j` share a quadratic variable `u` with remaining
   quadratic variables `w` (in `i`) and `z` (in `j`), NO pin `k` has any of the 4 cross-pairs
   `{z, a₁ i}, {z, a₂ i}, {w, a₁ j}, {w, a₂ j}` in `spec.activePairs k`. -/
structure _root_.RhoFloor.AvoidPercolationFloor.Goldreich4Spec.IsWedgeTriangleFree
    {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) : Prop where
  linear : ∀ i j : Fin N, i ≠ j → (spec.vars i ∩ spec.vars j).card ≤ 1
  no_wedge_tri : ∀ (i j k : Fin N) (u w z : Fin m), i ≠ j →
    ({spec.b i, spec.c i} : Finset (Fin m)) = {u, w} →
    ({spec.b j, spec.c j} : Finset (Fin m)) = {u, z} →
    ({z, spec.a₁ i} : Finset (Fin m)) ∉ spec.activePairs k ∧
    ({z, spec.a₂ i} : Finset (Fin m)) ∉ spec.activePairs k ∧
    ({w, spec.a₁ j} : Finset (Fin m)) ∉ spec.activePairs k ∧
    ({w, spec.a₂ j} : Finset (Fin m)) ∉ spec.activePairs k

/-- Closed-form degree-2 value `E_pair(S) = ∑ k, [S ∈ activePairs k] * (constBit k + y k)`.
On a linear hypergraph, each pair lies in at most one pin's `activePairs`, so this equals
`constBit i + y i` when `S ∈ activePairs i` and `0` otherwise (including whenever `|S| ≠ 2`). -/
def goldreich4PairVal {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (S : Finset (Fin m)) : ZMod 2 :=
  ∑ k : Fin N, if S ∈ spec.activePairs k then spec.constBit k + y k else 0

/-- **Explicit Closed-Form `D = 3` `DualLinear` Functional (`goldreich4ClosedFormDeg3Dual`):**
- `E(∅) = 1`, `E({v}) = 0`;
- `|S| = 2`: `E(S) = goldreich4PairVal spec y S`;
- `|S| = 3`: `E(S) = ∑ i, [{b i, c i} ⊆ S] * ∑ v ∈ S \ {b i, c i}, (E_pair({v, a₁ i}) + E_pair({v, a₂ i}))`;
- `|S| ≥ 4`: `E(S) = 0`. -/
def goldreich4ClosedFormDeg3Dual {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) : DualLinear m where
  evalMon S :=
    if S = ∅ then 1
    else if S.card = 2 then
      goldreich4PairVal spec y S
    else if S.card = 3 then
      ∑ i : Fin N,
        if ({spec.b i, spec.c i} : Finset (Fin m)) ⊆ S then
          ∑ v ∈ S \ {spec.b i, spec.c i},
            (goldreich4PairVal spec y {v, spec.a₁ i} + goldreich4PairVal spec y {v, spec.a₂ i})
        else 0
    else 0

theorem goldreich4ClosedFormDeg3Dual_evalMon_empty {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2) :
    (goldreich4ClosedFormDeg3Dual spec y).evalMon ∅ = 1 := by
  simp [goldreich4ClosedFormDeg3Dual]

theorem goldreich4ClosedFormDeg3Dual_evalMon_singleton {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2) (v : Fin m) :
    (goldreich4ClosedFormDeg3Dual spec y).evalMon {v} = 0 := by
  simp [goldreich4ClosedFormDeg3Dual]

theorem goldreich4PairVal_eq_zero_of_card_ne_two {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2) {S : Finset (Fin m)}
    (hcard : S.card ≠ 2) :
    goldreich4PairVal spec y S = 0 := by
  unfold goldreich4PairVal
  refine Finset.sum_eq_zero fun k _ => ?_
  have hnot : S ∉ spec.activePairs k := fun hmem =>
    hcard (spec.card_and_subset_of_mem_activePairs hmem).1
  simp [hnot]

theorem goldreich4ClosedFormDeg3Dual_evalMon_pair_eq {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2) (u v : Fin m) :
    (goldreich4ClosedFormDeg3Dual spec y).evalMon {u, v} = goldreich4PairVal spec y {u, v} := by
  by_cases huv : u = v
  · subst huv
    have hpair : ({u, u} : Finset (Fin m)) = {u} := by simp
    rw [hpair, goldreich4ClosedFormDeg3Dual_evalMon_singleton,
      goldreich4PairVal_eq_zero_of_card_ne_two spec y (by simp)]
  · have hne : ({u, v} : Finset (Fin m)) ≠ ∅ := by simp
    have hc2 : ({u, v} : Finset (Fin m)).card = 2 := Finset.card_pair huv
    simp [goldreich4ClosedFormDeg3Dual, hne, hc2]

theorem goldreich4PairVal_of_mem_activePairs {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hWTF : spec.IsWedgeTriangleFree)
    (y : Fin N → ZMod 2) {i : Fin N} {P : Finset (Fin m)} (hP : P ∈ spec.activePairs i) :
    goldreich4PairVal spec y P = spec.constBit i + y i := by
  unfold goldreich4PairVal
  have ⟨hPcard, hPsub⟩ := spec.card_and_subset_of_mem_activePairs hP
  rw [Finset.sum_eq_single i]
  · simp [hP]
  · intro k _ hki
    have hnot : P ∉ spec.activePairs k := fun hPk => by
      have hsubk := (spec.card_and_subset_of_mem_activePairs hPk).2
      have hinter : P ⊆ spec.vars i ∩ spec.vars k := Finset.subset_inter hPsub hsubk
      have hle := le_trans (Finset.card_le_card hinter) (hWTF.linear i k hki.symm)
      omega
    simp [hnot]
  · intro hnot; exact (hnot (Finset.mem_univ i)).elim

theorem goldreich4PairVal_of_subset_vars_notMem_activePairs {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hWTF : spec.IsWedgeTriangleFree)
    (y : Fin N → ZMod 2) {i : Fin N} {P : Finset (Fin m)}
    (hcard : P.card = 2) (hsub : P ⊆ spec.vars i) (hnot : P ∉ spec.activePairs i) :
    goldreich4PairVal spec y P = 0 := by
  unfold goldreich4PairVal
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hki : k = i
  · subst hki; simp [hnot]
  · have hnotk : P ∉ spec.activePairs k := fun hPk => by
      have hsubk := (spec.card_and_subset_of_mem_activePairs hPk).2
      have hinter : P ⊆ spec.vars i ∩ spec.vars k := Finset.subset_inter hsub hsubk
      have hle := le_trans (Finset.card_le_card hinter) (hWTF.linear i k (Ne.symm hki))
      omega
    simp [hnotk]

/-- Shared-triple decomposition lemma: if two distinct pins `i ≠ j` both have their quadratic
pairs contained in a 3-element set `T`, then their quadratic pairs form a shared-vertex wedge
`{u, w}` and `{u, z}` with `T \ {b i, c i} = {z}` and `T \ {b j, c j} = {w}`. -/
private theorem shared_triple_wedge_decomp {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) {T : Finset (Fin m)} (hT3 : T.card = 3)
    {i j : Fin N} (hij : i ≠ j)
    (hiT : ({spec.b i, spec.c i} : Finset (Fin m)) ⊆ T)
    (hjT : ({spec.b j, spec.c j} : Finset (Fin m)) ⊆ T) :
    ∃ u w z : Fin m,
      ({spec.b i, spec.c i} : Finset (Fin m)) = {u, w} ∧
      ({spec.b j, spec.c j} : Finset (Fin m)) = {u, z} ∧
      T \ {spec.b i, spec.c i} = {z} ∧
      T \ {spec.b j, spec.c j} = {w} := by
  set Pi : Finset (Fin m) := {spec.b i, spec.c i}
  set Pj : Finset (Fin m) := {spec.b j, spec.c j}
  have hPi2 : Pi.card = 2 := Finset.card_pair (spec.hDistinct i).2.2.2.2.2
  have hPj2 : Pj.card = 2 := Finset.card_pair (spec.hDistinct j).2.2.2.2.2
  have hne : Pi ≠ Pj := spec.hQuadDistinct i j hij
  have hunion_sub : Pi ∪ Pj ⊆ T := Finset.union_subset hiT hjT
  have hunion_le : (Pi ∪ Pj).card ≤ 3 := hT3 ▸ Finset.card_le_card hunion_sub
  have hinter_lt : (Pi ∩ Pj).card < 2 := by
    by_contra hge
    have hle : (Pi ∩ Pj).card ≤ 2 := hPi2 ▸ Finset.card_le_card Finset.inter_subset_left
    have heq2 : (Pi ∩ Pj).card = 2 := by omega
    have h1 : Pi ∩ Pj = Pi := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : Pi ∩ Pj = Pj := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (h1.symm.trans h2)
  have hinc := Finset.card_union_add_card_inter Pi Pj
  have hinter1 : (Pi ∩ Pj).card = 1 := by omega
  have hunion3 : (Pi ∪ Pj).card = 3 := by omega
  have hunion_eq : Pi ∪ Pj = T := Finset.eq_of_subset_of_card_le hunion_sub (by omega)
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hinter1
  have huPi : u ∈ Pi := Finset.mem_of_mem_inter_left (hu ▸ Finset.mem_singleton_self u)
  have huPj : u ∈ Pj := Finset.mem_of_mem_inter_right (hu ▸ Finset.mem_singleton_self u)
  have hwCard : (Pi.erase u).card = 1 := by rw [Finset.card_erase_of_mem huPi, hPi2]
  have hzCard : (Pj.erase u).card = 1 := by rw [Finset.card_erase_of_mem huPj, hPj2]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hwCard
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hzCard
  have hPi_eq : Pi = {u, w} := by
    rw [← Finset.insert_erase huPi, hw]
  have hPj_eq : Pj = {u, z} := by
    rw [← Finset.insert_erase huPj, hz]
  have hwNotPj : w ∉ Pj := by
    intro hwPj
    have hwIn : w ∈ Pi ∩ Pj := Finset.mem_inter.mpr
      ⟨Finset.mem_of_mem_erase (hw ▸ Finset.mem_singleton_self w), hwPj⟩
    rw [hu, Finset.mem_singleton] at hwIn
    exact (Finset.mem_erase.mp (hw ▸ Finset.mem_singleton_self w)).1 hwIn
  have hzNotPi : z ∉ Pi := by
    intro hzPi
    have hzIn : z ∈ Pi ∩ Pj := Finset.mem_inter.mpr
      ⟨hzPi, Finset.mem_of_mem_erase (hz ▸ Finset.mem_singleton_self z)⟩
    rw [hu, Finset.mem_singleton] at hzIn
    exact (Finset.mem_erase.mp (hz ▸ Finset.mem_singleton_self z)).1 hzIn
  have hT_sdiff_i : T \ Pi = {z} := by
    rw [← hunion_eq]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hxPi | hxPj, hxNotPi⟩
      · exact (hxNotPi hxPi).elim
      · rw [hPj_eq, Finset.mem_insert, Finset.mem_singleton] at hxPj
        rcases hxPj with rfl | rfl
        · exact (hxNotPi huPi).elim
        · rfl
    · rintro rfl
      exact ⟨Or.inr (by rw [hPj_eq]; simp), hzNotPi⟩
  have hT_sdiff_j : T \ Pj = {w} := by
    rw [← hunion_eq]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hxPi | hxPj, hxNotPj⟩
      · rw [hPi_eq, Finset.mem_insert, Finset.mem_singleton] at hxPi
        rcases hxPi with rfl | rfl
        · exact (hxNotPj huPj).elim
        · rfl
      · exact (hxNotPj hxPj).elim
    · rintro rfl
      exact ⟨Or.inl (by rw [hPi_eq]; simp), hwNotPj⟩
  exact ⟨u, w, z, hPi_eq, hPj_eq, hT_sdiff_i, hT_sdiff_j⟩

/-- **Exact Degree-3 Consistency Theorem (`goldreich4ClosedFormDeg3Dual_evalMon_triple`):**
Under `spec.IsWedgeTriangleFree`, for EVERY pin `i` and EVERY `v ∉ {b i, c i}`,
`E({v, b i, c i}) = E({v, a₁ i}) + E({v, a₂ i})` with ZERO triple conflicts! -/
theorem goldreich4ClosedFormDeg3Dual_evalMon_triple {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hWTF : spec.IsWedgeTriangleFree)
    (y : Fin N → ZMod 2) (i : Fin N) {v : Fin m}
    (hvb : v ≠ spec.b i) (hvc : v ≠ spec.c i) :
    (goldreich4ClosedFormDeg3Dual spec y).evalMon {v, spec.b i, spec.c i} =
      (goldreich4ClosedFormDeg3Dual spec y).evalMon {v, spec.a₁ i} +
      (goldreich4ClosedFormDeg3Dual spec y).evalMon {v, spec.a₂ i} := by
  rw [goldreich4ClosedFormDeg3Dual_evalMon_pair_eq, goldreich4ClosedFormDeg3Dual_evalMon_pair_eq]
  set T : Finset (Fin m) := {v, spec.b i, spec.c i}
  have hbc : spec.b i ≠ spec.c i := (spec.hDistinct i).2.2.2.2.2
  have hvNot : v ∉ ({spec.b i, spec.c i} : Finset (Fin m)) := by simp [hvb, hvc]
  have hT3 : T.card = 3 := by
    rw [Finset.card_insert_of_notMem hvNot, Finset.card_pair hbc]
  have hTne0 : T ≠ ∅ := by simp [T]
  have hsub_i : ({spec.b i, spec.c i} : Finset (Fin m)) ⊆ T := by
    intro x hx; simp [T, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hsdiff_i : T \ {spec.b i, spec.c i} = {v} := by
    ext x
    simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hnot⟩
      · rfl
      · exact (hnot (Or.inl rfl)).elim
      · exact (hnot (Or.inr rfl)).elim
    · rintro rfl
      exact ⟨Or.inl rfl, by push Not; exact ⟨hvb, hvc⟩⟩
  have hE_T : (goldreich4ClosedFormDeg3Dual spec y).evalMon T =
      ∑ r : Fin N,
        if ({spec.b r, spec.c r} : Finset (Fin m)) ⊆ T then
          ∑ x ∈ T \ {spec.b r, spec.c r},
            (goldreich4PairVal spec y {x, spec.a₁ r} + goldreich4PairVal spec y {x, spec.a₂ r})
        else 0 := by
    simp [goldreich4ClosedFormDeg3Dual, hTne0, hT3]
  rw [hE_T]
  -- Helper: whenever two distinct pins `r ≠ s` both have quadratic pairs inside `T`,
  -- the `r`-summand vanishes identically by `hWTF.no_wedge_tri`!
  have hzero_of_other : ∀ r s : Fin N, r ≠ s →
      ({spec.b r, spec.c r} : Finset (Fin m)) ⊆ T →
      ({spec.b s, spec.c s} : Finset (Fin m)) ⊆ T →
      (∑ x ∈ T \ {spec.b r, spec.c r},
        (goldreich4PairVal spec y {x, spec.a₁ r} + goldreich4PairVal spec y {x, spec.a₂ r})) = 0 := by
    intro r s hrs hrT hsT
    obtain ⟨u, w, z, hr_eq, hs_eq, hr_sdiff, _⟩ := shared_triple_wedge_decomp spec hT3 hrs hrT hsT
    rw [hr_sdiff, Finset.sum_singleton]
    have h1 : goldreich4PairVal spec y {z, spec.a₁ r} = 0 := by
      unfold goldreich4PairVal
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [(hWTF.no_wedge_tri r s k u w z hrs hr_eq hs_eq).1]
    have h2 : goldreich4PairVal spec y {z, spec.a₂ r} = 0 := by
      unfold goldreich4PairVal
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [(hWTF.no_wedge_tri r s k u w z hrs hr_eq hs_eq).2.1]
    rw [h1, h2, add_zero]
  by_cases hother : ∃ j : Fin N, j ≠ i ∧ ({spec.b j, spec.c j} : Finset (Fin m)) ⊆ T
  · -- Case 1: `T` is a shared-vertex wedge between `i` and another pin `j ≠ i`: BOTH sides equal `0`!
    obtain ⟨j, hji, hjT⟩ := hother
    have hLHS : (∑ r : Fin N,
        if ({spec.b r, spec.c r} : Finset (Fin m)) ⊆ T then
          ∑ x ∈ T \ {spec.b r, spec.c r},
            (goldreich4PairVal spec y {x, spec.a₁ r} + goldreich4PairVal spec y {x, spec.a₂ r})
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with hrT
      · by_cases hri : r = i
        · subst hri; exact hzero_of_other r j hji.symm hrT hjT
        · exact hzero_of_other r i hri hrT hsub_i
      · rfl
    have hRHS : goldreich4PairVal spec y {v, spec.a₁ i} + goldreich4PairVal spec y {v, spec.a₂ i} = 0 := by
      have h0 := hzero_of_other i j hji.symm hsub_i hjT
      rw [hsdiff_i, Finset.sum_singleton] at h0
      exact h0
    rw [hLHS, hRHS]
  · -- Case 2: `i` is the UNIQUE pin with `{b r, c r} ⊆ T`!
    push Not at hother
    rw [Finset.sum_eq_single i]
    · simp only [hsub_i, ↓reduceIte, hsdiff_i, Finset.sum_singleton]
    · intro r _ hri
      simp [hother r hri]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim

private theorem dualLinear_eval_const_mul {m : ℕ} (E : DualLinear m) (c : ZMod 2) (p : BoolPoly m) :
    E.eval (BoolPoly.const c * p) = c * E.eval p := by
  rcases f2_eq_zero_or_one c with rfl | rfl
  · simp [BoolPoly.const, show BoolPoly.zero m = 0 from rfl]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [BoolPoly.const, h10, show BoolPoly.one m = 1 from rfl]

/-- `E := goldreich4ClosedFormDeg3Dual spec y` annihilates every pin polynomial `pinPoly spec.toPrinter y i`. -/
theorem goldreich4ClosedFormDeg3Dual_ann_pin {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hWTF : spec.IsWedgeTriangleFree)
    (y : Fin N → ZMod 2) (i : Fin N) :
    (goldreich4ClosedFormDeg3Dual spec y).eval (pinPoly spec.toPrinter y i) = 0 := by
  let E := goldreich4ClosedFormDeg3Dual spec y
  rw [pinPoly_goldreich4_eq]
  unfold goldreich4PinPoly
  have hbc_mon : BoolPoly.var (spec.b i) * BoolPoly.var (spec.c i) =
      BoolPoly.monomial {spec.b i, spec.c i} := by
    unfold BoolPoly.var; rw [BoolPoly.monomial_mul_monomial]; rfl
  have hconst_eq : BoolPoly.const (spec.constBit i + y i) =
      BoolPoly.const (spec.constBit i + y i) * (1 : BoolPoly m) := by simp
  rw [hbc_mon, DualLinear.eval_add, DualLinear.eval_add, DualLinear.eval_add,
    hconst_eq, dualLinear_eval_const_mul, DualLinear.eval_one]
  simp only [BoolPoly.var, DualLinear.eval_monomial,
    goldreich4ClosedFormDeg3Dual_evalMon_empty,
    goldreich4ClosedFormDeg3Dual_evalMon_singleton,
    goldreich4ClosedFormDeg3Dual_evalMon_pair_eq]
  rw [goldreich4PairVal_of_mem_activePairs spec hWTF y (i := i) (by simp [Goldreich4Spec.activePairs])]
  simp

/-- `E := goldreich4ClosedFormDeg3Dual spec y` annihilates every degree-1 shift
`var v * pinPoly spec.toPrinter y i` for ALL `i : Fin N` and ALL `v : Fin m`! -/
theorem goldreich4ClosedFormDeg3Dual_ann_var_pin {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hWTF : spec.IsWedgeTriangleFree)
    (y : Fin N → ZMod 2) (i : Fin N) (v : Fin m) :
    (goldreich4ClosedFormDeg3Dual spec y).eval (BoolPoly.var v * pinPoly spec.toPrinter y i) = 0 := by
  let E := goldreich4ClosedFormDeg3Dual spec y
  rw [pinPoly_goldreich4_eq]
  unfold goldreich4PinPoly
  have hexp :
      BoolPoly.var v * (BoolPoly.var (spec.a₁ i) + BoolPoly.var (spec.a₂ i) +
        BoolPoly.var (spec.b i) * BoolPoly.var (spec.c i) + BoolPoly.const (spec.constBit i + y i)) =
      BoolPoly.monomial {v, spec.a₁ i} + BoolPoly.monomial {v, spec.a₂ i} +
      BoolPoly.monomial {v, spec.b i, spec.c i} +
      BoolPoly.const (spec.constBit i + y i) * BoolPoly.var v := by
    have hm1 : BoolPoly.var v * BoolPoly.var (spec.a₁ i) = BoolPoly.monomial {v, spec.a₁ i} := by
      unfold BoolPoly.var; rw [BoolPoly.monomial_mul_monomial]; rfl
    have hm2 : BoolPoly.var v * BoolPoly.var (spec.a₂ i) = BoolPoly.monomial {v, spec.a₂ i} := by
      unfold BoolPoly.var; rw [BoolPoly.monomial_mul_monomial]; rfl
    have hm3 : BoolPoly.var v * (BoolPoly.var (spec.b i) * BoolPoly.var (spec.c i)) =
        BoolPoly.monomial {v, spec.b i, spec.c i} := by
      unfold BoolPoly.var
      rw [BoolPoly.monomial_mul_monomial, BoolPoly.monomial_mul_monomial]
      rfl
    calc BoolPoly.var v * (BoolPoly.var (spec.a₁ i) + BoolPoly.var (spec.a₂ i) +
          BoolPoly.var (spec.b i) * BoolPoly.var (spec.c i) + BoolPoly.const (spec.constBit i + y i))
        = BoolPoly.var v * BoolPoly.var (spec.a₁ i) + BoolPoly.var v * BoolPoly.var (spec.a₂ i) +
          BoolPoly.var v * (BoolPoly.var (spec.b i) * BoolPoly.var (spec.c i)) +
          BoolPoly.const (spec.constBit i + y i) * BoolPoly.var v := by ring
      _ = _ := by rw [hm1, hm2, hm3]
  rw [hexp, DualLinear.eval_add, DualLinear.eval_add, DualLinear.eval_add,
    dualLinear_eval_const_mul, BoolPoly.var, DualLinear.eval_monomial,
    DualLinear.eval_monomial, DualLinear.eval_monomial, DualLinear.eval_monomial]
  change E.evalMon {v, spec.a₁ i} + E.evalMon {v, spec.a₂ i} +
      E.evalMon {v, spec.b i, spec.c i} + (spec.constBit i + y i) * E.evalMon {v} = 0
  rw [goldreich4ClosedFormDeg3Dual_evalMon_singleton, mul_zero, add_zero]
  have hd := spec.hDistinct i
  by_cases hvb : v = spec.b i
  · subst hvb
    have hset : ({spec.b i, spec.b i, spec.c i} : Finset (Fin m)) = {spec.b i, spec.c i} := by
      ext x; simp
    rw [hset, goldreich4ClosedFormDeg3Dual_evalMon_pair_eq,
      goldreich4ClosedFormDeg3Dual_evalMon_pair_eq,
      goldreich4ClosedFormDeg3Dual_evalMon_pair_eq]
    have h1 : goldreich4PairVal spec y {spec.b i, spec.a₁ i} = spec.constBit i + y i :=
      goldreich4PairVal_of_mem_activePairs spec hWTF y (by simp [Goldreich4Spec.activePairs])
    have h3 : goldreich4PairVal spec y {spec.b i, spec.c i} = spec.constBit i + y i :=
      goldreich4PairVal_of_mem_activePairs spec hWTF y (by simp [Goldreich4Spec.activePairs])
    have hnot2 : ({spec.b i, spec.a₂ i} : Finset (Fin m)) ∉ spec.activePairs i := by
      simp only [Goldreich4Spec.activePairs, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩ <;> intro hEq
      · have hm : spec.a₂ i ∈ ({spec.b i, spec.c i} : Finset (Fin m)) := hEq ▸ (by simp)
        simp [hd.2.2.2.1, hd.2.2.2.2.1] at hm
      · have hm : spec.a₂ i ∈ ({spec.b i, spec.a₁ i} : Finset (Fin m)) := hEq ▸ (by simp)
        simp [hd.2.2.2.1, hd.1.symm] at hm
      · have hm : spec.a₂ i ∈ ({spec.c i, spec.a₁ i} : Finset (Fin m)) := hEq ▸ (by simp)
        simp [hd.2.2.2.2.1, hd.1.symm] at hm
    have h2 : goldreich4PairVal spec y {spec.b i, spec.a₂ i} = 0 :=
      goldreich4PairVal_of_subset_vars_notMem_activePairs spec hWTF y
        (Finset.card_pair hd.2.2.2.1.symm)
        (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [Goldreich4Spec.vars])
        hnot2
    rw [h1, h2, h3, add_zero, f2_add_self]
  · by_cases hvc : v = spec.c i
    · subst hvc
      have hset : ({spec.c i, spec.b i, spec.c i} : Finset (Fin m)) = {spec.b i, spec.c i} := by
        ext x; simp [or_comm]
      rw [hset, goldreich4ClosedFormDeg3Dual_evalMon_pair_eq,
        goldreich4ClosedFormDeg3Dual_evalMon_pair_eq,
        goldreich4ClosedFormDeg3Dual_evalMon_pair_eq]
      have h1 : goldreich4PairVal spec y {spec.c i, spec.a₁ i} = spec.constBit i + y i :=
        goldreich4PairVal_of_mem_activePairs spec hWTF y (by simp [Goldreich4Spec.activePairs])
      have h3 : goldreich4PairVal spec y {spec.b i, spec.c i} = spec.constBit i + y i :=
        goldreich4PairVal_of_mem_activePairs spec hWTF y (by simp [Goldreich4Spec.activePairs])
      have hnot2 : ({spec.c i, spec.a₂ i} : Finset (Fin m)) ∉ spec.activePairs i := by
        simp only [Goldreich4Spec.activePairs, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩ <;> intro hEq
        · have hm : spec.a₂ i ∈ ({spec.b i, spec.c i} : Finset (Fin m)) := hEq ▸ (by simp)
          simp [hd.2.2.2.1, hd.2.2.2.2.1] at hm
        · have hm : spec.a₂ i ∈ ({spec.b i, spec.a₁ i} : Finset (Fin m)) := hEq ▸ (by simp)
          simp [hd.2.2.2.1, hd.1.symm] at hm
        · have hm : spec.a₂ i ∈ ({spec.c i, spec.a₁ i} : Finset (Fin m)) := hEq ▸ (by simp)
          simp [hd.2.2.2.2.1, hd.1.symm] at hm
      have h2 : goldreich4PairVal spec y {spec.c i, spec.a₂ i} = 0 :=
        goldreich4PairVal_of_subset_vars_notMem_activePairs spec hWTF y
          (Finset.card_pair hd.2.2.2.2.1.symm)
          (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> simp [Goldreich4Spec.vars])
          hnot2
      rw [h1, h2, h3, add_zero, f2_add_self]
    · rw [goldreich4ClosedFormDeg3Dual_evalMon_triple spec hWTF y i hvb hvc, f2_add_self]

/-- **Headline Theorem — Universal Closed-Form `D = 3` Syzygy Impossibility
(`goldreich4_wedgeTriangleFree_syzygyDeg3_impossible`):**
For EVERY wedge-triangle-free linear `Goldreich4Spec m N Δ_Q` and EVERY target `y : Fin N → ZMod 2`:
1. `IsEmpty (SyzygyDegDCert 3 spec.toPrinter y)` (NO degree-3 Boolean-ring Macaulay syzygy!);
2. `IsEmpty (SyzygyDegDCert 2 spec.toPrinter y)` (NO degree-2 `BeamNull` certificate!);
3. Every `SplitBranchTree spec.toPrinter y` requires depth `2 ≤ t.depth`;
4. Every hybrid `SplitBranchSyzygyTree D₀ spec.toPrinter y` requires `3 < D₀ + t.depth`! -/
theorem goldreich4_wedgeTriangleFree_syzygyDeg3_impossible {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hWTF : spec.IsWedgeTriangleFree)
    (y : Fin N → ZMod 2) :
    IsEmpty (SyzygyDegDCert 3 spec.toPrinter y) ∧
    IsEmpty (SyzygyDegDCert 2 spec.toPrinter y) ∧
    (∀ t : SplitBranchTree spec.toPrinter y, 2 ≤ t.depth) ∧
    (∀ (D₀ : ℕ) (t : SplitBranchSyzygyTree D₀ spec.toPrinter y), 3 < D₀ + t.depth) := by
  let E := goldreich4ClosedFormDeg3Dual spec y
  have hOne : E.evalMon ∅ = 1 := goldreich4ClosedFormDeg3Dual_evalMon_empty spec y
  have hAnn : ∀ (i : Fin N) (S : Finset (Fin m)), S.card + 2 ≤ 3 →
      E.eval (BoolPoly.monomial S * pinPoly spec.toPrinter y i) = 0 := by
    intro i S hS
    have hle1 : S.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
      subst hS0
      rw [BoolPoly.monomial_empty, one_mul]
      exact goldreich4ClosedFormDeg3Dual_ann_pin spec hWTF y i
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      exact goldreich4ClosedFormDeg3Dual_ann_var_pin spec hWTF y i v
  have h := syzygyDegD_impossible_of_pseudoExp E hOne hAnn
  refine ⟨h.1, ⟨fun c => h.1.false (c.mono (by decide))⟩, fun t => ?_, h.2.2⟩
  have hlt := h.2.1 t
  omega

/-! ### 2B. Non-Vacuity: Concrete `m = 24, N = 25` Witness & Infinite Stretching `N = m + 1` Families -/

/-- Disjoint union `spec₁ ⊕ spec₂` of two `Goldreich4Spec`s with identical quadratic-degree cap `Δ_Q`. -/
def _root_.RhoFloor.AvoidPercolationFloor.Goldreich4Spec.disjointUnion {m₁ m₂ N₁ N₂ Δ_Q : ℕ}
    (s₁ : Goldreich4Spec m₁ N₁ Δ_Q) (s₂ : Goldreich4Spec m₂ N₂ Δ_Q) :
    Goldreich4Spec (m₁ + m₂) (N₁ + N₂) Δ_Q where
  constBit i := if h : i.val < N₁ then s₁.constBit ⟨i.val, h⟩ else s₂.constBit ⟨i.val - N₁, by omega⟩
  a₁ i := if h : i.val < N₁ then Fin.castAdd m₂ (s₁.a₁ ⟨i.val, h⟩) else Fin.natAdd m₁ (s₂.a₁ ⟨i.val - N₁, by omega⟩)
  a₂ i := if h : i.val < N₁ then Fin.castAdd m₂ (s₁.a₂ ⟨i.val, h⟩) else Fin.natAdd m₁ (s₂.a₂ ⟨i.val - N₁, by omega⟩)
  b i := if h : i.val < N₁ then Fin.castAdd m₂ (s₁.b ⟨i.val, h⟩) else Fin.natAdd m₁ (s₂.b ⟨i.val - N₁, by omega⟩)
  c i := if h : i.val < N₁ then Fin.castAdd m₂ (s₁.c ⟨i.val, h⟩) else Fin.natAdd m₁ (s₂.c ⟨i.val - N₁, by omega⟩)
  hDistinct i := by
    by_cases h : i.val < N₁
    · simp only [h, ↓reduceDIte]
      have hd := s₁.hDistinct ⟨i.val, h⟩
      exact ⟨fun e => hd.1 (Fin.castAdd_injective m₁ m₂ e),
        fun e => hd.2.1 (Fin.castAdd_injective m₁ m₂ e),
        fun e => hd.2.2.1 (Fin.castAdd_injective m₁ m₂ e),
        fun e => hd.2.2.2.1 (Fin.castAdd_injective m₁ m₂ e),
        fun e => hd.2.2.2.2.1 (Fin.castAdd_injective m₁ m₂ e),
        fun e => hd.2.2.2.2.2 (Fin.castAdd_injective m₁ m₂ e)⟩
    · simp only [h, ↓reduceDIte]
      have hd := s₂.hDistinct ⟨i.val - N₁, by omega⟩
      exact ⟨fun e => hd.1 (Fin.natAdd_injective m₂ m₁ e),
        fun e => hd.2.1 (Fin.natAdd_injective m₂ m₁ e),
        fun e => hd.2.2.1 (Fin.natAdd_injective m₂ m₁ e),
        fun e => hd.2.2.2.1 (Fin.natAdd_injective m₂ m₁ e),
        fun e => hd.2.2.2.2.1 (Fin.natAdd_injective m₂ m₁ e),
        fun e => hd.2.2.2.2.2 (Fin.natAdd_injective m₂ m₁ e)⟩
  hQuadDistinct i j hij := by
    by_cases hi : i.val < N₁ <;> by_cases hj : j.val < N₁
    · simp only [hi, hj, ↓reduceDIte]
      intro hEq
      have hne : (⟨i.val, hi⟩ : Fin N₁) ≠ ⟨j.val, hj⟩ := fun h =>
        hij (Fin.ext (congrArg (Fin.val : Fin N₁ → ℕ) h))
      apply s₁.hQuadDistinct _ _ hne
      ext x
      have hx : Fin.castAdd m₂ x ∈ ({Fin.castAdd m₂ (s₁.b ⟨i.val, hi⟩), Fin.castAdd m₂ (s₁.c ⟨i.val, hi⟩)} : Finset (Fin (m₁ + m₂))) ↔
          Fin.castAdd m₂ x ∈ ({Fin.castAdd m₂ (s₁.b ⟨j.val, hj⟩), Fin.castAdd m₂ (s₁.c ⟨j.val, hj⟩)} : Finset (Fin (m₁ + m₂))) := by
        rw [hEq]
      simpa [(Fin.castAdd_injective m₁ m₂).eq_iff] using hx
    · simp only [hi, hj, ↓reduceDIte]
      intro hEq
      have hmem : Fin.castAdd m₂ (s₁.b ⟨i.val, hi⟩) ∈
          ({Fin.natAdd m₁ (s₂.b ⟨j.val - N₁, by omega⟩), Fin.natAdd m₁ (s₂.c ⟨j.val - N₁, by omega⟩)} : Finset (Fin (m₁ + m₂))) :=
        hEq ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h <;> { have hv := congrArg Fin.val h; simp at hv; omega }
    · simp only [hi, hj, ↓reduceDIte]
      intro hEq
      have hmem : Fin.natAdd m₁ (s₂.b ⟨i.val - N₁, by omega⟩) ∈
          ({Fin.castAdd m₂ (s₁.b ⟨j.val, hj⟩), Fin.castAdd m₂ (s₁.c ⟨j.val, hj⟩)} : Finset (Fin (m₁ + m₂))) :=
        hEq ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h <;> { have hv := congrArg Fin.val h; simp at hv; omega }
    · simp only [hi, hj, ↓reduceDIte]
      intro hEq
      have hne : (⟨i.val - N₁, by omega⟩ : Fin N₂) ≠ ⟨j.val - N₁, by omega⟩ := fun h =>
        hij (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      apply s₂.hQuadDistinct _ _ hne
      ext x
      have hx : Fin.natAdd m₁ x ∈ ({Fin.natAdd m₁ (s₂.b ⟨i.val - N₁, by omega⟩), Fin.natAdd m₁ (s₂.c ⟨i.val - N₁, by omega⟩)} : Finset (Fin (m₁ + m₂))) ↔
          Fin.natAdd m₁ x ∈ ({Fin.natAdd m₁ (s₂.b ⟨j.val - N₁, by omega⟩), Fin.natAdd m₁ (s₂.c ⟨j.val - N₁, by omega⟩)} : Finset (Fin (m₁ + m₂))) := by
        rw [hEq]
      simpa [(Fin.natAdd_injective m₂ m₁).eq_iff] using hx
  hQuadDeg v := by
    by_cases hv : v.val < m₁
    · let v₁ : Fin m₁ := ⟨v.val, hv⟩
      have hv_eq : v = Fin.castAdd m₂ v₁ := Fin.ext rfl
      rw [hv_eq]
      have hsub :
          (Finset.univ.filter fun i : Fin (N₁ + N₂) =>
            (if h : i.val < N₁ then Fin.castAdd m₂ (s₁.b ⟨i.val, h⟩) else Fin.natAdd m₁ (s₂.b ⟨i.val - N₁, by omega⟩)) = Fin.castAdd m₂ v₁ ∨
            (if h : i.val < N₁ then Fin.castAdd m₂ (s₁.c ⟨i.val, h⟩) else Fin.natAdd m₁ (s₂.c ⟨i.val - N₁, by omega⟩)) = Fin.castAdd m₂ v₁) ⊆
          (Finset.univ.filter fun j : Fin N₁ => s₁.b j = v₁ ∨ s₁.c j = v₁).image (Fin.castAdd N₂) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_cases hlt : i.val < N₁
        · simp only [hlt, ↓reduceDIte, (Fin.castAdd_injective m₁ m₂).eq_iff] at hi
          exact Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, Fin.ext rfl⟩
        · simp only [hlt, ↓reduceDIte] at hi
          rcases hi with h | h <;> { have hv' := congrArg Fin.val h; simp at hv'; omega }
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (s₁.hQuadDeg v₁))
    · let v₂ : Fin m₂ := ⟨v.val - m₁, by omega⟩
      have hv_eq : v = Fin.natAdd m₁ v₂ := Fin.ext (by dsimp [v₂]; omega)
      rw [hv_eq]
      have hsub :
          (Finset.univ.filter fun i : Fin (N₁ + N₂) =>
            (if h : i.val < N₁ then Fin.castAdd m₂ (s₁.b ⟨i.val, h⟩) else Fin.natAdd m₁ (s₂.b ⟨i.val - N₁, by omega⟩)) = Fin.natAdd m₁ v₂ ∨
            (if h : i.val < N₁ then Fin.castAdd m₂ (s₁.c ⟨i.val, h⟩) else Fin.natAdd m₁ (s₂.c ⟨i.val - N₁, by omega⟩)) = Fin.natAdd m₁ v₂) ⊆
          (Finset.univ.filter fun j : Fin N₂ => s₂.b j = v₂ ∨ s₂.c j = v₂).image (Fin.natAdd N₁) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_cases hlt : i.val < N₁
        · simp only [hlt, ↓reduceDIte] at hi
          rcases hi with h | h <;> { have hv' := congrArg Fin.val h; simp at hv'; omega }
        · simp only [hlt, ↓reduceDIte, (Fin.natAdd_injective m₂ m₁).eq_iff] at hi
          refine Finset.mem_image.mpr ⟨⟨i.val - N₁, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, ?_⟩
          exact Fin.ext (by dsimp; omega)
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (s₂.hQuadDeg v₂))

private theorem disjointUnion_vars_lt {m₁ m₂ N₁ N₂ Δ_Q : ℕ}
    (s₁ : Goldreich4Spec m₁ N₁ Δ_Q) (s₂ : Goldreich4Spec m₂ N₂ Δ_Q)
    {i : Fin (N₁ + N₂)} (hi : i.val < N₁) :
    (s₁.disjointUnion s₂).vars i = (s₁.vars ⟨i.val, hi⟩).image (Fin.castAdd m₂) := by
  ext v
  simp [Goldreich4Spec.vars, Goldreich4Spec.disjointUnion, hi]

private theorem disjointUnion_vars_ge {m₁ m₂ N₁ N₂ Δ_Q : ℕ}
    (s₁ : Goldreich4Spec m₁ N₁ Δ_Q) (s₂ : Goldreich4Spec m₂ N₂ Δ_Q)
    {i : Fin (N₁ + N₂)} (hi : ¬ i.val < N₁) :
    (s₁.disjointUnion s₂).vars i = (s₂.vars ⟨i.val - N₁, by omega⟩).image (Fin.natAdd m₁) := by
  ext v
  simp [Goldreich4Spec.vars, Goldreich4Spec.disjointUnion, hi]

/-- `IsWedgeTriangleFree` is preserved under disjoint union `s₁.disjointUnion s₂`. -/
theorem _root_.RhoFloor.AvoidPercolationFloor.Goldreich4Spec.disjointUnion_isWedgeTriangleFree
    {m₁ m₂ N₁ N₂ Δ_Q : ℕ}
    {s₁ : Goldreich4Spec m₁ N₁ Δ_Q} {s₂ : Goldreich4Spec m₂ N₂ Δ_Q}
    (h₁ : s₁.IsWedgeTriangleFree) (h₂ : s₂.IsWedgeTriangleFree) :
    (s₁.disjointUnion s₂).IsWedgeTriangleFree := by
  have hcast_ne_nat : ∀ (x : Fin m₁) (y : Fin m₂), Fin.castAdd m₂ x ≠ Fin.natAdd m₁ y := by
    intro x y h; have hv := congrArg Fin.val h; simp at hv; omega
  have hpair_img_cast : ∀ (x y : Fin m₁),
      ({Fin.castAdd m₂ x, Fin.castAdd m₂ y} : Finset (Fin (m₁ + m₂))) =
        ({x, y} : Finset (Fin m₁)).image (Fin.castAdd m₂) := by
    intro x y; ext z; simp
  have hpair_img_nat : ∀ (x y : Fin m₂),
      ({Fin.natAdd m₁ x, Fin.natAdd m₁ y} : Finset (Fin (m₁ + m₂))) =
        ({x, y} : Finset (Fin m₂)).image (Fin.natAdd m₁) := by
    intro x y; ext z; simp
  constructor
  · intro i j hij
    by_cases hi : i.val < N₁ <;> by_cases hj : j.val < N₁
    · rw [disjointUnion_vars_lt s₁ s₂ hi, disjointUnion_vars_lt s₁ s₂ hj,
        ← Finset.image_inter _ _ (Fin.castAdd_injective m₁ m₂),
        Finset.card_image_of_injective _ (Fin.castAdd_injective m₁ m₂)]
      exact h₁.linear ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (congrArg (Fin.val : Fin N₁ → ℕ) h)))
    · rw [disjointUnion_vars_lt s₁ s₂ hi, disjointUnion_vars_ge s₁ s₂ hj]
      have hemp : (s₁.vars ⟨i.val, hi⟩).image (Fin.castAdd m₂) ∩
          (s₂.vars ⟨j.val - N₁, by omega⟩).image (Fin.natAdd m₁) = ∅ := by
        ext v; simp only [Finset.mem_inter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨x, _, rfl⟩ ⟨y, _, hy⟩
        exact hcast_ne_nat x y hy.symm
      rw [hemp]; simp
    · rw [disjointUnion_vars_ge s₁ s₂ hi, disjointUnion_vars_lt s₁ s₂ hj]
      have hemp : (s₂.vars ⟨i.val - N₁, by omega⟩).image (Fin.natAdd m₁) ∩
          (s₁.vars ⟨j.val, hj⟩).image (Fin.castAdd m₂) = ∅ := by
        ext v; simp only [Finset.mem_inter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨x, _, rfl⟩ ⟨y, _, hy⟩
        exact hcast_ne_nat y x hy
      rw [hemp]; simp
    · rw [disjointUnion_vars_ge s₁ s₂ hi, disjointUnion_vars_ge s₁ s₂ hj,
        ← Finset.image_inter _ _ (Fin.natAdd_injective m₂ m₁),
        Finset.card_image_of_injective _ (Fin.natAdd_injective m₂ m₁)]
      exact h₂.linear ⟨i.val - N₁, by omega⟩ ⟨j.val - N₁, by omega⟩
        (fun h => hij (Fin.ext (by have hv := congrArg (Fin.val : Fin N₂ → ℕ) h; dsimp at hv; omega)))
  · intro i j k u w z hij hbc_i hbc_j
    by_cases hi : i.val < N₁ <;> by_cases hj : j.val < N₁
    · -- Both `i, j` in first half; `u, w, z` must all lie in `< m₁`.
      simp only [Goldreich4Spec.disjointUnion, hi, hj, ↓reduceDIte] at hbc_i hbc_j
      have hex_i : ∀ x ∈ ({Fin.castAdd m₂ (s₁.b ⟨i.val, hi⟩), Fin.castAdd m₂ (s₁.c ⟨i.val, hi⟩)} : Finset (Fin (m₁ + m₂))),
          ∃ x₁ : Fin m₁, x = Fin.castAdd m₂ x₁ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
      have hex_j : ∀ x ∈ ({Fin.castAdd m₂ (s₁.b ⟨j.val, hj⟩), Fin.castAdd m₂ (s₁.c ⟨j.val, hj⟩)} : Finset (Fin (m₁ + m₂))),
          ∃ x₁ : Fin m₁, x = Fin.castAdd m₂ x₁ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
      obtain ⟨u₁, rfl⟩ := hex_i u (hbc_i.symm ▸ (by simp))
      obtain ⟨w₁, rfl⟩ := hex_i w (hbc_i.symm ▸ (by simp))
      obtain ⟨z₁, rfl⟩ := hex_j z (hbc_j.symm ▸ (by simp))
      have hbc_i1 : ({s₁.b ⟨i.val, hi⟩, s₁.c ⟨i.val, hi⟩} : Finset (Fin m₁)) = {u₁, w₁} := by
        rw [hpair_img_cast, hpair_img_cast] at hbc_i
        exact Finset.image_injective (Fin.castAdd_injective m₁ m₂) hbc_i
      have hbc_j1 : ({s₁.b ⟨j.val, hj⟩, s₁.c ⟨j.val, hj⟩} : Finset (Fin m₁)) = {u₁, z₁} := by
        rw [hpair_img_cast, hpair_img_cast] at hbc_j
        exact Finset.image_injective (Fin.castAdd_injective m₁ m₂) hbc_j
      by_cases hk : k.val < N₁
      · have hwt := h₁.no_wedge_tri ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩ u₁ w₁ z₁
          (fun h => hij (Fin.ext (congrArg (Fin.val : Fin N₁ → ℕ) h))) hbc_i1 hbc_j1
        have hlift : ∀ x y : Fin m₁, ({x, y} : Finset (Fin m₁)) ∉ s₁.activePairs ⟨k.val, hk⟩ →
            ({Fin.castAdd m₂ x, Fin.castAdd m₂ y} : Finset (Fin (m₁ + m₂))) ∉
              (s₁.disjointUnion s₂).activePairs k := by
          intro x y hnot hmem
          apply hnot
          simp only [Goldreich4Spec.activePairs, Goldreich4Spec.disjointUnion, hk, ↓reduceDIte,
            Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with h | h | h
          · left; rw [hpair_img_cast, hpair_img_cast] at h
            exact Finset.image_injective (Fin.castAdd_injective m₁ m₂) h
          · right; left; rw [hpair_img_cast, hpair_img_cast] at h
            exact Finset.image_injective (Fin.castAdd_injective m₁ m₂) h
          · right; right; rw [hpair_img_cast, hpair_img_cast] at h
            exact Finset.image_injective (Fin.castAdd_injective m₁ m₂) h
        simp only [Goldreich4Spec.disjointUnion, hi, hj, ↓reduceDIte]
        exact ⟨hlift _ _ hwt.1, hlift _ _ hwt.2.1, hlift _ _ hwt.2.2.1, hlift _ _ hwt.2.2.2⟩
      · have hdisj : ∀ x y : Fin m₁,
            ({Fin.castAdd m₂ x, Fin.castAdd m₂ y} : Finset (Fin (m₁ + m₂))) ∉
              (s₁.disjointUnion s₂).activePairs k := by
          intro x y hmem
          have hsub := ((s₁.disjointUnion s₂).card_and_subset_of_mem_activePairs hmem).2
          rw [disjointUnion_vars_ge s₁ s₂ hk] at hsub
          have hx : Fin.castAdd m₂ x ∈ (s₂.vars ⟨k.val - N₁, by omega⟩).image (Fin.natAdd m₁) :=
            hsub (by simp)
          rcases Finset.mem_image.mp hx with ⟨t, _, ht⟩
          exact hcast_ne_nat x t ht.symm
        simp only [Goldreich4Spec.disjointUnion, hi, hj, ↓reduceDIte]
        exact ⟨hdisj _ _, hdisj _ _, hdisj _ _, hdisj _ _⟩
    · -- `i < N₁`, `j ≥ N₁`: impossible since `u` would be both `< m₁` and `≥ m₁`!
      simp only [Goldreich4Spec.disjointUnion, hi, hj, ↓reduceDIte] at hbc_i hbc_j
      have hu1 : u ∈ ({Fin.castAdd m₂ (s₁.b ⟨i.val, hi⟩), Fin.castAdd m₂ (s₁.c ⟨i.val, hi⟩)} : Finset (Fin (m₁ + m₂))) :=
        hbc_i.symm ▸ (by simp)
      have hu2 : u ∈ ({Fin.natAdd m₁ (s₂.b ⟨j.val - N₁, by omega⟩), Fin.natAdd m₁ (s₂.c ⟨j.val - N₁, by omega⟩)} : Finset (Fin (m₁ + m₂))) :=
        hbc_j.symm ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
      rcases hu1 with rfl | rfl <;> rcases hu2 with h | h <;> exact (hcast_ne_nat _ _ h).elim
    · -- `i ≥ N₁`, `j < N₁`: impossible!
      simp only [Goldreich4Spec.disjointUnion, hi, hj, ↓reduceDIte] at hbc_i hbc_j
      have hu1 : u ∈ ({Fin.natAdd m₁ (s₂.b ⟨i.val - N₁, by omega⟩), Fin.natAdd m₁ (s₂.c ⟨i.val - N₁, by omega⟩)} : Finset (Fin (m₁ + m₂))) :=
        hbc_i.symm ▸ (by simp)
      have hu2 : u ∈ ({Fin.castAdd m₂ (s₁.b ⟨j.val, hj⟩), Fin.castAdd m₂ (s₁.c ⟨j.val, hj⟩)} : Finset (Fin (m₁ + m₂))) :=
        hbc_j.symm ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
      rcases hu1 with rfl | rfl <;> rcases hu2 with h | h <;> exact (hcast_ne_nat _ _ h.symm).elim
    · -- Both `i, j` in second half; `u, w, z` all lie in `≥ m₁`.
      simp only [Goldreich4Spec.disjointUnion, hi, hj, ↓reduceDIte] at hbc_i hbc_j
      have hex_i : ∀ x ∈ ({Fin.natAdd m₁ (s₂.b ⟨i.val - N₁, by omega⟩), Fin.natAdd m₁ (s₂.c ⟨i.val - N₁, by omega⟩)} : Finset (Fin (m₁ + m₂))),
          ∃ x₂ : Fin m₂, x = Fin.natAdd m₁ x₂ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
      have hex_j : ∀ x ∈ ({Fin.natAdd m₁ (s₂.b ⟨j.val - N₁, by omega⟩), Fin.natAdd m₁ (s₂.c ⟨j.val - N₁, by omega⟩)} : Finset (Fin (m₁ + m₂))),
          ∃ x₂ : Fin m₂, x = Fin.natAdd m₁ x₂ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
      obtain ⟨u₂, rfl⟩ := hex_i u (hbc_i.symm ▸ (by simp))
      obtain ⟨w₂, rfl⟩ := hex_i w (hbc_i.symm ▸ (by simp))
      obtain ⟨z₂, rfl⟩ := hex_j z (hbc_j.symm ▸ (by simp))
      have hbc_i2 : ({s₂.b ⟨i.val - N₁, by omega⟩, s₂.c ⟨i.val - N₁, by omega⟩} : Finset (Fin m₂)) = {u₂, w₂} := by
        rw [hpair_img_nat, hpair_img_nat] at hbc_i
        exact Finset.image_injective (Fin.natAdd_injective m₂ m₁) hbc_i
      have hbc_j2 : ({s₂.b ⟨j.val - N₁, by omega⟩, s₂.c ⟨j.val - N₁, by omega⟩} : Finset (Fin m₂)) = {u₂, z₂} := by
        rw [hpair_img_nat, hpair_img_nat] at hbc_j
        exact Finset.image_injective (Fin.natAdd_injective m₂ m₁) hbc_j
      by_cases hk : k.val < N₁
      · have hdisj : ∀ x y : Fin m₂,
            ({Fin.natAdd m₁ x, Fin.natAdd m₁ y} : Finset (Fin (m₁ + m₂))) ∉
              (s₁.disjointUnion s₂).activePairs k := by
          intro x y hmem
          have hsub := ((s₁.disjointUnion s₂).card_and_subset_of_mem_activePairs hmem).2
          rw [disjointUnion_vars_lt s₁ s₂ hk] at hsub
          have hx : Fin.natAdd m₁ x ∈ (s₁.vars ⟨k.val, hk⟩).image (Fin.castAdd m₂) := hsub (by simp)
          rcases Finset.mem_image.mp hx with ⟨t, _, ht⟩
          exact hcast_ne_nat t x ht
        simp only [Goldreich4Spec.disjointUnion, hi, hj, ↓reduceDIte]
        exact ⟨hdisj _ _, hdisj _ _, hdisj _ _, hdisj _ _⟩
      · have hwt := h₂.no_wedge_tri ⟨i.val - N₁, by omega⟩ ⟨j.val - N₁, by omega⟩
          ⟨k.val - N₁, by omega⟩ u₂ w₂ z₂
          (fun h => hij (Fin.ext (by have hv := congrArg (Fin.val : Fin N₂ → ℕ) h; dsimp at hv; omega)))
          hbc_i2 hbc_j2
        have hlift : ∀ x y : Fin m₂, ({x, y} : Finset (Fin m₂)) ∉ s₂.activePairs ⟨k.val - N₁, by omega⟩ →
            ({Fin.natAdd m₁ x, Fin.natAdd m₁ y} : Finset (Fin (m₁ + m₂))) ∉
              (s₁.disjointUnion s₂).activePairs k := by
          intro x y hnot hmem
          apply hnot
          simp only [Goldreich4Spec.activePairs, Goldreich4Spec.disjointUnion, hk, ↓reduceDIte,
            Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with h | h | h
          · left; rw [hpair_img_nat, hpair_img_nat] at h
            exact Finset.image_injective (Fin.natAdd_injective m₂ m₁) h
          · right; left; rw [hpair_img_nat, hpair_img_nat] at h
            exact Finset.image_injective (Fin.natAdd_injective m₂ m₁) h
          · right; right; rw [hpair_img_nat, hpair_img_nat] at h
            exact Finset.image_injective (Fin.natAdd_injective m₂ m₁) h
        simp only [Goldreich4Spec.disjointUnion, hi, hj, ↓reduceDIte]
        exact ⟨hlift _ _ hwt.1, hlift _ _ hwt.2.1, hlift _ _ hwt.2.2.1, hlift _ _ hwt.2.2.2⟩

/-- Empty `Goldreich4Spec 0 0 Δ_Q` (base case for replication). -/
def _root_.RhoFloor.AvoidPercolationFloor.Goldreich4Spec.empty (Δ_Q : ℕ) :
    Goldreich4Spec 0 0 Δ_Q where
  constBit i := Fin.elim0 i
  a₁ i := Fin.elim0 i
  a₂ i := Fin.elim0 i
  b i := Fin.elim0 i
  c i := Fin.elim0 i
  hDistinct i := Fin.elim0 i
  hQuadDistinct i := Fin.elim0 i
  hQuadDeg v := Fin.elim0 v

theorem _root_.RhoFloor.AvoidPercolationFloor.Goldreich4Spec.empty_isWedgeTriangleFree (Δ_Q : ℕ) :
    (Goldreich4Spec.empty Δ_Q).IsWedgeTriangleFree :=
  ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- `t`-fold disjoint replication of `spec : Goldreich4Spec m N Δ_Q` (`m * t` vars, `N * t` pins). -/
def _root_.RhoFloor.AvoidPercolationFloor.Goldreich4Spec.replicate {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) :
    (t : ℕ) → Goldreich4Spec (m * t) (N * t) Δ_Q
  | 0 => Goldreich4Spec.empty Δ_Q
  | t + 1 => (spec.replicate t).disjointUnion spec

theorem _root_.RhoFloor.AvoidPercolationFloor.Goldreich4Spec.replicate_isWedgeTriangleFree
    {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q} (h : spec.IsWedgeTriangleFree) :
    ∀ t : ℕ, (spec.replicate t).IsWedgeTriangleFree
  | 0 => Goldreich4Spec.empty_isWedgeTriangleFree Δ_Q
  | t + 1 => Goldreich4Spec.disjointUnion_isWedgeTriangleFree (spec.replicate_isWedgeTriangleFree h t) h

/-- Restrict a `Goldreich4Spec m N Δ_Q` to its first `N' ≤ N` pins. -/
def _root_.RhoFloor.AvoidPercolationFloor.Goldreich4Spec.dropPins {m N N' Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (h : N' ≤ N) :
    Goldreich4Spec m N' Δ_Q where
  constBit i := spec.constBit (Fin.castLE h i)
  a₁ i := spec.a₁ (Fin.castLE h i)
  a₂ i := spec.a₂ (Fin.castLE h i)
  b i := spec.b (Fin.castLE h i)
  c i := spec.c (Fin.castLE h i)
  hDistinct i := spec.hDistinct (Fin.castLE h i)
  hQuadDistinct i j hij := spec.hQuadDistinct (Fin.castLE h i) (Fin.castLE h j)
    (fun hEq => hij (Fin.castLE_injective h hEq))
  hQuadDeg v := by
    refine le_trans ?_ (spec.hQuadDeg v)
    refine Finset.card_le_card_of_injOn (Fin.castLE h) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ hEq; exact Fin.castLE_injective h hEq

theorem _root_.RhoFloor.AvoidPercolationFloor.Goldreich4Spec.dropPins_isWedgeTriangleFree
    {m N N' Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q} (hWTF : spec.IsWedgeTriangleFree)
    (h : N' ≤ N) :
    (spec.dropPins h).IsWedgeTriangleFree where
  linear i j hij := hWTF.linear (Fin.castLE h i) (Fin.castLE h j)
    (fun hEq => hij (Fin.castLE_injective h hEq))
  no_wedge_tri i j k u w z hij h1 h2 :=
    hWTF.no_wedge_tri (Fin.castLE h i) (Fin.castLE h j) (Fin.castLE h k) u w z
      (fun hEq => hij (Fin.castLE_injective h hEq)) h1 h2

/-- Pad a `Goldreich4Spec m N Δ_Q` with extra unused variables (`m ≤ m'`). -/
def _root_.RhoFloor.AvoidPercolationFloor.Goldreich4Spec.addVars {m m' N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (h : m ≤ m') :
    Goldreich4Spec m' N Δ_Q where
  constBit := spec.constBit
  a₁ i := Fin.castLE h (spec.a₁ i)
  a₂ i := Fin.castLE h (spec.a₂ i)
  b i := Fin.castLE h (spec.b i)
  c i := Fin.castLE h (spec.c i)
  hDistinct i := by
    have hd := spec.hDistinct i
    have hinj := Fin.castLE_injective h
    exact ⟨fun e => hd.1 (hinj e), fun e => hd.2.1 (hinj e), fun e => hd.2.2.1 (hinj e),
      fun e => hd.2.2.2.1 (hinj e), fun e => hd.2.2.2.2.1 (hinj e), fun e => hd.2.2.2.2.2 (hinj e)⟩
  hQuadDistinct i j hij := by
    have hinj := Fin.castLE_injective h
    intro hEq
    apply spec.hQuadDistinct i j hij
    ext x
    have hx : Fin.castLE h x ∈ ({Fin.castLE h (spec.b i), Fin.castLE h (spec.c i)} : Finset (Fin m')) ↔
        Fin.castLE h x ∈ ({Fin.castLE h (spec.b j), Fin.castLE h (spec.c j)} : Finset (Fin m')) := by
      rw [hEq]
    simpa [hinj.eq_iff] using hx
  hQuadDeg v := by
    by_cases hv : v.val < m
    · let v₀ : Fin m := ⟨v.val, hv⟩
      have hveq : v = Fin.castLE h v₀ := Fin.ext rfl
      have hinj := Fin.castLE_injective h
      rw [hveq]
      have hf : (Finset.univ.filter fun i : Fin N =>
          Fin.castLE h (spec.b i) = Fin.castLE h v₀ ∨ Fin.castLE h (spec.c i) = Fin.castLE h v₀) =
          Finset.univ.filter fun i : Fin N => spec.b i = v₀ ∨ spec.c i = v₀ := by
        ext i; simp [hinj.eq_iff]
      rw [hf]
      exact spec.hQuadDeg v₀
    · have hemp : (Finset.univ.filter fun i : Fin N =>
          Fin.castLE h (spec.b i) = v ∨ Fin.castLE h (spec.c i) = v) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_or]
        exact ⟨fun e => hv (by rw [← e]; exact (spec.b i).isLt),
          fun e => hv (by rw [← e]; exact (spec.c i).isLt)⟩
      rw [hemp]; simp

theorem _root_.RhoFloor.AvoidPercolationFloor.Goldreich4Spec.addVars_isWedgeTriangleFree
    {m m' N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q} (hWTF : spec.IsWedgeTriangleFree)
    (h : m ≤ m') :
    (spec.addVars h).IsWedgeTriangleFree := by
  have hinj := Fin.castLE_injective h
  have hvars : ∀ i : Fin N, (spec.addVars h).vars i = (spec.vars i).image (Fin.castLE h) := fun i => by
    ext v; simp [Goldreich4Spec.vars, Goldreich4Spec.addVars]
  have hpair_img : ∀ x y : Fin m,
      ({Fin.castLE h x, Fin.castLE h y} : Finset (Fin m')) = ({x, y} : Finset (Fin m)).image (Fin.castLE h) := by
    intro x y; ext z; simp
  constructor
  · intro i j hij
    rw [hvars i, hvars j, ← Finset.image_inter _ _ hinj, Finset.card_image_of_injective _ hinj]
    exact hWTF.linear i j hij
  · intro i j k u w z hij hbc_i hbc_j
    simp only [Goldreich4Spec.addVars] at hbc_i hbc_j
    have hu_lt : u.val < m := by
      have hm : u ∈ ({Fin.castLE h (spec.b i), Fin.castLE h (spec.c i)} : Finset (Fin m')) := hbc_i.symm ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact (spec.b i).isLt
      · exact (spec.c i).isLt
    have hw_lt : w.val < m := by
      have hm : w ∈ ({Fin.castLE h (spec.b i), Fin.castLE h (spec.c i)} : Finset (Fin m')) := hbc_i.symm ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact (spec.b i).isLt
      · exact (spec.c i).isLt
    have hz_lt : z.val < m := by
      have hm : z ∈ ({Fin.castLE h (spec.b j), Fin.castLE h (spec.c j)} : Finset (Fin m')) := hbc_j.symm ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact (spec.b j).isLt
      · exact (spec.c j).isLt
    let u₀ : Fin m := ⟨u.val, hu_lt⟩
    let w₀ : Fin m := ⟨w.val, hw_lt⟩
    let z₀ : Fin m := ⟨z.val, hz_lt⟩
    have hu_eq : u = Fin.castLE h u₀ := Fin.ext rfl
    have hw_eq : w = Fin.castLE h w₀ := Fin.ext rfl
    have hz_eq : z = Fin.castLE h z₀ := Fin.ext rfl
    have hbc_i0 : ({spec.b i, spec.c i} : Finset (Fin m)) = {u₀, w₀} := by
      rw [hu_eq, hw_eq, hpair_img, hpair_img] at hbc_i
      exact Finset.image_injective hinj hbc_i
    have hbc_j0 : ({spec.b j, spec.c j} : Finset (Fin m)) = {u₀, z₀} := by
      rw [hu_eq, hz_eq, hpair_img, hpair_img] at hbc_j
      exact Finset.image_injective hinj hbc_j
    have hwt := hWTF.no_wedge_tri i j k u₀ w₀ z₀ hij hbc_i0 hbc_j0
    have hlift : ∀ x y : Fin m, ({x, y} : Finset (Fin m)) ∉ spec.activePairs k →
        ({Fin.castLE h x, Fin.castLE h y} : Finset (Fin m')) ∉ (spec.addVars h).activePairs k := by
      intro x y hnot hmem
      apply hnot
      simp only [Goldreich4Spec.activePairs, Goldreich4Spec.addVars, Finset.mem_insert,
        Finset.mem_singleton] at hmem ⊢
      rcases hmem with e | e | e
      · left; rw [hpair_img, hpair_img] at e; exact Finset.image_injective hinj e
      · right; left; rw [hpair_img, hpair_img] at e; exact Finset.image_injective hinj e
      · right; right; rw [hpair_img, hpair_img] at e; exact Finset.image_injective hinj e
    simp only [Goldreich4Spec.addVars, hw_eq, hz_eq]
    exact ⟨hlift _ _ hwt.1, hlift _ _ hwt.2.1, hlift _ _ hwt.2.2.1, hlift _ _ hwt.2.2.2⟩

/-! #### Fast Kernel-Checked `m = 24, N = 25, Δ_Q = 3` Wedge-Triangle-Free Witness -/

def wtf24_a1 : Fin 25 → Fin 24 :=
  ![3, 17, 9, 16, 7, 21, 12, 5, 21, 3, 22, 20, 2, 1, 2, 8, 10, 15, 7, 17, 14, 9, 5, 22, 12]

def wtf24_a2 : Fin 25 → Fin 24 :=
  ![16, 23, 14, 8, 13, 18, 5, 23, 0, 2, 10, 18, 7, 12, 4, 21, 20, 11, 9, 20, 11, 18, 19, 11, 0]

def wtf24_b : Fin 25 → Fin 24 :=
  ![19, 13, 2, 22, 8, 1, 18, 20, 11, 5, 14, 19, 22, 4, 16, 6, 21, 23, 0, 3, 7, 10, 17, 13, 8]

def wtf24_c : Fin 25 → Fin 24 :=
  ![6, 0, 15, 17, 10, 7, 14, 9, 3, 1, 6, 13, 23, 9, 11, 4, 15, 18, 19, 12, 20, 16, 15, 1, 2]

private def pairEqFin {m : ℕ} (x₁ y₁ x₂ y₂ : Fin m) : Bool :=
  (x₁ == x₂ && y₁ == y₂) || (x₁ == y₂ && y₁ == x₂)

private theorem pairEqFin_iff {m : ℕ} (x₁ y₁ x₂ y₂ : Fin m) :
    pairEqFin x₁ y₁ x₂ y₂ = true ↔ ({x₁, y₁} : Finset (Fin m)) = {x₂, y₂} := by
  simp only [pairEqFin, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _
  · intro hEq
    have h1 : x₁ ∈ ({x₂, y₂} : Finset (Fin m)) := hEq ▸ (by simp)
    have h2 : y₁ ∈ ({x₂, y₂} : Finset (Fin m)) := hEq ▸ (by simp)
    have h3 : x₂ ∈ ({x₁, y₁} : Finset (Fin m)) := hEq.symm ▸ (by simp)
    have h4 : y₂ ∈ ({x₁, y₁} : Finset (Fin m)) := hEq.symm ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> tauto

private def pinDistinctBool {m : ℕ} (a₁ a₂ b c : Fin m) : Bool :=
  a₁ != a₂ && a₁ != b && a₁ != c && a₂ != b && a₂ != c && b != c

private def checkAllDistinct24 : Bool :=
  (List.finRange 25).all fun i => pinDistinctBool (wtf24_a1 i) (wtf24_a2 i) (wtf24_b i) (wtf24_c i)

private def checkQuadDeg24 : Bool :=
  (List.finRange 24).all fun v =>
    ((List.finRange 25).countP fun i => wtf24_b i == v || wtf24_c i == v) ≤ 3

private def overlapCount24 (i j : Fin 25) : ℕ :=
  let vs := [wtf24_a1 i, wtf24_a2 i, wtf24_b i, wtf24_c i]
  let ws := [wtf24_a1 j, wtf24_a2 j, wtf24_b j, wtf24_c j]
  vs.countP fun x => ws.contains x

private def checkLinear24 : Bool :=
  (List.finRange 25).all fun i =>
    (List.finRange 25).all fun j =>
      (i == j) || (overlapCount24 i j ≤ 1)

private def isActivePair24 (x y : Fin 24) (k : Fin 25) : Bool :=
  pairEqFin x y (wtf24_b k) (wtf24_c k) ||
  pairEqFin x y (wtf24_b k) (wtf24_a1 k) ||
  pairEqFin x y (wtf24_c k) (wtf24_a1 k)

private def checkPairFree24 (x y : Fin 24) : Bool :=
  (List.finRange 25).all fun k => !isActivePair24 x y k

private def checkNoWedgeTri24 : Bool :=
  (List.finRange 25).all fun i =>
    (List.finRange 25).all fun j =>
      if i == j then true
      else
        let bi := wtf24_b i; let ci := wtf24_c i
        let bj := wtf24_b j; let cj := wtf24_c j
        let ok := fun w z =>
          checkPairFree24 z (wtf24_a1 i) && checkPairFree24 z (wtf24_a2 i) &&
          checkPairFree24 w (wtf24_a1 j) && checkPairFree24 w (wtf24_a2 j)
        (if bi == bj then ok ci cj else true) &&
        (if bi == cj then ok ci bj else true) &&
        (if ci == bj then ok bi cj else true) &&
        (if ci == cj then ok bi bj else true)

private theorem wtf24_check_distinct : checkAllDistinct24 = true := by decide
private theorem wtf24_check_quadDeg : checkQuadDeg24 = true := by decide
private theorem wtf24_check_linear : checkLinear24 = true := by decide
private theorem wtf24_check_noWedgeTri : checkNoWedgeTri24 = true := by decide

theorem wtf24_distinct (i : Fin 25) :
    wtf24_a1 i ≠ wtf24_a2 i ∧ wtf24_a1 i ≠ wtf24_b i ∧ wtf24_a1 i ≠ wtf24_c i ∧
    wtf24_a2 i ≠ wtf24_b i ∧ wtf24_a2 i ≠ wtf24_c i ∧ wtf24_b i ≠ wtf24_c i := by
  have h := List.all_eq_true.mp wtf24_check_distinct i (List.mem_finRange i)
  simp only [pinDistinctBool, Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem wtf24_linear_raw (i j : Fin 25) (hij : i ≠ j) :
    (({wtf24_a1 i, wtf24_a2 i, wtf24_b i, wtf24_c i} : Finset (Fin 24)) ∩
      {wtf24_a1 j, wtf24_a2 j, wtf24_b j, wtf24_c j}).card ≤ 1 := by
  have h1 := List.all_eq_true.mp wtf24_check_linear i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  simp only [Bool.or_eq_true, beq_iff_eq, hij, false_or, decide_eq_true_eq] at h2
  let L : List (Fin 24) := [wtf24_a1 i, wtf24_a2 i, wtf24_b i, wtf24_c i]
  let R : List (Fin 24) := [wtf24_a1 j, wtf24_a2 j, wtf24_b j, wtf24_c j]
  have hset : ({wtf24_a1 i, wtf24_a2 i, wtf24_b i, wtf24_c i} : Finset (Fin 24)) ∩
      {wtf24_a1 j, wtf24_a2 j, wtf24_b j, wtf24_c j} =
      (L.filter fun x => R.contains x).toFinset := by
    ext x
    simp [L, R, List.contains_eq_mem]
  rw [hset]
  calc (L.filter fun x => R.contains x).toFinset.card
      ≤ (L.filter fun x => R.contains x).length := List.toFinset_card_le _
    _ = overlapCount24 i j := by simp [overlapCount24, List.countP_eq_length_filter, L, R]
    _ ≤ 1 := h2

/-- Concrete stretching (`m = 24, N = 25 = m + 1`, `Δ_Q = 3`) wedge-triangle-free linear
`Goldreich4Spec` from Sketch 17 Experiment 3D (`seed = 9745`). -/
def wtf24Spec : Goldreich4Spec 24 25 3 where
  constBit := fun _ => 0
  a₁ := wtf24_a1
  a₂ := wtf24_a2
  b := wtf24_b
  c := wtf24_c
  hDistinct := wtf24_distinct
  hQuadDistinct i j hij hEq := by
    have hlin := wtf24_linear_raw i j hij
    have hsub : ({wtf24_b i, wtf24_c i} : Finset (Fin 24)) ⊆
        ({wtf24_a1 i, wtf24_a2 i, wtf24_b i, wtf24_c i} : Finset (Fin 24)) ∩
          {wtf24_a1 j, wtf24_a2 j, wtf24_b j, wtf24_c j} := by
      intro x hx
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      · rw [hEq] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have h2 : ({wtf24_b i, wtf24_c i} : Finset (Fin 24)).card = 2 :=
      Finset.card_pair (wtf24_distinct i).2.2.2.2.2
    have hle := le_trans (Finset.card_le_card hsub) hlin
    omega
  hQuadDeg v := by
    have h := List.all_eq_true.mp wtf24_check_quadDeg v (List.mem_finRange v)
    simp only [decide_eq_true_eq] at h
    have hset : (Finset.univ.filter fun i : Fin 25 => wtf24_b i = v ∨ wtf24_c i = v) =
        ((List.finRange 25).filter fun i => wtf24_b i == v || wtf24_c i == v).toFinset := by
      ext i; simp
    rw [hset]
    calc ((List.finRange 25).filter fun i => wtf24_b i == v || wtf24_c i == v).toFinset.card
        ≤ ((List.finRange 25).filter fun i => wtf24_b i == v || wtf24_c i == v).length :=
          List.toFinset_card_le _
      _ = (List.finRange 25).countP (fun i => wtf24_b i == v || wtf24_c i == v) := by
          rw [List.countP_eq_length_filter]
      _ ≤ 3 := h

/-- **Kernel-Verified `IsWedgeTriangleFree` Proof for `wtf24Spec` (`m = 24, N = 25`).** -/
theorem wtf24Spec_isWedgeTriangleFree : wtf24Spec.IsWedgeTriangleFree := by
  have hfree : ∀ (x y : Fin 24) (k : Fin 25),
      checkPairFree24 x y = true → ({x, y} : Finset (Fin 24)) ∉ wtf24Spec.activePairs k := by
    intro x y k hcf hmem
    have hk := List.all_eq_true.mp hcf k (List.mem_finRange k)
    simp only [Bool.not_eq_true', isActivePair24, Bool.or_eq_false_iff] at hk
    simp only [Goldreich4Spec.activePairs, wtf24Spec, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · have ht := (pairEqFin_iff x y (wtf24_b k) (wtf24_c k)).mpr h
      rw [hk.1.1] at ht; exact absurd ht (by decide)
    · have ht := (pairEqFin_iff x y (wtf24_b k) (wtf24_a1 k)).mpr h
      rw [hk.1.2] at ht; exact absurd ht (by decide)
    · have ht := (pairEqFin_iff x y (wtf24_c k) (wtf24_a1 k)).mpr h
      rw [hk.2] at ht; exact absurd ht (by decide)
  refine ⟨wtf24_linear_raw, fun i j k u w z hij hbc_i hbc_j => ?_⟩
  have h1 := List.all_eq_true.mp wtf24_check_noWedgeTri i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  have hijB : (i == j) = false := beq_false_of_ne hij
  simp only [hijB, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h2
  have hdi := (pairEqFin_iff (wtf24_b i) (wtf24_c i) u w).mpr hbc_i
  have hdj := (pairEqFin_iff (wtf24_b j) (wtf24_c j) u z).mpr hbc_j
  simp only [pairEqFin, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hdi hdj
  rcases hdi with ⟨hbi, hci⟩ | ⟨hbi, hci⟩ <;> rcases hdj with ⟨hbj, hcj⟩ | ⟨hbj, hcj⟩
  · have hok := h2.1.1.1
    have hbe : (wtf24_b i == wtf24_b j) = true := beq_iff_eq.mpr (hbi.trans hbj.symm)
    simp only [hbe, ↓reduceIte, hci, hcj, Bool.and_eq_true] at hok
    exact ⟨hfree _ _ k hok.1.1.1, hfree _ _ k hok.1.1.2, hfree _ _ k hok.1.2, hfree _ _ k hok.2⟩
  · have hok := h2.1.1.2
    have hbe : (wtf24_b i == wtf24_c j) = true := beq_iff_eq.mpr (hbi.trans hcj.symm)
    simp only [hbe, ↓reduceIte, hci, hbj, Bool.and_eq_true] at hok
    exact ⟨hfree _ _ k hok.1.1.1, hfree _ _ k hok.1.1.2, hfree _ _ k hok.1.2, hfree _ _ k hok.2⟩
  · have hok := h2.1.2
    have hbe : (wtf24_c i == wtf24_b j) = true := beq_iff_eq.mpr (hci.trans hbj.symm)
    simp only [hbe, ↓reduceIte, hbi, hcj, Bool.and_eq_true] at hok
    exact ⟨hfree _ _ k hok.1.1.1, hfree _ _ k hok.1.1.2, hfree _ _ k hok.1.2, hfree _ _ k hok.2⟩
  · have hok := h2.2
    have hbe : (wtf24_c i == wtf24_c j) = true := beq_iff_eq.mpr (hci.trans hcj.symm)
    simp only [hbe, ↓reduceIte, hbi, hbj, Bool.and_eq_true] at hok
    exact ⟨hfree _ _ k hok.1.1.1, hfree _ _ k hok.1.1.2, hfree _ _ k hok.1.2, hfree _ _ k hok.2⟩

/-- Pigeonhole helper: every stretching `QuadPrinter m (m + 1)` genuinely avoids some target `y`. -/
private theorem quadPrinter_stretching_exists_avoid {m : ℕ} (G : QuadPrinter m (m + 1)) :
    ∃ y : Fin (m + 1) → ZMod 2, G.Avoids y := by
  by_contra hno
  push Not at hno
  have hsurj : Function.Surjective G.eval := fun y => by
    by_contra hnone
    exact hno y (fun x hx => hnone ⟨x, hx⟩)
  have hle : Fintype.card (Fin (m + 1) → ZMod 2) ≤ Fintype.card (Fin m → ZMod 2) :=
    Fintype.card_le_of_surjective G.eval hsurj
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hle
  have hlt : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m)
  omega

/-- **Exact Stretching `N = m + 1` Family for ALL Multiples `m = 24 * t` (`t ≥ 1`)
(`exists_stretching_wedgeTriangleFree_goldreich4_mul24`):**
For EVERY `t ≥ 1`, there exists a genuine stretching `Goldreich4Spec (24 * t) (24 * t + 1) 3`
that is `IsWedgeTriangleFree`, genuinely avoids some target `y₀`, and for EVERY target `y`
admits ZERO `SyzygyDegDCert 3`, ZERO `SyzygyDegDCert 2`, and forces `2 ≤ t.depth` on every
`SplitBranchTree`! -/
theorem exists_stretching_wedgeTriangleFree_goldreich4_mul24 (t : ℕ) (ht : 1 ≤ t) :
    ∃ spec : Goldreich4Spec (24 * t) (24 * t + 1) 3,
      spec.IsWedgeTriangleFree ∧
      (∃ y₀ : Fin (24 * t + 1) → ZMod 2, spec.toPrinter.Avoids y₀) ∧
      ∀ y : Fin (24 * t + 1) → ZMod 2,
        IsEmpty (SyzygyDegDCert 3 spec.toPrinter y) ∧
        IsEmpty (SyzygyDegDCert 2 spec.toPrinter y) ∧
        (∀ tr : SplitBranchTree spec.toPrinter y, 2 ≤ tr.depth) := by
  have hle : 24 * t + 1 ≤ 25 * t := by omega
  let spec : Goldreich4Spec (24 * t) (24 * t + 1) 3 := (wtf24Spec.replicate t).dropPins hle
  have hspec : spec.IsWedgeTriangleFree :=
    Goldreich4Spec.dropPins_isWedgeTriangleFree
      (Goldreich4Spec.replicate_isWedgeTriangleFree wtf24Spec_isWedgeTriangleFree t) hle
  refine ⟨spec, hspec, quadPrinter_stretching_exists_avoid spec.toPrinter, fun y => ?_⟩
  have h := goldreich4_wedgeTriangleFree_syzygyDeg3_impossible spec hspec y
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Exact Stretching `N = m + 1` Family for ALL `m ≥ 576`
(`exists_stretching_wedgeTriangleFree_goldreich4_all_large`):**
For EVERY integer `m ≥ 576` (not just multiples of `24`!), there exists a stretching
`Goldreich4Spec m (m + 1) 3` that is `IsWedgeTriangleFree`, genuinely avoids some target `y₀`,
and kills `SyzygyDegDCert 3`, `SyzygyDegDCert 2`, and depth-`≤ 1` `SplitBranchTree` for ALL
`2 ^ (m + 1)` targets `y`! -/
theorem exists_stretching_wedgeTriangleFree_goldreich4_all_large (m : ℕ) (hm : 576 ≤ m) :
    ∃ spec : Goldreich4Spec m (m + 1) 3,
      spec.IsWedgeTriangleFree ∧
      (∃ y₀ : Fin (m + 1) → ZMod 2, spec.toPrinter.Avoids y₀) ∧
      ∀ y : Fin (m + 1) → ZMod 2,
        IsEmpty (SyzygyDegDCert 3 spec.toPrinter y) ∧
        IsEmpty (SyzygyDegDCert 2 spec.toPrinter y) ∧
        (∀ tr : SplitBranchTree spec.toPrinter y, 2 ≤ tr.depth) := by
  let q := m / 24
  have hqm : 24 * q ≤ m := by dsimp [q]; omega
  have hqN : m + 1 ≤ 25 * q := by dsimp [q]; omega
  let spec : Goldreich4Spec m (m + 1) 3 := ((wtf24Spec.replicate q).addVars hqm).dropPins hqN
  have hspec : spec.IsWedgeTriangleFree :=
    Goldreich4Spec.dropPins_isWedgeTriangleFree
      (Goldreich4Spec.addVars_isWedgeTriangleFree
        (Goldreich4Spec.replicate_isWedgeTriangleFree wtf24Spec_isWedgeTriangleFree q) hqm) hqN
  refine ⟨spec, hspec, quadPrinter_stretching_exists_avoid spec.toPrinter, fun y => ?_⟩
  have h := goldreich4_wedgeTriangleFree_syzygyDeg3_impossible spec hspec y
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Infinitely Many Stretching `N = m + 1` Wedge-Triangle-Free `Goldreich4` Instances
(`exists_infinitely_many_stretching_wedgeTriangleFree_goldreich4`):** -/
theorem exists_infinitely_many_stretching_wedgeTriangleFree_goldreich4 (M : ℕ) :
    ∃ m : ℕ, M ≤ m ∧
      ∃ spec : Goldreich4Spec m (m + 1) 3,
        spec.IsWedgeTriangleFree ∧
        (∃ y₀ : Fin (m + 1) → ZMod 2, spec.toPrinter.Avoids y₀) ∧
        ∀ y : Fin (m + 1) → ZMod 2,
          IsEmpty (SyzygyDegDCert 3 spec.toPrinter y) ∧
          IsEmpty (SyzygyDegDCert 2 spec.toPrinter y) ∧
          (∀ tr : SplitBranchTree spec.toPrinter y, 2 ≤ tr.depth) := by
  refine ⟨max M 576, le_max_left M 576, ?_⟩
  exact exists_stretching_wedgeTriangleFree_goldreich4_all_large (max M 576) (le_max_right M 576)

end Section2ClosedFormDeg3Dual

/-! ## Section 3 — Linear-Pivot Ring-Homomorphism Peeling & `(r, 7/2)` Expander Closure Ideal-Invariance Engine -/

section Section3ExpanderClosureEngine

/-- Single-variable polynomial substitution `x_a ↦ q` on `BoolPoly m` (underlying function). -/
def _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.substVarFun {m : ℕ} (a : Fin m)
    (q : BoolPoly m) (p : BoolPoly m) : BoolPoly m :=
  ∑ S ∈ p.supp, ∏ v ∈ S, if v = a then q else BoolPoly.var v

theorem _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.eval_prod {m : ℕ} {ι : Type*}
    (x : Fin m → ZMod 2) (s : Finset ι) (f : ι → BoolPoly m) :
    (∏ i ∈ s, f i).eval x = ∏ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, BoolPoly.eval_mul, ih]

/-- Exact evaluation semantics of `BoolPoly.substVarFun`: evaluating `p[x_a := q]` at `x` equals
evaluating `p` at `Function.update x a (q.eval x)`! -/
theorem _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.eval_substVarFun {m : ℕ} (a : Fin m)
    (q p : BoolPoly m) (x : Fin m → ZMod 2) :
    (BoolPoly.substVarFun a q p).eval x = p.eval (Function.update x a (q.eval x)) := by
  unfold BoolPoly.substVarFun
  rw [BoolPoly.eval_sum]
  conv_rhs => unfold BoolPoly.eval
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [BoolPoly.eval_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hva : v = a
  · subst hva; simp [BoolPoly.eval]
  · simp [hva]

/-- **Single-Variable Substitution Ring Homomorphism (`BoolPoly.substVar`):**
The unique `BoolPoly m →+* BoolPoly m` sending `var a ↦ q` and fixing every `var v` (`v ≠ a`). -/
def _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.substVar {m : ℕ} (a : Fin m) (q : BoolPoly m) :
    BoolPoly m →+* BoolPoly m where
  toFun := BoolPoly.substVarFun a q
  map_one' := by
    apply BoolPoly.ext_eval; intro x
    rw [BoolPoly.eval_substVarFun, BoolPoly.eval_one, BoolPoly.eval_one]
  map_mul' p₁ p₂ := by
    apply BoolPoly.ext_eval; intro x
    simp [BoolPoly.eval_substVarFun]
  map_zero' := by
    apply BoolPoly.ext_eval; intro x
    rw [BoolPoly.eval_substVarFun, BoolPoly.eval_zero, BoolPoly.eval_zero]
  map_add' p₁ p₂ := by
    apply BoolPoly.ext_eval; intro x
    simp [BoolPoly.eval_substVarFun]

@[simp] theorem _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.eval_substVar {m : ℕ} (a : Fin m)
    (q p : BoolPoly m) (x : Fin m → ZMod 2) :
    (BoolPoly.substVar a q p).eval x = p.eval (Function.update x a (q.eval x)) :=
  BoolPoly.eval_substVarFun a q p x

@[simp] theorem _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.substVar_var_self {m : ℕ}
    (a : Fin m) (q : BoolPoly m) :
    BoolPoly.substVar a q (BoolPoly.var a) = q := by
  apply BoolPoly.ext_eval; intro x; simp

@[simp] theorem _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.substVar_var_ne {m : ℕ}
    {a v : Fin m} (hva : v ≠ a) (q : BoolPoly m) :
    BoolPoly.substVar a q (BoolPoly.var v) = BoolPoly.var v := by
  apply BoolPoly.ext_eval; intro x; simp [Function.update_of_ne hva]

@[simp] theorem _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.substVar_const {m : ℕ}
    (a : Fin m) (q : BoolPoly m) (c : ZMod 2) :
    BoolPoly.substVar a q (BoolPoly.const c) = BoolPoly.const c := by
  apply BoolPoly.ext_eval; intro x; simp

/-- `BoolPoly.substVar a q` fixes every polynomial supported on a variable set `W` avoiding `a`. -/
theorem _root_.RhoFloor.SyzygyAvoidFloor.BoolPoly.substVar_eq_self_of_supportedOn {m : ℕ}
    {a : Fin m} {W : Finset (Fin m)}
    (haW : a ∉ W) (q : BoolPoly m) {p : BoolPoly m} (hp : p.SupportedOn W) :
    BoolPoly.substVar a q p = p := by
  apply BoolPoly.ext_eval
  intro x
  rw [BoolPoly.eval_substVar]
  refine BoolPoly.eval_eq_of_supportedOn hp fun v hv => ?_
  have hne : v ≠ a := fun h => haW (h ▸ hv)
  simp [Function.update_of_ne hne]

/-- Variable union `⋃_{i ∈ U} spec.vars i` (definitional alias of `AvoidPercolationFloor.Goldreich4Spec.nbrs`). -/
abbrev varsUnion {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (U : Finset (Fin N)) :
    Finset (Fin m) :=
  spec.nbrs U

/-- Helper constructing the linear-pivot elimination polynomial `q` for `a ∈ {spec.a₁ i, spec.a₂ i}`
such that `substVar a q (pinPoly spec.toPrinter y i) = 0`. -/
private theorem goldreich4_linear_pivot_subst_exists {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2) (i : Fin N) {a : Fin m}
    (ha : a = spec.a₁ i ∨ a = spec.a₂ i) :
    ∃ q : BoolPoly m, BoolPoly.substVar a q (pinPoly spec.toPrinter y i) = 0 := by
  have hd := spec.hDistinct i
  rcases ha with rfl | rfl
  · refine ⟨BoolPoly.var (spec.a₂ i) + BoolPoly.var (spec.b i) * BoolPoly.var (spec.c i) +
      BoolPoly.const (spec.constBit i + y i), ?_⟩
    rw [pinPoly_goldreich4_eq]
    unfold goldreich4PinPoly
    simp only [map_add, map_mul, BoolPoly.substVar_var_self,
      BoolPoly.substVar_var_ne hd.1.symm, BoolPoly.substVar_var_ne hd.2.1.symm,
      BoolPoly.substVar_var_ne hd.2.2.1.symm, BoolPoly.substVar_const]
    set q₀ := BoolPoly.var (spec.a₂ i) + BoolPoly.var (spec.b i) * BoolPoly.var (spec.c i) +
      BoolPoly.const (spec.constBit i + y i)
    calc q₀ + BoolPoly.var (spec.a₂ i) + BoolPoly.var (spec.b i) * BoolPoly.var (spec.c i) +
          BoolPoly.const (spec.constBit i + y i)
        = q₀ + q₀ := by dsimp [q₀]; ring
      _ = 0 := BoolPoly.add_self q₀
  · refine ⟨BoolPoly.var (spec.a₁ i) + BoolPoly.var (spec.b i) * BoolPoly.var (spec.c i) +
      BoolPoly.const (spec.constBit i + y i), ?_⟩
    rw [pinPoly_goldreich4_eq]
    unfold goldreich4PinPoly
    simp only [map_add, map_mul, BoolPoly.substVar_var_self,
      BoolPoly.substVar_var_ne hd.1, BoolPoly.substVar_var_ne hd.2.2.2.1.symm,
      BoolPoly.substVar_var_ne hd.2.2.2.2.1.symm, BoolPoly.substVar_const]
    set q₀ := BoolPoly.var (spec.a₁ i) + BoolPoly.var (spec.b i) * BoolPoly.var (spec.c i) +
      BoolPoly.const (spec.constBit i + y i)
    calc BoolPoly.var (spec.a₁ i) + q₀ + BoolPoly.var (spec.b i) * BoolPoly.var (spec.c i) +
          BoolPoly.const (spec.constBit i + y i)
        = q₀ + q₀ := by dsimp [q₀]; ring
      _ = 0 := BoolPoly.add_self q₀

/-- **Linear-Pivot Satisfiability Extension (`goldreich4_linear_pivot_sat_extend`):**
If pin `i` has a linear pivot `a ∈ {spec.a₁ i, spec.a₂ i}` outside `V ∪ varsUnion spec U`, then
EVERY assignment `x` satisfying all pins in `U` extends (modifying ONLY `x a`!) to satisfy all
pins in `insert i U` while agreeing identically with `x` on `V ∪ varsUnion spec U`. -/
theorem goldreich4_linear_pivot_sat_extend {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (U : Finset (Fin N)) (V : Finset (Fin m)) (i : Fin N) {a : Fin m}
    (ha : a = spec.a₁ i ∨ a = spec.a₂ i)
    (haNot : a ∉ V ∪ varsUnion spec U)
    (x : Fin m → ZMod 2) (hsat : ∀ j ∈ U, (pinPoly spec.toPrinter y j).eval x = 0) :
    ∃ x' : Fin m → ZMod 2,
      (∀ v ∈ V ∪ varsUnion spec U, x' v = x v) ∧
      (∀ j ∈ insert i U, (pinPoly spec.toPrinter y j).eval x' = 0) := by
  obtain ⟨q, hq0⟩ := goldreich4_linear_pivot_subst_exists spec y i ha
  let x' := Function.update x a (q.eval x)
  refine ⟨x', ?_, ?_⟩
  · intro v hv
    have hne : v ≠ a := fun h => haNot (h ▸ hv)
    simp [x', Function.update_of_ne hne]
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjU
    · have h := congrArg (BoolPoly.eval x) hq0
      simpa [x'] using h
    · have ha_not_j : a ∉ spec.vars j := fun hmem =>
        haNot (Finset.mem_union_right V (Finset.mem_biUnion.mpr ⟨j, hjU, hmem⟩))
      have hfix := BoolPoly.substVar_eq_self_of_supportedOn ha_not_j q
        (pinPoly_goldreich4_supportedOn spec y j)
      have h := congrArg (BoolPoly.eval x) hfix
      simp only [BoolPoly.eval_substVar] at h
      rw [h, hsat j hjU]

/-- **4-Line Linear-Pivot Ring-Homomorphism Ideal Elimination (`goldreich4_linear_pivot_ideal_elim`):**
If pin `i` has a linear pivot `a ∈ {spec.a₁ i, spec.a₂ i}` outside `V ∪ varsUnion spec U`, then
ANY polynomial `g` supported on `V ∪ varsUnion spec U` that lies in
`Ideal.span (pinPoly spec.toPrinter y '' (insert i U))` ALREADY lies in
`Ideal.span (pinPoly spec.toPrinter y '' U)`! -/
theorem goldreich4_linear_pivot_ideal_elim {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (U : Finset (Fin N)) (V : Finset (Fin m)) (i : Fin N) {a : Fin m}
    (ha : a = spec.a₁ i ∨ a = spec.a₂ i)
    (haNot : a ∉ V ∪ varsUnion spec U)
    {g : BoolPoly m} (hg_supp : g.SupportedOn (V ∪ varsUnion spec U))
    (hg_mem : g ∈ Ideal.span (pinPoly spec.toPrinter y '' ((insert i U : Finset (Fin N)) : Set (Fin N)))) :
    g ∈ Ideal.span (pinPoly spec.toPrinter y '' (U : Set (Fin N))) := by
  obtain ⟨q, hq0⟩ := goldreich4_linear_pivot_subst_exists spec y i ha
  let φ := BoolPoly.substVar a q
  have hφg : φ g = g := BoolPoly.substVar_eq_self_of_supportedOn haNot q hg_supp
  rw [← hφg]
  refine Submodule.span_induction
    (p := fun h _ => φ h ∈ Ideal.span (pinPoly spec.toPrinter y '' (U : Set (Fin N)))) ?_ ?_ ?_ ?_ hg_mem
  · rintro _ ⟨j, hj, rfl⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hj
    rcases hj with rfl | hjU
    · rw [hq0]; exact Ideal.zero_mem _
    · have ha_not_j : a ∉ spec.vars j := fun hmem =>
        haNot (Finset.mem_union_right V (Finset.mem_biUnion.mpr ⟨j, hjU, hmem⟩))
      rw [BoolPoly.substVar_eq_self_of_supportedOn ha_not_j q (pinPoly_goldreich4_supportedOn spec y j)]
      exact Ideal.subset_span ⟨j, hjU, rfl⟩
  · rw [map_zero]; exact Ideal.zero_mem _
  · intro x₁ x₂ _ _ hx₁ hx₂; rw [map_add]; exact Ideal.add_mem _ hx₁ hx₂
  · intro r x₁ _ hx₁; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx₁

/-- **Unique-Neighbor Linear-Pivot Pigeonhole Lemma (`goldreich4_expander_unique_linear_pivot`):**
For ANY 4-uniform `Goldreich4Spec`, any variable set `S`, and any nonempty pin set `W`:
if `3 * W.card < (varsUnion spec W \ S).card`, then:
1. `2 * W.card < (spec.uniqueVars W \ S).card`, AND
2. there exists a pin `i ∈ W` with `≥ 3` unique neighbors outside `S`, which AUTOMATICALLY
   includes a linear pivot `a ∈ {spec.a₁ i, spec.a₂ i}` outside `S ∪ varsUnion spec (W.erase i)`! -/
theorem goldreich4_expander_unique_linear_pivot {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (S : Finset (Fin m)) (W : Finset (Fin N))
    (hWne : W.Nonempty) (hexp : 3 * W.card < (varsUnion spec W \ S).card) :
    2 * W.card < (spec.uniqueVars W \ S).card ∧
    ∃ i ∈ W,
      3 ≤ ((spec.uniqueVars W \ S).filter fun v => v ∈ spec.vars i).card ∧
      ∃ a : Fin m, (a = spec.a₁ i ∨ a = spec.a₂ i) ∧ a ∉ S ∪ varsUnion spec (W.erase i) := by
  have hdc := uniqueVars_sdiff_lower spec W S
  have huniq_gt : 2 * W.card < (spec.uniqueVars W \ S).card := by
    dsimp only [varsUnion] at hexp; omega
  refine ⟨huniq_gt, ?_⟩
  -- Partition `spec.uniqueVars W \ S` across `i ∈ W` by each variable's unique owner.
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
  -- Pigeonhole: some `i ∈ W` has `≥ 3` unique neighbors outside `S`.
  have hex_i : ∃ i ∈ W, 3 ≤ ((spec.uniqueVars W \ S).filter fun v => v ∈ spec.vars i).card := by
    by_contra hall
    push Not at hall
    have hle : (spec.uniqueVars W \ S).card ≤ 2 * W.card := by
      rw [hsum]
      calc (∑ i ∈ W, ((spec.uniqueVars W \ S).filter fun v => v ∈ spec.vars i).card)
          ≤ ∑ _ ∈ W, 2 := Finset.sum_le_sum fun i hi => Nat.le_of_lt_succ (hall i hi)
        _ = 2 * W.card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  obtain ⟨i, hiW, hi3⟩ := hex_i
  let F : Finset (Fin m) := (spec.uniqueVars W \ S).filter fun v => v ∈ spec.vars i
  have hFsub : F ⊆ spec.vars i := fun v hv => (Finset.mem_filter.mp hv).2
  -- Since `|F| ≥ 3` and `F ⊆ {a₁ i, a₂ i, b i, c i}`, at least one linear wire `a₁ i` or `a₂ i` lies in `F`!
  have hlin_mem : spec.a₁ i ∈ F ∨ spec.a₂ i ∈ F := by
    by_contra hneither
    push Not at hneither
    have hFbc : F ⊆ ({spec.b i, spec.c i} : Finset (Fin m)) := by
      intro v hv
      have hvm := hFsub hv
      simp only [Goldreich4Spec.vars, Finset.mem_insert, Finset.mem_singleton] at hvm ⊢
      rcases hvm with rfl | rfl | rfl | rfl
      · exact (hneither.1 hv).elim
      · exact (hneither.2 hv).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hle2 : F.card ≤ 2 := le_trans (Finset.card_le_card hFbc) Finset.card_le_two
    dsimp only [F] at hle2
    omega
  have hnot_out : ∀ a ∈ F, a ∉ S ∪ varsUnion spec (W.erase i) := by
    intro a haF hmem
    have haSdiff := (Finset.mem_filter.mp haF).1
    have haUniq := (Finset.mem_sdiff.mp haSdiff).1
    have haNotS := (Finset.mem_sdiff.mp haSdiff).2
    have haVi := (Finset.mem_filter.mp haF).2
    rcases Finset.mem_union.mp hmem with haS | haNbr
    · exact haNotS haS
    · rcases Finset.mem_biUnion.mp haNbr with ⟨j, hjErase, haj⟩
      rcases Finset.mem_erase.mp hjErase with ⟨hji, hjW⟩
      have hc1 : (W.filter fun r => a ∈ spec.vars r).card = 1 := (Finset.mem_filter.mp haUniq).2
      have hmem_j : j ∈ W.filter fun r => a ∈ spec.vars r := Finset.mem_filter.mpr ⟨hjW, haj⟩
      have hmem_i : i ∈ W.filter fun r => a ∈ spec.vars r := Finset.mem_filter.mpr ⟨hiW, haVi⟩
      exact hji (Finset.card_le_one.mp (le_of_eq hc1) j hmem_j i hmem_i)
  have _ := hWne
  rcases hlin_mem with ha1 | ha2
  · exact ⟨i, hiW, hi3, spec.a₁ i, Or.inl rfl, hnot_out _ ha1⟩
  · exact ⟨i, hiW, hi3, spec.a₂ i, Or.inr rfl, hnot_out _ ha2⟩

/-- **`(r, 7/2)` Variable Expansion (`HasSevenHalvesExpansion spec r`):**
Every nonempty subset `U` of at most `r` pins touches strictly more than `(7/2) |U|` variables
(`7 * |U| < 2 * |N(U)|`). -/
def HasSevenHalvesExpansion {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (r : ℕ) : Prop :=
  ∀ U : Finset (Fin N), U.Nonempty → U.card ≤ r → 7 * U.card < 2 * (varsUnion spec U).card

/-- **Unconditional `r`-Local Satisfiability & Active-Pin Wall (`goldreich4_expander_local_sat`):**
Under `HasSevenHalvesExpansion spec r`, for EVERY pin set `U` with `U.card ≤ r` and EVERY target `y`:
1. `∃ x : Fin m → ZMod 2, ∀ i ∈ U, (pinPoly spec.toPrinter y i).eval x = 0`;
2. `1 ∉ Ideal.span (pinPoly spec.toPrinter y '' U)`;
3. Every `SyzygyDegDCert D spec.toPrinter y` (of ANY degree `D`!) satisfies `r < cert.activePins.card`! -/
theorem goldreich4_expander_local_sat {m N Δ_Q r : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : HasSevenHalvesExpansion spec r)
    (y : Fin N → ZMod 2) :
    (∀ U : Finset (Fin N), U.card ≤ r →
      (∃ x : Fin m → ZMod 2, ∀ i ∈ U, (pinPoly spec.toPrinter y i).eval x = 0) ∧
      (1 : BoolPoly m) ∉ Ideal.span (pinPoly spec.toPrinter y '' (U : Set (Fin N)))) ∧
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
        have h72 := hExp U hne (hsz ▸ hUr)
        have h3 : 3 * U.card < (varsUnion spec U \ ∅).card := by simp; omega
        obtain ⟨_, i, hiU, _, a, ha_lin, haNot⟩ :=
          goldreich4_expander_unique_linear_pivot spec ∅ U hne h3
        have herase_lt : (U.erase i).card < n := by
          rw [← hsz]; exact Finset.card_erase_lt_of_mem hiU
        obtain ⟨x₀, hx₀⟩ := ih (U.erase i).card herase_lt (U.erase i) rfl (by omega)
        obtain ⟨x, _, hx_sat⟩ := goldreich4_linear_pivot_sat_extend spec y (U.erase i) ∅ i
          ha_lin haNot x₀ hx₀
        refine ⟨x, fun j hj => hx_sat j ?_⟩
        rwa [Finset.insert_erase hiU]
  have hnot1 : ∀ U : Finset (Fin N), U.card ≤ r →
      (1 : BoolPoly m) ∉ Ideal.span (pinPoly spec.toPrinter y '' (U : Set (Fin N))) := by
    intro U hUr h1
    obtain ⟨x, hx⟩ := hsat U hUr
    have hev0 : ∀ h ∈ Ideal.span (pinPoly spec.toPrinter y '' (U : Set (Fin N))), h.eval x = 0 := by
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
  refine Ideal.sum_mem _ fun i hi => ?_
  exact Ideal.mul_mem_left _ (cert.q i) (Ideal.subset_span ⟨i, hi, rfl⟩)

/-- **3-Boundary Closed Set (`IsThreeClosed spec r V C`):**
A pin subset `C` of size `≤ r` satisfying `|N(C) \ V| ≤ 3 |C|` whose exterior has strict `> 3`
expansion for every disjoint subset `W` of size `1 ≤ |W| ≤ r / 2`. -/
def IsThreeClosed {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (r : ℕ)
    (V : Finset (Fin m)) (C : Finset (Fin N)) : Prop :=
  C.card ≤ r ∧
  (varsUnion spec C \ V).card ≤ 3 * C.card ∧
  ∀ W : Finset (Fin N), Disjoint W C → W.Nonempty → W.card ≤ r / 2 →
    3 * W.card < (varsUnion spec W \ (V ∪ varsUnion spec C)).card

/-- Eligible pin subsets for the maximal `(r, 7/2)` expander closure of `V`. -/
def closureEligible {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (r : ℕ)
    (V : Finset (Fin m)) : Finset (Finset (Fin N)) :=
  Finset.univ.filter fun U => U.card ≤ r ∧ (varsUnion spec U \ V).card ≤ 3 * U.card

theorem closureEligible_nonempty {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (r : ℕ) (V : Finset (Fin m)) : (closureEligible spec r V).Nonempty :=
  ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le r, by simp [varsUnion, Goldreich4Spec.nbrs]⟩⟩

/-- **Maximal Closure (`expanderClosure spec r V`):**
A maximum-cardinality pin subset `U` with `U.card ≤ r` and `(varsUnion spec U \ V).card ≤ 3 * U.card`. -/
noncomputable def expanderClosure {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (r : ℕ)
    (V : Finset (Fin m)) : Finset (Fin N) :=
  (Finset.exists_max_image (closureEligible spec r V) Finset.card
    (closureEligible_nonempty spec r V)).choose

private theorem expanderClosure_spec {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (r : ℕ)
    (V : Finset (Fin m)) :
    expanderClosure spec r V ∈ closureEligible spec r V ∧
    ∀ U ∈ closureEligible spec r V, U.card ≤ (expanderClosure spec r V).card :=
  (Finset.exists_max_image (closureEligible spec r V) Finset.card
    (closureEligible_nonempty spec r V)).choose_spec

/-- Any closure-eligible `U` under `HasSevenHalvesExpansion spec r` satisfies `U.card ≤ 2 * V.card`
(and strictly `U.card < 2 * V.card` whenever `U.Nonempty` or `V.Nonempty`). -/
theorem closureEligible_card_bounds {m N Δ_Q r : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (hExp : HasSevenHalvesExpansion spec r) (V : Finset (Fin m)) {U : Finset (Fin N)}
    (hU : U ∈ closureEligible spec r V) :
    U.card ≤ 2 * V.card ∧ (U.Nonempty → U.card < 2 * V.card) ∧ (V.Nonempty → U.card < 2 * V.card) := by
  obtain ⟨_, hUr, hbd⟩ := Finset.mem_filter.mp hU
  have hne_imp : U.Nonempty → U.card < 2 * V.card := by
    intro hne
    have h72 := hExp U hne hUr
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

/-- **Closure Size Bound (`expanderClosure_card_lt_two_mul`):**
Under `HasSevenHalvesExpansion spec r`:
1. `(expanderClosure spec r V).card ≤ 2 * V.card`;
2. Whenever `V.Nonempty`, `(expanderClosure spec r V).card < 2 * V.card`;
3. For any `V₁, V₂` with `V₁.card ≤ r / 4`, `V₂.card ≤ r / 4`, and `1 ≤ r`,
   `(expanderClosure spec r V₁ ∪ expanderClosure spec r V₂).card < r`! -/
theorem expanderClosure_card_lt_two_mul {m N Δ_Q r : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (hExp : HasSevenHalvesExpansion spec r) :
    (∀ V : Finset (Fin m), (expanderClosure spec r V).card ≤ 2 * V.card) ∧
    (∀ V : Finset (Fin m), V.Nonempty → (expanderClosure spec r V).card < 2 * V.card) ∧
    (∀ V₁ V₂ : Finset (Fin m), V₁.card ≤ r / 4 → V₂.card ≤ r / 4 → 1 ≤ r →
      (expanderClosure spec r V₁ ∪ expanderClosure spec r V₂).card < r) := by
  have h1 : ∀ V, (expanderClosure spec r V).card ≤ 2 * V.card := fun V =>
    (closureEligible_card_bounds spec hExp V (expanderClosure_spec spec r V).1).1
  have h2 : ∀ V, V.Nonempty → (expanderClosure spec r V).card < 2 * V.card := fun V hV =>
    (closureEligible_card_bounds spec hExp V (expanderClosure_spec spec r V).1).2.2 hV
  refine ⟨h1, h2, fun V₁ V₂ hV₁ hV₂ hr => ?_⟩
  have hu := Finset.card_union_le (expanderClosure spec r V₁) (expanderClosure spec r V₂)
  by_cases hne1 : V₁.Nonempty
  · have := h2 V₁ hne1; have := h1 V₂; omega
  · by_cases hne2 : V₂.Nonempty
    · have := h1 V₁; have := h2 V₂ hne2; omega
    · have hV1e : V₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne1
      have hV2e : V₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne2
      subst hV1e; subst hV2e
      have h01 : expanderClosure spec r ∅ = ∅ := by simpa using h1 ∅
      rw [h01]
      simp; omega

/-- Whenever `V.card ≤ r / 4`, `expanderClosure spec r V` satisfies `IsThreeClosed spec r V`. -/
theorem expanderClosure_isThreeClosed {m N Δ_Q r : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (hExp : HasSevenHalvesExpansion spec r) {V : Finset (Fin m)} (hV : V.card ≤ r / 4) :
    IsThreeClosed spec r V (expanderClosure spec r V) := by
  have hspec := expanderClosure_spec spec r V
  obtain ⟨_, hCr, hCbd⟩ := Finset.mem_filter.mp hspec.1
  have hC2V := (closureEligible_card_bounds spec hExp V hspec.1).1
  refine ⟨hCr, hCbd, fun W hDisj hWne hWle => ?_⟩
  by_contra hnot
  push Not at hnot
  let C' := expanderClosure spec r V ∪ W
  have hC'card : C'.card = (expanderClosure spec r V).card + W.card :=
    Finset.card_union_of_disjoint hDisj.symm
  have hC'r : C'.card ≤ r := by omega
  have hNbr_eq : varsUnion spec C' \ V =
      (varsUnion spec (expanderClosure spec r V) \ V) ∪
      (varsUnion spec W \ (V ∪ varsUnion spec (expanderClosure spec r V))) := by
    have hbi : varsUnion spec C' = varsUnion spec (expanderClosure spec r V) ∪ varsUnion spec W :=
      Finset.union_biUnion
    rw [hbi]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have hC'bd : (varsUnion spec C' \ V).card ≤ 3 * C'.card := by
    have hu : (varsUnion spec C' \ V).card ≤
        (varsUnion spec (expanderClosure spec r V) \ V).card +
        (varsUnion spec W \ (V ∪ varsUnion spec (expanderClosure spec r V))).card := by
      rw [hNbr_eq]; exact Finset.card_union_le _ _
    omega
  have hC'el : C' ∈ closureEligible spec r V :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC'r, hC'bd⟩
  have hmax := hspec.2 C' hC'el
  have hWpos : 0 < W.card := Finset.card_pos.mpr hWne
  omega

/-- **Inductive Multi-Pin Linear-Pivot Ideal Peeling (`goldreich4_peel_ideal_elim`):**
If `W` is disjoint from `C`, `varsUnion spec C ⊆ S`, and every nonempty `W' ⊆ W` satisfies
`3 * W'.card < (varsUnion spec W' \ S).card`, then EVERY polynomial `g` supported on `S`
that lies in `Ideal.span (pinPoly '' (C ∪ W))` ALREADY lies in `Ideal.span (pinPoly '' C)`! -/
theorem goldreich4_peel_ideal_elim {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (C : Finset (Fin N)) (S : Finset (Fin m)) (hCS : varsUnion spec C ⊆ S)
    (W : Finset (Fin N)) (hDisj : Disjoint W C)
    (hExpW : ∀ W' : Finset (Fin N), W' ⊆ W → W'.Nonempty → 3 * W'.card < (varsUnion spec W' \ S).card)
    {g : BoolPoly m} (hg_supp : g.SupportedOn S)
    (hg_mem : g ∈ Ideal.span (pinPoly spec.toPrinter y '' ((C ∪ W : Finset (Fin N)) : Set (Fin N)))) :
    g ∈ Ideal.span (pinPoly spec.toPrinter y '' (C : Set (Fin N))) := by
  induction hsz : W.card using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    by_cases hemp : W = ∅
    · subst hemp; simpa using hg_mem
    · have hWne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      have h3 := hExpW W (Finset.Subset.refl W) hWne
      obtain ⟨_, i, hiW, _, a, ha_lin, haNot⟩ :=
        goldreich4_expander_unique_linear_pivot spec S W hWne h3
      let U := C ∪ W.erase i
      have haNotU : a ∉ S ∪ varsUnion spec U := by
        intro hmem
        apply haNot
        rcases Finset.mem_union.mp hmem with haS | haU
        · exact Finset.mem_union_left _ haS
        · have hbi : varsUnion spec U = varsUnion spec C ∪ varsUnion spec (W.erase i) :=
            Finset.union_biUnion
          rw [hbi] at haU
          rcases Finset.mem_union.mp haU with haC | haWe
          · exact Finset.mem_union_left _ (hCS haC)
          · exact Finset.mem_union_right _ haWe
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
      have hg_U : g ∈ Ideal.span (pinPoly spec.toPrinter y '' (U : Set (Fin N))) :=
        goldreich4_linear_pivot_ideal_elim spec y U S i ha_lin haNotU
          (BoolPoly.supportedOn_mono Finset.subset_union_left hg_supp) hg_mem
      have herase_lt : (W.erase i).card < n := by
        rw [← hsz]; exact Finset.card_erase_lt_of_mem hiW
      exact ih (W.erase i).card herase_lt (W.erase i)
        (Finset.disjoint_of_subset_left (Finset.erase_subset i W) hDisj)
        (fun W' hW' hW'ne => hExpW W' (hW'.trans (Finset.erase_subset i W)) hW'ne)
        hg_U rfl

/-- **Exact Closure Ideal-Invariance Theorem (`expanderClosure_ideal_invariance`):**
Under `HasSevenHalvesExpansion spec r`, for EVERY nested pair of small variable sets
`V₁ ⊆ V₂` with `V₂.card ≤ r / 4`, EVERY target `y`, and EVERY polynomial `g : BoolPoly m`
supported on `V₁`:
`g ∈ Ideal.span (pinPoly '' Cl(V₂)) ↔ g ∈ Ideal.span (pinPoly '' Cl(V₁))`! -/
theorem expanderClosure_ideal_invariance {m N Δ_Q r : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : HasSevenHalvesExpansion spec r)
    (y : Fin N → ZMod 2)
    {V₁ V₂ : Finset (Fin m)} (hV12 : V₁ ⊆ V₂) (hV₂ : V₂.card ≤ r / 4)
    {g : BoolPoly m} (hg : g.SupportedOn V₁) :
    g ∈ Ideal.span (pinPoly spec.toPrinter y '' ((expanderClosure spec r V₂ : Finset (Fin N)) : Set (Fin N))) ↔
    g ∈ Ideal.span (pinPoly spec.toPrinter y '' ((expanderClosure spec r V₁ : Finset (Fin N)) : Set (Fin N))) := by
  have hV₁ : V₁.card ≤ r / 4 := le_trans (Finset.card_le_card hV12) hV₂
  set C₁ := expanderClosure spec r V₁
  set C₂ := expanderClosure spec r V₂
  have hcl₁ : IsThreeClosed spec r V₁ C₁ := expanderClosure_isThreeClosed spec hExp hV₁
  have hcl₂ : IsThreeClosed spec r V₂ C₂ := expanderClosure_isThreeClosed spec hExp hV₂
  have hC₁_le : C₁.card ≤ r / 2 := by
    have := (expanderClosure_card_lt_two_mul spec hExp).1 V₁
    dsimp only [C₁]; omega
  have hC₂_le : C₂.card ≤ r / 2 := by
    have := (expanderClosure_card_lt_two_mul spec hExp).1 V₂
    dsimp only [C₂]; omega
  have hspan_mono : ∀ A B : Finset (Fin N), A ⊆ B →
      Ideal.span (pinPoly spec.toPrinter y '' (A : Set (Fin N))) ≤
      Ideal.span (pinPoly spec.toPrinter y '' (B : Set (Fin N))) := fun A B hAB =>
    Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr hAB))
  constructor
  · intro hg₂
    have hsub : C₂ ⊆ C₁ ∪ (C₂ \ C₁) := fun j hj => by
      by_cases hj1 : j ∈ C₁
      · exact Finset.mem_union_left _ hj1
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, hj1⟩)
    have hg_u := hspan_mono C₂ (C₁ ∪ (C₂ \ C₁)) hsub hg₂
    exact goldreich4_peel_ideal_elim spec y C₁ (V₁ ∪ varsUnion spec C₁) Finset.subset_union_right
      (C₂ \ C₁) Finset.sdiff_disjoint
      (fun W' hW' hW'ne => hcl₁.2.2 W'
        (Finset.disjoint_of_subset_left hW' Finset.sdiff_disjoint) hW'ne
        (le_trans (Finset.card_le_card (hW'.trans Finset.sdiff_subset)) hC₂_le))
      (BoolPoly.supportedOn_mono Finset.subset_union_left hg) hg_u
  · intro hg₁
    have hsub : C₁ ⊆ C₂ ∪ (C₁ \ C₂) := fun j hj => by
      by_cases hj2 : j ∈ C₂
      · exact Finset.mem_union_left _ hj2
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, hj2⟩)
    have hg_u := hspan_mono C₁ (C₂ ∪ (C₁ \ C₂)) hsub hg₁
    exact goldreich4_peel_ideal_elim spec y C₂ (V₂ ∪ varsUnion spec C₂) Finset.subset_union_right
      (C₁ \ C₂) Finset.sdiff_disjoint
      (fun W' hW' hW'ne => hcl₂.2.2 W'
        (Finset.disjoint_of_subset_left hW' Finset.sdiff_disjoint) hW'ne
        (le_trans (Finset.card_le_card (hW'.trans Finset.sdiff_subset)) hC₁_le))
      (BoolPoly.supportedOn_mono (hV12.trans Finset.subset_union_left) hg) hg_u

/-- **Unified Expander Local Satisfiability & Closure Ideal-Invariance Engine
(`goldreich4_expander_local_sat_and_closure_invariance`):** -/
theorem goldreich4_expander_local_sat_and_closure_invariance {m N Δ_Q r : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : HasSevenHalvesExpansion spec r)
    (y : Fin N → ZMod 2) :
    (∀ U : Finset (Fin N), U.card ≤ r →
      (∃ x : Fin m → ZMod 2, ∀ i ∈ U, (pinPoly spec.toPrinter y i).eval x = 0) ∧
      (1 : BoolPoly m) ∉ Ideal.span (pinPoly spec.toPrinter y '' (U : Set (Fin N)))) ∧
    (∀ (D : ℕ) (cert : SyzygyDegDCert D spec.toPrinter y), r < cert.activePins.card) ∧
    (∀ V : Finset (Fin m), V.Nonempty → (expanderClosure spec r V).card < 2 * V.card) ∧
    (∀ V₁ V₂ : Finset (Fin m), V₁ ⊆ V₂ → V₂.card ≤ r / 4 →
      ∀ g : BoolPoly m, g.SupportedOn V₁ →
        (g ∈ Ideal.span (pinPoly spec.toPrinter y '' ((expanderClosure spec r V₂ : Finset (Fin N)) : Set (Fin N))) ↔
         g ∈ Ideal.span (pinPoly spec.toPrinter y '' ((expanderClosure spec r V₁ : Finset (Fin N)) : Set (Fin N))))) := by
  have hsat := goldreich4_expander_local_sat spec hExp y
  have hsz := expanderClosure_card_lt_two_mul spec hExp
  exact ⟨hsat.1, hsat.2, hsz.2.1, fun V₁ V₂ h12 hV₂ g hg =>
    expanderClosure_ideal_invariance spec hExp y h12 hV₂ hg⟩

end Section3ExpanderClosureEngine

/-! ## Section 4 — Exact Semi-Regular `Goldreich4` Hilbert Slope & Unified Capstone -/

section Section4HilbertSlopeAndCapstone

/-- Exact asymptotic semi-regular `Goldreich4` Hilbert-series slope from
`H_{G4}(t) = (1 + 3 t)^{m+1} / (1 + t)^{2 m + 3}`: `c^*_{G4} = (5 - 2 * √6) / 2 ≈ 0.0505102572`. -/
noncomputable def goldreich4HilbertSlope : ℝ :=
  (5 - 2 * Real.sqrt 6) / 2

/-- Saddle-point slope function `t * (d/dt) log((1 + 3t) / (1 + t)^2) = t (1 - 3 t) / ((1 + 3 t)(1 + t))`. -/
noncomputable def goldreich4SaddleSlope (t : ℝ) : ℝ :=
  t * (1 - 3 * t) / ((1 + 3 * t) * (1 + t))

/-- Exact maximizing saddle point `t^* = (2 * √6 - 3) / 15 = 1 / (3 + 2 * √6)`. -/
noncomputable def goldreich4SaddlePoint : ℝ :=
  (2 * Real.sqrt 6 - 3) / 15

/-- Generic quadratic BFS saddle-point slope function `t * (d/dt) log((1 + t) / (1 + t^2))`
over `𝔽₂` (`max ≈ 0.08998`). -/
noncomputable def genericQuadBFSSaddleSlope (t : ℝ) : ℝ :=
  t * (1 - 2 * t - t ^ 2) / ((1 + t) * (1 + t ^ 2))

/-- **Exact Semi-Regular `Goldreich4` Hilbert Slope Theorem (`goldreich4HilbertSlope_algebraic_and_bounds`):**
Proves:
1. Exact minimal polynomial `4 * c² - 20 * c + 1 = 0`;
2. Global saddle-point maximum: `∀ t ≥ 0, goldreich4SaddleSlope t ≤ goldreich4HilbertSlope`,
   achieved strictly at `goldreich4SaddlePoint > 0`;
3. Exact numeric bounds `1 / 20 < 505 / 10000 < goldreich4HilbertSlope < 506 / 10000 < 51 / 1000`;
4. Strictly below the generic quadratic BFS slope (`goldreich4HilbertSlope < genericQuadBFSSaddleSlope (19 / 100) < 9 / 100`,
   with `89 / 1000 < genericQuadBFSSaddleSlope (19 / 100)`). -/
theorem goldreich4HilbertSlope_algebraic_and_bounds :
    (4 * goldreich4HilbertSlope ^ 2 - 20 * goldreich4HilbertSlope + 1 = 0) ∧
    ((∀ t : ℝ, 0 ≤ t → goldreich4SaddleSlope t ≤ goldreich4HilbertSlope) ∧
      0 < goldreich4SaddlePoint ∧
      goldreich4SaddleSlope goldreich4SaddlePoint = goldreich4HilbertSlope) ∧
    (1 / 20 < goldreich4HilbertSlope ∧
      505 / 10000 < goldreich4HilbertSlope ∧
      goldreich4HilbertSlope < 506 / 10000 ∧
      goldreich4HilbertSlope < 51 / 1000) ∧
    (goldreich4HilbertSlope < genericQuadBFSSaddleSlope (19 / 100) ∧
      89 / 1000 < genericQuadBFSSaddleSlope (19 / 100) ∧
      genericQuadBFSSaddleSlope (19 / 100) < 9 / 100) := by
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsqrt6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt6_lo : (244948 / 100000 : ℝ) < Real.sqrt 6 := by
    have hlt : (244948 / 100000 : ℝ) ^ 2 < Real.sqrt 6 ^ 2 := by rw [hsq6]; norm_num
    nlinarith [hsqrt6_pos]
  have hsqrt6_hi : Real.sqrt 6 < (24495 / 10000 : ℝ) := by
    have hlt : Real.sqrt 6 ^ 2 < (24495 / 10000 : ℝ) ^ 2 := by rw [hsq6]; norm_num
    nlinarith [hsqrt6_pos]
  have hquad : 4 * goldreich4HilbertSlope ^ 2 - 20 * goldreich4HilbertSlope + 1 = 0 := by
    unfold goldreich4HilbertSlope
    nlinarith [hsq6]
  have hmax : ∀ t : ℝ, 0 ≤ t → goldreich4SaddleSlope t ≤ goldreich4HilbertSlope := by
    intro t ht
    unfold goldreich4SaddleSlope goldreich4HilbertSlope
    have hden : 0 < (1 + 3 * t) * (1 + t) := by nlinarith
    rw [div_le_iff₀ hden]
    have hpos : 0 < 5 + 2 * Real.sqrt 6 := by linarith
    have hid :
        ((5 - 2 * Real.sqrt 6) * ((1 + 3 * t) * (1 + t)) - 2 * (t * (1 - 3 * t))) *
          (5 + 2 * Real.sqrt 6) = ((3 + 2 * Real.sqrt 6) * t - 1) ^ 2 := by
      nlinarith [hsq6]
    have hnn : 0 ≤ (5 - 2 * Real.sqrt 6) * ((1 + 3 * t) * (1 + t)) - 2 * (t * (1 - 3 * t)) := by
      nlinarith [sq_nonneg ((3 + 2 * Real.sqrt 6) * t - 1), hid, hpos]
    linarith
  have ht_pos : 0 < goldreich4SaddlePoint := by
    unfold goldreich4SaddlePoint; linarith
  have hach : goldreich4SaddleSlope goldreich4SaddlePoint = goldreich4HilbertSlope := by
    unfold goldreich4SaddleSlope goldreich4SaddlePoint goldreich4HilbertSlope
    have hden : (1 + 3 * ((2 * Real.sqrt 6 - 3) / 15)) * (1 + (2 * Real.sqrt 6 - 3) / 15) ≠ 0 := by
      nlinarith
    rw [div_eq_div_iff hden (by norm_num : (2 : ℝ) ≠ 0)]
    nlinarith [hsq6]
  have hbfs_val : genericQuadBFSSaddleSlope (19 / 100) = 110941 / 1232959 := by
    unfold genericQuadBFSSaddleSlope
    norm_num
  have hlo1 : (1 / 20 : ℝ) < goldreich4HilbertSlope := by
    unfold goldreich4HilbertSlope; linarith
  have hlo2 : (505 / 10000 : ℝ) < goldreich4HilbertSlope := by
    unfold goldreich4HilbertSlope; linarith
  have hhi1 : goldreich4HilbertSlope < (506 / 10000 : ℝ) := by
    unfold goldreich4HilbertSlope; linarith
  have hhi2 : goldreich4HilbertSlope < (51 / 1000 : ℝ) := by
    unfold goldreich4HilbertSlope; linarith
  refine ⟨hquad, ⟨hmax, ht_pos, hach⟩, ⟨hlo1, hlo2, hhi1, hhi2⟩, ?_⟩
  rw [hbfs_val]
  exact ⟨by linarith, by norm_num, by norm_num⟩

/-- **Wave 25E Unified Master Capstone (`wave25e_goldreich4_dual_linear_master`):**
Unites all four sections of `RhoFloor.Goldreich4DualLinearFloor`:
1. **Single-Pin `Goldreich4` Ideal & Wedge Anatomy:** Exact `x² = x` quadratic annihilators and
   complete proper-subset leak classification (`A = {a₁, a₂, b}` or `A = {a₁, a₂, c}`);
2. **Universal Closed-Form `D = 3` `DualLinear` Impossibility & All-`m` Stretching Non-Vacuity:**
   `IsEmpty (SyzygyDegDCert 3)` and `2 ≤ SplitBranchTree.depth` for EVERY `IsWedgeTriangleFree`
   `Goldreich4Spec` and EVERY target `y`, instantiated non-vacuously at exact stretch `N = m + 1`
   for EVERY `m = 24 * t` (`t ≥ 1`) AND EVERY `m ≥ 576`;
3. **Linear-Pivot `(r, 7/2)` Expander Closure Ideal-Invariance Engine:** Unconditional `r`-local
   satisfiability, `r < cert.activePins.card` active-pin wall, `< 2 |V|` closure size bound, and
   exact closure ideal-invariance `Ideal(Cl(V₂)) ∩ BoolPoly(V₁) = Ideal(Cl(V₁)) ∩ BoolPoly(V₁)`;
4. **Exact Semi-Regular `Goldreich4` Hilbert Slope:**
   `1 / 20 < (5 - 2 * √6) / 2 < 51 / 1000 < genericQuadBFSSaddleSlope (19 / 100) < 9 / 100`. -/
theorem wave25e_goldreich4_dual_linear_master :
    -- (1) Exact single-pin proper-subset leak classification
    (∀ {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2) (i : Fin N)
      {A : Finset (Fin m)}, A ⊂ spec.vars i →
        ((∃ q : BoolPoly m, q * pinPoly spec.toPrinter y i ≠ 0 ∧
            (q * pinPoly spec.toPrinter y i).SupportedOn A) ↔
          (A = {spec.a₁ i, spec.a₂ i, spec.b i} ∨ A = {spec.a₁ i, spec.a₂ i, spec.c i}))) ∧
    -- (2) Universal closed-form D = 3 DualLinear impossibility + all-m stretching non-vacuity
    ((∀ {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q), spec.IsWedgeTriangleFree →
        ∀ y : Fin N → ZMod 2,
          IsEmpty (SyzygyDegDCert 3 spec.toPrinter y) ∧
          IsEmpty (SyzygyDegDCert 2 spec.toPrinter y) ∧
          (∀ tr : SplitBranchTree spec.toPrinter y, 2 ≤ tr.depth)) ∧
     (∀ t : ℕ, 1 ≤ t →
        ∃ spec : Goldreich4Spec (24 * t) (24 * t + 1) 3,
          spec.IsWedgeTriangleFree ∧
          (∃ y₀ : Fin (24 * t + 1) → ZMod 2, spec.toPrinter.Avoids y₀) ∧
          ∀ y : Fin (24 * t + 1) → ZMod 2, IsEmpty (SyzygyDegDCert 3 spec.toPrinter y)) ∧
     (∀ m : ℕ, 576 ≤ m →
        ∃ spec : Goldreich4Spec m (m + 1) 3,
          spec.IsWedgeTriangleFree ∧
          (∃ y₀ : Fin (m + 1) → ZMod 2, spec.toPrinter.Avoids y₀) ∧
          ∀ y : Fin (m + 1) → ZMod 2, IsEmpty (SyzygyDegDCert 3 spec.toPrinter y))) ∧
    -- (3) Linear-pivot (r, 7/2) expander local sat, active-pin wall & closure ideal-invariance
    (∀ {m N Δ_Q r : ℕ} (spec : Goldreich4Spec m N Δ_Q), HasSevenHalvesExpansion spec r →
      ∀ y : Fin N → ZMod 2,
        (∀ U : Finset (Fin N), U.card ≤ r →
          (1 : BoolPoly m) ∉ Ideal.span (pinPoly spec.toPrinter y '' (U : Set (Fin N)))) ∧
        (∀ (D : ℕ) (cert : SyzygyDegDCert D spec.toPrinter y), r < cert.activePins.card) ∧
        (∀ V₁ V₂ : Finset (Fin m), V₁ ⊆ V₂ → V₂.card ≤ r / 4 →
          ∀ g : BoolPoly m, g.SupportedOn V₁ →
            (g ∈ Ideal.span (pinPoly spec.toPrinter y '' ((expanderClosure spec r V₂ : Finset (Fin N)) : Set (Fin N))) ↔
             g ∈ Ideal.span (pinPoly spec.toPrinter y '' ((expanderClosure spec r V₁ : Finset (Fin N)) : Set (Fin N)))))) ∧
    -- (4) Exact semi-regular Goldreich4 Hilbert slope bounds
    (1 / 20 < goldreich4HilbertSlope ∧
      goldreich4HilbertSlope < 51 / 1000 ∧
      goldreich4HilbertSlope < genericQuadBFSSaddleSlope (19 / 100) ∧
      genericQuadBFSSaddleSlope (19 / 100) < 9 / 100) := by
  have hSlope := goldreich4HilbertSlope_algebraic_and_bounds
  refine ⟨fun {_ _ _} spec y i {_} hprop => goldreich4Spec_pin_proper_subset_leak_iff spec y i hprop,
    ⟨fun spec hWTF y => ?_, fun t ht => ?_, fun m hm => ?_⟩,
    fun spec hExp y => ?_,
    ⟨hSlope.2.2.1.1, hSlope.2.2.1.2.2.2, hSlope.2.2.2.1, hSlope.2.2.2.2.2⟩⟩
  · have h := goldreich4_wedgeTriangleFree_syzygyDeg3_impossible spec hWTF y
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · obtain ⟨spec, hWTF, hav, himp⟩ := exists_stretching_wedgeTriangleFree_goldreich4_mul24 t ht
    exact ⟨spec, hWTF, hav, fun y => (himp y).1⟩
  · obtain ⟨spec, hWTF, hav, himp⟩ := exists_stretching_wedgeTriangleFree_goldreich4_all_large m hm
    exact ⟨spec, hWTF, hav, fun y => (himp y).1⟩
  · have h := goldreich4_expander_local_sat_and_closure_invariance spec hExp y
    exact ⟨fun U hUr => (h.1 U hUr).2, h.2.1, h.2.2.2⟩

end Section4HilbertSlopeAndCapstone

end RhoFloor.Goldreich4DualLinearFloor
