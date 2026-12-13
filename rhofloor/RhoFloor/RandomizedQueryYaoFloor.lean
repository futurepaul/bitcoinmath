module

public import RhoFloor.DecisionTreeSpectralFloor
public import RhoFloor.MAJ3HigherOrderPush
public import RhoFloor.AC0ECBridge
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Yao's Minimax Principle, Exact Von Neumann Equality, Randomized (`R_ε`) & Las Vegas (`R_0`) Query Complexity, Saks–Wigderson `((1 + √33)/4)^h` `NAND`-Tree Lower Bound, and Concrete `secp256k1` Randomized Query Floors

This module develops a self-contained, axiom-clean randomized query complexity foundation and
applies it both to classical Boolean benchmark functions (`Parity`, balanced binary `NAND` trees)
and to concrete Bitcoin `secp256k1` cryptographic predicates:

1. **Part 1 — Yao's Minimax Principle & Exact Finite Von Neumann Minimax Theorem
   (`Simplex`, `payoff`, `yao_minimax_lower`, `von_neumann_minimax_equality`, `yao_minimax_exact`,
   `von_neumann_saddle_point`):**
   * Formalizes finite probability simplices `Simplex α`, pushforward and product distributions,
     bilinear two-player zero-sum game payoffs `payoff M p q`, and worst-case / best-response
     evaluations `maxRowPayoff M p` and `minColPayoff M q`.
   * Proves the weak duality / distributional lower bound (`yao_minimax_lower`):
     `min_a E_q[M a ·] ≤ payoff M p q ≤ max_b E_p[M · b]` for all mixed strategies `p, q`.
   * Proves **exact finite Von Neumann minimax equality** (`von_neumann_minimax_equality` /
     `yao_minimax_exact`) via `geometric_hahn_banach_compact_closed` separating the compact convex
     payoff polytope `{ rowExpected M p | p ∈ Simplex A }` from the closed convex cone
     `{ y : B → ℝ | ∀ b, y b ≤ v }`, plus existence of an attaining Nash equilibrium saddle point
     `(p*, q*)` (`von_neumann_saddle_point`).

2. **Part 2 — Randomized (`R_ε`) & Zero-Error Las Vegas (`R_0`) Decision Trees, Zero-Speedup
   `Parity` Floor, and Multi-Point `secp256k1` Summation Pullbacks
   (`DTree`, `queryCount`, `RandDTree`, `expectedCost`, `maxExpectedCost`, `maxError`,
   `IsZeroError`, `parity_randomized_query_lower`, `secp256k1_iterAdd_randomized_query_lower`,
   `secp256k1_compressed_iterAdd_randomized_query_lower`):**
   * Reuses `AC0Floor.DecTree` (`abbrev DTree := DecTree`) with exact per-input query cost
     `queryCount T x` and concrete finite-support randomized decision trees `RandDTree n`.
   * Bridges randomized decision trees directly to Yao's Minimax Principle
     (`yao_randomized_query_lower`, `yao_affine_tradeoff_lower`, `yao_las_vegas_lower`).
   * Proves **exact zero randomized speedup on `Parity n`** (`parity_randomized_query_lower`):
     `(1 - 2 * ε) * n ≤ maxExpectedCost R` for every `R` with `maxError R (parityFn n) ≤ ε`,
     via the canonical minimum-unqueried-coordinate involution on the uniform hypercube.
   * Pulls back unconditionally via `decTreeSubstInput` onto both `{0, G}` bit-selector and 257-bit
     compressed `m`-point `secp256k1` summation + discrete-log parity readout
     (`(1 - 2 * ε) * m ≤ maxExpectedCost R`, and `m ≤ maxExpectedCost R` for Las Vegas `R_0`).

3. **Part 3 — Saks–Wigderson (1986) `((1 + √33) / 4)^h` (`≈ N^{0.7537}`) Las Vegas `R_0` Lower
   Bound for Balanced Binary `NAND` Trees (`nandTree`, `swDist`, `swCost0`, `swCost1`,
   `saks_wigderson_nand_tree_exact_lower`, `saks_wigderson_nand_tree_lower`):**
   * Formalizes the balanced binary `NAND` tree `nandTree h : Cube (2 ^ h) → Bool` and the
     Saks–Wigderson method of generalized leaf costs `(c₀, c₁)` with bottom-layer stochastic
     lifting `liftInput` and irredundant tree collapse `collapseTree`.
   * Proves unconditionally for **ALL** zero-error Las Vegas randomized decision trees
     `R : RandDTree (2 ^ h)` (including arbitrary non-directional / interleaving and even redundant
     trees!) that:
     `((1 + Real.sqrt 33) / 4) ^ h ≤ swCost0 h ≤ maxExpectedCost R`,
     where `(1 + √33) / 4 ∈ (1.68, 1.69)` (`≈ 2^{0.7537}`).

4. **Part 4 — Star-Distribution Tradeoff & Concrete Bitcoin `secp256k1` Curve-Membership
   Randomized Query Floors (`starDist`, `star_dist_query_error_tradeoff`,
   `pointSensitivity_randomized_query_lower`, `secpStarDist`,
   `secp256k1_isValidSecpX_randomized_query_lower`,
   `secp256k1_isValidSecpX_randomized_query_third_ge_58`,
   `secp256k1_isValidSecpX_randomized_query_tenth_ge_137`,
   `secp256k1_isValidSecpX_las_vegas_query_ge_172`):**
   * Constructs the general sensitive-neighbor star distribution `starDist x₀ S hS` and proves
     `|S| * (1 - 2 * err(T, starDist)) ≤ queryCount T x₀` for every deterministic tree `T`.
   * Instantiates on `MAJ3HigherOrderPush.secp256k1_isValidSecpX_point_sensitivity_ge_172`
     (the valid Bitcoin public-key `x`-coordinate `10144602` with `172` certified in-field
     sensitive neighbors), yielding concrete randomized query floors for 256-bit `secp256k1`
     curve membership `y² = x³ + 7 (mod p)`:
     - `172 * (1 - 2 * ε) ≤ maxExpectedCost R` for all `ε` (even assuming only in-field error `≤ ε`),
     - `172 / 3 ≤ maxExpectedCost R` (`57 < maxExpectedCost R`, integer budget `≥ 58`) at `ε = 1/3`,
     - `137.6 ≤ maxExpectedCost R` (integer budget `≥ 138`) at `ε = 1/10`, and
     - `172 ≤ expectedCost R secpStarBase ≤ maxExpectedCost R` for every zero-error Las Vegas `R`.
-/

@[expose] public section

namespace RhoFloor.RandomizedQueryYaoFloor

open scoped BigOperators
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge
open RhoFloor.PTFFloor
open RhoFloor.PTFSensitivityFloor
open RhoFloor.MAJ3SpectralPush
open RhoFloor.MAJ3HigherOrderPush
open RhoFloor.DecisionTreeSpectralFloor

noncomputable section

/-! ## Part 1: Yao's Minimax Principle & Exact Finite Von Neumann Minimax Theorem -/

/-- Finite probability simplex over a finite type `α`. -/
abbrev Simplex (α : Type*) [Fintype α] : Type _ :=
  { p : α → ℝ // (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 }

/-- Point-mass (Dirac) distribution concentrated at `a₀ : α`. -/
def Simplex.point {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) : Simplex α :=
  ⟨fun a => if a = a₀ then 1 else 0,
   ⟨fun a => by dsimp only; split_ifs <;> norm_num, by simp⟩⟩

@[simp] theorem Simplex.point_apply {α : Type*} [Fintype α] [DecidableEq α] (a₀ a : α) :
    (Simplex.point a₀).1 a = if a = a₀ then 1 else 0 := rfl

/-- Uniform distribution over a finite nonempty type `α`. -/
def uniformSimplex (α : Type*) [Fintype α] [Nonempty α] : Simplex α :=
  ⟨fun _ => 1 / (Fintype.card α : ℝ),
   ⟨fun _ => by positivity,
    by
      have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hpos]⟩⟩

@[simp] theorem uniformSimplex_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    (uniformSimplex α).1 a = 1 / (Fintype.card α : ℝ) := rfl

/-- Pushforward of a finite simplex distribution along a function `f : α → β`. -/
def pushforwardSimplex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : Simplex α) (f : α → β) : Simplex β :=
  ⟨fun b => ∑ a : α, if f a = b then μ.1 a else 0,
   ⟨fun b => Finset.sum_nonneg fun a _ => by
      split_ifs
      · exact μ.2.1 a
      · exact le_rfl,
    by
      rw [Finset.sum_comm]
      simp [μ.2.2]⟩⟩

/-- Change-of-variables expectation identity for `pushforwardSimplex`. -/
theorem sum_pushforwardSimplex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : Simplex α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, (pushforwardSimplex μ f).1 b * g b = ∑ a : α, μ.1 a * g (f a) := by
  unfold pushforwardSimplex
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [ite_mul, zero_mul]

/-- Any point with positive mass under `pushforwardSimplex μ f` has a positive-mass preimage. -/
theorem exists_of_pushforwardSimplex_pos {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : Simplex α) (f : α → β) (b : β) (hpos : 0 < (pushforwardSimplex μ f).1 b) :
    ∃ a : α, f a = b ∧ 0 < μ.1 a := by
  by_contra hall
  push Not at hall
  have hle : (pushforwardSimplex μ f).1 b ≤ 0 := by
    unfold pushforwardSimplex
    refine Finset.sum_nonpos fun a _ => ?_
    split_ifs with hfa
    · exact hall a hfa
    · exact le_rfl
  linarith

/-- Independent product of two finite simplex distributions. -/
def prodSimplex {α β : Type*} [Fintype α] [Fintype β]
    (μ : Simplex α) (ν : Simplex β) : Simplex (α × β) :=
  ⟨fun p => μ.1 p.1 * ν.1 p.2,
   ⟨fun p => mul_nonneg (μ.2.1 p.1) (ν.2.1 p.2),
    by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ν.2.2, mul_one, μ.2.2]⟩⟩

/-- Fubini expectation identity for `prodSimplex`. -/
theorem sum_prodSimplex {α β : Type*} [Fintype α] [Fintype β]
    (μ : Simplex α) (ν : Simplex β) (g : α × β → ℝ) :
    ∑ p : α × β, (prodSimplex μ ν).1 p * g p =
      ∑ a : α, μ.1 a * ∑ b : β, ν.1 b * g (a, b) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [prodSimplex, mul_assoc]

/-- Bilinear expected payoff `pᵀ M q = ∑_a ∑_b p(a) M(a, b) q(b)` of a finite two-player game. -/
def payoff {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℝ) (p : Simplex A) (q : Simplex B) : ℝ :=
  ∑ a : A, ∑ b : B, p.1 a * M a b * q.1 b

/-- Expected payoff of mixed row strategy `p` against pure column `b`. -/
def rowExpected {A B : Type*} [Fintype A] (M : A → B → ℝ) (p : Simplex A) (b : B) : ℝ :=
  ∑ a : A, p.1 a * M a b

/-- Expected payoff of pure row `a` against mixed column strategy `q`. -/
def colExpected {A B : Type*} [Fintype B] (M : A → B → ℝ) (a : A) (q : Simplex B) : ℝ :=
  ∑ b : B, M a b * q.1 b

/-- Worst-case expected payoff `max_b E_p[M · b]` of mixed row strategy `p`. -/
def maxRowPayoff {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (M : A → B → ℝ) (p : Simplex A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (rowExpected M p)

/-- Best-response expected payoff `min_a E_q[M a ·]` against mixed column strategy `q`. -/
def minColPayoff {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    (M : A → B → ℝ) (q : Simplex B) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a => colExpected M a q)

theorem payoff_eq_sum_rowExpected {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℝ) (p : Simplex A) (q : Simplex B) :
    payoff M p q = ∑ b : B, rowExpected M p b * q.1 b := by
  unfold payoff rowExpected
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]

theorem payoff_eq_sum_colExpected {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℝ) (p : Simplex A) (q : Simplex B) :
    payoff M p q = ∑ a : A, p.1 a * colExpected M a q := by
  unfold payoff colExpected
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

theorem rowExpected_le_maxRowPayoff {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (M : A → B → ℝ) (p : Simplex A) (b : B) :
    rowExpected M p b ≤ maxRowPayoff M p :=
  Finset.le_sup' (rowExpected M p) (Finset.mem_univ b)

theorem minColPayoff_le_colExpected {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    (M : A → B → ℝ) (q : Simplex B) (a : A) :
    minColPayoff M q ≤ colExpected M a q :=
  Finset.inf'_le (fun a => colExpected M a q) (Finset.mem_univ a)

/-- **Yao's Minimax Principle (Distributional Lower Bound, `yao_minimax_lower`):**
For every finite payoff matrix `M : A → B → ℝ`, every mixed row strategy `p : Simplex A`
(randomized algorithm), and every mixed column strategy `q : Simplex B` (input distribution):
`min_a E_q[M a ·] ≤ payoff M p q ≤ max_b E_p[M · b]`. -/
theorem yao_minimax_lower {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (M : A → B → ℝ) (p : Simplex A) (q : Simplex B) :
    minColPayoff M q ≤ payoff M p q ∧ payoff M p q ≤ maxRowPayoff M p := by
  constructor
  · rw [payoff_eq_sum_colExpected]
    calc minColPayoff M q
        = (∑ a : A, p.1 a) * minColPayoff M q := by rw [p.2.2, one_mul]
      _ = ∑ a : A, p.1 a * minColPayoff M q := Finset.sum_mul _ _ _
      _ ≤ ∑ a : A, p.1 a * colExpected M a q :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (minColPayoff_le_colExpected M q a) (p.2.1 a)
  · rw [payoff_eq_sum_rowExpected]
    calc ∑ b : B, rowExpected M p b * q.1 b
        ≤ ∑ b : B, maxRowPayoff M p * q.1 b :=
            Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_right (rowExpected_le_maxRowPayoff M p b) (q.2.1 b)
      _ = maxRowPayoff M p * ∑ b : B, q.1 b := (Finset.mul_sum _ _ _).symm
      _ = maxRowPayoff M p := by rw [q.2.2, mul_one]

/-- Weak minimax inequality: `sup_q min_a E_q[M a ·] ≤ inf_p max_b E_p[M · b]`. -/
theorem yao_minimax_sup_le_inf {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (M : A → B → ℝ) :
    (⨆ q : Simplex B, minColPayoff M q) ≤ (⨅ p : Simplex A, maxRowPayoff M p) := by
  have : Nonempty (Simplex A) := ⟨uniformSimplex A⟩
  have : Nonempty (Simplex B) := ⟨uniformSimplex B⟩
  have hle : ∀ (q : Simplex B) (p : Simplex A), minColPayoff M q ≤ maxRowPayoff M p :=
    fun q p => (yao_minimax_lower M p q).1.trans (yao_minimax_lower M p q).2
  refine ciSup_le fun q => le_ciInf fun p => hle q p

/-! ### Exact Finite Von Neumann Minimax Theorem via Geometric Hahn–Banach -/

private theorem continuous_sum_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
      have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The finite probability simplex viewed as a subset of `α → ℝ`. -/
def simplexSet (α : Type*) [Fintype α] : Set (α → ℝ) :=
  { p | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 }

private theorem convex_simplexSet (α : Type*) [Fintype α] : Convex ℝ (simplexSet α) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun x => add_nonneg (mul_nonneg ha (hp.1 x)) (mul_nonneg hb (hq.1 x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2, mul_one, hab]

private theorem isClosed_simplexSet (α : Type*) [Fintype α] : IsClosed (simplexSet α) := by
  have heq : simplexSet α =
      (⋂ a : α, { p : α → ℝ | (0 : ℝ) ≤ p a }) ∩ { p : α → ℝ | ∑ a : α, p a = 1 } := by
    ext p
    simp [simplexSet]
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
  · exact isClosed_eq (continuous_sum_finset Finset.univ (fun (a : α) (p : α → ℝ) => p a)
      fun a _ => continuous_apply a) continuous_const

private theorem isCompact_simplexSet (α : Type*) [Fintype α] : IsCompact (simplexSet α) := by
  have hcube : IsCompact (Set.pi (Set.univ : Set α) fun _ : α => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hcube.of_isClosed_subset (isClosed_simplexSet α) ?_
  intro p hp a _
  refine ⟨hp.1 a, ?_⟩
  calc p a ≤ ∑ x : α, p x := Finset.single_le_sum (fun x _ => hp.1 x) (Finset.mem_univ a)
    _ = 1 := hp.2

/-- **Geometric Hahn–Banach Separating Distribution (`hahn_banach_game_separation`):**
If every mixed row strategy `p : Simplex A` suffers worst-case payoff strictly above `v`,
then separating the compact convex polytope `{ rowExpected M p | p ∈ Simplex A }` from the
closed convex cone `{ y : B → ℝ | ∀ b, y b ≤ v }` produces an input distribution `q : Simplex B`
forcing every pure row `a : A` strictly above `v` (`v < minColPayoff M q`). -/
theorem hahn_banach_game_separation {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (M : A → B → ℝ) (v : ℝ)
    (hstrict : ∀ p : Simplex A, v < maxRowPayoff M p) :
    ∃ q : Simplex B, v < minColPayoff M q := by
  classical
  -- Linear payoff map `T : (A → ℝ) →ₗ[ℝ] (B → ℝ)` sending `p ↦ (b ↦ ∑ a, p a * M a b)`
  let T : (A → ℝ) →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun p b => ∑ a : A, p a * M a b
      map_add' := fun p₁ p₂ => by
        funext b; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c p => by
        funext b; simp [Finset.mul_sum, mul_assoc] }
  have hT_cont : Continuous T :=
    continuous_pi fun b =>
      continuous_sum_finset Finset.univ (fun (a : A) (p : A → ℝ) => p a * M a b) fun a _ =>
        (continuous_apply a).mul continuous_const
  let K : Set (B → ℝ) := T '' simplexSet A
  let C : Set (B → ℝ) := { y : B → ℝ | ∀ b : B, y b ≤ v }
  have hK_conv : Convex ℝ K := (convex_simplexSet A).linear_image T
  have hK_comp : IsCompact K := (isCompact_simplexSet A).image hT_cont
  have hC_conv : Convex ℝ C := by
    intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hsum b
    change c₁ * y₁ b + c₂ * y₂ b ≤ v
    calc c₁ * y₁ b + c₂ * y₂ b ≤ c₁ * v + c₂ * v :=
            add_le_add (mul_le_mul_of_nonneg_left (hy₁ b) hc₁)
              (mul_le_mul_of_nonneg_left (hy₂ b) hc₂)
      _ = (c₁ + c₂) * v := by ring
      _ = v := by rw [hsum, one_mul]
  have hC_closed : IsClosed C := by
    have heq : C = ⋂ b : B, { y : B → ℝ | y b ≤ v } := by ext y; simp [C]
    rw [heq]
    exact isClosed_iInter fun b => isClosed_le (continuous_apply b) continuous_const
  have hdisj : Disjoint K C := by
    rw [Set.disjoint_left]
    rintro y ⟨p, hp, rfl⟩ hyC
    have hlt := hstrict ⟨p, hp⟩
    have hle : maxRowPayoff M ⟨p, hp⟩ ≤ v := Finset.sup'_le _ _ fun b _ => hyC b
    linarith
  obtain ⟨f, u₁, u₂, hfK, hu, hfC⟩ :=
    geometric_hahn_banach_compact_closed hK_conv hK_comp hC_conv hC_closed hdisj
  -- Extract coordinate weights `w b := -f (Pi.single b 1)`
  let w : B → ℝ := fun b => -f (Pi.single b (1 : ℝ))
  have hf_expand : ∀ y : B → ℝ, f y = -∑ b : B, w b * y b := by
    intro y
    have hy : y = ∑ b : B, y b • Pi.single b (1 : ℝ) := by
      funext b₀
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, w, neg_mul, Finset.sum_neg_distrib, neg_neg]
    refine Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hw_nonneg : ∀ b : B, 0 ≤ w b := by
    intro b
    by_contra hneg
    push Not at hneg
    have hneg_pos : 0 < -w b := by linarith
    set c₀ : ℝ := f (fun _ => v)
    set t : ℝ := max 0 ((c₀ - u₂) / (-w b) + 1)
    have ht_nonneg : 0 ≤ t := le_max_left _ _
    have ht_gt : (c₀ - u₂) / (-w b) < t :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let y : B → ℝ := (fun _ => v) - t • Pi.single b (1 : ℝ)
    have hyC : y ∈ C := by
      intro b'
      simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> linarith
    have hfy_gt : u₂ < f y := hfC y hyC
    have hfy_eq : f y = c₀ + t * w b := by
      dsimp only [y, c₀]
      rw [map_sub, map_smul, smul_eq_mul]
      dsimp only [w]
      ring
    have hmul : c₀ - u₂ < t * (-w b) := (div_lt_iff₀ hneg_pos).mp ht_gt
    linarith
  have hw_sum_pos : 0 < ∑ b : B, w b := by
    have hnonneg : 0 ≤ ∑ b : B, w b := Finset.sum_nonneg fun b _ => hw_nonneg b
    rcases lt_or_eq_of_le hnonneg with hpos | hzero
    · exact hpos
    · exfalso
      have hall : ∀ b : B, w b = 0 := fun b =>
        (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hw_nonneg b').mp hzero.symm b (Finset.mem_univ b)
      have hfzero : ∀ y : B → ℝ, f y = 0 := fun y => by
        rw [hf_expand]; simp [hall]
      obtain ⟨a₀⟩ := ‹Nonempty A›
      have hMa₀ : M a₀ ∈ K := by
        refine ⟨(Simplex.point a₀).1, (Simplex.point a₀).2, ?_⟩
        funext b
        simp [T, Simplex.point]
      have h1 := hfK (M a₀) hMa₀
      have h2 := hfC (fun _ => v) (fun _ => le_rfl)
      rw [hfzero] at h1 h2
      linarith
  set S : ℝ := ∑ b : B, w b
  let q : Simplex B :=
    ⟨fun b => w b / S,
     ⟨fun b => div_nonneg (hw_nonneg b) (le_of_lt hw_sum_pos),
      by rw [← Finset.sum_div, div_self (ne_of_gt hw_sum_pos)]⟩⟩
  refine ⟨q, ?_⟩
  rw [minColPayoff, Finset.lt_inf'_iff]
  intro a _
  have hMa : M a ∈ K := by
    refine ⟨(Simplex.point a).1, (Simplex.point a).2, ?_⟩
    funext b
    simp [T, Simplex.point]
  have h1 : f (M a) < u₁ := hfK (M a) hMa
  have h2 : u₂ < f (fun _ => v) := hfC (fun _ => v) (fun _ => le_rfl)
  rw [hf_expand (M a)] at h1
  rw [hf_expand (fun _ => v)] at h2
  have hconst : ∑ b : B, w b * v = S * v := by
    rw [← Finset.sum_mul]
  rw [hconst] at h2
  have hSv_lt : S * v < ∑ b : B, w b * M a b := by linarith
  have hcol : colExpected M a q = (∑ b : B, w b * M a b) / S := by
    unfold colExpected
    dsimp only [q]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hcol, lt_div_iff₀ hw_sum_pos]
  linarith

/-- **Exact Finite Von Neumann Minimax Theorem (`von_neumann_minimax_equality`):**
For every finite two-player zero-sum game matrix `M : A → B → ℝ`:
`⨅ p : Simplex A, max_b E_p[M · b] = ⨆ q : Simplex B, min_a E_q[M a ·]`. -/
theorem von_neumann_minimax_equality {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (M : A → B → ℝ) :
    (⨅ p : Simplex A, maxRowPayoff M p) = (⨆ q : Simplex B, minColPayoff M q) := by
  have : Nonempty (Simplex A) := ⟨uniformSimplex A⟩
  have : Nonempty (Simplex B) := ⟨uniformSimplex B⟩
  refine le_antisymm ?_ (yao_minimax_sup_le_inf M)
  by_contra hlt
  push Not at hlt
  set v : ℝ := ((⨆ q : Simplex B, minColPayoff M q) + (⨅ p : Simplex A, maxRowPayoff M p)) / 2
  have hv_gt : (⨆ q : Simplex B, minColPayoff M q) < v := by dsimp [v]; linarith
  have hv_lt : v < (⨅ p : Simplex A, maxRowPayoff M p) := by dsimp [v]; linarith
  have hbdd_inf : BddBelow (Set.range (maxRowPayoff M)) := by
    refine ⟨minColPayoff M (uniformSimplex B), ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (yao_minimax_lower M p (uniformSimplex B)).1.trans
      (yao_minimax_lower M p (uniformSimplex B)).2
  have hbdd_sup : BddAbove (Set.range (minColPayoff M)) := by
    refine ⟨maxRowPayoff M (uniformSimplex A), ?_⟩
    rintro _ ⟨q, rfl⟩
    exact (yao_minimax_lower M (uniformSimplex A) q).1.trans
      (yao_minimax_lower M (uniformSimplex A) q).2
  have hstrict : ∀ p : Simplex A, v < maxRowPayoff M p := fun p =>
    lt_of_lt_of_le hv_lt (ciInf_le hbdd_inf p)
  obtain ⟨q, hq⟩ := hahn_banach_game_separation M v hstrict
  have hq_le : minColPayoff M q ≤ ⨆ q' : Simplex B, minColPayoff M q' := le_ciSup hbdd_sup q
  linarith

/-- **Yao's Exact Minimax Equality (`yao_minimax_exact`):** alias for `von_neumann_minimax_equality`. -/
theorem yao_minimax_exact {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (M : A → B → ℝ) :
    (⨅ p : Simplex A, maxRowPayoff M p) = (⨆ q : Simplex B, minColPayoff M q) :=
  von_neumann_minimax_equality M

private theorem continuous_finset_sup' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs fun i => f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hf a (Finset.mem_singleton_self a)
      · have heq : (fun x => (insert a t).sup' hs fun i => f i x) =
            fun x => max (f a x) (t.sup' ht fun i => f i x) := by
          funext x
          exact Finset.sup'_insert ht (fun i => f i x)
        rw [heq]
        exact (hf a (Finset.mem_insert_self a t)).max
          (ih ht fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_inf' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs fun i => f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hf a (Finset.mem_singleton_self a)
      · have heq : (fun x => (insert a t).inf' hs fun i => f i x) =
            fun x => min (f a x) (t.inf' ht fun i => f i x) := by
          funext x
          exact Finset.inf'_insert ht (fun i => f i x)
        rw [heq]
        exact (hf a (Finset.mem_insert_self a t)).min
          (ih ht fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Attaining Von Neumann Saddle Point (`von_neumann_saddle_point`):**
Every finite two-player zero-sum game admits an optimal mixed strategy pair `(p*, q*)` achieving
`maxRowPayoff M p* = payoff M p* q* = minColPayoff M q*` and the Nash saddle inequalities. -/
theorem von_neumann_saddle_point {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (M : A → B → ℝ) :
    ∃ (pStar : Simplex A) (qStar : Simplex B),
      maxRowPayoff M pStar = minColPayoff M qStar ∧
      (∀ q : Simplex B, payoff M pStar q ≤ payoff M pStar qStar) ∧
      (∀ p : Simplex A, payoff M pStar qStar ≤ payoff M p qStar) := by
  let fRow : (A → ℝ) → ℝ := fun p =>
    Finset.univ.sup' Finset.univ_nonempty fun b : B => ∑ a : A, p a * M a b
  let fCol : (B → ℝ) → ℝ := fun q =>
    Finset.univ.inf' Finset.univ_nonempty fun a : A => ∑ b : B, M a b * q b
  have hfRow_cont : Continuous fRow :=
    continuous_finset_sup' Finset.univ Finset.univ_nonempty
      (fun (b : B) (p : A → ℝ) => ∑ a : A, p a * M a b)
      fun b _ => continuous_sum_finset Finset.univ (fun (a : A) (p : A → ℝ) => p a * M a b) fun a _ =>
        (continuous_apply a).mul continuous_const
  have hfCol_cont : Continuous fCol :=
    continuous_finset_inf' Finset.univ Finset.univ_nonempty
      (fun (a : A) (q : B → ℝ) => ∑ b : B, M a b * q b)
      fun a _ => continuous_sum_finset Finset.univ (fun (b : B) (q : B → ℝ) => M a b * q b) fun b _ =>
        continuous_const.mul (continuous_apply b)
  have hAne : (simplexSet A).Nonempty := ⟨(uniformSimplex A).1, (uniformSimplex A).2⟩
  have hBne : (simplexSet B).Nonempty := ⟨(uniformSimplex B).1, (uniformSimplex B).2⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    (isCompact_simplexSet A).exists_isMinOn hAne hfRow_cont.continuousOn
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ :=
    (isCompact_simplexSet B).exists_isMaxOn hBne hfCol_cont.continuousOn
  let pStar : Simplex A := ⟨p₀, hp₀_mem⟩
  let qStar : Simplex B := ⟨q₀, hq₀_mem⟩
  have : Nonempty (Simplex A) := ⟨pStar⟩
  have : Nonempty (Simplex B) := ⟨qStar⟩
  have hinf_eq : (⨅ p : Simplex A, maxRowPayoff M p) = maxRowPayoff M pStar := by
    refine le_antisymm (ciInf_le ?_ pStar) (le_ciInf fun p => hp₀_min p.2)
    exact ⟨maxRowPayoff M pStar, by rintro _ ⟨p, rfl⟩; exact hp₀_min p.2⟩
  have hsup_eq : (⨆ q : Simplex B, minColPayoff M q) = minColPayoff M qStar := by
    refine le_antisymm (ciSup_le fun q => hq₀_max q.2) (le_ciSup ?_ qStar)
    exact ⟨minColPayoff M qStar, by rintro _ ⟨q, rfl⟩; exact hq₀_max q.2⟩
  have hval : maxRowPayoff M pStar = minColPayoff M qStar := by
    rw [← hinf_eq, ← hsup_eq, von_neumann_minimax_equality M]
  have hpay_eq : payoff M pStar qStar = minColPayoff M qStar := by
    have h1 := (yao_minimax_lower M pStar qStar).1
    have h2 := (yao_minimax_lower M pStar qStar).2
    linarith
  refine ⟨pStar, qStar, hval, fun q => ?_, fun p => ?_⟩
  · have h2 := (yao_minimax_lower M pStar q).2
    linarith
  · have h1 := (yao_minimax_lower M p qStar).1
    linarith

/-! ## Part 2: Randomized (`R_ε`) & Zero-Error Las Vegas (`R_0`) Query Complexity, `Parity` & Multi-Point `secp256k1` Floors -/

/-- Alias for `AC0Floor.DecTree n` (binary decision tree on `Cube n := Fin n → Bool`). -/
abbrev DTree (n : ℕ) := DecTree n

/-- Exact number of variable queries made by `T : DecTree n` along the root-to-leaf path of `x`. -/
def queryCount {n : ℕ} : DecTree n → Cube n → ℕ
  | .leaf _, _ => 0
  | .branch v lo hi, x => 1 + if x v then queryCount hi x else queryCount lo x

theorem queryCount_le_depth {n : ℕ} (T : DecTree n) (x : Cube n) :
    queryCount T x ≤ T.depth := by
  induction T with
  | leaf _ => simp [queryCount, DecTree.depth]
  | branch v lo hi ihl ihr =>
      simp only [queryCount, DecTree.depth]
      split_ifs <;> omega

theorem decTreeQueriedVars_card_le_queryCount {n : ℕ} (T : DecTree n) (x : Cube n) :
    (decTreeQueriedVars T x).card ≤ queryCount T x := by
  induction T with
  | leaf _ => simp [decTreeQueriedVars, queryCount]
  | branch v lo hi ihl ihr =>
      simp only [decTreeQueriedVars, queryCount]
      calc (insert v (if x v then decTreeQueriedVars hi x else decTreeQueriedVars lo x)).card
          ≤ (if x v then decTreeQueriedVars hi x else decTreeQueriedVars lo x).card + 1 :=
              Finset.card_insert_le _ _
        _ ≤ 1 + if x v then queryCount hi x else queryCount lo x := by
              split_ifs <;> omega

/-- Path invariance: if `y` agrees with `x` on every variable queried along `T`'s path on `x`,
then `T` queries the exact same variable set, takes the exact same number of steps, and outputs
the exact same leaf on `y` as on `x`. -/
theorem decTree_path_eq_of_agree_queriedVars {n : ℕ} (T : DecTree n) (x y : Cube n)
    (h : ∀ i ∈ decTreeQueriedVars T x, y i = x i) :
    decTreeQueriedVars T y = decTreeQueriedVars T x ∧
    queryCount T y = queryCount T x ∧
    T.eval y = T.eval x := by
  induction T with
  | leaf _ => simp [decTreeQueriedVars, queryCount, DecTree.eval]
  | branch v lo hi ihl ihr =>
      have hv : y v = x v := h v (by simp [decTreeQueriedVars])
      simp only [decTreeQueriedVars, queryCount, DecTree.eval, hv]
      split_ifs with hxv
      · obtain ⟨h1, h2, h3⟩ := ihr fun i hi => h i (by simp [decTreeQueriedVars, hxv, hi])
        exact ⟨by rw [h1], by rw [h2], h3⟩
      · obtain ⟨h1, h2, h3⟩ := ihl fun i hi => h i (by simp [decTreeQueriedVars, hxv, hi])
        exact ⟨by rw [h1], by rw [h2], h3⟩

/-- Concrete finite-support randomized decision tree on `Cube n`: a finite convex combination of
deterministic decision trees `trees : Fin k → DecTree n` with nonnegative weights summing to `1`. -/
structure RandDTree (n : ℕ) where
  k : ℕ
  trees : Fin k → DecTree n
  weights : Fin k → ℝ
  weights_nonneg : ∀ t : Fin k, 0 ≤ weights t
  weights_sum : ∑ t : Fin k, weights t = 1

/-- Convert the weights of a `RandDTree n` into a `Simplex (Fin R.k)`. -/
def RandDTree.toSimplex {n : ℕ} (R : RandDTree n) : Simplex (Fin R.k) :=
  ⟨R.weights, R.weights_nonneg, R.weights_sum⟩

theorem RandDTree.k_pos {n : ℕ} (R : RandDTree n) : 0 < R.k := by
  by_contra h
  have hk0 : R.k = 0 := by omega
  have hsum := R.weights_sum
  cases R with
  | mk k trees weights wn ws =>
      subst hk0
      simp at ws

/-- Expected query count of randomized decision tree `R` on input `x : Cube n`. -/
def expectedCost {n : ℕ} (R : RandDTree n) (x : Cube n) : ℝ :=
  ∑ t : Fin R.k, R.weights t * (queryCount (R.trees t) x : ℝ)

theorem expectedCost_nonneg {n : ℕ} (R : RandDTree n) (x : Cube n) :
    0 ≤ expectedCost R x :=
  Finset.sum_nonneg fun t _ => mul_nonneg (R.weights_nonneg t) (Nat.cast_nonneg _)

/-- Worst-case expected query cost `max_x E_t[queryCount (R.trees t) x]` of `R`. -/
def maxExpectedCost {n : ℕ} (R : RandDTree n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (expectedCost R)

theorem expectedCost_le_maxExpectedCost {n : ℕ} (R : RandDTree n) (x : Cube n) :
    expectedCost R x ≤ maxExpectedCost R :=
  Finset.le_sup' (expectedCost R) (Finset.mem_univ x)

theorem maxExpectedCost_nonneg {n : ℕ} (R : RandDTree n) : 0 ≤ maxExpectedCost R :=
  (expectedCost_nonneg R (fun _ => false)).trans (expectedCost_le_maxExpectedCost R _)

/-- Per-input `0/1` error indicator of deterministic tree `T` against `f` on `x`. -/
def treeErr {n : ℕ} (T : DecTree n) (f : Cube n → Bool) (x : Cube n) : ℝ :=
  if T.eval x ≠ f x then 1 else 0

theorem treeErr_nonneg {n : ℕ} (T : DecTree n) (f : Cube n → Bool) (x : Cube n) :
    0 ≤ treeErr T f x := by
  unfold treeErr; split_ifs <;> norm_num

/-- Error probability `Pr_t[(R.trees t).eval x ≠ f x]` of randomized tree `R` on input `x`. -/
def errorProb {n : ℕ} (R : RandDTree n) (f : Cube n → Bool) (x : Cube n) : ℝ :=
  ∑ t : Fin R.k, R.weights t * treeErr (R.trees t) f x

theorem errorProb_nonneg {n : ℕ} (R : RandDTree n) (f : Cube n → Bool) (x : Cube n) :
    0 ≤ errorProb R f x :=
  Finset.sum_nonneg fun t _ => mul_nonneg (R.weights_nonneg t) (treeErr_nonneg _ _ _)

/-- Worst-case error probability `max_x Pr_t[(R.trees t).eval x ≠ f x]` of `R` on `f`. -/
def maxError {n : ℕ} (R : RandDTree n) (f : Cube n → Bool) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (errorProb R f)

theorem errorProb_le_maxError {n : ℕ} (R : RandDTree n) (f : Cube n → Bool) (x : Cube n) :
    errorProb R f x ≤ maxError R f :=
  Finset.le_sup' (errorProb R f) (Finset.mem_univ x)

/-- Zero-error Las Vegas randomized decision tree: every tree in the support of `R` computes `f`
exactly on every input `x : Cube n`. -/
def IsZeroError {n : ℕ} (R : RandDTree n) (f : Cube n → Bool) : Prop :=
  ∀ t : Fin R.k, 0 < R.weights t → ∀ x : Cube n, (R.trees t).eval x = f x

theorem isZeroError_iff_maxError_eq_zero {n : ℕ} (R : RandDTree n) (f : Cube n → Bool) :
    IsZeroError R f ↔ maxError R f = 0 := by
  constructor
  · intro hz
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun x _ => ?_
      unfold errorProb
      have hzero : ∀ t : Fin R.k, R.weights t * treeErr (R.trees t) f x = 0 := by
        intro t
        rcases lt_or_eq_of_le (R.weights_nonneg t) with hpos | h0
        · simp [treeErr, hz t hpos x]
        · rw [← h0, zero_mul]
      simp [hzero]
    · exact (errorProb_nonneg R f (fun _ => false)).trans (errorProb_le_maxError R f _)
  · intro h0 t hpos x
    have hle : errorProb R f x ≤ 0 := h0 ▸ errorProb_le_maxError R f x
    have heq0 : errorProb R f x = 0 := le_antisymm hle (errorProb_nonneg R f x)
    have hterm :=
      (Finset.sum_eq_zero_iff_of_nonneg fun t' _ =>
        mul_nonneg (R.weights_nonneg t') (treeErr_nonneg _ _ _)).mp heq0 t (Finset.mem_univ t)
    rcases mul_eq_zero.mp hterm with hw0 | herr0
    · linarith
    · unfold treeErr at herr0
      by_contra hne
      simp [hne] at herr0

/-- Distributional expected query cost `E_{x ~ μ}[queryCount T x]` of deterministic tree `T`. -/
def distCost {n : ℕ} (T : DecTree n) (μ : Simplex (Cube n)) : ℝ :=
  ∑ x : Cube n, μ.1 x * (queryCount T x : ℝ)

/-- Distributional error `Pr_{x ~ μ}[T.eval x ≠ f x]` of deterministic tree `T` against `f`. -/
def distError {n : ℕ} (T : DecTree n) (f : Cube n → Bool) (μ : Simplex (Cube n)) : ℝ :=
  ∑ x : Cube n, μ.1 x * treeErr T f x

/-- **Yao Bridge for Randomized Decision Trees (`yao_randomized_query_lower`):**
For every `R : RandDTree n` and input distribution `μ : Simplex (Cube n)`, the `R`-averaged
distributional cost is bounded by `maxExpectedCost R` and the `R`-averaged distributional error
is bounded by `maxError R f` (direct instantiations of `yao_minimax_lower`). -/
theorem yao_randomized_query_lower {n : ℕ} (R : RandDTree n) (f : Cube n → Bool)
    (μ : Simplex (Cube n)) :
    (∑ t : Fin R.k, R.weights t * distCost (R.trees t) μ) ≤ maxExpectedCost R ∧
    (∑ t : Fin R.k, R.weights t * distError (R.trees t) f μ) ≤ maxError R f := by
  have : Nonempty (Fin R.k) := ⟨⟨0, R.k_pos⟩⟩
  let Mcost : Fin R.k → Cube n → ℝ := fun t x => (queryCount (R.trees t) x : ℝ)
  let Merr : Fin R.k → Cube n → ℝ := fun t x => treeErr (R.trees t) f x
  have h1 := (yao_minimax_lower Mcost R.toSimplex μ).2
  have h2 := (yao_minimax_lower Merr R.toSimplex μ).2
  rw [payoff_eq_sum_colExpected] at h1 h2
  have hcol1 : ∀ t : Fin R.k, colExpected Mcost t μ = distCost (R.trees t) μ := fun t => by
    unfold colExpected distCost Mcost
    refine Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hcol2 : ∀ t : Fin R.k, colExpected Merr t μ = distError (R.trees t) f μ := fun t => by
    unfold colExpected distError Merr
    refine Finset.sum_congr rfl fun x _ => mul_comm _ _
  simp only [RandDTree.toSimplex, hcol1, hcol2] at h1 h2
  exact ⟨h1, h2⟩

/-- **Yao Affine Cost–Error Tradeoff Lower Bound (`yao_affine_tradeoff_lower`):**
If every deterministic decision tree `T` satisfies `a - b * distError T f μ ≤ distCost T μ`
(`0 ≤ b`) on input distribution `μ`, then every randomized decision tree `R` with
`maxError R f ≤ ε` satisfies `a - b * ε ≤ maxExpectedCost R`. -/
theorem yao_affine_tradeoff_lower {n : ℕ} {f : Cube n → Bool} {μ : Simplex (Cube n)}
    {a b ε : ℝ} (hb : 0 ≤ b)
    (htrade : ∀ T : DecTree n, a - b * distError T f μ ≤ distCost T μ)
    (R : RandDTree n) (herr : maxError R f ≤ ε) :
    a - b * ε ≤ maxExpectedCost R := by
  obtain ⟨hcost, he⟩ := yao_randomized_query_lower R f μ
  have he' : (∑ t : Fin R.k, R.weights t * distError (R.trees t) f μ) ≤ ε := he.trans herr
  calc a - b * ε
      ≤ a - b * (∑ t : Fin R.k, R.weights t * distError (R.trees t) f μ) := by
          linarith [mul_le_mul_of_nonneg_left he' hb]
    _ = (∑ t : Fin R.k, R.weights t) * a -
          b * (∑ t : Fin R.k, R.weights t * distError (R.trees t) f μ) := by
          rw [R.weights_sum, one_mul]
    _ = ∑ t : Fin R.k, R.weights t * (a - b * distError (R.trees t) f μ) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
    _ ≤ ∑ t : Fin R.k, R.weights t * distCost (R.trees t) μ :=
          Finset.sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_left (htrade (R.trees t)) (R.weights_nonneg t)
    _ ≤ maxExpectedCost R := hcost

/-- **Yao Las Vegas Distributional Lower Bound (`yao_las_vegas_lower`):**
If every exact deterministic tree `T` computing `f` has `L ≤ distCost T μ`, then every
zero-error Las Vegas randomized decision tree `R` computing `f` has `L ≤ maxExpectedCost R`. -/
theorem yao_las_vegas_lower {n : ℕ} {f : Cube n → Bool} {μ : Simplex (Cube n)} {L : ℝ}
    (hdet : ∀ T : DecTree n, (∀ x : Cube n, T.eval x = f x) → L ≤ distCost T μ)
    (R : RandDTree n) (hz : IsZeroError R f) :
    L ≤ maxExpectedCost R := by
  obtain ⟨hcost, _⟩ := yao_randomized_query_lower R f μ
  calc L = (∑ t : Fin R.k, R.weights t) * L := by rw [R.weights_sum, one_mul]
    _ = ∑ t : Fin R.k, R.weights t * L := Finset.sum_mul _ _ _
    _ ≤ ∑ t : Fin R.k, R.weights t * distCost (R.trees t) μ := by
          refine Finset.sum_le_sum fun t _ => ?_
          rcases lt_or_eq_of_le (R.weights_nonneg t) with hpos | h0
          · exact mul_le_mul_of_nonneg_left (hdet (R.trees t) (hz t hpos)) (le_of_lt hpos)
          · rw [← h0, zero_mul, zero_mul]
    _ ≤ maxExpectedCost R := hcost

/-! ### Zero Randomized Speedup on `Parity n` -/

private theorem parityFn_flip_ne {n : ℕ} (i : Fin n) (x : Cube n) :
    parityFn n (flipBit i x) ≠ parityFn n x := by
  have hodd : ∀ m : ℕ, (m + 1) % 2 ≠ m % 2 := fun m => by omega
  have hpar : ∀ y : Cube n, parityFn n y = decide (hammingWeight y % 2 = 1) := by
    intro y
    unfold parityFn hammingWeight
    have hgo : ∀ (l : List (Fin n)) (acc : Bool),
        l.foldl (fun a j => xor a (y j)) acc =
          decide (((l.countP fun j => y j) + if acc then 1 else 0) % 2 = 1) := by
      intro l
      induction l with
      | nil => intro acc; cases acc <;> simp
      | cons a rest ih =>
          intro acc
          simp only [List.foldl_cons, ih, List.countP_cons]
          have hmod := Nat.mod_two_eq_zero_or_one (rest.countP fun j => y j)
          cases acc <;> cases hya : y a <;> rcases hmod with hm | hm <;>
            simp [hm, Nat.add_mod]
    rw [hgo (List.finRange n) false]
    have hcnt : ((List.finRange n).countP fun j => y j) =
        (Finset.univ.filter fun j : Fin n => y j = true).card := by
      rw [List.countP_eq_length_filter]
      have hnod : ((List.finRange n).filter fun j => y j).Nodup :=
        (List.nodup_finRange n).filter _
      rw [← List.toFinset_card_of_nodup hnod]
      congr 1; ext j; simp
    simp [hcnt]
  rw [hpar, hpar]
  have hsign := paritySign_flip i x
  unfold paritySign at hsign
  rcases Nat.even_or_odd (hammingWeight x) with he | ho
  · have hmodx : hammingWeight x % 2 = 0 := by obtain ⟨k, hk⟩ := he; omega
    rw [he.neg_one_pow] at hsign
    have hodd' : Odd (hammingWeight (flipBit i x)) := by
      rcases Nat.even_or_odd (hammingWeight (flipBit i x)) with he' | ho'
      · rw [he'.neg_one_pow] at hsign; norm_num at hsign
      · exact ho'
    have hmodfx : hammingWeight (flipBit i x) % 2 = 1 := by obtain ⟨k, hk⟩ := hodd'; omega
    rw [hmodx, hmodfx]; decide
  · have hmodx : hammingWeight x % 2 = 1 := by obtain ⟨k, hk⟩ := ho; omega
    rw [ho.neg_one_pow] at hsign
    have hev' : Even (hammingWeight (flipBit i x)) := by
      rcases Nat.even_or_odd (hammingWeight (flipBit i x)) with he' | ho'
      · exact he'
      · rw [ho'.neg_one_pow] at hsign; norm_num at hsign
    have hmodfx : hammingWeight (flipBit i x) % 2 = 0 := by obtain ⟨k, hk⟩ := hev'; omega
    rw [hmodx, hmodfx]; decide

/-- Uniform-distribution deterministic query-error tradeoff for `Parity n`:
every deterministic tree `T : DecTree n` satisfies
`n * (1 - 2 * Pr_U[T errs on Parity n]) ≤ E_U[queryCount T x]`. -/
theorem parity_uniform_tradeoff {n : ℕ} (T : DecTree n) :
    (n : ℝ) - (2 * (n : ℝ)) * distError T (parityFn n) (uniformSimplex (Cube n)) ≤
      distCost T (uniformSimplex (Cube n)) := by
  let U : Simplex (Cube n) := uniformSimplex (Cube n)
  let B : Finset (Cube n) := Finset.univ.filter fun x : Cube n => (decTreeQueriedVars T x).card < n
  let G : Finset (Cube n) := Finset.univ.filter fun x : Cube n => ¬ ((decTreeQueriedVars T x).card < n)
  let E : Finset (Cube n) := Finset.univ.filter fun x : Cube n => T.eval x ≠ parityFn n x
  let BErr : Finset (Cube n) := B.filter fun x => T.eval x ≠ parityFn n x
  let BOk : Finset (Cube n) := B.filter fun x => ¬ (T.eval x ≠ parityFn n x)
  -- Canonical minimum unqueried coordinate for any `x ∈ B`
  have hunq : ∀ x ∈ B, (Finset.univ \ decTreeQueriedVars T x).Nonempty := by
    intro x hx
    have hlt : (decTreeQueriedVars T x).card < (Finset.univ : Finset (Fin n)).card := by
      simpa using (Finset.mem_filter.mp hx).2
    exact Finset.sdiff_nonempty.mpr fun hsub =>
      not_lt_of_ge (Finset.card_le_card hsub) hlt
  -- Canonical involution `φ x := flipBit (minUnqueried T x) x` pairing `BErr` and `BOk`
  let φ : Cube n → Cube n := fun x =>
    if hx : x ∈ B then flipBit ((Finset.univ \ decTreeQueriedVars T x).min' (hunq x hx)) x else x
  have hφ_prop : ∀ x (hx : x ∈ B),
      φ x ∈ B ∧ φ (φ x) = x ∧ (T.eval (φ x) ≠ parityFn n (φ x) ↔ ¬ (T.eval x ≠ parityFn n x)) := by
    intro x hx
    set i : Fin n := (Finset.univ \ decTreeQueriedVars T x).min' (hunq x hx) with hi_def
    have hi_not : i ∉ decTreeQueriedVars T x :=
      (Finset.mem_sdiff.mp (Finset.min'_mem _ (hunq x hx))).2
    have hφx : φ x = flipBit i x := by simp [φ, hx, hi_def]
    have hagree : ∀ j ∈ decTreeQueriedVars T x, flipBit i x j = x j := by
      intro j hj
      have hji : j ≠ i := fun h => hi_not (h ▸ hj)
      exact flip_apply_ne i x j hji
    obtain ⟨hqvars, _, heval⟩ := decTree_path_eq_of_agree_queriedVars T x (flipBit i x) hagree
    have hmemB : φ x ∈ B := by
      rw [hφx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hqvars]; exact (Finset.mem_filter.mp hx).2⟩
    have hinv : φ (φ x) = x := by
      have hmin_congr : ∀ {s t : Finset (Fin n)} (hs : s.Nonempty) (ht : t.Nonempty),
          s = t → s.min' hs = t.min' ht := fun _ _ h => by subst h; rfl
      have hmin_eq : (Finset.univ \ decTreeQueriedVars T (φ x)).min' (hunq (φ x) hmemB) = i := by
        rw [hi_def]
        exact hmin_congr _ _ (by rw [hφx, hqvars])
      calc φ (φ x)
          = flipBit ((Finset.univ \ decTreeQueriedVars T (φ x)).min' (hunq (φ x) hmemB)) (φ x) := by
              change (if hx : φ x ∈ B then
                flipBit ((Finset.univ \ decTreeQueriedVars T (φ x)).min' (hunq (φ x) hx)) (φ x)
                else φ x) = _
              simp only [hmemB, ↓reduceDIte]
        _ = flipBit i (flipBit i x) := by rw [hmin_eq, hφx]
        _ = x := flip_flip i x
    have hflip_par : parityFn n (φ x) ≠ parityFn n x := by
      rw [hφx]; exact parityFn_flip_ne i x
    have hflip_err : (T.eval (φ x) ≠ parityFn n (φ x)) ↔ ¬ (T.eval x ≠ parityFn n x) := by
      rw [hφx, heval]
      cases hTe : T.eval x <;> cases hp1 : parityFn n x <;> cases hp2 : parityFn n (flipBit i x) <;>
        simp [hφx, hp1, hp2] at hflip_par ⊢
    exact ⟨hmemB, hinv, hflip_err⟩
  have hcard_eq : BOk.card = BErr.card := by
    refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
    · intro x hx
      have hxB : x ∈ B := (Finset.mem_filter.mp hx).1
      have hxOk : ¬ (T.eval x ≠ parityFn n x) := (Finset.mem_filter.mp hx).2
      obtain ⟨hB', _, hiff⟩ := hφ_prop x hxB
      exact Finset.mem_filter.mpr ⟨hB', hiff.mpr hxOk⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (hφ_prop x₁ (Finset.mem_filter.mp hx₁).1).2.1
      have h2 := (hφ_prop x₂ (Finset.mem_filter.mp hx₂).1).2.1
      calc x₁ = φ (φ x₁) := h1.symm
        _ = φ (φ x₂) := by rw [heq]
        _ = x₂ := h2
    · intro y hy
      have hyB : y ∈ B := (Finset.mem_filter.mp hy).1
      have hyErr : T.eval y ≠ parityFn n y := (Finset.mem_filter.mp hy).2
      obtain ⟨hB', hinv, hiff⟩ := hφ_prop y hyB
      refine ⟨φ y, Finset.mem_filter.mpr ⟨hB', ?_⟩, hinv⟩
      intro hcontra
      exact (hiff.mp hcontra) hyErr
  have hpart_card : ∀ (s : Finset (Cube n)) (p : Cube n → Prop) [DecidablePred p],
      (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
    intro s p _
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1
    ext x
    by_cases hx : p x <;> simp [hx]
  have hB_eq : B.card = 2 * BErr.card := by
    have hpart := hpart_card B (fun x => T.eval x ≠ parityFn n x)
    change BErr.card + BOk.card = B.card at hpart
    omega
  have hBErr_le_E : BErr.card ≤ E.card := by
    refine Finset.card_le_card fun x hx => ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
  have hBG : B.card + G.card = 2 ^ n := by
    have hpart := hpart_card (Finset.univ : Finset (Cube n)) (fun x => (decTreeQueriedVars T x).card < n)
    simpa [B, G, card_cube] using hpart
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcard_cube_real : (Fintype.card (Cube n) : ℝ) = (2 : ℝ) ^ n := by
    rw [card_cube]; norm_cast
  have herr_eq : distError T (parityFn n) U = (E.card : ℝ) / (2 : ℝ) ^ n := by
    unfold distError U treeErr
    simp only [uniformSimplex_apply, hcard_cube_real, one_div]
    rw [← Finset.mul_sum]
    have hsum : (∑ x : Cube n, if T.eval x ≠ parityFn n x then (1 : ℝ) else 0) = (E.card : ℝ) := by
      rw [← Finset.sum_filter]
      simp [E]
    rw [hsum, inv_mul_eq_div]
  have hcost_ge : (n : ℝ) * ((G.card : ℝ) / (2 : ℝ) ^ n) ≤ distCost T U := by
    unfold distCost U
    simp only [uniformSimplex_apply, hcard_cube_real, one_div]
    rw [← Finset.mul_sum, mul_div_assoc', inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt h2n_pos)
    calc (n : ℝ) * (G.card : ℝ)
        = ∑ _x ∈ G, (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ G, (queryCount T x : ℝ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hge : n ≤ (decTreeQueriedVars T x).card := not_lt.mp (Finset.mem_filter.mp hx).2
            exact_mod_cast hge.trans (decTreeQueriedVars_card_le_queryCount T x)
      _ ≤ ∑ x : Cube n, (queryCount T x : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun x => Nat.cast_nonneg _
  have hG_ge : (2 : ℝ) ^ n - 2 * (E.card : ℝ) ≤ (G.card : ℝ) := by
    have hnat : 2 ^ n ≤ G.card + 2 * E.card := by omega
    have hreal : ((2 : ℝ) ^ n) ≤ (G.card : ℝ) + 2 * (E.card : ℝ) := by exact_mod_cast hnat
    linarith
  calc (n : ℝ) - 2 * (n : ℝ) * distError T (parityFn n) U
      = (n : ℝ) * (((2 : ℝ) ^ n - 2 * (E.card : ℝ)) / (2 : ℝ) ^ n) := by
          rw [herr_eq]; field_simp [ne_of_gt h2n_pos]
    _ ≤ (n : ℝ) * ((G.card : ℝ) / (2 : ℝ) ^ n) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
          exact div_le_div_of_nonneg_right hG_ge (le_of_lt h2n_pos)
    _ ≤ distCost T U := hcost_ge

/-- **Zero Randomized Speedup on `Parity n` (`parity_randomized_query_lower`):**
For every `ε : ℝ` and every randomized decision tree `R : RandDTree n` computing `parityFn n`
with worst-case error `maxError R (parityFn n) ≤ ε`:
`(1 - 2 * ε) * n ≤ maxExpectedCost R`. -/
theorem parity_randomized_query_lower {n : ℕ} (R : RandDTree n) {ε : ℝ}
    (herr : maxError R (parityFn n) ≤ ε) :
    (1 - 2 * ε) * (n : ℝ) ≤ maxExpectedCost R := by
  have h := yao_affine_tradeoff_lower (f := parityFn n) (μ := uniformSimplex (Cube n))
    (a := (n : ℝ)) (b := 2 * (n : ℝ)) (by positivity) parity_uniform_tradeoff R herr
  linarith

/-- **Zero Las Vegas Speedup on `Parity n` (`parity_las_vegas_query_lower`):**
Every zero-error Las Vegas randomized decision tree `R : RandDTree n` computing `parityFn n`
has `n ≤ maxExpectedCost R`. -/
theorem parity_las_vegas_query_lower {n : ℕ} (R : RandDTree n)
    (hz : IsZeroError R (parityFn n)) :
    (n : ℝ) ≤ maxExpectedCost R := by
  have h := parity_randomized_query_lower R (ε := 0)
    (le_of_eq ((isZeroError_iff_maxError_eq_zero R (parityFn n)).mp hz))
  linarith

/-! ### Input-Substitution Pullback & Multi-Point `secp256k1` Summation Randomized Query Floors -/

/-- Pull back a deterministic `DecTree N` along an input-literal substitution
`σ : Fin N → InputLit m`, eliminating constant branches at zero query cost. -/
def decTreeSubstInput {N m : ℕ} (σ : Fin N → InputLit m) : DecTree N → DecTree m
  | .leaf b => .leaf b
  | .branch v lo hi =>
      match σ v with
      | .const false => decTreeSubstInput σ lo
      | .const true => decTreeSubstInput σ hi
      | .pos i => .branch i (decTreeSubstInput σ lo) (decTreeSubstInput σ hi)
      | .neg i => .branch i (decTreeSubstInput σ hi) (decTreeSubstInput σ lo)

theorem decTreeSubstInput_eval {N m : ℕ} (σ : Fin N → InputLit m) (T : DecTree N) (x : Cube m) :
    (decTreeSubstInput σ T).eval x = T.eval (fun j => (σ j).eval x) := by
  set x' : Cube N := fun j => (σ j).eval x with hx'_def
  induction T with
  | leaf b => rfl
  | branch v lo hi ihl ihr =>
      cases hσ : σ v with
      | const b =>
          have hxv : x' v = b := by simp [hx'_def, hσ, InputLit.eval]
          cases b <;> simp [decTreeSubstInput, hσ, DecTree.eval, hxv, ihl, ihr]
      | pos i =>
          have hxv : x' v = x i := by simp [hx'_def, hσ, InputLit.eval]
          simp only [decTreeSubstInput, hσ, DecTree.eval, hxv]
          cases x i <;> simp [ihl, ihr]
      | neg i =>
          have hxv : x' v = !(x i) := by simp [hx'_def, hσ, InputLit.eval]
          simp only [decTreeSubstInput, hσ, DecTree.eval, hxv]
          cases x i <;> simp [ihl, ihr]

theorem decTreeSubstInput_queryCount_le {N m : ℕ} (σ : Fin N → InputLit m)
    (T : DecTree N) (x : Cube m) :
    queryCount (decTreeSubstInput σ T) x ≤ queryCount T (fun j => (σ j).eval x) := by
  set x' : Cube N := fun j => (σ j).eval x with hx'_def
  induction T with
  | leaf _ => simp [decTreeSubstInput, queryCount]
  | branch v lo hi ihl ihr =>
      cases hσ : σ v with
      | const b =>
          have hxv : x' v = b := by simp [hx'_def, hσ, InputLit.eval]
          cases b
          · simp only [decTreeSubstInput, hσ, queryCount, hxv, Bool.false_eq_true, ↓reduceIte]
            omega
          · simp only [decTreeSubstInput, hσ, queryCount, hxv, ↓reduceIte]
            omega
      | pos i =>
          have hxv : x' v = x i := by simp [hx'_def, hσ, InputLit.eval]
          simp only [decTreeSubstInput, hσ, queryCount, hxv]
          cases x i <;> simp <;> omega
      | neg i =>
          have hxv : x' v = !(x i) := by simp [hx'_def, hσ, InputLit.eval]
          simp only [decTreeSubstInput, hσ, queryCount, hxv]
          cases x i <;> simp <;> omega

/-- Pull back a randomized decision tree `R : RandDTree N` along `σ : Fin N → InputLit m`. -/
def randDTreeSubstInput {N m : ℕ} (σ : Fin N → InputLit m) (R : RandDTree N) : RandDTree m where
  k := R.k
  trees := fun t => decTreeSubstInput σ (R.trees t)
  weights := R.weights
  weights_nonneg := R.weights_nonneg
  weights_sum := R.weights_sum

theorem randDTreeSubstInput_expectedCost_le {N m : ℕ} (σ : Fin N → InputLit m)
    (R : RandDTree N) (x : Cube m) :
    expectedCost (randDTreeSubstInput σ R) x ≤ expectedCost R (fun j => (σ j).eval x) :=
  Finset.sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (decTreeSubstInput_queryCount_le σ (R.trees t) x)) (R.weights_nonneg t)

private theorem secp256k1_iterAdd_bitToSecp_eq_parity {m : ℕ} (hm : m < Secp256k1.n) (x : Cube m) :
    decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1) = parityFn m x := by
  rw [secpIterAdd_bitToSecp]
  have hcnt_lt : ((List.finRange m).countP fun i => x i) < Secp256k1.n :=
    lt_of_le_of_lt (le_trans List.countP_le_length (by simp)) hm
  rw [secpDlog_nsmul_gen hcnt_lt]
  unfold parityFn
  have hgo : ∀ (l : List (Fin m)) (acc : Bool),
      l.foldl (fun a i => xor a (x i)) acc =
        decide (((l.countP fun i => x i) + if acc then 1 else 0) % 2 = 1) := by
    intro l
    induction l with
    | nil => intro acc; cases acc <;> simp
    | cons a rest ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.countP_cons]
        have hmod := Nat.mod_two_eq_zero_or_one (rest.countP fun i => x i)
        cases acc <;> cases hxa : x a <;> rcases hmod with hm | hm <;>
          simp [hm, Nat.add_mod]
  simpa using (hgo (List.finRange m) false).symm

/-- **Unconditional Randomized Query Floor on `m`-Point `secp256k1` Summation**
*(multi-point summation + discrete-log parity readout on `{0, G}` inputs, NOT single-point `ECDLP`)*:
For every `m < Secp256k1.n`, `ε : ℝ`, and `R : RandDTree m` computing
`x ↦ dlog_G(∑_i bitToSecp (x i)) % 2` with worst-case error `≤ ε`:
`(1 - 2 * ε) * m ≤ maxExpectedCost R` (and `m ≤ maxExpectedCost R` for Las Vegas `R_0`). -/
theorem secp256k1_iterAdd_randomized_query_lower {m : ℕ} (hm : m < Secp256k1.n)
    (R : RandDTree m) {ε : ℝ}
    (herr : maxError R
      (fun x => decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1)) ≤ ε) :
    (1 - 2 * ε) * (m : ℝ) ≤ maxExpectedCost R := by
  have hf : (fun x : Cube m =>
      decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1)) = parityFn m :=
    funext (secp256k1_iterAdd_bitToSecp_eq_parity hm)
  rw [hf] at herr
  exact parity_randomized_query_lower R herr

/-- Zero-error Las Vegas corollary for `m`-point `secp256k1` summation on `{0, G}` inputs. -/
theorem secp256k1_iterAdd_las_vegas_query_lower {m : ℕ} (hm : m < Secp256k1.n)
    (R : RandDTree m)
    (hz : IsZeroError R
      (fun x => decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1))) :
    (m : ℝ) ≤ maxExpectedCost R := by
  have hf : (fun x : Cube m =>
      decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1)) = parityFn m :=
    funext (secp256k1_iterAdd_bitToSecp_eq_parity hm)
  rw [hf] at hz
  exact parity_las_vegas_query_lower R hz

private theorem eval_compressedBitSub' {m : ℕ} (x : Cube m) :
    (fun j => (compressedBitSub m j).eval x) =
      encodeCompressedSecpTuple (fun i => bitToSecp (x i)) := by
  funext j
  unfold compressedBitSub encodeCompressedSecpTuple bitToSecp encodeCompressedSecpPoint
  dsimp only
  by_cases hx : x ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩ = true
  · simp only [hx, ↓reduceIte, Secp256k1.gen_ne_zero, secpDlog_gen]
    by_cases hbit : encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ = true
    · simp [hbit, InputLit.eval, hx]
    · have hbitf : encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ = false :=
        Bool.eq_false_iff.mpr hbit
      simp [hbitf, InputLit.eval]
  · have hxf : x ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩ = false :=
      Bool.eq_false_iff.mpr hx
    simp only [hxf, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [InputLit.eval, hxf]

/-- **Unconditional Compressed `m * 257`-Bit `secp256k1` Multi-Point Summation Randomized Query
Floor (`secp256k1_compressed_iterAdd_randomized_query_lower`):**
Every randomized decision tree `R : RandDTree (m * 257)` (`m < Secp256k1.n`) achieving error `≤ ε`
on all compressed `m`-tuples `encodeCompressedSecpTuple Ps` for `dlog_G (P₁ + ... + P_m) % 2`
satisfies `(1 - 2 * ε) * m ≤ maxExpectedCost R`. -/
theorem secp256k1_compressed_iterAdd_randomized_query_lower {m : ℕ} (hm : m < Secp256k1.n)
    (R : RandDTree (m * 257)) {ε : ℝ}
    (herr : ∀ Ps : Fin m → Secp256k1.Subgroup,
      (∑ t : Fin R.k, R.weights t *
        if (R.trees t).eval (encodeCompressedSecpTuple Ps) ≠
            decide (secpDlog (secpIterAdd m Ps) % 2 = 1)
        then 1 else 0) ≤ ε) :
    (1 - 2 * ε) * (m : ℝ) ≤ maxExpectedCost R := by
  let R' : RandDTree m := randDTreeSubstInput (compressedBitSub m) R
  have herr' : maxError R' (parityFn m) ≤ ε := by
    refine Finset.sup'_le _ _ fun x _ => ?_
    have hspec := herr (fun i => bitToSecp (x i))
    have heq : errorProb R' (parityFn m) x =
        ∑ t : Fin R.k, R.weights t *
          if (R.trees t).eval (encodeCompressedSecpTuple (fun i => bitToSecp (x i))) ≠
              decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1)
          then 1 else 0 := by
      unfold errorProb R' randDTreeSubstInput treeErr
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [decTreeSubstInput_eval, eval_compressedBitSub',
        secp256k1_iterAdd_bitToSecp_eq_parity hm x]
    rw [heq]
    exact hspec
  have hlb := parity_randomized_query_lower R' herr'
  have hcost_le : maxExpectedCost R' ≤ maxExpectedCost R := by
    refine Finset.sup'_le _ _ fun x _ => ?_
    exact (randDTreeSubstInput_expectedCost_le (compressedBitSub m) R x).trans
      (expectedCost_le_maxExpectedCost R _)
  exact hlb.trans hcost_le

/-- Zero-error Las Vegas corollary for compressed `m * 257`-bit `secp256k1` multi-point summation:
`m ≤ maxExpectedCost R`. -/
theorem secp256k1_compressed_iterAdd_las_vegas_query_lower {m : ℕ} (hm : m < Secp256k1.n)
    (R : RandDTree (m * 257))
    (hz : ∀ t : Fin R.k, 0 < R.weights t → ∀ Ps : Fin m → Secp256k1.Subgroup,
      (R.trees t).eval (encodeCompressedSecpTuple Ps) =
        decide (secpDlog (secpIterAdd m Ps) % 2 = 1)) :
    (m : ℝ) ≤ maxExpectedCost R := by
  have h := secp256k1_compressed_iterAdd_randomized_query_lower hm R (ε := 0) fun Ps => by
    have hzero : ∀ t : Fin R.k, R.weights t *
        (if (R.trees t).eval (encodeCompressedSecpTuple Ps) ≠
            decide (secpDlog (secpIterAdd m Ps) % 2 = 1) then (1 : ℝ) else 0) = 0 := by
      intro t
      rcases lt_or_eq_of_le (R.weights_nonneg t) with hpos | h0
      · simp [hz t hpos Ps]
      · rw [← h0, zero_mul]
    have heq : (∑ t : Fin R.k, R.weights t *
        if (R.trees t).eval (encodeCompressedSecpTuple Ps) ≠
            decide (secpDlog (secpIterAdd m Ps) % 2 = 1) then (1 : ℝ) else 0) = 0 := by
      calc (∑ t : Fin R.k, R.weights t *
              if (R.trees t).eval (encodeCompressedSecpTuple Ps) ≠
                  decide (secpDlog (secpIterAdd m Ps) % 2 = 1) then (1 : ℝ) else 0)
          = ∑ _t : Fin R.k, (0 : ℝ) := Finset.sum_congr rfl fun t _ => hzero t
        _ = 0 := by simp
    exact le_of_eq heq
  linarith

/-! ## Part 3: Saks–Wigderson (1986) `((1 + √33) / 4)^h` (`≈ N^{0.7537}`) Las Vegas `R_0` Lower Bound on Balanced Binary `NAND` Trees -/

/-- Left half of a `2 ^ (h + 1)`-bit Boolean input vector. -/
def leftHalf {h : ℕ} (x : Cube (2 ^ (h + 1))) : Cube (2 ^ h) :=
  fun i => x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_succ h))⟩

/-- Right half of a `2 ^ (h + 1)`-bit Boolean input vector. -/
def rightHalf {h : ℕ} (x : Cube (2 ^ (h + 1))) : Cube (2 ^ h) :=
  fun i => x ⟨2 ^ h + i.val, by
    have hi := i.isLt
    have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ, mul_two]
    omega⟩

/-- Balanced binary `NAND` tree of height `h` on `2 ^ h` Boolean leaves. -/
def nandTree : (h : ℕ) → Cube (2 ^ h) → Bool
  | 0, x => x ⟨0, by decide⟩
  | h + 1, x => !(nandTree h (leftHalf x) && nandTree h (rightHalf x))

/-- Bottom-layer pair index `j ↦ ⌊j / 2⌋` mapping `Fin (2 ^ (h + 1))` to `Fin (2 ^ h)`. -/
def pairIdx {h : ℕ} (j : Fin (2 ^ (h + 1))) : Fin (2 ^ h) :=
  ⟨j.val / 2, by
    have hpow : 2 ^ (h + 1) = 2 ^ h * 2 := pow_succ 2 h
    have hj := j.isLt
    omega⟩

/-- Apply `2 ^ h` disjoint bottom-layer `NAND` gates to consecutive leaf pairs `(2k, 2k+1)`. -/
def bottomNand {h : ℕ} (x : Cube (2 ^ (h + 1))) : Cube (2 ^ h) :=
  fun k =>
    !(x ⟨2 * k.val, by have hpow := pow_succ 2 h; have hk := k.isLt; omega⟩ &&
      x ⟨2 * k.val + 1, by have hpow := pow_succ 2 h; have hk := k.isLt; omega⟩)

/-- Bottom-layer decomposition: evaluating `nandTree (h + 1)` equals evaluating `nandTree h`
after applying `2 ^ h` disjoint bottom-layer `NAND` gates to consecutive pairs `(2k, 2k+1)`. -/
theorem nandTree_bottom_layer : ∀ (h : ℕ) (x : Cube (2 ^ (h + 1))),
    nandTree (h + 1) x = nandTree h (bottomNand x)
  | 0, x => by
      simp [nandTree, leftHalf, rightHalf, bottomNand]
  | h + 1, x => by
      conv_lhs => unfold nandTree
      rw [nandTree_bottom_layer h (leftHalf x), nandTree_bottom_layer h (rightHalf x)]
      have hL : bottomNand (leftHalf x) = leftHalf (bottomNand x) := by
        funext k
        simp [bottomNand, leftHalf]
      have hR : bottomNand (rightHalf x) = rightHalf (bottomNand x) := by
        funext k
        simp only [bottomNand, rightHalf]
        have h1 : 2 ^ (h + 1) + 2 * k.val = 2 * (2 ^ h + k.val) := by
          have hpow := pow_succ 2 h; omega
        have h2 : 2 ^ (h + 1) + (2 * k.val + 1) = 2 * (2 ^ h + k.val) + 1 := by
          have hpow := pow_succ 2 h; omega
        congr 2
        · congr 1; exact Fin.ext h1
        · congr 1; exact Fin.ext h2
      rw [hL, hR]
      rfl

/-- Saks–Wigderson stochastic bottom-layer lifting: given coin vector `r : Cube (2 ^ h)` and
target `y : Cube (2 ^ h)`, assigns pair `(2k, 2k+1)` to `(1, 1)` when `y k = false`, and to
`(0, 1)` or `(1, 0)` (chosen by `r k`) when `y k = true`. -/
def liftInput {h : ℕ} (r y : Cube (2 ^ h)) : Cube (2 ^ (h + 1)) :=
  fun j =>
    let k : Fin (2 ^ h) := pairIdx j
    let side : Bool := decide (j.val % 2 = 1)
    if side = r k then !(y k) else true

theorem nandTree_liftInput {h : ℕ} (r y : Cube (2 ^ h)) :
    nandTree (h + 1) (liftInput r y) = nandTree h y := by
  rw [nandTree_bottom_layer]
  congr 1
  funext k
  unfold bottomNand liftInput
  have hk0 : pairIdx (⟨2 * k.val, by have hpow := pow_succ 2 h; have := k.isLt; omega⟩ : Fin (2 ^ (h + 1))) = k :=
    Fin.ext (by simp [pairIdx])
  have hk1 : pairIdx (⟨2 * k.val + 1, by have hpow := pow_succ 2 h; have := k.isLt; omega⟩ : Fin (2 ^ (h + 1))) = k :=
    Fin.ext (by simp [pairIdx]; omega)
  have hmod0 : (2 * k.val) % 2 = 0 := by omega
  have hmod1 : (2 * k.val + 1) % 2 = 1 := by omega
  simp only [hk0, hk1, hmod0, hmod1]
  cases r k <;> cases y k <;> rfl

/-! ### Generalized Leaf Costs, Irredundant Pruning, and Bottom-Layer Tree Collapse -/

/-- Generalized leaf-query cost `genCost c₀ c₁ T x`: querying a variable whose value in `x` is
`false` costs `c₀`, and querying a variable whose value in `x` is `true` costs `c₁`. -/
def genCost {n : ℕ} (c₀ c₁ : ℝ) : DecTree n → Cube n → ℝ
  | .leaf _, _ => 0
  | .branch v lo hi, x =>
      if x v then c₁ + genCost c₀ c₁ hi x else c₀ + genCost c₀ c₁ lo x

theorem genCost_one_one {n : ℕ} (T : DecTree n) (x : Cube n) :
    genCost 1 1 T x = (queryCount T x : ℝ) := by
  induction T with
  | leaf _ => simp [genCost, queryCount]
  | branch v lo hi ihl ihr =>
      simp only [genCost, queryCount]
      cases hxv : x v <;> simp [ihl, ihr]

/-- Generalized cost restricted to queries satisfying predicate `P : Fin n → Prop`. -/
def genCostAt {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (c₀ c₁ : ℝ) :
    DecTree n → Cube n → ℝ
  | .leaf _, _ => 0
  | .branch v lo hi, x =>
      (if P v then (if x v then c₁ else c₀) else 0) +
      if x v then genCostAt P c₀ c₁ hi x else genCostAt P c₀ c₁ lo x

theorem genCostAt_nonneg {n : ℕ} (P : Fin n → Prop) [DecidablePred P] {c₀ c₁ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (T : DecTree n) (x : Cube n) :
    0 ≤ genCostAt P c₀ c₁ T x := by
  induction T with
  | leaf _ => simp [genCostAt]
  | branch v lo hi ihl ihr =>
      unfold genCostAt
      refine add_nonneg ?_ ?_
      · split_ifs <;> first | exact hc₁ | exact hc₀ | exact le_rfl
      · split_ifs <;> first | exact ihr | exact ihl

private theorem genCost_eq_sum_pairs {h : ℕ} (c₀ c₁ : ℝ)
    (T : DecTree (2 ^ (h + 1))) (x : Cube (2 ^ (h + 1))) :
    genCost c₀ c₁ T x =
      ∑ k : Fin (2 ^ h), genCostAt (fun j : Fin (2 ^ (h + 1)) => j.val / 2 = k.val) c₀ c₁ T x := by
  induction T with
  | leaf _ => simp [genCost, genCostAt]
  | branch v lo hi ihl ihr =>
      simp only [genCost, genCostAt, Finset.sum_add_distrib]
      have hhead : (∑ k : Fin (2 ^ h),
          if v.val / 2 = k.val then (if x v then c₁ else c₀) else 0) =
          if x v then c₁ else c₀ := by
        have hcond : ∀ k : Fin (2 ^ h), (v.val / 2 = k.val) ↔ k = pairIdx v := fun k => by
          constructor
          · intro h'; exact Fin.ext h'.symm
          · intro h'; subst h'; rfl
        simp only [hcond]
        simp
      rw [hhead]
      cases hxv : x v <;> simp [ihl, ihr]

private theorem genCost_eq_sum_coords {n : ℕ} (c₀ c₁ : ℝ) (T : DecTree n) (x : Cube n) :
    genCost c₀ c₁ T x = ∑ k : Fin n, genCostAt (fun k' : Fin n => k' = k) c₀ c₁ T x := by
  induction T with
  | leaf _ => simp [genCost, genCostAt]
  | branch v lo hi ihl ihr =>
      simp only [genCost, genCostAt, Finset.sum_add_distrib]
      have hhead : (∑ k : Fin n, if v = k then (if x v then c₁ else c₀) else 0) =
          if x v then c₁ else c₀ := by
        have hcond : ∀ k : Fin n, (v = k) ↔ (k = v) := fun _ => eq_comm
        simp only [hcond]
        simp
      rw [hhead]
      cases hxv : x v <;> simp [ihl, ihr]

/-- Set of all variables appearing anywhere in a `DecTree n`. -/
def decTreeVars {n : ℕ} : DecTree n → Finset (Fin n)
  | .leaf _ => ∅
  | .branch v lo hi => insert v (decTreeVars lo ∪ decTreeVars hi)

/-- A `DecTree n` is irredundant if no variable is queried twice along any root-to-leaf path. -/
def IsIrredundant {n : ℕ} : DecTree n → Prop
  | .leaf _ => True
  | .branch v lo hi =>
      v ∉ decTreeVars lo ∧ v ∉ decTreeVars hi ∧ IsIrredundant lo ∧ IsIrredundant hi

/-- Prune redundant repeated queries along every path, maintaining partial assignment `ρ`. -/
def pruneTreeAux {n : ℕ} (ρ : Fin n → Option Bool) : DecTree n → DecTree n
  | .leaf b => .leaf b
  | .branch v lo hi =>
      match ρ v with
      | some false => pruneTreeAux ρ lo
      | some true => pruneTreeAux ρ hi
      | none =>
          .branch v
            (pruneTreeAux (Function.update ρ v (some false)) lo)
            (pruneTreeAux (Function.update ρ v (some true)) hi)

/-- Prune a decision tree into an equivalent irredundant tree with no greater generalized cost. -/
def pruneTree {n : ℕ} (T : DecTree n) : DecTree n :=
  pruneTreeAux (fun _ => none) T

private theorem pruneTreeAux_vars_disjoint {n : ℕ} (T : DecTree n) (ρ : Fin n → Option Bool)
    (v : Fin n) (hv : (ρ v).isSome) :
    v ∉ decTreeVars (pruneTreeAux ρ T) := by
  induction T generalizing ρ with
  | leaf _ => simp [pruneTreeAux, decTreeVars]
  | branch w lo hi ihl ihr =>
      simp only [pruneTreeAux]
      cases hρw : ρ w with
      | some b =>
          cases b
          · exact ihl ρ hv
          · exact ihr ρ hv
      | none =>
          have hvw : v ≠ w := by
            intro heq; subst heq; simp [hρw] at hv
          simp only [decTreeVars, Finset.mem_insert, Finset.mem_union, not_or]
          refine ⟨hvw, ?_, ?_⟩
          · exact ihl _ (by simp [Function.update, hvw, hv])
          · exact ihr _ (by simp [Function.update, hvw, hv])

private theorem pruneTreeAux_isIrredundant {n : ℕ} (T : DecTree n) (ρ : Fin n → Option Bool) :
    IsIrredundant (pruneTreeAux ρ T) := by
  induction T generalizing ρ with
  | leaf _ => trivial
  | branch w lo hi ihl ihr =>
      simp only [pruneTreeAux]
      cases hρw : ρ w with
      | some b =>
          cases b
          · exact ihl ρ
          · exact ihr ρ
      | none =>
          refine ⟨?_, ?_, ihl _, ihr _⟩
          · exact pruneTreeAux_vars_disjoint lo _ w (by simp)
          · exact pruneTreeAux_vars_disjoint hi _ w (by simp)

theorem pruneTree_isIrredundant {n : ℕ} (T : DecTree n) : IsIrredundant (pruneTree T) :=
  pruneTreeAux_isIrredundant T (fun _ => none)

private theorem pruneTreeAux_eval_and_cost {n : ℕ} {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (T : DecTree n) (x : Cube n) (ρ : Fin n → Option Bool)
    (hρ : ∀ i b, ρ i = some b → x i = b) :
    (pruneTreeAux ρ T).eval x = T.eval x ∧
    genCost c₀ c₁ (pruneTreeAux ρ T) x ≤ genCost c₀ c₁ T x := by
  induction T generalizing ρ with
  | leaf b => simp [pruneTreeAux, DecTree.eval, genCost]
  | branch v lo hi ihl ihr =>
      simp only [pruneTreeAux, DecTree.eval, genCost]
      cases hρv : ρ v with
      | some b =>
          have hxv : x v = b := hρ v b hρv
          cases b
          · simp only [hxv, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨he, hc⟩ := ihl ρ hρ
            exact ⟨he, by linarith⟩
          · simp only [hxv, ↓reduceIte]
            obtain ⟨he, hc⟩ := ihr ρ hρ
            exact ⟨he, by linarith⟩
      | none =>
          simp only [DecTree.eval, genCost]
          cases hxv : x v
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hρ' : ∀ i b, Function.update ρ v (some false) i = some b → x i = b := by
              intro i b hib
              by_cases hiv : i = v
              · subst hiv; simp at hib; subst hib; exact hxv
              · rw [Function.update_of_ne hiv] at hib; exact hρ i b hib
            obtain ⟨he, hc⟩ := ihl _ hρ'
            exact ⟨he, by linarith⟩
          · simp only [↓reduceIte]
            have hρ' : ∀ i b, Function.update ρ v (some true) i = some b → x i = b := by
              intro i b hib
              by_cases hiv : i = v
              · subst hiv; simp at hib; subst hib; exact hxv
              · rw [Function.update_of_ne hiv] at hib; exact hρ i b hib
            obtain ⟨he, hc⟩ := ihr _ hρ'
            exact ⟨he, by linarith⟩

theorem pruneTree_eval {n : ℕ} (T : DecTree n) (x : Cube n) :
    (pruneTree T).eval x = T.eval x :=
  (pruneTreeAux_eval_and_cost (c₀ := 0) (c₁ := 0) le_rfl le_rfl T x (fun _ => none)
    (fun _ _ h => by simp at h)).1

theorem pruneTree_genCost_le {n : ℕ} {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (T : DecTree n) (x : Cube n) :
    genCost c₀ c₁ (pruneTree T) x ≤ genCost c₀ c₁ T x :=
  (pruneTreeAux_eval_and_cost hc₀ hc₁ T x (fun _ => none) (fun _ _ h => by simp at h)).2

private theorem queryCount_eq_of_not_mem_vars {n : ℕ} (T : DecTree n) (x y : Cube n)
    (h : ∀ v ∈ decTreeVars T, y v = x v) :
    queryCount T y = queryCount T x := by
  induction T with
  | leaf _ => rfl
  | branch v lo hi ihl ihr =>
      have hv : y v = x v := h v (by simp [decTreeVars])
      simp only [queryCount, hv]
      split_ifs
      · rw [ihr fun w hw => h w (by simp [decTreeVars, hw])]
      · rw [ihl fun w hw => h w (by simp [decTreeVars, hw])]

/-- For every irredundant `DecTree n`, its worst-case `queryCount` over `Cube n` equals `T.depth`. -/
theorem irredundant_depth_eq_max_queryCount {n : ℕ} (T : DecTree n) (hirr : IsIrredundant T) :
    T.depth = Finset.univ.sup' Finset.univ_nonempty (queryCount T) := by
  have hle : Finset.univ.sup' Finset.univ_nonempty (queryCount T) ≤ T.depth :=
    Finset.sup'_le _ _ fun x _ => queryCount_le_depth T x
  have hex : ∀ (T : DecTree n), IsIrredundant T → ∃ x : Cube n, queryCount T x = T.depth := by
    intro T' hirr'
    induction T' with
    | leaf _ => exact ⟨fun _ => false, rfl⟩
    | branch v lo hi ihl ihr =>
        obtain ⟨hv_lo, hv_hi, hirr_lo, hirr_hi⟩ := hirr'
        obtain ⟨xlo, hxlo⟩ := ihl hirr_lo
        obtain ⟨xhi, hxhi⟩ := ihr hirr_hi
        by_cases hcmp : hi.depth ≤ lo.depth
        · refine ⟨Function.update xlo v false, ?_⟩
          have hq : queryCount lo (Function.update xlo v false) = queryCount lo xlo :=
            queryCount_eq_of_not_mem_vars lo xlo _ fun w hw =>
              Function.update_of_ne (fun h => hv_lo (by rwa [← h])) _ _
          simp only [queryCount, DecTree.depth, Function.update_self, Bool.false_eq_true, ↓reduceIte,
            hq, hxlo]
          omega
        · refine ⟨Function.update xhi v true, ?_⟩
          have hq : queryCount hi (Function.update xhi v true) = queryCount hi xhi :=
            queryCount_eq_of_not_mem_vars hi xhi _ fun w hw =>
              Function.update_of_ne (fun h => hv_hi (by rwa [← h])) _ _
          simp only [queryCount, DecTree.depth, Function.update_self, ↓reduceIte, hq, hxhi]
          omega
  obtain ⟨x, hx⟩ := hex T hirr
  exact le_antisymm (hx ▸ Finset.le_sup' (queryCount T) (Finset.mem_univ x)) hle

/-- Collapse a `DecTree (2 ^ (h + 1))` along coin vector `r : Cube (2 ^ h)` into a
`DecTree (2 ^ h)`: dummy (`side ≠ r k`) queries are bypassed as `true`, while active
(`side = r k`) queries branch on `y k` (with swapped children because `liftInput r y j = !(y k)`). -/
def collapseTree {h : ℕ} (r : Cube (2 ^ h)) : DecTree (2 ^ (h + 1)) → DecTree (2 ^ h)
  | .leaf b => .leaf b
  | .branch j lo hi =>
      let k : Fin (2 ^ h) := pairIdx j
      let side : Bool := decide (j.val % 2 = 1)
      if side = r k then
        .branch k (collapseTree r hi) (collapseTree r lo)
      else
        collapseTree r hi

theorem collapseTree_eval {h : ℕ} (r : Cube (2 ^ h)) (T : DecTree (2 ^ (h + 1)))
    (y : Cube (2 ^ h)) :
    (collapseTree r T).eval y = T.eval (liftInput r y) := by
  induction T with
  | leaf b => rfl
  | branch j lo hi ihl ihr =>
      simp only [collapseTree, DecTree.eval, liftInput]
      by_cases hs : decide (j.val % 2 = 1) = r (pairIdx j)
      · simp only [hs, ↓reduceIte, DecTree.eval]
        cases hyk : y (pairIdx j) <;> simp [ihl, ihr]
      · simp only [hs, ↓reduceIte, ihr]

/-- Indicator of whether variable `v` is queried along `T`'s execution path on `x`. -/
private def visitsVar {n : ℕ} (v : Fin n) : DecTree n → Cube n → Bool
  | .leaf _, _ => false
  | .branch w lo hi, x =>
      if w = v then true else if x w then visitsVar v hi x else visitsVar v lo x

private theorem genCostAt_zero_of_disjoint_vars {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (c₀ c₁ : ℝ) (T : DecTree n) (x : Cube n)
    (hdisj : ∀ v ∈ decTreeVars T, ¬ P v) :
    genCostAt P c₀ c₁ T x = 0 := by
  induction T with
  | leaf _ => simp [genCostAt]
  | branch w lo hi ihl ihr =>
      have hw : ¬ P w := hdisj w (by simp [decTreeVars])
      have hlo : ∀ v ∈ decTreeVars lo, ¬ P v :=
        fun v hv => hdisj v (by simp [decTreeVars, hv])
      have hhi : ∀ v ∈ decTreeVars hi, ¬ P v :=
        fun v hv => hdisj v (by simp [decTreeVars, hv])
      simp only [genCostAt, hw, ↓reduceIte, zero_add]
      split_ifs
      · exact ihr hhi
      · exact ihl hlo

private theorem collapse_coordCost_zero_of_no_active {h : ℕ} (k : Fin (2 ^ h))
    (r : Cube (2 ^ h)) (c₀' c₁' : ℝ) (T : DecTree (2 ^ (h + 1))) (y : Cube (2 ^ h))
    (hno : ∀ j ∈ decTreeVars T, j.val / 2 = k.val → decide (j.val % 2 = 1) ≠ r k) :
    genCostAt (fun k' => k' = k) c₀' c₁' (collapseTree r T) y = 0 := by
  induction T with
  | leaf _ => simp [collapseTree, genCostAt]
  | branch j lo hi ihl ihr =>
      have hlo : ∀ j' ∈ decTreeVars lo, j'.val / 2 = k.val → decide (j'.val % 2 = 1) ≠ r k :=
        fun j' hj' => hno j' (by simp [decTreeVars, hj'])
      have hhi : ∀ j' ∈ decTreeVars hi, j'.val / 2 = k.val → decide (j'.val % 2 = 1) ≠ r k :=
        fun j' hj' => hno j' (by simp [decTreeVars, hj'])
      simp only [collapseTree]
      by_cases hs : decide (j.val % 2 = 1) = r (pairIdx j)
      · simp only [hs, ↓reduceIte, genCostAt]
        have hne : pairIdx j ≠ k := by
          intro heq
          have hdiv : j.val / 2 = k.val := congrArg Fin.val heq
          have hbad := hno j (by simp [decTreeVars]) hdiv
          rw [heq] at hs
          exact hbad hs
        simp only [hne, ↓reduceIte, zero_add]
        split_ifs
        · exact ihl hlo
        · exact ihr hhi
      · simp only [hs, ↓reduceIte]
        exact ihr hhi

private theorem pair_single_var_costs {h : ℕ} (k : Fin (2 ^ h))
    (jAct jOth : Fin (2 ^ (h + 1)))
    (hAct_div : jAct.val / 2 = k.val)
    (hpair_cases : ∀ j : Fin (2 ^ (h + 1)), j.val / 2 = k.val → j = jAct ∨ j = jOth)
    (r : Cube (2 ^ h)) (hAct_side : decide (jAct.val % 2 = 1) = r k)
    (c₀ c₁ c₀' c₁' : ℝ) (T : DecTree (2 ^ (h + 1))) (y : Cube (2 ^ h))
    (hirr : IsIrredundant T) (hnoOth : jOth ∉ decTreeVars T) :
    genCostAt (fun j => j.val / 2 = k.val) c₀ c₁ T (liftInput r y) =
      (if visitsVar jAct T (liftInput r y) then 1 else 0) * (if y k then c₀ else c₁) ∧
    genCostAt (fun k' => k' = k) c₀' c₁' (collapseTree r T) y =
      (if visitsVar jAct T (liftInput r y) then 1 else 0) * (if y k then c₁' else c₀') := by
  induction T with
  | leaf _ => simp [genCostAt, collapseTree, visitsVar]
  | branch j lo hi ihl ihr =>
      obtain ⟨hj_lo, hj_hi, hirr_lo, hirr_hi⟩ := hirr
      have hnoOth_ne : j ≠ jOth := fun h => hnoOth (by simp [decTreeVars, h])
      have hnoOth_lo : jOth ∉ decTreeVars lo := fun h => hnoOth (by simp [decTreeVars, h])
      have hnoOth_hi : jOth ∉ decTreeVars hi := fun h => hnoOth (by simp [decTreeVars, h])
      by_cases hjAct : j = jAct
      · rcases hjAct with rfl
        have hdisj_lo : ∀ j' ∈ decTreeVars lo, ¬ (j'.val / 2 = k.val) := by
          intro j' hj' hdiv
          rcases hpair_cases j' hdiv with rfl | rfl
          · exact hj_lo hj'
          · exact hnoOth_lo hj'
        have hdisj_hi : ∀ j' ∈ decTreeVars hi, ¬ (j'.val / 2 = k.val) := by
          intro j' hj' hdiv
          rcases hpair_cases j' hdiv with rfl | rfl
          · exact hj_hi hj'
          · exact hnoOth_hi hj'
        have hk_eq : pairIdx j = k := Fin.ext hAct_div
        have hlift : liftInput r y j = !(y k) := by
          simp [liftInput, hk_eq, hAct_side]
        have hpair_lo := genCostAt_zero_of_disjoint_vars (fun j' => j'.val / 2 = k.val) c₀ c₁ lo (liftInput r y) hdisj_lo
        have hpair_hi := genCostAt_zero_of_disjoint_vars (fun j' => j'.val / 2 = k.val) c₀ c₁ hi (liftInput r y) hdisj_hi
        have hcol_lo := collapse_coordCost_zero_of_no_active k r c₀' c₁' lo y
          fun j' hj' hdiv => absurd hdiv (hdisj_lo j' hj')
        have hcol_hi := collapse_coordCost_zero_of_no_active k r c₀' c₁' hi y
          fun j' hj' hdiv => absurd hdiv (hdisj_hi j' hj')
        constructor
        · simp only [genCostAt, visitsVar, ↓reduceIte, one_mul, hAct_div, hlift, hpair_lo, hpair_hi]
          cases y k <;> simp
        · simp only [collapseTree, visitsVar, ↓reduceIte, one_mul, hk_eq, hAct_side, genCostAt,
            hcol_lo, hcol_hi]
          cases y k <;> simp
      · have hdiv_ne : j.val / 2 ≠ k.val := fun hdiv => by
          rcases hpair_cases j hdiv with h1 | h2
          · exact hjAct h1
          · exact hnoOth_ne h2
        obtain ⟨hlo1, hlo2⟩ := ihl hirr_lo hnoOth_lo
        obtain ⟨hhi1, hhi2⟩ := ihr hirr_hi hnoOth_hi
        constructor
        · simp only [genCostAt, hdiv_ne, ↓reduceIte, zero_add, visitsVar, hjAct]
          cases liftInput r y j <;> simp [hhi1, hlo1]
        · simp only [collapseTree, visitsVar, hjAct, ↓reduceIte]
          have hkj_ne : pairIdx j ≠ k := fun h => hdiv_ne (congrArg Fin.val h)
          by_cases hs : decide (j.val % 2 = 1) = r (pairIdx j)
          · have hlift : liftInput r y j = !(y (pairIdx j)) := by simp [liftInput, hs]
            simp only [hs, ↓reduceIte, genCostAt, hkj_ne, zero_add, hlift]
            cases hyk : y (pairIdx j) <;> simp [hlo2, hhi2]
          · have hlift : liftInput r y j = true := by simp [liftInput, hs]
            simp only [hs, ↓reduceIte, hlift, hhi2]

private theorem pair_dummy_var_cost {h : ℕ} (k : Fin (2 ^ h))
    (jDum jOth : Fin (2 ^ (h + 1)))
    (hDum_div : jDum.val / 2 = k.val)
    (hpair_cases : ∀ j : Fin (2 ^ (h + 1)), j.val / 2 = k.val → j = jDum ∨ j = jOth)
    (r : Cube (2 ^ h)) (hDum_side : decide (jDum.val % 2 = 1) ≠ r k)
    (c₀ c₁ : ℝ) (T : DecTree (2 ^ (h + 1))) (y : Cube (2 ^ h))
    (hirr : IsIrredundant T) (hnoOth : jOth ∉ decTreeVars T) :
    genCostAt (fun j => j.val / 2 = k.val) c₀ c₁ T (liftInput r y) =
      (if visitsVar jDum T (liftInput r y) then 1 else 0) * c₁ := by
  induction T with
  | leaf _ => simp [genCostAt, visitsVar]
  | branch j lo hi ihl ihr =>
      obtain ⟨hj_lo, hj_hi, hirr_lo, hirr_hi⟩ := hirr
      have hnoOth_ne : j ≠ jOth := fun h => hnoOth (by simp [decTreeVars, h])
      have hnoOth_lo : jOth ∉ decTreeVars lo := fun h => hnoOth (by simp [decTreeVars, h])
      have hnoOth_hi : jOth ∉ decTreeVars hi := fun h => hnoOth (by simp [decTreeVars, h])
      by_cases hjDum : j = jDum
      · rcases hjDum with rfl
        have hdisj_hi : ∀ j' ∈ decTreeVars hi, ¬ (j'.val / 2 = k.val) := by
          intro j' hj' hdiv
          rcases hpair_cases j' hdiv with rfl | rfl
          · exact hj_hi hj'
          · exact hnoOth_hi hj'
        have hk_eq : pairIdx j = k := Fin.ext hDum_div
        have hlift : liftInput r y j = true := by simp [liftInput, hk_eq, hDum_side]
        have hpair_hi := genCostAt_zero_of_disjoint_vars (fun j' => j'.val / 2 = k.val) c₀ c₁ hi (liftInput r y) hdisj_hi
        simp [genCostAt, visitsVar, hDum_div, hlift, hpair_hi]
      · have hdiv_ne : j.val / 2 ≠ k.val := fun hdiv => by
          rcases hpair_cases j hdiv with h1 | h2
          · exact hjDum h1
          · exact hnoOth_ne h2
        simp only [genCostAt, hdiv_ne, ↓reduceIte, zero_add, visitsVar, hjDum]
        cases liftInput r y j
        · simp [ihl hirr_lo hnoOth_lo]
        · simp [ihr hirr_hi hnoOth_hi]

/-- **Core Saks–Wigderson Per-Pair Generalized-Cost Inequality (`pairCost_collapse_le`):**
For every irredundant `T : DecTree (2 ^ (h + 1))`, `0 ≤ c₀`, `0 ≤ c₁`, fixed bottom gate
`k : Fin (2 ^ h)`, fixed other coins `r`, and fixed target `y`, averaging over the single coin
`r k ∈ {false, true}` transfers `(c₀, c₁)` into `(2 * c₁, c₀ + c₁ / 2)`. -/
private theorem pairCost_collapse_le {h : ℕ} {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (k : Fin (2 ^ h)) (r y : Cube (2 ^ h)) (T : DecTree (2 ^ (h + 1))) (hirr : IsIrredundant T) :
    let r₀ := Function.update r k false
    let r₁ := Function.update r k true
    genCostAt (fun k' => k' = k) (2 * c₁) (c₀ + c₁ / 2) (collapseTree r₀ T) y +
    genCostAt (fun k' => k' = k) (2 * c₁) (c₀ + c₁ / 2) (collapseTree r₁ T) y ≤
    genCostAt (fun j => j.val / 2 = k.val) c₀ c₁ T (liftInput r₀ y) +
    genCostAt (fun j => j.val / 2 = k.val) c₀ c₁ T (liftInput r₁ y) := by
  intro r₀ r₁
  let j₀ : Fin (2 ^ (h + 1)) := ⟨2 * k.val, by have hpow := pow_succ 2 h; have := k.isLt; omega⟩
  let j₁ : Fin (2 ^ (h + 1)) := ⟨2 * k.val + 1, by have hpow := pow_succ 2 h; have := k.isLt; omega⟩
  have hj₀_div : j₀.val / 2 = k.val := by dsimp [j₀]; omega
  have hj₁_div : j₁.val / 2 = k.val := by dsimp [j₁]; omega
  have hj₀_mod : decide (j₀.val % 2 = 1) = false := by dsimp [j₀]; simp [Nat.mul_mod_right]
  have hj₁_mod : decide (j₁.val % 2 = 1) = true := by
    dsimp [j₁]; rw [decide_eq_true_iff]; omega
  have hpair_cases : ∀ j : Fin (2 ^ (h + 1)), j.val / 2 = k.val → j = j₀ ∨ j = j₁ := by
    intro j hdiv
    rcases Nat.mod_two_eq_zero_or_one j.val with hm | hm
    · left; exact Fin.ext (by dsimp [j₀]; omega)
    · right; exact Fin.ext (by dsimp [j₁]; omega)
  have hpair_cases' : ∀ j : Fin (2 ^ (h + 1)), j.val / 2 = k.val → j = j₁ ∨ j = j₀ :=
    fun j hj => (hpair_cases j hj).symm
  have hr₀_k : r₀ k = false := by simp [r₀]
  have hr₁_k : r₁ k = true := by simp [r₁]
  have hlift_eq_of_false : y k = false → liftInput r₀ y = liftInput r₁ y := by
    intro hyf
    funext j
    unfold liftInput
    by_cases hkj : pairIdx j = k
    · simp [hkj, hyf]
    · simp [r₀, r₁, Function.update_of_ne hkj]
  induction T with
  | leaf _ => simp [collapseTree, genCostAt]
  | branch j lo hi ihl ihr =>
      obtain ⟨hj_lo, hj_hi, hirr_lo, hirr_hi⟩ := hirr
      by_cases hdiv : j.val / 2 = k.val
      · rcases hpair_cases j hdiv with rfl | rfl
        · -- Case `j = j₀`
          have hk_eq : pairIdx j₀ = k := Fin.ext hj₀_div
          have hlift0 : liftInput r₀ y j₀ = !(y k) := by
            simp [liftInput, hk_eq, hj₀_mod, hr₀_k]
          have hlift1 : liftInput r₁ y j₀ = true := by
            simp [liftInput, hk_eq, hj₀_mod, hr₁_k]
          have hcol0_root : collapseTree r₀ (.branch j₀ lo hi) =
              .branch k (collapseTree r₀ hi) (collapseTree r₀ lo) := by
            simp [collapseTree, hk_eq, hj₀_mod, hr₀_k]
          have hcol1_root : collapseTree r₁ (.branch j₀ lo hi) = collapseTree r₁ hi := by
            simp [collapseTree, hk_eq, hj₀_mod, hr₁_k]
          rw [hcol0_root, hcol1_root]
          simp only [genCostAt, ↓reduceIte, hdiv, hlift0, hlift1]
          have hhi_act := pair_single_var_costs k j₁ j₀ hj₁_div hpair_cases'
            r₁ (by rw [hj₁_mod, hr₁_k]) c₀ c₁ (2 * c₁) (c₀ + c₁ / 2) hi y hirr_hi hj_hi
          have hno_act_r0 : ∀ j' ∈ decTreeVars hi, j'.val / 2 = k.val → decide (j'.val % 2 = 1) ≠ r₀ k := by
            intro j' hj' hdiv'
            rcases hpair_cases j' hdiv' with rfl | rfl
            · exact absurd hj' hj_hi
            · rw [hj₁_mod, hr₀_k]; decide
          have hno_act_lo_r0 : ∀ j' ∈ decTreeVars lo, j'.val / 2 = k.val → decide (j'.val % 2 = 1) ≠ r₀ k := by
            intro j' hj' hdiv'
            rcases hpair_cases j' hdiv' with rfl | rfl
            · exact absurd hj' hj_lo
            · rw [hj₁_mod, hr₀_k]; decide
          cases hyk : y k
          · -- Subcase `y k = false`: exact equality `(2 + 2 q) c₁ = (2 + 2 q) c₁`
            have hcol0_hi := collapse_coordCost_zero_of_no_active k r₀ (2 * c₁) (c₀ + c₁ / 2) hi y hno_act_r0
            have hdum_hi := pair_dummy_var_cost k j₁ j₀ hj₁_div hpair_cases' r₀
              (by rw [hj₁_mod, hr₀_k]; decide) c₀ c₁ hi y hirr_hi hj_hi
            have hsame : liftInput r₀ y = liftInput r₁ y := hlift_eq_of_false hyk
            simp only [hyk, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hhi_act ⊢
            rw [hcol0_hi, hhi_act.2, hdum_hi, hsame, hhi_act.1]
            cases visitsVar j₁ hi (liftInput r₁ y) <;> simp <;> ring_nf <;> linarith
          · -- Subcase `y k = true`: `(1 + q)(c₀ + c₁/2) ≤ c₀ + cost_lo + c₁ + q * c₀`
            have hcol0_lo := collapse_coordCost_zero_of_no_active k r₀ (2 * c₁) (c₀ + c₁ / 2) lo y hno_act_lo_r0
            have hlo_nn := genCostAt_nonneg (fun j' : Fin (2 ^ (h + 1)) => j'.val / 2 = k.val)
              hc₀ hc₁ lo (liftInput r₀ y)
            simp only [hyk, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hhi_act ⊢
            rw [hcol0_lo, hhi_act.2, hhi_act.1]
            cases visitsVar j₁ hi (liftInput r₁ y) <;> simp <;> linarith
        · -- Case `j = j₁` (symmetric to `j = j₀` with `r₀ ↔ r₁`)
          have hk_eq : pairIdx j₁ = k := Fin.ext hj₁_div
          have hlift0 : liftInput r₀ y j₁ = true := by
            simp [liftInput, hk_eq, hj₁_mod, hr₀_k]
          have hlift1 : liftInput r₁ y j₁ = !(y k) := by
            simp [liftInput, hk_eq, hj₁_mod, hr₁_k]
          have hcol0_root : collapseTree r₀ (.branch j₁ lo hi) = collapseTree r₀ hi := by
            simp [collapseTree, hk_eq, hj₁_mod, hr₀_k]
          have hcol1_root : collapseTree r₁ (.branch j₁ lo hi) =
              .branch k (collapseTree r₁ hi) (collapseTree r₁ lo) := by
            simp [collapseTree, hk_eq, hj₁_mod, hr₁_k]
          rw [hcol0_root, hcol1_root]
          simp only [genCostAt, ↓reduceIte, hdiv, hlift0, hlift1]
          have hhi_act := pair_single_var_costs k j₀ j₁ hj₀_div hpair_cases
            r₀ (by rw [hj₀_mod, hr₀_k]) c₀ c₁ (2 * c₁) (c₀ + c₁ / 2) hi y hirr_hi hj_hi
          have hno_act_r1 : ∀ j' ∈ decTreeVars hi, j'.val / 2 = k.val → decide (j'.val % 2 = 1) ≠ r₁ k := by
            intro j' hj' hdiv'
            rcases hpair_cases j' hdiv' with rfl | rfl
            · rw [hj₀_mod, hr₁_k]; decide
            · exact absurd hj' hj_hi
          have hno_act_lo_r1 : ∀ j' ∈ decTreeVars lo, j'.val / 2 = k.val → decide (j'.val % 2 = 1) ≠ r₁ k := by
            intro j' hj' hdiv'
            rcases hpair_cases j' hdiv' with rfl | rfl
            · rw [hj₀_mod, hr₁_k]; decide
            · exact absurd hj' hj_lo
          cases hyk : y k
          · have hcol1_hi := collapse_coordCost_zero_of_no_active k r₁ (2 * c₁) (c₀ + c₁ / 2) hi y hno_act_r1
            have hdum_hi := pair_dummy_var_cost k j₀ j₁ hj₀_div hpair_cases r₁
              (by rw [hj₀_mod, hr₁_k]; decide) c₀ c₁ hi y hirr_hi hj_hi
            have hsame : liftInput r₀ y = liftInput r₁ y := hlift_eq_of_false hyk
            simp only [hyk, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hhi_act ⊢
            rw [hcol1_hi, hhi_act.2, hdum_hi, ← hsame, hhi_act.1]
            cases visitsVar j₀ hi (liftInput r₀ y) <;> simp <;> ring_nf <;> linarith
          · have hcol1_lo := collapse_coordCost_zero_of_no_active k r₁ (2 * c₁) (c₀ + c₁ / 2) lo y hno_act_lo_r1
            have hlo_nn := genCostAt_nonneg (fun j' : Fin (2 ^ (h + 1)) => j'.val / 2 = k.val)
              hc₀ hc₁ lo (liftInput r₁ y)
            simp only [hyk, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hhi_act ⊢
            rw [hcol1_lo, hhi_act.2, hhi_act.1]
            cases visitsVar j₀ hi (liftInput r₀ y) <;> simp <;> linarith
      · -- Case `j.val / 2 ≠ k.val`: `r₀` and `r₁` agree on `j`, recurse into the common child
        have hkj_ne : pairIdx j ≠ k := fun h => hdiv (congrArg Fin.val h)
        have hr0_kj : r₀ (pairIdx j) = r (pairIdx j) := Function.update_of_ne hkj_ne _ _
        have hr1_kj : r₁ (pairIdx j) = r (pairIdx j) := Function.update_of_ne hkj_ne _ _
        have hlift0 : liftInput r₀ y j = liftInput r y j := by simp [liftInput, hr0_kj]
        have hlift1 : liftInput r₁ y j = liftInput r y j := by simp [liftInput, hr1_kj]
        simp only [genCostAt, hdiv, ↓reduceIte, zero_add, hlift0, hlift1, collapseTree, hr0_kj, hr1_kj]
        by_cases hs : decide (j.val % 2 = 1) = r (pairIdx j)
        · have hlift : liftInput r y j = !(y (pairIdx j)) := by simp [liftInput, hs]
          simp only [hs, ↓reduceIte, genCostAt, hkj_ne, zero_add, hlift]
          cases hyk : y (pairIdx j)
          · simp only [Bool.not_false, ↓reduceIte]
            exact ihr hirr_hi
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ihl hirr_lo
        · have hlift : liftInput r y j = true := by simp [liftInput, hs]
          simp only [hs, ↓reduceIte, hlift]
          exact ihr hirr_hi

/-- Averaged generalized-cost collapse inequality over all coin vectors `r : Cube (2 ^ h)`. -/
theorem sum_genCost_collapse_le {h : ℕ} {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (T : DecTree (2 ^ (h + 1))) (hirr : IsIrredundant T) (y : Cube (2 ^ h)) :
    (∑ r : Cube (2 ^ h), genCost (2 * c₁) (c₀ + c₁ / 2) (collapseTree r T) y) ≤
    (∑ r : Cube (2 ^ h), genCost c₀ c₁ T (liftInput r y)) := by
  have hlhs : (∑ r : Cube (2 ^ h), genCost (2 * c₁) (c₀ + c₁ / 2) (collapseTree r T) y) =
      ∑ k : Fin (2 ^ h), ∑ r : Cube (2 ^ h),
        genCostAt (fun k' => k' = k) (2 * c₁) (c₀ + c₁ / 2) (collapseTree r T) y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => genCost_eq_sum_coords _ _ _ _
  have hrhs : (∑ r : Cube (2 ^ h), genCost c₀ c₁ T (liftInput r y)) =
      ∑ k : Fin (2 ^ h), ∑ r : Cube (2 ^ h),
        genCostAt (fun j => j.val / 2 = k.val) c₀ c₁ T (liftInput r y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => genCost_eq_sum_pairs _ _ _ _
  rw [hlhs, hrhs]
  refine Finset.sum_le_sum fun k _ => ?_
  have hpair_sum : ∀ f : Cube (2 ^ h) → ℝ,
      2 * (∑ r : Cube (2 ^ h), f r) =
        ∑ r : Cube (2 ^ h), (f (Function.update r k false) + f (Function.update r k true)) := by
    intro f
    have hbij : ∑ r : Cube (2 ^ h), f (flipBit k r) = ∑ r : Cube (2 ^ h), f r := by
      let e : Cube (2 ^ h) ≃ Cube (2 ^ h) :=
        ⟨flipBit k, flipBit k, flip_flip k, flip_flip k⟩
      exact Fintype.sum_equiv e (fun r => f (flipBit k r)) f (fun _ => rfl)
    calc 2 * (∑ r : Cube (2 ^ h), f r)
        = (∑ r : Cube (2 ^ h), f r) + (∑ r : Cube (2 ^ h), f (flipBit k r)) := by
            rw [hbij]; ring
      _ = ∑ r : Cube (2 ^ h), (f r + f (flipBit k r)) := (Finset.sum_add_distrib).symm
      _ = ∑ r : Cube (2 ^ h), (f (Function.update r k false) + f (Function.update r k true)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hupd_self : Function.update r k (r k) = r := Function.update_eq_self k r
            have hupd_flip : Function.update r k (!(r k)) = flipBit k r := rfl
            cases hrk : r k
            · rw [← hrk, hupd_self, show (true : Bool) = !(r k) by simp [hrk], hupd_flip]
            · rw [← hrk, hupd_self, show (false : Bool) = !(r k) by simp [hrk], hupd_flip, add_comm]
  have hle2 :
      2 * (∑ r : Cube (2 ^ h),
        genCostAt (fun k' => k' = k) (2 * c₁) (c₀ + c₁ / 2) (collapseTree r T) y) ≤
      2 * (∑ r : Cube (2 ^ h),
        genCostAt (fun j => j.val / 2 = k.val) c₀ c₁ T (liftInput r y)) := by
    rw [hpair_sum, hpair_sum]
    exact Finset.sum_le_sum fun r _ => pairCost_collapse_le hc₀ hc₁ k r y T hirr
  linarith

/-! ### Saks–Wigderson Reluctant Distributions `swDist` & Exact `((1 + √33) / 4)^h` Floor -/

/-- Recursive Saks–Wigderson reluctant input distributions `swDist h false` (supported on
`0`-inputs of `nandTree h`) and `swDist h true` (supported on `1`-inputs of `nandTree h`). -/
def swDist : (h : ℕ) → Bool → Simplex (Cube (2 ^ h))
  | 0, b => Simplex.point (fun _ => b)
  | h + 1, b =>
      pushforwardSimplex
        (prodSimplex (swDist h b) (uniformSimplex (Cube (2 ^ h))))
        (fun p => liftInput p.2 p.1)

/-- Every input in the support of `swDist h b` evaluates `nandTree h` to `b`. -/
theorem swDist_support_eval :
    ∀ (h : ℕ) (b : Bool) (x : Cube (2 ^ h)), 0 < (swDist h b).1 x → nandTree h x = b
  | 0, b, x, hx => by
      simp only [swDist, Simplex.point_apply] at hx
      by_cases heq : x = fun _ => b
      · subst heq; rfl
      · simp only [heq, ↓reduceIte] at hx
        linarith
  | h + 1, b, x, hx => by
      unfold swDist pushforwardSimplex at hx
      dsimp only at hx
      have hex : ∃ p : Cube (2 ^ h) × Cube (2 ^ h),
          0 < (if liftInput p.2 p.1 = x then (prodSimplex (swDist h b) (uniformSimplex (Cube (2 ^ h)))).1 p else 0) := by
        by_contra hall
        push Not at hall
        have hle : (∑ p : Cube (2 ^ h) × Cube (2 ^ h),
            if liftInput p.2 p.1 = x then (prodSimplex (swDist h b) (uniformSimplex (Cube (2 ^ h)))).1 p else 0) ≤ 0 :=
          Finset.sum_nonpos fun p _ => hall p
        linarith
      obtain ⟨⟨y, r⟩, hpos⟩ := hex
      by_cases hlift : liftInput r y = x
      · simp only [hlift, ↓reduceIte, prodSimplex, uniformSimplex_apply] at hpos
        have hypos : 0 < (swDist h b).1 y := by
          rcases lt_or_eq_of_le ((swDist h b).2.1 y) with hp | h0
          · exact hp
          · rw [← h0, zero_mul] at hpos; linarith
        rw [← hlift, nandTree_liftInput]
        exact swDist_support_eval h b y hypos
      · simp [hlift] at hpos

/-- Distributional generalized cost `E_{x ~ μ}[genCost c₀ c₁ T x]`. -/
def distGenCost {n : ℕ} (c₀ c₁ : ℝ) (T : DecTree n) (μ : Simplex (Cube n)) : ℝ :=
  ∑ x : Cube n, μ.1 x * genCost c₀ c₁ T x

theorem distGenCost_one_one {n : ℕ} (T : DecTree n) (μ : Simplex (Cube n)) :
    distGenCost 1 1 T μ = distCost T μ := by
  unfold distGenCost distCost
  refine Finset.sum_congr rfl fun x _ => by rw [genCost_one_one]

/-- Exact Saks–Wigderson generalized-cost recurrence `swGenCost h c₀ c₁ b`. -/
def swGenCost : ℕ → ℝ → ℝ → Bool → ℝ
  | 0, c₀, c₁, b => if b then c₁ else c₀
  | h + 1, c₀, c₁, b => swGenCost h (2 * c₁) (c₀ + c₁ / 2) b

/-- Exact Saks–Wigderson reluctant `0`-input cost sequence (`1, 2, 3, 5.5, 8.75, ...`). -/
def swCost0 (h : ℕ) : ℝ := swGenCost h 1 1 false

/-- Exact Saks–Wigderson reluctant `1`-input cost sequence (`1, 1.5, 2.75, 4.375, ...`). -/
def swCost1 (h : ℕ) : ℝ := swGenCost h 1 1 true

/-- **Saks–Wigderson Distributional Generalized-Cost Lower Bound (`swDist_genCost_lower`):**
For EVERY height `h`, EVERY `0 ≤ c₀, 0 ≤ c₁`, EVERY target value `b : Bool`, and EVERY exact
deterministic decision tree `T : DecTree (2 ^ h)` computing `nandTree h` (including arbitrarily
interleaving and even redundant trees):
`swGenCost h c₀ c₁ b ≤ distGenCost c₀ c₁ T (swDist h b)`. -/
theorem swDist_genCost_lower :
    ∀ (h : ℕ) {c₀ c₁ : ℝ}, 0 ≤ c₀ → 0 ≤ c₁ → ∀ (b : Bool) (T : DecTree (2 ^ h)),
      (∀ x : Cube (2 ^ h), T.eval x = nandTree h x) →
      swGenCost h c₀ c₁ b ≤ distGenCost c₀ c₁ T (swDist h b)
  | 0, c₀, c₁, hc₀, hc₁, b, T, hT => by
      simp only [swGenCost, distGenCost, swDist, Simplex.point_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      cases T with
      | leaf v =>
          exfalso
          have h0 := hT (fun _ => false)
          have h1 := hT (fun _ => true)
          simp [DecTree.eval, nandTree] at h0 h1
          rw [h0] at h1
          exact Bool.false_ne_true h1
      | branch v lo hi =>
          have hnn : ∀ T' : DecTree (2 ^ 0), ∀ x, 0 ≤ genCost c₀ c₁ T' x := by
            intro T' x
            induction T' with
            | leaf _ => simp [genCost]
            | branch w l r ihl ihr =>
                simp only [genCost]
                split_ifs <;> linarith
          simp only [genCost]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            linarith [hnn lo (fun _ => false)]
          · simp only [↓reduceIte]
            linarith [hnn hi (fun _ => true)]
  | h + 1, c₀, c₁, hc₀, hc₁, b, T, hT => by
      set T' : DecTree (2 ^ (h + 1)) := pruneTree T
      have hT'_irr : IsIrredundant T' := pruneTree_isIrredundant T
      have hT'_eval : ∀ x, T'.eval x = nandTree (h + 1) x := fun x =>
        (pruneTree_eval T x).trans (hT x)
      have hprune : distGenCost c₀ c₁ T' (swDist (h + 1) b) ≤
          distGenCost c₀ c₁ T (swDist (h + 1) b) :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (pruneTree_genCost_le hc₀ hc₁ T x) ((swDist (h + 1) b).2.1 x)
      have hcard_pos : (0 : ℝ) < (Fintype.card (Cube (2 ^ h)) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hexpand : distGenCost c₀ c₁ T' (swDist (h + 1) b) =
          ∑ y : Cube (2 ^ h), (swDist h b).1 y *
            ((1 / (Fintype.card (Cube (2 ^ h)) : ℝ)) *
              ∑ r : Cube (2 ^ h), genCost c₀ c₁ T' (liftInput r y)) := by
        change ∑ x : Cube (2 ^ (h + 1)),
            (pushforwardSimplex
              (prodSimplex (swDist h b) (uniformSimplex (Cube (2 ^ h))))
              (fun p => liftInput p.2 p.1)).1 x * genCost c₀ c₁ T' x = _
        rw [sum_pushforwardSimplex, sum_prodSimplex]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        dsimp only [uniformSimplex]
        rw [Finset.mul_sum]
      have hcollapse_le :
          (∑ r : Cube (2 ^ h),
            (1 / (Fintype.card (Cube (2 ^ h)) : ℝ)) *
              distGenCost (2 * c₁) (c₀ + c₁ / 2) (collapseTree r T') (swDist h b)) ≤
          distGenCost c₀ c₁ T' (swDist (h + 1) b) := by
        rw [hexpand]
        have hswap :
            (∑ r : Cube (2 ^ h),
              (1 / (Fintype.card (Cube (2 ^ h)) : ℝ)) *
                distGenCost (2 * c₁) (c₀ + c₁ / 2) (collapseTree r T') (swDist h b)) =
            ∑ y : Cube (2 ^ h), (swDist h b).1 y *
              ((1 / (Fintype.card (Cube (2 ^ h)) : ℝ)) *
                ∑ r : Cube (2 ^ h),
                  genCost (2 * c₁) (c₀ + c₁ / 2) (collapseTree r T') y) := by
          unfold distGenCost
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hswap]
        refine Finset.sum_le_sum fun y _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ ((swDist h b).2.1 y)
        refine mul_le_mul_of_nonneg_left (sum_genCost_collapse_le hc₀ hc₁ T' hT'_irr y) (by positivity)
      have hih : ∀ r : Cube (2 ^ h),
          swGenCost h (2 * c₁) (c₀ + c₁ / 2) b ≤
            distGenCost (2 * c₁) (c₀ + c₁ / 2) (collapseTree r T') (swDist h b) := fun r =>
        swDist_genCost_lower h (by linarith) (by linarith) b (collapseTree r T') fun y => by
          rw [collapseTree_eval, hT'_eval, nandTree_liftInput]
      have havg : swGenCost (h + 1) c₀ c₁ b ≤
          ∑ r : Cube (2 ^ h),
            (1 / (Fintype.card (Cube (2 ^ h)) : ℝ)) *
              distGenCost (2 * c₁) (c₀ + c₁ / 2) (collapseTree r T') (swDist h b) := by
        simp only [swGenCost]
        calc swGenCost h (2 * c₁) (c₀ + c₁ / 2) b
            = ∑ _r : Cube (2 ^ h),
                (1 / (Fintype.card (Cube (2 ^ h)) : ℝ)) *
                  swGenCost h (2 * c₁) (c₀ + c₁ / 2) b := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                field_simp [ne_of_gt hcard_pos]
          _ ≤ ∑ r : Cube (2 ^ h),
                (1 / (Fintype.card (Cube (2 ^ h)) : ℝ)) *
                  distGenCost (2 * c₁) (c₀ + c₁ / 2) (collapseTree r T') (swDist h b) :=
                Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hih r) (by positivity)
      exact havg.trans (hcollapse_le.trans hprune)

/-- The Saks–Wigderson branching constant `α = (1 + √33) / 4 ≈ 1.68614 = 2^{0.7537}`. -/
def saksWigdersonBase : ℝ := (1 + Real.sqrt 33) / 4

theorem saksWigdersonBase_sq :
    saksWigdersonBase ^ 2 = saksWigdersonBase / 2 + 2 := by
  unfold saksWigdersonBase
  have hsq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem saksWigdersonBase_bounds :
    (168 : ℝ) / 100 < saksWigdersonBase ∧ saksWigdersonBase < (169 : ℝ) / 100 := by
  unfold saksWigdersonBase
  have hlo : (572 : ℝ) / 100 < Real.sqrt 33 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 33 < (576 : ℝ) / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

private theorem swGenCost_ge_eigenvector :
    ∀ (h : ℕ) {c₀ c₁ u : ℝ},
      u ≤ c₀ → (saksWigdersonBase / 2) * u ≤ c₁ →
      saksWigdersonBase ^ h * u ≤ swGenCost h c₀ c₁ false ∧
      (saksWigdersonBase / 2) * saksWigdersonBase ^ h * u ≤ swGenCost h c₀ c₁ true
  | 0, _, _, _, hc₀, hc₁ => by
      simp only [swGenCost, pow_zero, one_mul, mul_one, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hc₀, hc₁⟩
  | h + 1, c₀, c₁, u, hc₀, hc₁ => by
      have hsq := saksWigdersonBase_sq
      have hnew0 : saksWigdersonBase * u ≤ 2 * c₁ := by linarith
      have hnew1 : (saksWigdersonBase / 2) * (saksWigdersonBase * u) ≤ c₀ + c₁ / 2 := by
        have hid : (saksWigdersonBase / 2) * (saksWigdersonBase * u) =
            (saksWigdersonBase ^ 2 / 2) * u := by ring
        rw [hid, hsq]
        linarith
      obtain ⟨ih0, ih1⟩ := swGenCost_ge_eigenvector h hnew0 hnew1
      simp only [swGenCost]
      constructor
      · calc saksWigdersonBase ^ (h + 1) * u
            = saksWigdersonBase ^ h * (saksWigdersonBase * u) := by rw [pow_succ]; ring
          _ ≤ swGenCost h (2 * c₁) (c₀ + c₁ / 2) false := ih0
      · calc (saksWigdersonBase / 2) * saksWigdersonBase ^ (h + 1) * u
            = (saksWigdersonBase / 2) * saksWigdersonBase ^ h * (saksWigdersonBase * u) := by
                rw [pow_succ]; ring
          _ ≤ swGenCost h (2 * c₁) (c₀ + c₁ / 2) true := ih1

theorem saksWigdersonBase_pow_le_swCost0 (h : ℕ) :
    ((1 + Real.sqrt 33) / 4) ^ h ≤ swCost0 h := by
  have hbd := saksWigdersonBase_bounds.2
  have hhalf : saksWigdersonBase / 2 * 1 ≤ 1 := by linarith
  have h1 := (swGenCost_ge_eigenvector h (c₀ := 1) (c₁ := 1) (u := 1) le_rfl hhalf).1
  simpa [saksWigdersonBase, swCost0] using h1

/-- **Saks–Wigderson (1986) Exact Recurrence Las Vegas Floor (`saks_wigderson_nand_tree_exact_lower`):**
Every zero-error Las Vegas randomized decision tree `R : RandDTree (2 ^ h)` computing `nandTree h`
(with NO directional restriction) satisfies `swCost0 h ≤ maxExpectedCost R`. -/
theorem saks_wigderson_nand_tree_exact_lower {h : ℕ} (R : RandDTree (2 ^ h))
    (hz : IsZeroError R (nandTree h)) :
    swCost0 h ≤ maxExpectedCost R := by
  refine yao_las_vegas_lower (μ := swDist h false) ?_ R hz
  intro T hT
  rw [← distGenCost_one_one]
  exact swDist_genCost_lower h zero_le_one zero_le_one false T hT

/-- **Saks–Wigderson (1986) `((1 + √33) / 4)^h` (`≈ N^{0.7537}`) Balanced `NAND`-Tree Lower Bound
(`saks_wigderson_nand_tree_lower`):**
For EVERY height `h : ℕ` and EVERY zero-error Las Vegas randomized decision tree
`R : RandDTree (2 ^ h)` computing `nandTree h` (allowing arbitrary interleaving across subtrees):
`((1 + Real.sqrt 33) / 4) ^ h ≤ maxExpectedCost R`. -/
theorem saks_wigderson_nand_tree_lower {h : ℕ} (R : RandDTree (2 ^ h))
    (hz : IsZeroError R (nandTree h)) :
    ((1 + Real.sqrt 33) / 4) ^ h ≤ maxExpectedCost R :=
  (saksWigdersonBase_pow_le_swCost0 h).trans (saks_wigderson_nand_tree_exact_lower R hz)

/-- Concrete numerical corollary: `(168 / 100) ^ h ≤ maxExpectedCost R` for every Las Vegas
randomized decision tree `R` computing `nandTree h`. -/
theorem saks_wigderson_nand_tree_numeric_lower {h : ℕ} (R : RandDTree (2 ^ h))
    (hz : IsZeroError R (nandTree h)) :
    ((168 : ℝ) / 100) ^ h ≤ maxExpectedCost R := by
  have hbase : (168 : ℝ) / 100 ≤ (1 + Real.sqrt 33) / 4 := le_of_lt saksWigdersonBase_bounds.1
  exact (pow_le_pow_left₀ (by norm_num) hbase h).trans (saks_wigderson_nand_tree_lower R hz)

/-! ## Part 4: Star-Distribution Tradeoff & Concrete Bitcoin `secp256k1` Curve-Membership Randomized Query Floors -/

/-- Explicit star distribution centered at `x₀ : Cube n` with sensitive neighbor set `S`:
places weight `1/2` on `x₀` and weight `1 / (2 * |S|)` on each neighbor `flipBit i x₀` (`i ∈ S`). -/
def starDist {n : ℕ} (x₀ : Cube n) (S : Finset (Fin n)) (hS : 0 < S.card) : Simplex (Cube n) :=
  let optDist : Simplex (Option { i : Fin n // i ∈ S }) :=
    ⟨fun o => match o with
      | none => (1 : ℝ) / 2
      | some _ => (1 : ℝ) / (2 * (S.card : ℝ)),
     ⟨fun o => by cases o <;> positivity,
      by
        have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS
        rw [Fintype.sum_option]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        field_simp [ne_of_gt hpos]
        ring⟩⟩
  pushforwardSimplex optDist fun o => match o with
    | none => x₀
    | some i => flipBit i.1 x₀

/-- Exact expectation formula for `starDist x₀ S hS`. -/
theorem sum_starDist {n : ℕ} (x₀ : Cube n) (S : Finset (Fin n)) (hS : 0 < S.card)
    (g : Cube n → ℝ) :
    ∑ x : Cube n, (starDist x₀ S hS).1 x * g x =
      (1 / 2) * g x₀ + (1 / (2 * (S.card : ℝ))) * ∑ i ∈ S, g (flipBit i x₀) := by
  unfold starDist
  rw [sum_pushforwardSimplex, Fintype.sum_option]
  congr 1
  dsimp only
  rw [← Finset.mul_sum, Finset.sum_coe_sort S (fun i => g (flipBit i x₀))]

/-- **Star-Distribution Deterministic Query–Error Tradeoff (`star_dist_query_error_tradeoff`):**
If every coordinate `i ∈ S` is sensitive for `f` at `x₀` (`f (flipBit i x₀) ≠ f x₀`), then for
EVERY deterministic decision tree `T : DecTree n`:
`|S| * (1 - 2 * distError T f (starDist x₀ S hS)) ≤ queryCount T x₀`. -/
theorem star_dist_query_error_tradeoff {n : ℕ} {f : Cube n → Bool}
    {x₀ : Cube n} {S : Finset (Fin n)} (hS : 0 < S.card)
    (hsens : ∀ i ∈ S, f (flipBit i x₀) ≠ f x₀) (T : DecTree n) :
    (S.card : ℝ) * (1 - 2 * distError T f (starDist x₀ S hS)) ≤ (queryCount T x₀ : ℝ) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS
  have herr_exp : distError T f (starDist x₀ S hS) =
      (1 / 2) * treeErr T f x₀ +
      (1 / (2 * (S.card : ℝ))) * ∑ i ∈ S, treeErr T f (flipBit i x₀) :=
    sum_starDist x₀ S hS (treeErr T f)
  by_cases hbase : T.eval x₀ = f x₀
  · -- `T` is correct on `x₀`, so it errs on every unqueried sensitive neighbor `i ∈ S \ Q`
    set Q : Finset (Fin n) := decTreeQueriedVars T x₀
    have hsum_ge : ((S \ Q).card : ℝ) ≤ ∑ i ∈ S, treeErr T f (flipBit i x₀) := by
      calc ((S \ Q).card : ℝ)
          = ∑ _i ∈ S \ Q, (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ S \ Q, treeErr T f (flipBit i x₀) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
              have hiQ : i ∉ Q := (Finset.mem_sdiff.mp hi).2
              have hagree : ∀ j ∈ Q, flipBit i x₀ j = x₀ j := fun j hj =>
                flip_apply_ne i x₀ j (fun h => hiQ (h ▸ hj))
              have hev : T.eval (flipBit i x₀) = T.eval x₀ :=
                decTree_eval_eq_of_agree_queriedVars T x₀ (flipBit i x₀) hagree
              have hne : T.eval (flipBit i x₀) ≠ f (flipBit i x₀) := by
                rw [hev, hbase]; exact (hsens i hiS).symm
              simp [treeErr, hne]
        _ ≤ ∑ i ∈ S, treeErr T f (flipBit i x₀) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                fun i _ _ => treeErr_nonneg T f (flipBit i x₀)
    have hcard_sdiff : (S.card : ℝ) - (queryCount T x₀ : ℝ) ≤ ((S \ Q).card : ℝ) := by
      have hsub : S ⊆ (S \ Q) ∪ Q := fun i hi => by
        by_cases h : i ∈ Q
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
      have hnat : S.card ≤ (S \ Q).card + Q.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hq : Q.card ≤ queryCount T x₀ := decTreeQueriedVars_card_le_queryCount T x₀
      have hnat' : S.card ≤ (S \ Q).card + queryCount T x₀ := by omega
      have hreal : (S.card : ℝ) ≤ ((S \ Q).card : ℝ) + (queryCount T x₀ : ℝ) := by exact_mod_cast hnat'
      linarith
    have h2S : 2 * (S.card : ℝ) * distError T f (starDist x₀ S hS) ≥
        ∑ i ∈ S, treeErr T f (flipBit i x₀) := by
      rw [herr_exp]
      have hbase_nn : 0 ≤ treeErr T f x₀ := treeErr_nonneg T f x₀
      have hcancel : 2 * (S.card : ℝ) * (1 / (2 * (S.card : ℝ))) = 1 := by
        field_simp [ne_of_gt hSpos]
      nlinarith
    linarith
  · -- `T` errs on `x₀`, so `distError ≥ 1 / 2` and LHS `≤ 0 ≤ queryCount T x₀`
    have hsum_nn : 0 ≤ ∑ i ∈ S, treeErr T f (flipBit i x₀) :=
      Finset.sum_nonneg fun i _ => treeErr_nonneg T f (flipBit i x₀)
    have herr_ge : (1 : ℝ) / 2 ≤ distError T f (starDist x₀ S hS) := by
      rw [herr_exp]
      have h1 : treeErr T f x₀ = 1 := by simp [treeErr, hbase]
      rw [h1]
      have hterm_nn : 0 ≤ 1 / (2 * (S.card : ℝ)) * ∑ i ∈ S, treeErr T f (flipBit i x₀) :=
        mul_nonneg (by positivity) hsum_nn
      linarith
    have hlhs : (S.card : ℝ) * (1 - 2 * distError T f (starDist x₀ S hS)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hSpos) (by linarith)
    exact hlhs.trans (Nat.cast_nonneg _)

/-- **General Sensitive-Star Randomized Query Lower Bound (`star_dist_randomized_query_lower`):**
If every `i ∈ S` is sensitive for `f` at `x₀`, and `R : RandDTree n` achieves error `≤ ε` on `x₀`
and on every sensitive neighbor `flipBit i x₀` (`i ∈ S`), then:
`|S| * (1 - 2 * ε) ≤ expectedCost R x₀ ≤ maxExpectedCost R`. -/
theorem star_dist_randomized_query_lower {n : ℕ} {f : Cube n → Bool}
    {x₀ : Cube n} {S : Finset (Fin n)} (hS : 0 < S.card)
    (hsens : ∀ i ∈ S, f (flipBit i x₀) ≠ f x₀)
    (R : RandDTree n) {ε : ℝ}
    (herr_base : errorProb R f x₀ ≤ ε)
    (herr_nbrs : ∀ i ∈ S, errorProb R f (flipBit i x₀) ≤ ε) :
    (S.card : ℝ) * (1 - 2 * ε) ≤ expectedCost R x₀ ∧
    (S.card : ℝ) * (1 - 2 * ε) ≤ maxExpectedCost R := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS
  have hdist_err_le :
      (∑ t : Fin R.k, R.weights t * distError (R.trees t) f (starDist x₀ S hS)) ≤ ε := by
    have hswap :
        (∑ t : Fin R.k, R.weights t * distError (R.trees t) f (starDist x₀ S hS)) =
        ∑ x : Cube n, (starDist x₀ S hS).1 x * errorProb R f x := by
      unfold distError errorProb
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hswap, sum_starDist]
    have hsum_le : ∑ i ∈ S, errorProb R f (flipBit i x₀) ≤ (S.card : ℝ) * ε := by
      calc ∑ i ∈ S, errorProb R f (flipBit i x₀)
          ≤ ∑ _i ∈ S, ε := Finset.sum_le_sum fun i hi => herr_nbrs i hi
        _ = (S.card : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]
    calc (1 / 2) * errorProb R f x₀ +
            (1 / (2 * (S.card : ℝ))) * ∑ i ∈ S, errorProb R f (flipBit i x₀)
        ≤ (1 / 2) * ε + (1 / (2 * (S.card : ℝ))) * ((S.card : ℝ) * ε) := by
            refine add_le_add (by linarith) ?_
            exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ε := by field_simp [ne_of_gt hSpos]; ring
  have hpt : (S.card : ℝ) * (1 - 2 * ε) ≤ expectedCost R x₀ := by
    calc (S.card : ℝ) * (1 - 2 * ε)
        ≤ (S.card : ℝ) *
            (1 - 2 * ∑ t : Fin R.k, R.weights t * distError (R.trees t) f (starDist x₀ S hS)) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hSpos)
      _ = ∑ t : Fin R.k,
            R.weights t *
              ((S.card : ℝ) * (1 - 2 * distError (R.trees t) f (starDist x₀ S hS))) := by
            have h1 : (1 : ℝ) - 2 * ∑ t : Fin R.k, R.weights t * distError (R.trees t) f (starDist x₀ S hS) =
                ∑ t : Fin R.k, R.weights t * (1 - 2 * distError (R.trees t) f (starDist x₀ S hS)) := by
              simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, R.weights_sum]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by ring
            rw [h1, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ ∑ t : Fin R.k, R.weights t * (queryCount (R.trees t) x₀ : ℝ) :=
            Finset.sum_le_sum fun t _ =>
              mul_le_mul_of_nonneg_left
                (star_dist_query_error_tradeoff hS hsens (R.trees t)) (R.weights_nonneg t)
      _ = expectedCost R x₀ := rfl
  exact ⟨hpt, hpt.trans (expectedCost_le_maxExpectedCost R x₀)⟩

/-- General point-sensitivity randomized query floor:
`(pointSensitivity f x₀ : ℝ) * (1 - 2 * ε) ≤ expectedCost R x₀`. -/
theorem pointSensitivity_randomized_query_lower {n : ℕ} (f : Cube n → Bool) (x₀ : Cube n)
    (R : RandDTree n) {ε : ℝ} (herr : maxError R f ≤ ε) :
    (pointSensitivity f x₀ : ℝ) * (1 - 2 * ε) ≤ expectedCost R x₀ := by
  by_cases hpos : 0 < (sensitiveCoords f x₀).card
  · exact (star_dist_randomized_query_lower hpos
      (fun i hi => (Finset.mem_filter.mp hi).2) R
      ((errorProb_le_maxError R f x₀).trans herr)
      (fun i _ => (errorProb_le_maxError R f _).trans herr)).1
  · have h0 : pointSensitivity f x₀ = 0 := by unfold pointSensitivity; omega
    rw [h0, Nat.cast_zero, zero_mul]
    exact expectedCost_nonneg R x₀

/-- General maximum-sensitivity randomized query floor:
`(maxSensitivity f : ℝ) * (1 - 2 * ε) ≤ maxExpectedCost R`. -/
theorem maxSensitivity_randomized_query_lower {n : ℕ} (f : Cube n → Bool)
    (R : RandDTree n) {ε : ℝ} (herr : maxError R f ≤ ε) :
    (maxSensitivity f : ℝ) * (1 - 2 * ε) ≤ maxExpectedCost R := by
  have hne : (Finset.univ : Finset (Cube n)).Nonempty := Finset.univ_nonempty
  obtain ⟨x₀, _, hx₀_max⟩ := Finset.exists_max_image Finset.univ (pointSensitivity f) hne
  have hmax : maxSensitivity f = pointSensitivity f x₀ := by
    refine le_antisymm ?_ (pointSensitivity_le_maxSensitivity f x₀)
    exact Finset.sup_le fun x _ => hx₀_max x (Finset.mem_univ x)
  rw [hmax]
  exact (pointSensitivity_randomized_query_lower f x₀ R herr).trans
    (expectedCost_le_maxExpectedCost R x₀)

/-! ### Concrete Bitcoin `secp256k1` Curve-Membership Randomized Query Floors (`172 * (1 - 2ε)`, `58`, `138`, `172`) -/

/-- Valid Bitcoin `secp256k1` base point `x₀ = 10144602` (`y² = x₀³ + 7 (mod p)`) with `≥ 172`
certified in-field sensitive Hamming-1 neighbors. -/
def secpStarBase : Cube 256 := encodeNat 256 10144602

/-- Certified in-field sensitive bit coordinates at `secpStarBase`. -/
def secpStarCoords : Finset (Fin 256) :=
  Finset.univ.filter fun j : Fin 256 =>
    decodeNat (flipBit j secpStarBase) < Secp256k1.p ∧
    isValidSecpXBool (flipBit j secpStarBase) ≠ isValidSecpXBool secpStarBase

theorem secpStarBase_in_field : decodeNat secpStarBase < Secp256k1.p :=
  secp256k1_isValidSecpX_point_sensitivity_ge_172.1

theorem secpStarBase_valid : isValidSecpXBool secpStarBase = true :=
  secp256k1_isValidSecpX_point_sensitivity_ge_172.2.1

theorem secpStarCoords_card_ge_172 : 172 ≤ secpStarCoords.card :=
  secp256k1_isValidSecpX_point_sensitivity_ge_172.2.2

theorem secpStarCoords_pos : 0 < secpStarCoords.card := by
  have := secpStarCoords_card_ge_172; omega

/-- Concrete `172+`-neighbor hard star distribution supported strictly on valid field elements
`< Secp256k1.p` around `x₀ = 10144602`. -/
def secpStarDist : Simplex (Cube 256) :=
  starDist secpStarBase secpStarCoords secpStarCoords_pos

/-- Every point in the support of `secpStarDist` is a genuine `secp256k1` field element `< p`. -/
theorem secpStarDist_support_in_field (xb : Cube 256) (hpos : 0 < secpStarDist.1 xb) :
    decodeNat xb < Secp256k1.p := by
  unfold secpStarDist starDist at hpos
  obtain ⟨o, ho, _⟩ := exists_of_pushforwardSimplex_pos _ _ xb hpos
  cases o with
  | none =>
      rw [← ho]
      exact secpStarBase_in_field
  | some i =>
      rw [← ho]
      exact (Finset.mem_filter.mp i.2).2.1

/-- **In-Field Concrete `secp256k1` Curve-Membership Randomized Query Floor:**
Even assuming error `≤ ε` ONLY on genuine field elements `decodeNat xb < Secp256k1.p`, every
randomized decision tree `R : RandDTree 256` satisfies
`172 * (1 - 2 * ε) ≤ expectedCost R secpStarBase ≤ maxExpectedCost R`. -/
theorem secp256k1_isValidSecpX_inField_randomized_query_lower (R : RandDTree 256) {ε : ℝ}
    (herr : ∀ xb : Cube 256, decodeNat xb < Secp256k1.p →
      errorProb R isValidSecpXBool xb ≤ ε) :
    172 * (1 - 2 * ε) ≤ expectedCost R secpStarBase ∧
    172 * (1 - 2 * ε) ≤ maxExpectedCost R := by
  have hstar := star_dist_randomized_query_lower secpStarCoords_pos
    (fun i hi => (Finset.mem_filter.mp hi).2.2) R
    (herr secpStarBase secpStarBase_in_field)
    (fun i hi => herr (flipBit i secpStarBase) (Finset.mem_filter.mp hi).2.1)
  have h172 : (172 : ℝ) ≤ (secpStarCoords.card : ℝ) := by
    exact_mod_cast secpStarCoords_card_ge_172
  have hpt : 172 * (1 - 2 * ε) ≤ expectedCost R secpStarBase := by
    by_cases hnonneg : 0 ≤ 1 - 2 * ε
    · exact (mul_le_mul_of_nonneg_right h172 hnonneg).trans hstar.1
    · have hneg : 172 * (1 - 2 * ε) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge hnonneg)
      exact hneg.trans (expectedCost_nonneg R secpStarBase)
  exact ⟨hpt, hpt.trans (expectedCost_le_maxExpectedCost R secpStarBase)⟩

/-- **Headline Concrete `secp256k1` Curve-Membership Randomized Query Floor
(`secp256k1_isValidSecpX_randomized_query_lower`):**
For EVERY `ε : ℝ` and EVERY randomized decision tree `R : RandDTree 256` testing Bitcoin
`secp256k1` curve membership `isValidSecpXBool` (`y² = x³ + 7 (mod p)`) with worst-case error
`maxError R isValidSecpXBool ≤ ε`:
`172 * (1 - 2 * ε) ≤ maxExpectedCost R`. -/
theorem secp256k1_isValidSecpX_randomized_query_lower (R : RandDTree 256) {ε : ℝ}
    (herr : maxError R isValidSecpXBool ≤ ε) :
    172 * (1 - 2 * ε) ≤ maxExpectedCost R :=
  (secp256k1_isValidSecpX_inField_randomized_query_lower R fun xb _ =>
    (errorProb_le_maxError R isValidSecpXBool xb).trans herr).2

/-- **Concrete `secp256k1` Curve-Membership `ε = 1/3` Randomized Query Floor (`≥ 172/3 > 57`,
integer budget `≥ 58`, `secp256k1_isValidSecpX_randomized_query_third_ge_58`):**
Every bounded-error randomized decision tree with error `≤ 1/3` requires expected query cost
`≥ 172/3 > 57` (hence at least `58` queries for any integer query budget `B`). -/
theorem secp256k1_isValidSecpX_randomized_query_third_ge_58 (R : RandDTree 256)
    (herr : maxError R isValidSecpXBool ≤ (1 : ℝ) / 3) :
    (172 : ℝ) / 3 ≤ maxExpectedCost R ∧
    (57 : ℝ) < maxExpectedCost R ∧
    (∀ B : ℕ, maxExpectedCost R ≤ (B : ℝ) → 58 ≤ B) := by
  have h := secp256k1_isValidSecpX_randomized_query_lower R herr
  have h1 : (172 : ℝ) / 3 ≤ maxExpectedCost R := by linarith
  have h2 : (57 : ℝ) < maxExpectedCost R := by linarith
  refine ⟨h1, h2, fun B hB => ?_⟩
  have h57 : (57 : ℝ) < (B : ℝ) := lt_of_lt_of_le h2 hB
  have hnat : 57 < B := by exact_mod_cast h57
  omega

/-- **Concrete `secp256k1` Curve-Membership `ε = 1/10` Randomized Query Floor (`≥ 137.6`,
integer budget `≥ 138`, `secp256k1_isValidSecpX_randomized_query_tenth_ge_137`):** -/
theorem secp256k1_isValidSecpX_randomized_query_tenth_ge_137 (R : RandDTree 256)
    (herr : maxError R isValidSecpXBool ≤ (1 : ℝ) / 10) :
    (1376 : ℝ) / 10 ≤ maxExpectedCost R ∧
    (∀ B : ℕ, maxExpectedCost R ≤ (B : ℝ) → 138 ≤ B) := by
  have h := secp256k1_isValidSecpX_randomized_query_lower R herr
  have h1 : (1376 : ℝ) / 10 ≤ maxExpectedCost R := by linarith
  refine ⟨h1, fun B hB => ?_⟩
  have h137 : (137 : ℝ) < (B : ℝ) := by linarith
  have hnat : 137 < B := by exact_mod_cast h137
  omega

/-- **Concrete `secp256k1` Curve-Membership Zero-Error Las Vegas Floor (`172 ≤ R_0`,
`secp256k1_isValidSecpX_las_vegas_query_ge_172`):**
Even with Las Vegas randomness (zero error), EVERY randomized decision tree computing Bitcoin
`secp256k1` curve membership `isValidSecpXBool` makes at least `172` expected queries on the single
valid public-key `x`-coordinate `10144602` (`172 ≤ expectedCost R secpStarBase ≤ maxExpectedCost R`). -/
theorem secp256k1_isValidSecpX_las_vegas_query_ge_172 (R : RandDTree 256)
    (hz : IsZeroError R isValidSecpXBool) :
    (172 : ℝ) ≤ expectedCost R secpStarBase ∧ (172 : ℝ) ≤ maxExpectedCost R := by
  have h0 : maxError R isValidSecpXBool = 0 :=
    (isZeroError_iff_maxError_eq_zero R isValidSecpXBool).mp hz
  have h := secp256k1_isValidSecpX_inField_randomized_query_lower R (ε := 0) fun xb _ =>
    (errorProb_le_maxError R isValidSecpXBool xb).trans (le_of_eq h0)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end

end RhoFloor.RandomizedQueryYaoFloor
