module

public import RhoFloor.Secp256k1
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Track 7 Frontier Formalization — Three-Bead Echoes (`E_3(S)`), Translate-Incidence Reductions,
Paul's Triangle-Flip & Oriented Parabola Geometry, & Rim Walls

This module formalizes in Lean 4 (`v4.36.0`) both the productive mathematical **advances** and the
sharp **walls guarding the rim** for Track 7 (`sketches/frontier_tracks/track7_three_bead_echoes/`),
with **zero `sorry`**, **zero custom axioms**, **zero `native_decide`**, and **zero warnings**:

1. **`[ADVANCE 1]` Unconditional `E_3(S) → M ≪ n^{1/(2+2ε)} → B ≫ n^{1-1/(2+2ε)}` Master Pipeline &
   Popular-Translate Anatomy:**
   * Exact lower-half Cauchy bound `2 * M^6 ≤ 3 * n * E3 S` (hence `M^6 ≤ 3 * n * E3 S`).
   * Self-contained pair-sum cap `≤ 2` unordered (`≤ 5` ordered) on any lower-half line `x(kG) = c k + d`.
   * Exact translate-incidence reduction `E3 S ≤ 25 * E(S, S+S) ≤ 25 * ∑_{a ∈ A} J_a` in `𝔽_p × E(𝔽_p)`.
   * Unconditional curve-translate intersection cap `|(C + d₁) ∩ (C + d₂)| ≤ 4` for all `d₁ ≠ d₂` (`K_{2, 5}`-free!).
   * Unconditional elimination of all in-`A` translates `t - a ∈ A`: `∑_{b ∈ A} μ(b) N_b ≤ 3 * M^3`,
     and non-`A` multiplicity reduction `E3 S ≤ 25 * (M^3 + μ_out * M * |T|)`.
   * Exact integer-cleared conditional pipeline: any saving `E3(S)^q ≤ C · M^{4q - r}` forces
     `M^{2q + r} ≤ (3 n)^q C` and affine-bank branch count `((n - 1)/2)^{2q + r} ≤ (3 n)^q C · B^{2q + r}`
     (for fixed `r > 0` and uniform `C`, strictly sub-`√n` line cap and strictly super-`√n` branch count,
     including the concrete `ε = 1/6` (`q = 3, r = 1`) showcase `M ≪ n^{3/7}, B ≫ n^{4/7}`; `r = 0`
     recovers the `√n` boundary).

2. **`[ADVANCE 2]` Paul's Exact Triangle-Flip, Collinearity, Oriented Parabola Determinant, &
   Universal Curvature-Slope Identity (Over ANY Field `K`):**
   * Exact `3 × 3` triangle determinant `triDet = det [[1, x₁, y₁], [1, x₂, y₂], [1, x₃, y₃]]`:
     `triDet = 0 ↔ P₁ + P₂ + P₃ = 0` for nonsingular affine points with distinct `x`-coordinates;
     full negation flips sign (`triDet ↦ -triDet`); single-vertex flip `y₁ ↦ -y₁` shifts `triDet`
     by `+2(x₂ - x₃)y₁` (strictly nonzero when `char K ≠ 2`, `x₂ ≠ x₃`, and `y₁ ≠ 0`).
   * Exact `4 × 4` oriented parabola determinant `parabolaDet4`:
     `parabolaDet4(P₁, P₂, P₃, -P_H) = 0 ↔ P₁ + P₂ + P₃ = P_H` for nonsingular affine points with
     all four `x`-coordinates pairwise distinct, separating `P₁ + P₂ + P₃ = P_H` from sign-flipped
     echoes of `x`-only Semaev `f_4`.
   * Universal curvature-slope identity (for nonsingular affine points with distinct vertex
     `x`-coordinates, `x₁ ≠ x_H`, and balancing sum `P₁ + P₂ + P₃ = P_H`):
     `triDet(P₁, P₂, P₃) * (slope(P₁, -P_H) + slope(P₂, P₃)) = vand3(x₁, x₂, x₃)`.
   * Exact line curvature quadratic `(2 x₁ + x_H - (c H + 3 d)) α² - 2 slope(P₁, -P_H) α + 1 = 0`
     and `paul_curvature_injective_on_hook` (`u₁ ∈ {x₁, x₂, x₃}` under its explicit distinctness and
     `char K ≠ 2` hypotheses, yielding unordered-set injectivity by permutation under full pairwise distinctness).
   * Exact algebraic numerator-sign theorem `real_secp_inflection_sign` (`3 x (x³ + 4 b)` flips sign
     across `x = 0` when `b > 0` and `x³ + b > 0`; analytic differentiation and chord concavity are prose context).

3. **`[WALL 1]` Kernel-Verified Disjoint Triple-Echo Witness (`E₄₃₃`, `n = 397`, `G = (1, 21)`):**
   * On `y² = x³ + 7` over `𝔽_433`, the lower-half line `x = 331 k + 427` hits `S = {15, 26, 119, 129, 139, 140}`,
     containing disjoint triples `(15, 129, 140)` and `(26, 119, 139)` both summing to `284`,
     with `E3(S) = 1512`, `E(S, S+S) = 350`, non-collinear `triDet = 403, 389`, distinct curvatures
     `303 ≠ 314`, and `parabolaDet4 = 0` at `-284·G` — permanently sealing against absolute exclusion claims.

4. **`[WALL 2]` Combinatorial Sidon / Singer Wall & `[WALL 3]` Cyclic-Subgroup / Full-Curve Wall:**
   * General dense Sidon lower bound + kernel-verified Singer witness `M = 8, L = 57` (`r_{S+S} ≤ 1`,
     `r_{S-S} ≤ 1`, yet `E3 = 3326 > (4/5) M^4`), sealing pure pair/difference multiplicity bounds
     (combined with the classical dense Singer family `M ≈ √L`).
   * General cyclic-subgroup graph wall in `𝔽_p × E(𝔽_p)`: for any odd-order point `G` of order `n ≥ 3`
     (`p ≥ 5` prime), `C = {(x(kG), kG) : 1 ≤ k < n}` satisfies BOTH the pair-sum cap `≤ 5` ordered AND
     the translate cap `|(C + d₁) ∩ (C + d₂)| ≤ 4`, yet unconditionally obeys `(n - 1)^6 ≤ p * n * E3_grp C`
     (hence when `G` generates a curve/subgroup with `n ≍ p`, `E3_grp(C) ≳ |C|^4`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 65536

namespace RhoFloor.Frontier.Track7

open scoped BigOperators Matrix Polynomial

/-! ## Section 0: Self-Contained Short-Weierstrass Curve, Cauchy–Schwarz, & Almost-Sidon Helpers -/

section SharedInfra

/-- Short Weierstrass elliptic curve `y² = x³ + a·x + b` over any commutative ring `K`. -/
def swCurveK (K : Type*) [CommRing K] (a b : K) : WeierstrassCurve K := ⟨0, 0, 0, a, b⟩

/-- Affine chart of `swCurveK K a b`. -/
abbrev swAffCurveK (K : Type*) [CommRing K] (a b : K) : WeierstrassCurve.Affine K :=
  (swCurveK K a b).toAffine

/-- Short Weierstrass elliptic curve `y² = x³ + a·x + b` over `𝔽_p = ZMod p`. -/
abbrev swCurve (p : ℕ) (a b : ZMod p) : WeierstrassCurve (ZMod p) := swCurveK (ZMod p) a b

/-- Affine chart of `swCurve p a b`. -/
abbrev swAffCurve (p : ℕ) (a b : ZMod p) : WeierstrassCurve.Affine (ZMod p) :=
  swAffCurveK (ZMod p) a b

/-- The right-hand cubic `g(X) = X³ + a·X + b ∈ K[X]`. -/
noncomputable def swCubicK {K : Type*} [CommRing K] (a b : K) : K[X] :=
  Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b

noncomputable abbrev swCubic {p : ℕ} (a b : ZMod p) : (ZMod p)[X] := swCubicK a b

theorem swAffCurveK_equation_iff {K : Type*} [CommRing K] {a b x y : K} :
    (swAffCurveK K a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + a * x + b ↔ _
  constructor <;> intro h <;> linear_combination h

theorem swAffCurveK_negY {K : Type*} [CommRing K] {a b : K} (x y : K) :
    (swAffCurveK K a b).negY x y = -y := by
  unfold WeierstrassCurve.Affine.negY
  change -y - 0 * x - 0 = -y
  ring

theorem swAffCurveK_addX {K : Type*} [CommRing K] {a b : K} (x₁ x₂ ℓ : K) :
    (swAffCurveK K a b).addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  unfold WeierstrassCurve.Affine.addX
  change ℓ ^ 2 + 0 * ℓ - 0 - x₁ - x₂ = ℓ ^ 2 - x₁ - x₂
  ring

theorem swAffCurveK_addY {K : Type*} [CommRing K] {a b : K} (x₁ x₂ y₁ ℓ : K) :
    (swAffCurveK K a b).addY x₁ x₂ y₁ ℓ = ℓ * (x₁ - (ℓ ^ 2 - x₁ - x₂)) - y₁ := by
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, swAffCurveK_negY,
    swAffCurveK_addX]
  ring

theorem swCubicK_eval {K : Type*} [CommRing K] (a b x : K) :
    (swCubicK a b).eval x = x ^ 3 + a * x + b := by
  simp [swCubicK]

theorem swCubicK_natDegree {K : Type*} [Field K] (a b : K) :
    (swCubicK a b).natDegree = 3 := by
  have hlt : (Polynomial.C a * Polynomial.X + Polynomial.C b : K[X]).natDegree <
      (Polynomial.X ^ 3 : K[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
      omega
    · rw [Polynomial.natDegree_C]; omega
  unfold swCubicK
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

theorem swCubicK_ne_zero {K : Type*} [Field K] (a b : K) : swCubicK a b ≠ 0 := by
  intro h
  have hd := swCubicK_natDegree a b
  rw [h, Polynomial.natDegree_zero] at hd
  omega

/-- Affine `x`-coordinate of `k • G` on `swAffCurve p a b` (returns `0` at infinity). -/
noncomputable def swPtX {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (k : ℕ) : ZMod p :=
  match k • G with
  | .zero => 0
  | .some x _ _ => x

/-- Affine `y`-coordinate of `k • G` on `swAffCurve p a b` (returns `0` at infinity). -/
noncomputable def swPtY {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (k : ℕ) : ZMod p :=
  match k • G with
  | .zero => 0
  | .some _ y _ => y

theorem swPt_spec {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ hns : (swAffCurve p a b).Nonsingular (swPtX G k) (swPtY G k),
      k • G = WeierstrassCurve.Affine.Point.some (swPtX G k) (swPtY G k) hns := by
  have hne : k • G ≠ 0 := by
    intro h0
    have hdvd : n ∣ k := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  unfold swPtX swPtY
  cases hP : k • G with
  | zero => exact absurd hP hne
  | some x y hns => exact ⟨hns, rfl⟩

theorem swPt_equation {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (swPtY G k) ^ 2 = (swPtX G k) ^ 3 + a * (swPtX G k) + b := by
  rcases swPt_spec hord hk1 hkn with ⟨hns, _⟩
  exact swAffCurveK_equation_iff.mp hns.1

theorem swPt_neg_eq {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {k : ℕ} (hkn : k < n) :
    (n - k) • G = -(k • G) := by
  have hsum : (n - k) • G + k • G = 0 := by
    rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hkn), ← hord, addOrderOf_nsmul_eq_zero]
  exact eq_neg_of_add_eq_zero_left hsum

theorem swPt_neg_coords {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    swPtX G (n - k) = swPtX G k ∧ swPtY G (n - k) = -(swPtY G k) := by
  rcases swPt_spec hord hk1 hkn with ⟨hns, hP⟩
  rcases swPt_spec hord (by omega : 1 ≤ n - k) (by omega : n - k < n) with ⟨hns', hP'⟩
  have hneg : (n - k) • G = -(k • G) := swPt_neg_eq hord hkn
  rw [hP', hP, WeierstrassCurve.Affine.Point.neg_some] at hneg
  injection hneg with hx hy
  rw [swAffCurveK_negY] at hy
  exact ⟨hx, hy⟩

theorem swPt_inj_on_Ico {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {k₁ k₂ : ℕ} (h1 : k₁ < n) (h2 : k₂ < n) (heq : k₁ • G = k₂ • G) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h0 : (k₂ - k₁) • G = 0 := by
      have : (k₂ - k₁) • G + k₁ • G = 0 + k₁ • G := by
        rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hlt), zero_add, heq]
      exact add_right_cancel this
    have hdvd : n ∣ (k₂ - k₁) := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · have h0 : (k₁ - k₂) • G = 0 := by
      have : (k₁ - k₂) • G + k₂ • G = 0 + k₂ • G := by
        rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hgt), zero_add, heq]
      exact add_right_cancel this
    have hdvd : n ∣ (k₁ - k₂) := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

theorem swPtY_ne_zero_of_odd_order {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n) (hodd : Odd n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    swPtY G k ≠ 0 := by
  intro hy0
  rcases swPt_spec hord hk1 hkn with ⟨hns, hP⟩
  have hneg := swPt_neg_coords hord hk1 hkn
  have hnk_eq : (n - k) • G = k • G := by
    rcases swPt_spec hord (by omega : 1 ≤ n - k) (by omega : n - k < n) with ⟨hns', hP'⟩
    rw [hP', hP]
    have hx : swPtX G (n - k) = swPtX G k := hneg.1
    have hy : swPtY G (n - k) = swPtY G k := by rw [hneg.2, hy0, neg_zero]
    congr 1
  have hkeq : n - k = k := swPt_inj_on_Ico hord (by omega) hkn hnk_eq
  rcases hodd with ⟨m, hm⟩
  omega

theorem swPtX_eq_iff {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {k₁ k₂ : ℕ} (h1a : 1 ≤ k₁) (h1b : k₁ < n) (h2a : 1 ≤ k₂) (h2b : k₂ < n)
    (hx : swPtX G k₁ = swPtX G k₂) :
    k₁ = k₂ ∨ k₁ = n - k₂ := by
  have heq1 := swPt_equation hord h1a h1b
  have heq2 := swPt_equation hord h2a h2b
  rw [hx] at heq1
  have hy2 : (swPtY G k₁) ^ 2 = (swPtY G k₂) ^ 2 := by rw [heq1, heq2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy | hy
  · left
    apply swPt_inj_on_Ico hord h1b h2b
    rcases swPt_spec hord h1a h1b with ⟨hns1, hP1⟩
    rcases swPt_spec hord h2a h2b with ⟨hns2, hP2⟩
    rw [hP1, hP2]
    congr 1
  · right
    apply swPt_inj_on_Ico hord h1b (by omega : n - k₂ < n)
    rcases swPt_spec hord h1a h1b with ⟨hns1, hP1⟩
    rcases swPt_spec hord (by omega : 1 ≤ n - k₂) (by omega : n - k₂ < n) with ⟨hns2, hP2⟩
    have hneg := swPt_neg_coords hord h2a h2b
    rw [hP1, hP2]
    have hx' : swPtX G k₁ = swPtX G (n - k₂) := by rw [hx, hneg.1]
    have hy' : swPtY G k₁ = swPtY G (n - k₂) := by rw [hy, hneg.2]
    congr 1

/-- Pure-integer finite Cauchy–Schwarz inequality: `(∑ x ∈ s, f x)² ≤ s.card * ∑ x ∈ s, (f x)²`. -/
theorem nat_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, f x ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexpand : ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
      2 * ((s.card : ℤ) * (∑ x ∈ s, (f x : ℤ) ^ 2) - (∑ x ∈ s, (f x : ℤ)) ^ 2) := by
    have hsub : ∀ x y : α, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
        (f x : ℤ) ^ 2 + (f y : ℤ) ^ 2 - 2 * ((f x : ℤ) * (f y : ℤ)) := fun x y => by ring
    simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hexpand] at hnonneg
  have hle : (∑ x ∈ s, (f x : ℤ)) ^ 2 ≤ (s.card : ℤ) * (∑ x ∈ s, (f x : ℤ) ^ 2) := by linarith
  exact_mod_cast hle

private theorem lin_natDegree_le_one {K : Type*} [Field K] (u v : K) :
    (Polynomial.C u * Polynomial.X + Polynomial.C v : K[X]).natDegree ≤ 1 := by
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact Polynomial.natDegree_X_le

private theorem poly_eq_zero_of_natDegree_le_one_two_roots {K : Type*} [Field K]
    {P : K[X]} (hdeg : P.natDegree ≤ 1) {x₁ x₂ : K} (hne : x₁ ≠ x₂)
    (h1 : P.eval x₁ = 0) (h2 : P.eval x₂ = 0) : P = 0 := by
  classical
  by_contra hP0
  have hsub : ({x₁, x₂} : Finset K) ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  have hcard : 2 ≤ P.roots.toFinset.card := by
    rw [← Finset.card_pair hne]
    exact Finset.card_le_card hsub
  have hroots : P.roots.toFinset.card ≤ P.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
  omega

/-- Self-contained Semaev `f_3` helper polynomial `N(X)` for `x(P + R) = x(P) + γ`. -/
noncomputable def shiftN {p : ℕ} (a b xR : ZMod p) : (ZMod p)[X] :=
  Polynomial.C xR * Polynomial.X ^ 2 +
    Polynomial.C (xR ^ 2 + a) * Polynomial.X +
    Polynomial.C (a * xR + 2 * b)

/-- Self-contained Semaev `f_3` helper polynomial `Q(X)`. -/
noncomputable def shiftQ {p : ℕ} (a b xR : ZMod p) : (ZMod p)[X] :=
  (Polynomial.C xR * Polynomial.X - Polynomial.C a) ^ 2 -
    Polynomial.C (4 * b) * (Polynomial.X + Polynomial.C xR)

/-- Semaev elimination polynomial for `x(P + R) = x(P) + γ`, degree `≤ 4`. -/
noncomputable def shiftAddSemaevPoly {p : ℕ} (a b xR γ : ZMod p) : (ZMod p)[X] :=
  (Polynomial.X - Polynomial.C xR) ^ 2 * (Polynomial.X + Polynomial.C γ) ^ 2 -
    2 * shiftN a b xR * (Polynomial.X + Polynomial.C γ) +
    shiftQ a b xR

private theorem shiftN_natDegree_le_two {p : ℕ} (a b xR : ZMod p) :
    (shiftN a b xR).natDegree ≤ 2 := by
  unfold shiftN
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_pow_le 2
  · refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact le_trans Polynomial.natDegree_X_le (by omega)

private theorem shiftQ_natDegree_le_two {p : ℕ} (a b xR : ZMod p) :
    (shiftQ a b xR).natDegree ≤ 2 := by
  unfold shiftQ
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · refine le_trans Polynomial.natDegree_pow_le ?_
    have h1 : (Polynomial.C xR * Polynomial.X - Polynomial.C a : (ZMod p)[X]).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le
    omega
  · refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    exact le_trans Polynomial.natDegree_X_le (by omega)

theorem shiftAddSemaevPoly_natDegree_le_four {p : ℕ} (a b xR γ : ZMod p) :
    (shiftAddSemaevPoly a b xR γ).natDegree ≤ 4 := by
  unfold shiftAddSemaevPoly
  have hXR : ((Polynomial.X - Polynomial.C xR : (ZMod p)[X]) ^ 2).natDegree ≤ 2 := by
    refine le_trans Polynomial.natDegree_pow_le ?_
    have h1 : (Polynomial.X - Polynomial.C xR : (ZMod p)[X]).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le Polynomial.natDegree_X_le (by simp))
    omega
  have hG1 : (Polynomial.X + Polynomial.C γ : (ZMod p)[X]).natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_add_le _ _) (max_le Polynomial.natDegree_X_le (by simp))
  have hG2 : ((Polynomial.X + Polynomial.C γ : (ZMod p)[X]) ^ 2).natDegree ≤ 2 :=
    le_trans Polynomial.natDegree_pow_le (by omega)
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.natDegree_mul_le (by omega)
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have h2 : (2 * shiftN a b xR).natDegree ≤ 2 := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_ofNat 2, zero_add]
        exact shiftN_natDegree_le_two a b xR
      omega
  · exact le_trans (shiftQ_natDegree_le_two a b xR) (by omega)

theorem shiftAddSemaevPoly_ne_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b xR yR γ : ZMod p} (hR : yR ^ 2 = xR ^ 3 + a * xR + b) (hyR : yR ≠ 0) :
    shiftAddSemaevPoly a b xR γ ≠ 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  set H : (ZMod p)[X] :=
    (Polynomial.X - Polynomial.C xR) ^ 2 * (Polynomial.X + Polynomial.C γ) - shiftN a b xR
  have hid : (Polynomial.X - Polynomial.C xR) ^ 2 * shiftAddSemaevPoly a b xR γ =
      H ^ 2 - Polynomial.C (4 * yR ^ 2) * swCubic a b := by
    have hC4 : Polynomial.C (4 * yR ^ 2) =
        4 * (Polynomial.C xR ^ 3 + Polynomial.C a * Polynomial.C xR + Polynomial.C b) := by
      rw [hR]; simp only [map_mul, map_add, map_pow, map_ofNat]
    rw [hC4]
    dsimp only [H]
    unfold shiftAddSemaevPoly shiftN shiftQ swCubic swCubicK
    simp only [map_mul, map_add, map_pow, map_ofNat]
    ring
  intro hS0
  rw [hS0, mul_zero] at hid
  have heq : H ^ 2 = Polynomial.C (4 * yR ^ 2) * swCubic a b := sub_eq_zero.mp hid.symm
  have hc4ne : (4 * yR ^ 2 : ZMod p) ≠ 0 := by
    have h4 : (4 : ZMod p) = 2 * 2 := by ring
    rw [h4]
    exact mul_ne_zero (mul_ne_zero h2ne h2ne) (pow_ne_zero 2 hyR)
  have hgne : swCubic a b ≠ 0 := swCubicK_ne_zero a b
  have hrhs_ne : Polynomial.C (4 * yR ^ 2) * swCubic a b ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hc4ne) hgne
  have hdeg_lhs : (H ^ 2).natDegree = 2 * H.natDegree := Polynomial.natDegree_pow H 2
  have hdeg_rhs : (Polynomial.C (4 * yR ^ 2) * swCubic a b).natDegree = 3 := by
    rw [Polynomial.natDegree_C_mul hc4ne, swCubicK_natDegree]
  have hdeg_eq : 2 * H.natDegree = 3 := by rw [← hdeg_lhs, ← hdeg_rhs, heq]
  omega

/-- Self-contained Abel–Jacobi shift cap `≤ 4` for `x(P + sG) = x(P) + γ` on odd-order curves (`p ≥ 5`). -/
theorem shift_add_cap_le_four {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    (hord : addOrderOf G = n) (hodd : Odd n)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n) (γ : ZMod p) :
    ((Finset.Ico 1 n).filter (fun k =>
      k + s ≠ n ∧ swPtX G ((k + s) % n) = swPtX G k + γ)).card ≤ 4 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  set xR := swPtX G s
  set yR := swPtY G s
  have hReq : yR ^ 2 = xR ^ 3 + a * xR + b := swPt_equation hord hs1 hsn
  have hyR : yR ≠ 0 := swPtY_ne_zero_of_odd_order hord hodd hs1 hsn
  set S_poly := shiftAddSemaevPoly a b xR γ
  have hSne : S_poly ≠ 0 := shiftAddSemaevPoly_ne_zero hp5 hReq hyR
  have hSdeg : S_poly.natDegree ≤ 4 := shiftAddSemaevPoly_natDegree_le_four a b xR γ
  set Sol := (Finset.Ico 1 n).filter (fun k =>
    k + s ≠ n ∧ swPtX G ((k + s) % n) = swPtX G k + γ)
  have hsum_rel : ∀ k : ℕ, 1 ≤ k → k < n → k + s ≠ n →
      (1 ≤ (k + s) % n ∧ (k + s) % n < n) ∧ ((k + s) % n) • G = k • G + s • G := by
    intro k hk1 hkn hks
    have hlt : (k + s) % n < n := Nat.mod_lt _ (by omega)
    have hpos : 1 ≤ (k + s) % n := by
      by_contra h0
      have hdvd : n ∣ (k + s) := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hdvd with ⟨q, hq⟩
      have hq1 : q = 1 := by nlinarith
      subst hq1; omega
    have hpt : ((k + s) % n) • G = k • G + s • G := by
      rw [← add_nsmul]
      conv_rhs => rw [← Nat.div_add_mod (k + s) n]
      rw [add_nsmul, mul_nsmul, ← hord, addOrderOf_nsmul_eq_zero, smul_zero, zero_add]
    exact ⟨⟨hpos, hlt⟩, hpt⟩
  have hchord : ∀ k : ℕ, 1 ≤ k → k < n → k + s ≠ n →
      let x := swPtX G k
      let y := swPtY G k
      let x' := swPtX G ((k + s) % n)
      (x ≠ xR → (x - xR) ^ 2 * x' = (shiftN a b xR).eval x - 2 * yR * y) ∧
      (x = xR → k = s ∧ 4 * yR ^ 2 * x' = (shiftQ a b xR).eval xR) := by
    intro k hk1 hkn hks
    dsimp only
    rcases hsum_rel k hk1 hkn hks with ⟨⟨hk'1, hk'n⟩, hpt⟩
    rcases swPt_spec hord hk1 hkn with ⟨hns1, hP1⟩
    rcases swPt_spec hord hs1 hsn with ⟨hnsR, hPR⟩
    rcases swPt_spec hord hk'1 hk'n with ⟨hns', hP'⟩
    have hEq1 : (swPtY G k) ^ 2 = (swPtX G k) ^ 3 + a * (swPtX G k) + b :=
      swPt_equation hord hk1 hkn
    constructor
    · intro hne
      rw [hP', hP1, hPR] at hpt
      have hadd := WeierstrassCurve.Affine.Point.add_some (fun hxy => hne hxy.1)
        (h₁ := hns1) (h₂ := hnsR)
      rw [hadd] at hpt
      injection hpt with hx' _
      rw [swAffCurveK_addX, WeierstrassCurve.Affine.slope_of_X_ne hne] at hx'
      have hsub_ne : swPtX G k - xR ≠ 0 := sub_ne_zero.mpr hne
      have hmul : (swPtX G k - xR) ^ 2 * swPtX G ((k + s) % n) =
          (swPtY G k - yR) ^ 2 - (swPtX G k + xR) * (swPtX G k - xR) ^ 2 := by
        rw [hx']; field_simp [hsub_ne]; ring
      rw [hmul]
      unfold shiftN
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      linear_combination hEq1 + hReq
    · intro heq
      have hks_eq : k = s := by
        rcases swPtX_eq_iff hord hk1 hkn hs1 hsn heq with rfl | hnk
        · rfl
        · omega
      subst hks_eq
      refine ⟨rfl, ?_⟩
      rw [hP', hPR] at hpt
      have hyneg : yR ≠ (swAffCurve p a b).negY xR yR := by
        rw [swAffCurveK_negY]
        intro hneg
        have h2y : 2 * yR = 0 := by linear_combination hneg
        exact hyR ((mul_eq_zero.mp h2y).resolve_left h2ne)
      have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne hyneg (h₁ := hnsR) (h₂ := hnsR)
      rw [hadd] at hpt
      injection hpt with hx' _
      rw [swAffCurveK_addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg, swAffCurveK_negY] at hx'
      have hsl : (3 * xR ^ 2 + 2 * 0 * xR + a - 0 * yR) / (yR - -yR) =
          (3 * xR ^ 2 + a) / (2 * yR) := by congr 1 <;> ring
      change swPtX G ((k + k) % n) =
        ((3 * xR ^ 2 + 2 * 0 * xR + a - 0 * yR) / (yR - -yR)) ^ 2 - xR - xR at hx'
      rw [hsl] at hx'
      have h2y_ne : 2 * yR ≠ 0 := mul_ne_zero h2ne hyR
      have hmul : 4 * yR ^ 2 * swPtX G ((k + k) % n) =
          (3 * xR ^ 2 + a) ^ 2 - 8 * xR * yR ^ 2 := by
        rw [hx']; field_simp [h2y_ne]; ring
      rw [hmul]
      unfold shiftQ
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination -8 * xR * hReq
  have hmaps : ∀ k ∈ Sol, swPtX G k ∈ S_poly.roots.toFinset := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hr := Finset.mem_Ico.mp hk'.1
    rcases hk'.2 with ⟨hks, hmob⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hSne, Polynomial.IsRoot.def]
    set x := swPtX G k
    set y := swPtY G k
    have hEq1 : y ^ 2 = x ^ 3 + a * x + b := swPt_equation hord hr.1 hr.2
    rcases hchord k hr.1 hr.2 hks with ⟨hneq, heq⟩
    by_cases hxxR : x = xR
    · rcases heq hxxR with ⟨rfl, h4y⟩
      have hNxR : (shiftN a b xR).eval xR = 2 * yR ^ 2 := by
        unfold shiftN
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        linear_combination -2 * hReq
      unfold S_poly shiftAddSemaevPoly
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
      rw [hNxR, ← h4y]
      linear_combination 4 * yR ^ 2 * hmob
    · have hlin := hneq hxxR
      have hsub_ne : x - xR ≠ 0 := sub_ne_zero.mpr hxxR
      have hS_mul : (x - xR) ^ 2 * S_poly.eval x =
          ((x - xR) ^ 2 * (x + γ) - (shiftN a b xR).eval x) ^ 2 -
          4 * yR ^ 2 * (x ^ 3 + a * x + b) := by
        unfold S_poly shiftAddSemaevPoly shiftN shiftQ
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
        linear_combination 4 * (x ^ 3 + a * x + b) * hReq
      have hdiff : (x - xR) ^ 2 * (x + γ) - (shiftN a b xR).eval x = -2 * yR * y := by
        linear_combination -(x - xR) ^ 2 * hmob + hlin
      rw [hdiff] at hS_mul
      have hzero : (x - xR) ^ 2 * S_poly.eval x = 0 := by
        rw [hS_mul]
        linear_combination 4 * yR ^ 2 * hEq1
      exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hsub_ne)
  have hinj : Set.InjOn (swPtX G) (Sol : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hx_eq
    have hk₁' := Finset.mem_filter.mp hk₁
    have hk₂' := Finset.mem_filter.mp hk₂
    have hr₁ := Finset.mem_Ico.mp hk₁'.1
    have hr₂ := Finset.mem_Ico.mp hk₂'.1
    rcases hk₁'.2 with ⟨hks₁, hmob₁⟩
    rcases hk₂'.2 with ⟨hks₂, hmob₂⟩
    rcases hchord k₁ hr₁.1 hr₁.2 hks₁ with ⟨hneq₁, heq₁⟩
    rcases hchord k₂ hr₂.1 hr₂.2 hks₂ with ⟨hneq₂, heq₂⟩
    by_cases hxxR : swPtX G k₁ = xR
    · exact (heq₁ hxxR).1.trans (heq₂ (hx_eq.symm.trans hxxR)).1.symm
    · have hxxR₂ : swPtX G k₂ ≠ xR := by rwa [← hx_eq]
      have h1 := hneq₁ hxxR
      have h2 := hneq₂ hxxR₂
      have hy_eq : swPtY G k₁ = swPtY G k₂ := by
        have hmul : 2 * yR * (swPtY G k₁ - swPtY G k₂) = 0 := by
          have h1' : 2 * yR * swPtY G k₁ =
              (shiftN a b xR).eval (swPtX G k₁) - (swPtX G k₁ + γ) * (swPtX G k₁ - xR) ^ 2 := by
            linear_combination -(swPtX G k₁ - xR) ^ 2 * hmob₁ + h1
          have h2' : 2 * yR * swPtY G k₂ =
              (shiftN a b xR).eval (swPtX G k₁) - (swPtX G k₁ + γ) * (swPtX G k₁ - xR) ^ 2 := by
            rw [hx_eq]
            linear_combination -(swPtX G k₂ - xR) ^ 2 * hmob₂ + h2
          linear_combination h1' - h2'
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h2ne hyR))
      apply swPt_inj_on_Ico hord hr₁.2 hr₂.2
      rcases swPt_spec hord hr₁.1 hr₁.2 with ⟨hns1, hP1⟩
      rcases swPt_spec hord hr₂.1 hr₂.2 with ⟨hns2, hP2⟩
      rw [hP1, hP2]; congr 1
  calc Sol.card
      ≤ S_poly.roots.toFinset.card := Finset.card_le_card_of_injOn (swPtX G) hmaps hinj
    _ ≤ S_poly.natDegree := le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
    _ ≤ 4 := hSdeg

/-- Self-contained Elliptic Almost-Sidon Lemma: unordered distinct pairs `{k₁ < k₂} ⊆ S` with
`k₁ + k₂ = s` on a lower-half line `x(k·G) = c·k + d` (`c ≠ 0`) have multiplicity `≤ 2`. -/
theorem elliptic_almost_sidon_sum_rep_le_two {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n) (hnp : n ≤ p)
    {c d : ZMod p} (hc : c ≠ 0) {S : Finset ℕ}
    (hS_lh : ∀ k ∈ S, 1 ≤ k ∧ 2 * k < n)
    (hS_line : ∀ k ∈ S, swPtX G k = c * (k : ZMod p) + d)
    (s : ℕ) :
    ((S ×ˢ S).filter (fun q => q.1 < q.2 ∧ q.1 + q.2 = s)).card ≤ 2 := by
  set Pairs := (S ×ˢ S).filter (fun q => q.1 < q.2 ∧ q.1 + q.2 = s)
  by_cases hemp : Pairs = ∅
  · rw [hemp]; simp
  · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨⟨k0a, k0b⟩, hk0_mem⟩
    have hk0' := Finset.mem_filter.mp hk0_mem
    have hk0_prod := Finset.mem_product.mp hk0'.1
    have h0a := hS_lh k0a hk0_prod.1
    have h0b := hS_lh k0b hk0_prod.2
    have hs1 : 1 ≤ s := by omega
    have hsn : s < n := by omega
    set xs := swPtX G s
    set ys := swPtY G s
    let slopeOf : ℕ × ℕ → ZMod p := fun q =>
      (swPtY G q.1 - swPtY G q.2) / (swPtX G q.1 - swPtX G q.2)
    have hpair_props : ∀ q ∈ Pairs,
        let x1 := swPtX G q.1
        let x2 := swPtX G q.2
        let ℓ := slopeOf q
        x1 ≠ x2 ∧
        ℓ ^ 2 = xs + c * (s : ZMod p) + 2 * d ∧
        swCubic a b - (Polynomial.C ℓ * (Polynomial.X - Polynomial.C xs) - Polynomial.C ys) ^ 2 =
          (Polynomial.X - Polynomial.C xs) * (Polynomial.X - Polynomial.C x1) *
            (Polynomial.X - Polynomial.C x2) := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hq_prod := Finset.mem_product.mp hq'.1
      have h1_lh := hS_lh q.1 hq_prod.1
      have h2_lh := hS_lh q.2 hq_prod.2
      have h1_line := hS_line q.1 hq_prod.1
      have h2_line := hS_line q.2 hq_prod.2
      have hlt : q.1 < q.2 := hq'.2.1
      have hsum : q.1 + q.2 = s := hq'.2.2
      have hne_zmod : (q.1 : ZMod p) ≠ (q.2 : ZMod p) := by
        intro heq
        have hv1 : (q.1 : ZMod p).val = q.1 := ZMod.val_natCast_of_lt (by omega)
        have hv2 : (q.2 : ZMod p).val = q.2 := ZMod.val_natCast_of_lt (by omega)
        have : q.1 = q.2 := hv1.symm.trans ((congrArg ZMod.val heq).trans hv2)
        omega
      have hx_ne : swPtX G q.1 ≠ swPtX G q.2 := by
        rw [h1_line, h2_line]
        intro heq
        have : c * ((q.1 : ZMod p) - (q.2 : ZMod p)) = 0 := by linear_combination heq
        exact hne_zmod (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc))
      rcases swPt_spec hord h1_lh.1 (by omega) with ⟨hns1, hP1⟩
      rcases swPt_spec hord h2_lh.1 (by omega) with ⟨hns2, hP2⟩
      rcases swPt_spec hord hs1 hsn with ⟨hnsS, hPS⟩
      have hadd_pt : q.1 • G + q.2 • G = s • G := by rw [← add_nsmul, hsum]
      rw [hP1, hP2, hPS] at hadd_pt
      have hadd_eq := WeierstrassCurve.Affine.Point.add_some (fun hxy => hx_ne hxy.1)
        (h₁ := hns1) (h₂ := hns2)
      rw [hadd_eq] at hadd_pt
      injection hadd_pt with hxs_eq hys_eq
      rw [swAffCurveK_addX, WeierstrassCurve.Affine.slope_of_X_ne hx_ne] at hxs_eq
      rw [swAffCurveK_addY, WeierstrassCurve.Affine.slope_of_X_ne hx_ne] at hys_eq
      set ℓ := slopeOf q
      have hxs : xs = ℓ ^ 2 - swPtX G q.1 - swPtX G q.2 := hxs_eq.symm
      have hys : ys = ℓ * (swPtX G q.1 - xs) - swPtY G q.1 := by rw [hxs]; exact hys_eq.symm
      have hℓ2 : ℓ ^ 2 = xs + c * (s : ZMod p) + 2 * d := by
        have hs_cast : (s : ZMod p) = (q.1 : ZMod p) + (q.2 : ZMod p) := by
          rw [← hsum, Nat.cast_add]
        rw [hs_cast]
        linear_combination -hxs + h1_line + h2_line
      set F : (ZMod p)[X] :=
        swCubic a b - (Polynomial.C ℓ * (Polynomial.X - Polynomial.C xs) - Polynomial.C ys) ^ 2
      set Prod3 : (ZMod p)[X] :=
        (Polynomial.X - Polynomial.C xs) * (Polynomial.X - Polynomial.C (swPtX G q.1)) *
          (Polynomial.X - Polynomial.C (swPtX G q.2))
      have hGdeg : (F - Prod3).natDegree ≤ 1 := by
        have hF_exp : F - Prod3 =
            Polynomial.C (a + 2 * ℓ ^ 2 * xs + 2 * ℓ * ys -
              (xs * swPtX G q.1 + xs * swPtX G q.2 + swPtX G q.1 * swPtX G q.2)) * Polynomial.X +
            Polynomial.C (b - (ℓ * xs + ys) ^ 2 + xs * swPtX G q.1 * swPtX G q.2) := by
          unfold F Prod3 swCubic swCubicK
          have hℓsq : Polynomial.C (ℓ ^ 2) =
              Polynomial.C xs + Polynomial.C (swPtX G q.1) + Polynomial.C (swPtX G q.2) := by
            have : ℓ ^ 2 = xs + swPtX G q.1 + swPtX G q.2 := by linear_combination -hxs
            rw [this, map_add, map_add]
          simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hℓsq ⊢
          linear_combination -Polynomial.X ^ 2 * hℓsq
        rw [hF_exp]; exact lin_natDegree_le_one _ _
      have hF1 : F.eval (swPtX G q.1) = 0 := by
        unfold F
        simp only [Polynomial.eval_sub, swCubicK_eval, Polynomial.eval_pow, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        have hy1_lin : ℓ * (swPtX G q.1 - xs) - ys = swPtY G q.1 := by linear_combination -hys
        rw [hy1_lin]
        linear_combination -(swPt_equation hord h1_lh.1 (by omega))
      have hF2 : F.eval (swPtX G q.2) = 0 := by
        unfold F
        simp only [Polynomial.eval_sub, swCubicK_eval, Polynomial.eval_pow, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        have hslope_mul : ℓ * (swPtX G q.1 - swPtX G q.2) = swPtY G q.1 - swPtY G q.2 :=
          div_mul_cancel₀ _ (sub_ne_zero.mpr hx_ne)
        have hy2_lin : ℓ * (swPtX G q.2 - xs) - ys = swPtY G q.2 := by
          linear_combination -hys - hslope_mul
        rw [hy2_lin]
        linear_combination -(swPt_equation hord h2_lh.1 (by omega))
      have hG1 : (F - Prod3).eval (swPtX G q.1) = 0 := by simp [Polynomial.eval_sub, hF1, Prod3]
      have hG2 : (F - Prod3).eval (swPtX G q.2) = 0 := by simp [Polynomial.eval_sub, hF2, Prod3]
      exact ⟨hx_ne, hℓ2, sub_eq_zero.mp (poly_eq_zero_of_natDegree_le_one_two_roots hGdeg hx_ne hG1 hG2)⟩
    have hinj_slope : Set.InjOn slopeOf (Pairs : Set (ℕ × ℕ)) := by
      intro q₁ hq₁ q₂ hq₂ hsl_eq
      rcases hpair_props q₁ hq₁ with ⟨_, _, hfac₁⟩
      rcases hpair_props q₂ hq₂ with ⟨_, _, hfac₂⟩
      rw [hsl_eq] at hfac₁
      have hEq3 : (Polynomial.X - Polynomial.C xs) *
          ((Polynomial.X - Polynomial.C (swPtX G q₁.1)) *
            (Polynomial.X - Polynomial.C (swPtX G q₁.2))) =
          (Polynomial.X - Polynomial.C xs) *
          ((Polynomial.X - Polynomial.C (swPtX G q₂.1)) *
            (Polynomial.X - Polynomial.C (swPtX G q₂.2))) := by
        rw [← mul_assoc, ← mul_assoc, ← hfac₁, hfac₂]
      have hEq2 := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero xs) hEq3
      have heval := congrArg (Polynomial.eval (swPtX G q₁.1)) hEq2
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self, zero_mul] at heval
      have hq₁' := Finset.mem_filter.mp hq₁
      have hq₂' := Finset.mem_filter.mp hq₂
      have h1a := Finset.mem_product.mp hq₁'.1
      have h2a := Finset.mem_product.mp hq₂'.1
      have hline_inj : ∀ k₁ ∈ S, ∀ k₂ ∈ S, swPtX G k₁ = swPtX G k₂ → k₁ = k₂ := by
        intro k₁ hk₁ k₂ hk₂ hx
        rw [hS_line k₁ hk₁, hS_line k₂ hk₂] at hx
        have : c * ((k₁ : ZMod p) - (k₂ : ZMod p)) = 0 := by linear_combination hx
        have hzeq : (k₁ : ZMod p) = (k₂ : ZMod p) :=
          sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc)
        have h1_lh := hS_lh k₁ hk₁
        have h2_lh := hS_lh k₂ hk₂
        have hv1 : (k₁ : ZMod p).val = k₁ := ZMod.val_natCast_of_lt (by omega)
        have hv2 : (k₂ : ZMod p).val = k₂ := ZMod.val_natCast_of_lt (by omega)
        exact hv1.symm.trans ((congrArg ZMod.val hzeq).trans hv2)
      rcases mul_eq_zero.mp heval.symm with hL | hR
      · have hk1_eq : q₁.1 = q₂.1 := hline_inj q₁.1 h1a.1 q₂.1 h2a.1 (sub_eq_zero.mp hL)
        have hk2_eq : q₁.2 = q₂.2 := by have := hq₁'.2.2; have := hq₂'.2.2; omega
        exact Prod.ext hk1_eq hk2_eq
      · have hk1_eq : q₁.1 = q₂.2 := hline_inj q₁.1 h1a.1 q₂.2 h2a.2 (sub_eq_zero.mp hR)
        have := hq₁'.2.1; have := hq₂'.2.1; have := hq₁'.2.2; have := hq₂'.2.2; omega
    set ℓ₀ := slopeOf (k0a, k0b)
    have hℓ₀_sq : ℓ₀ ^ 2 = xs + c * (s : ZMod p) + 2 * d := (hpair_props (k0a, k0b) hk0_mem).2.1
    have hmaps : ∀ q ∈ Pairs, slopeOf q ∈ ({ℓ₀, -ℓ₀} : Finset (ZMod p)) := by
      intro q hq
      have hsq : (slopeOf q) ^ 2 = ℓ₀ ^ 2 := (hpair_props q hq).2.1.trans hℓ₀_sq.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> simp [h]
    exact le_trans (Finset.card_le_card_of_injOn slopeOf hmaps hinj_slope) Finset.card_le_two

/-- Ordered pair-sum representation cap `≤ 5` (including a diagonal double `(k, k)`), derived
directly from `elliptic_almost_sidon_sum_rep_le_two`. -/
theorem elliptic_almost_sidon_ordered_sum_rep_le_five {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n) (hnp : n ≤ p)
    {c d : ZMod p} (hc : c ≠ 0) {S : Finset ℕ}
    (hS_lh : ∀ k ∈ S, 1 ≤ k ∧ 2 * k < n)
    (hS_line : ∀ k ∈ S, swPtX G k = c * (k : ZMod p) + d)
    (s : ℕ) :
    ((S ×ˢ S).filter (fun q => q.1 + q.2 = s)).card ≤ 5 := by
  set All := (S ×ˢ S).filter (fun q => q.1 + q.2 = s)
  set LtSet := (S ×ˢ S).filter (fun q => q.1 < q.2 ∧ q.1 + q.2 = s)
  set GtSet := (S ×ˢ S).filter (fun q => q.2 < q.1 ∧ q.1 + q.2 = s)
  set EqSet := (S ×ˢ S).filter (fun q => q.1 = q.2 ∧ q.1 + q.2 = s)
  have hlt_le : LtSet.card ≤ 2 := elliptic_almost_sidon_sum_rep_le_two hord hnp hc hS_lh hS_line s
  have hgt_eq : GtSet.card = LtSet.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hq
      simp only [GtSet, LtSet, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.1, by omega⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1
    · intro ⟨u, v⟩ hq
      simp only [LtSet, Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩,
        hq.2.1, by omega⟩, rfl⟩
  have heq_le : EqSet.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    ext <;> omega
  have hsub : All ⊆ LtSet ∪ EqSet ∪ GtSet := by
    intro ⟨u, v⟩ hq
    simp only [All, LtSet, EqSet, GtSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product] at hq ⊢
    rcases lt_trichotomy u v with hlt | heq | hgt
    · left; left; exact ⟨hq.1, hlt, hq.2⟩
    · left; right; exact ⟨hq.1, heq, hq.2⟩
    · right; exact ⟨hq.1, hgt, hq.2⟩
  calc All.card
      ≤ (LtSet ∪ EqSet ∪ GtSet).card := Finset.card_le_card hsub
    _ ≤ (LtSet ∪ EqSet).card + GtSet.card := Finset.card_union_le _ _
    _ ≤ LtSet.card + EqSet.card + GtSet.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 2 + 1 + 2 := by omega
    _ = 5 := rfl

end SharedInfra

/-! ## Section 1 (`[ADVANCE 1]`): Conditional `E_3(S) → M ≪ n^{1/(2+2ε)} → B ≫ n^{1-1/(2+2ε)}` Master Pipeline & Popular-Translate Anatomy -/

section Advance1Pipeline

/-- Ordered triple-sum representation count `r_3(S, H) = #{(a,b,c) ∈ S³ : a + b + c = H}`. -/
def r3 (S : Finset ℕ) (H : ℕ) : ℕ :=
  ((S ×ˢ S ×ˢ S).filter (fun t => t.1 + t.2.1 + t.2.2 = H)).card

/-- Additive triple energy `E_3(S) = #{(a,b,c,d,e,f) ∈ S⁶ : a + b + c = d + e + f}`. -/
def E3 (S : Finset ℕ) : ℕ :=
  (((S ×ˢ S ×ˢ S) ×ˢ (S ×ˢ S ×ˢ S)).filter
    (fun p => p.1.1 + p.1.2.1 + p.1.2.2 = p.2.1 + p.2.2.1 + p.2.2.2)).card

/-- Pair-sum set `T = S + S ⊆ ℕ`. -/
def pairSumSet (S : Finset ℕ) : Finset ℕ :=
  (S ×ˢ S).image (fun q => q.1 + q.2)

/-- Cross additive energy `E(S, T) = #{(a, s, b, t) ∈ S × T × S × T : a + s = b + t}`. -/
def E_ST (S T : Finset ℕ) : ℕ :=
  (((S ×ˢ T) ×ˢ (S ×ˢ T)).filter (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2)).card

/-- `E_3(S)` equals `∑ H ∈ I, r3(S, H)²` whenever `I` contains all sums `a + b + c` (`a,b,c ∈ S`). -/
theorem E3_eq_sum_r3_sq (S I : Finset ℕ)
    (hI : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b + c ∈ I) :
    E3 S = ∑ H ∈ I, (r3 S H) ^ 2 := by
  unfold E3 r3
  set Tri := S ×ˢ S ×ˢ S
  have hpart : (Tri ×ˢ Tri).filter (fun p => p.1.1 + p.1.2.1 + p.1.2.2 = p.2.1 + p.2.2.1 + p.2.2.2) =
      I.biUnion (fun H =>
        (Tri.filter (fun t => t.1 + t.2.1 + t.2.2 = H)) ×ˢ
        (Tri.filter (fun t => t.1 + t.2.1 + t.2.2 = H))) := by
    ext ⟨t₁, t₂⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨ht₁, ht₂⟩, heq⟩
      have h1 : t₁.1 ∈ S ∧ t₁.2.1 ∈ S ∧ t₁.2.2 ∈ S := by
        simpa [Tri, Finset.mem_product] using ht₁
      exact ⟨t₁.1 + t₁.2.1 + t₁.2.2, hI _ h1.1 _ h1.2.1 _ h1.2.2, ⟨ht₁, rfl⟩, ⟨ht₂, heq.symm⟩⟩
    · rintro ⟨H, _, ⟨ht₁, h1⟩, ⟨ht₂, h2⟩⟩
      exact ⟨⟨ht₁, ht₂⟩, h1.trans h2.symm⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.card_product, sq]
  · intro H₁ _ H₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
    exact hne (h1.symm.trans h2)

/-- **`[ADVANCE 1A]` — Exact Lower-Half Cauchy Lower Bound (`2 M^6 ≤ 3 n · E_3(S)` and `M^6 ≤ 3 n · E_3(S)`):**
For ANY lower-half scalar set `S ⊆ {k | 1 ≤ k ∧ 2 * k < n}`, all triple sums lie in an interval
of length `≤ 3 n / 2`, forcing `2 * S.card ^ 6 ≤ 3 * n * E3 S` and `S.card ^ 6 ≤ 3 * n * E3 S`. -/
theorem e3_cauchy_lower_bound {n : ℕ} {S : Finset ℕ}
    (hS_lh : ∀ k ∈ S, 1 ≤ k ∧ 2 * k < n) :
    2 * S.card ^ 6 ≤ 3 * n * E3 S ∧ S.card ^ 6 ≤ 3 * n * E3 S := by
  set L := 3 * ((n - 1) / 2)
  set I := Finset.Ico 3 (L + 1)
  have hI : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b + c ∈ I := by
    intro a ha b hb c hc
    have h1 := hS_lh a ha; have h2 := hS_lh b hb; have h3 := hS_lh c hc
    rw [Finset.mem_Ico]; omega
  have hE3 : E3 S = ∑ H ∈ I, (r3 S H) ^ 2 := E3_eq_sum_r3_sq S I hI
  have hsum_r3 : ∑ H ∈ I, r3 S H = S.card ^ 3 := by
    unfold r3
    rw [← Finset.card_biUnion]
    · have hEq : I.biUnion (fun H => (S ×ˢ S ×ˢ S).filter (fun t => t.1 + t.2.1 + t.2.2 = H)) =
          S ×ˢ S ×ˢ S := by
        ext ⟨a, b, c⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨_, _, hmem, _⟩; exact hmem
        · intro ⟨ha, hb, hc⟩; exact ⟨a + b + c, hI a ha b hb c hc, ⟨ha, hb, hc⟩, rfl⟩
      rw [hEq, Finset.card_product, Finset.card_product]; ring
    · intro H₁ _ H₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      exact hne ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
  have hcs := nat_sq_sum_le_card_mul_sum_sq I (r3 S)
  rw [hsum_r3, ← hE3] at hcs
  have hcardI : 2 * I.card ≤ 3 * n := by
    simp only [I, Nat.card_Ico, L]; omega
  have hpow : (S.card ^ 3) ^ 2 = S.card ^ 6 := by ring
  rw [hpow] at hcs
  have hsharp : 2 * S.card ^ 6 ≤ 3 * n * E3 S := by
    calc 2 * S.card ^ 6
        ≤ 2 * (I.card * E3 S) := Nat.mul_le_mul_left 2 hcs
      _ = (2 * I.card) * E3 S := by ring
      _ ≤ (3 * n) * E3 S := Nat.mul_le_mul_right (E3 S) hcardI
  exact ⟨hsharp, by omega⟩

/-- **`[ADVANCE 1B]` — Exact Pair-Energy Reduction (`E_3(S) ≤ 25 · E(S, S + S)`):**
Using `elliptic_almost_sidon_ordered_sum_rep_le_five`, every additive quadruple `a + s = b + t`
with `a, b ∈ S` and `s, t ∈ S + S` lifts to at most `5 × 5 = 25` ordered 6-tuples in `S⁶`. -/
theorem e3_le_25_mul_E_ST {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n) (hnp : n ≤ p)
    {c d : ZMod p} (hc : c ≠ 0) {S : Finset ℕ}
    (hS_lh : ∀ k ∈ S, 1 ≤ k ∧ 2 * k < n)
    (hS_line : ∀ k ∈ S, swPtX G k = c * (k : ZMod p) + d) :
    E3 S ≤ 25 * E_ST S (pairSumSet S) := by
  set T := pairSumSet S
  set Sol6 := ((S ×ˢ S ×ˢ S) ×ˢ (S ×ˢ S ×ˢ S)).filter
    (fun q => q.1.1 + q.1.2.1 + q.1.2.2 = q.2.1 + q.2.2.1 + q.2.2.2)
  set Sol4 := ((S ×ˢ T) ×ˢ (S ×ˢ T)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
  let proj : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun q => ((q.1.1, q.1.2.1 + q.1.2.2), (q.2.1, q.2.2.1 + q.2.2.2))
  have hmaps : ∀ q ∈ Sol6, proj q ∈ Sol4 := by
    intro ⟨⟨k1, k2, k3⟩, ⟨k4, k5, k6⟩⟩ hq
    simp only [Sol6, Sol4, T, pairSumSet, proj, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image] at hq ⊢
    refine ⟨⟨⟨hq.1.1.1, ⟨(k2, k3), ⟨hq.1.1.2.1, hq.1.1.2.2⟩, rfl⟩⟩,
             ⟨hq.1.2.1, ⟨(k5, k6), ⟨hq.1.2.2.1, hq.1.2.2.2⟩, rfl⟩⟩⟩, ?_⟩
    omega
  have hfiber : ∀ w ∈ Sol4, (Sol6.filter (fun q => proj q = w)).card ≤ 25 := by
    intro ⟨⟨k1, s⟩, ⟨k4, t⟩⟩ _
    set F1 := (S ×ˢ S).filter (fun r => r.1 + r.2 = s)
    set F2 := (S ×ˢ S).filter (fun r => r.1 + r.2 = t)
    have h1 : F1.card ≤ 5 := elliptic_almost_sidon_ordered_sum_rep_le_five hord hnp hc hS_lh hS_line s
    have h2 : F2.card ≤ 5 := elliptic_almost_sidon_ordered_sum_rep_le_five hord hnp hc hS_lh hS_line t
    have hcard : (Sol6.filter (fun q => proj q = ((k1, s), (k4, t)))).card ≤ (F1 ×ˢ F2).card := by
      refine Finset.card_le_card_of_injOn (fun q => ((q.1.2.1, q.1.2.2), (q.2.2.1, q.2.2.2))) ?_ ?_
      · intro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ hq
        simp only [Finset.mem_coe, Sol6, proj, F1, F2, Finset.mem_filter, Finset.mem_product,
          Prod.mk.injEq] at hq ⊢
        exact ⟨⟨⟨hq.1.1.1.2.1, hq.1.1.1.2.2⟩, hq.2.1.2⟩, ⟨⟨hq.1.1.2.2.1, hq.1.1.2.2.2⟩, hq.2.2.2⟩⟩
      · intro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ hq1 ⟨⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩⟩ hq2 heq
        simp only [Finset.mem_coe, proj, Finset.mem_filter, Prod.mk.injEq] at hq1 hq2 heq
        have ha1 : a1 = k1 := hq1.2.1.1
        have hc1 : c1 = k1 := hq2.2.1.1
        have hb1 : b1 = k4 := hq1.2.2.1
        have hd1 : d1 = k4 := hq2.2.2.1
        rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        rw [ha1, hc1, hb1, hd1]
    calc (Sol6.filter (fun q => proj q = ((k1, s), (k4, t)))).card
        ≤ (F1 ×ˢ F2).card := hcard
      _ = F1.card * F2.card := Finset.card_product F1 F2
      _ ≤ 5 * 5 := Nat.mul_le_mul h1 h2
      _ = 25 := rfl
  have hpart : Sol6.card ≤ ∑ w ∈ Sol4, (Sol6.filter (fun q => proj q = w)).card := by
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro q hq
      exact Finset.mem_biUnion.mpr ⟨proj q, hmaps q hq, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
    · intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  calc E3 S = Sol6.card := rfl
    _ ≤ ∑ w ∈ Sol4, (Sol6.filter (fun q => proj q = w)).card := hpart
    _ ≤ ∑ _w ∈ Sol4, 25 := Finset.sum_le_sum hfiber
    _ = 25 * E_ST S T := by simp [Sol4, E_ST, T, Nat.mul_comm]

/-- Cyclic-subgroup curve graph `C = {(x(kG), kG) : 1 ≤ k < n} ⊆ 𝔽_p × E(𝔽_p)` (the full curve graph when `G` generates `E(𝔽_p)`). -/
noncomputable def curveGraph {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    [DecidableEq (swAffCurve p a b).Point]
    (G : (swAffCurve p a b).Point) : Finset (ZMod p × (swAffCurve p a b).Point) :=
  (Finset.Ico 1 n).image (fun k => (swPtX G k, k • G))

/-- Embedded line set `A = {(x(kG), kG) : k ∈ S} ⊆ 𝔽_p × E(𝔽_p)`. -/
noncomputable def lineGraphSet {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    [DecidableEq (swAffCurve p a b).Point]
    (G : (swAffCurve p a b).Point) (S : Finset ℕ) :
    Finset (ZMod p × (swAffCurve p a b).Point) :=
  S.image (fun k => (swPtX G k, k • G))

/-- Pair-sum set `T = A + A ⊆ 𝔽_p × E(𝔽_p)`. -/
def grpSumSet {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Finset G :=
  (A ×ˢ A).image (fun pq => pq.1 + pq.2)

/-- Translate incidence count `J_a = #{(s, t) ∈ T² : a + s - t ∈ C}` in `𝔽_p × E(𝔽_p)`. -/
def translateJ {G : Type*} [AddCommGroup G] [DecidableEq G]
    (C T : Finset G) (a_pt : G) : ℕ :=
  ((T ×ˢ T).filter (fun st => a_pt + st.1 - st.2 ∈ C)).card

/-- **`[ADVANCE 1C]` — Exact Translate-Incidence Reduction (`E_3(S) ≤ 25 · ∑_{a ∈ A} J_a`):**
In the abelian group `𝔽_p × E(𝔽_p)` with `A = {(x(kG), kG) : k ∈ S}`, `C = {(x(P), P) : P ≠ O}`,
and `T = A + A`, every lower-half quadruple in `E(S, S + S)` produces a translate incidence
`a + s - t ∈ A ⊆ C`, yielding `E_3(S) ≤ 25 · ∑_{a ∈ A} J_a` unconditionally! -/
theorem e3_le_25_mul_sum_J_a {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    [DecidableEq (swAffCurve p a b).Point]
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n) (hnp : n ≤ p)
    {c d : ZMod p} (hc : c ≠ 0) {S : Finset ℕ}
    (hS_lh : ∀ k ∈ S, 1 ≤ k ∧ 2 * k < n)
    (hS_line : ∀ k ∈ S, swPtX G k = c * (k : ZMod p) + d) :
    E3 S ≤ 25 * ∑ a_pt ∈ lineGraphSet G S,
      translateJ (curveGraph (n := n) G) (grpSumSet (lineGraphSet G S)) a_pt := by
  set A := lineGraphSet G S
  set T := grpSumSet A
  set C := curveGraph (n := n) G
  set TS := pairSumSet S
  have h1 := e3_le_25_mul_E_ST hord hnp hc hS_lh hS_line
  -- Map each ((k1, s), (k2, t)) in E_ST to (φ_A k1, (φ_T s, φ_T t))
  let φA : ℕ → ZMod p × (swAffCurve p a b).Point := fun k => (swPtX G k, k • G)
  let φT : ℕ → ZMod p × (swAffCurve p a b).Point := fun s => (c * (s : ZMod p) + 2 * d, s • G)
  have hφA_mem : ∀ k ∈ S, φA k ∈ A := fun k hk => Finset.mem_image.mpr ⟨k, hk, rfl⟩
  have hφA_inC : ∀ k ∈ S, φA k ∈ C := by
    intro k hk
    have hklh := hS_lh k hk
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨hklh.1, by omega⟩, rfl⟩
  have hφT_mem : ∀ s ∈ TS, φT s ∈ T := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨⟨k₁, k₂⟩, hmem, rfl⟩
    have h12 := Finset.mem_product.mp hmem
    refine Finset.mem_image.mpr ⟨(φA k₁, φA k₂), Finset.mem_product.mpr ⟨hφA_mem k₁ h12.1, hφA_mem k₂ h12.2⟩, ?_⟩
    ext
    · change swPtX G k₁ + swPtX G k₂ = c * ((k₁ + k₂ : ℕ) : ZMod p) + 2 * d
      rw [hS_line k₁ h12.1, hS_line k₂ h12.2, Nat.cast_add]; ring
    · change k₁ • G + k₂ • G = (k₁ + k₂) • G
      rw [add_nsmul]
  have hφT_lt : ∀ s ∈ TS, 1 ≤ s ∧ s < n := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨⟨k₁, k₂⟩, hmem, rfl⟩
    have h12 := Finset.mem_product.mp hmem
    have h1 := hS_lh k₁ h12.1; have h2 := hS_lh k₂ h12.2; omega
  have hE_le : E_ST S TS ≤ ∑ a_pt ∈ A, translateJ C T a_pt := by
    set Sol4 := ((S ×ˢ TS) ×ˢ (S ×ˢ TS)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
    set RHS := A.biUnion (fun a_pt => ((T ×ˢ T).filter (fun st => a_pt + st.1 - st.2 ∈ C)).image
      (fun st => (a_pt, st)))
    have hRHS_card : RHS.card = ∑ a_pt ∈ A, translateJ C T a_pt := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a_pt _ => ?_
        rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
        rfl
      · intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
    rw [← hRHS_card]
    refine Finset.card_le_card_of_injOn (fun q => (φA q.1.1, (φT q.1.2, φT q.2.2))) ?_ ?_
    · intro ⟨⟨k1, s⟩, ⟨k2, t⟩⟩ hq
      have hq' := Finset.mem_filter.mp hq
      have hp := Finset.mem_product.mp hq'.1
      have hp1 := Finset.mem_product.mp hp.1
      have hp2 := Finset.mem_product.mp hp.2
      refine Finset.mem_biUnion.mpr ⟨φA k1, hφA_mem k1 hp1.1, Finset.mem_image.mpr
        ⟨(φT s, φT t), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hφT_mem s hp1.2, hφT_mem t hp2.2⟩, ?_⟩, rfl⟩⟩
      have heq_pt : φA k1 + φT s - φT t = φA k2 := by
        have hsum_cast : ((k1 + s : ℕ) : ZMod p) = ((k2 + t : ℕ) : ZMod p) := by
          rw [hq'.2]
        have hsum_pt : (k1 + s) • G = (k2 + t) • G := by rw [hq'.2]
        ext
        · change swPtX G k1 + (c * (s : ZMod p) + 2 * d) - (c * (t : ZMod p) + 2 * d) = swPtX G k2
          rw [hS_line k1 hp1.1, hS_line k2 hp2.1]
          simp only [Nat.cast_add] at hsum_cast
          linear_combination c * hsum_cast
        · change k1 • G + s • G - t • G = k2 • G
          rw [← add_nsmul, hsum_pt, add_nsmul, add_sub_cancel_right]
      rw [heq_pt]
      exact hφA_inC k2 hp2.1
    · intro ⟨⟨k1, s1⟩, ⟨k2, t1⟩⟩ hq1 ⟨⟨j1, s2⟩, ⟨j2, t2⟩⟩ hq2 heq
      have hq1' := Finset.mem_filter.mp hq1
      have hq2' := Finset.mem_filter.mp hq2
      have hp1a := Finset.mem_product.mp (Finset.mem_product.mp hq1'.1).1
      have hp1b := Finset.mem_product.mp (Finset.mem_product.mp hq1'.1).2
      have hp2a := Finset.mem_product.mp (Finset.mem_product.mp hq2'.1).1
      have hp2b := Finset.mem_product.mp (Finset.mem_product.mp hq2'.1).2
      rcases Prod.mk.inj heq with ⟨hk1_eq, hst_eq⟩
      rcases Prod.mk.inj hst_eq with ⟨hs_eq, ht_eq⟩
      have hk1 : k1 = j1 := swPt_inj_on_Ico hord (by have := hS_lh k1 hp1a.1; omega)
        (by have := hS_lh j1 hp2a.1; omega) (Prod.mk.inj hk1_eq).2
      have hs : s1 = s2 := swPt_inj_on_Ico hord (hφT_lt s1 hp1a.2).2 (hφT_lt s2 hp2a.2).2
        (Prod.mk.inj hs_eq).2
      have ht : t1 = t2 := swPt_inj_on_Ico hord (hφT_lt t1 hp1b.2).2 (hφT_lt t2 hp2b.2).2
        (Prod.mk.inj ht_eq).2
      have h1sum : k1 + s1 = k2 + t1 := hq1'.2
      have h2sum : j1 + s2 = j2 + t2 := hq2'.2
      have hk2 : k2 = j2 := by omega
      subst hk1; subst hs; subst ht; subst hk2; rfl
  exact le_trans h1 (Nat.mul_le_mul_left 25 hE_le)

/-- **`[ADVANCE 1D-i]` — Unconditional Curve-Translate Intersection Cap `|(C + d₁) ∩ (C + d₂)| ≤ 4`:**
On ANY odd-order smooth short Weierstrass curve over `𝔽_p` (`p ≥ 5`), two distinct translates
`C + d₁` and `C + d₂` of the curve graph `C = {(x(P), P) : P ≠ O}` in `𝔽_p × E(𝔽_p)` intersect
in **at most `4` points** (`K_{2, 5}`-free incidence graph!). -/
theorem curve_translate_inter_le_four {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} [DecidableEq (swAffCurve p a b).Point]
    {G : (swAffCurve p a b).Point}
    (hord : addOrderOf G = n) (hodd : Odd n)
    (d₁ d₂ : ZMod p × (swAffCurve p a b).Point) (hne : d₁ ≠ d₂) :
    (((curveGraph (n := n) G).image (fun z => z + d₁)) ∩
      ((curveGraph (n := n) G).image (fun z => z + d₂))).card ≤ 4 := by
  set C := curveGraph (n := n) G
  set Inter := (C.image (fun z => z + d₁)) ∩ (C.image (fun z => z + d₂))
  by_cases hemp : Inter = ∅
  · rw [hemp]; simp
  · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨z₀, hz₀⟩
    have hz₀_1 := (Finset.mem_inter.mp hz₀).1
    have hz₀_2 := (Finset.mem_inter.mp hz₀).2
    rcases Finset.mem_image.mp hz₀_1 with ⟨c₁, hc₁, hcz₁⟩
    rcases Finset.mem_image.mp hz₀_2 with ⟨c₂, hc₂, hcz₂⟩
    rcases Finset.mem_image.mp hc₁ with ⟨k₁₀, hk₁₀, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨k₂₀, hk₂₀, rfl⟩
    have hr₁₀ := Finset.mem_Ico.mp hk₁₀
    have hr₂₀ := Finset.mem_Ico.mp hk₂₀
    -- Shift Δ := d₁ - d₂ = c₂ - c₁ has group component s • G with 1 ≤ s < n!
    have hdiff_eq : (swPtX G k₂₀ - swPtX G k₁₀, k₂₀ • G - k₁₀ • G) = d₁ - d₂ := by
      have : (swPtX G k₁₀, k₁₀ • G) + d₁ = (swPtX G k₂₀, k₂₀ • G) + d₂ := hcz₁.trans hcz₂.symm
      ext
      · have h1 := (Prod.mk.inj this).1; change swPtX G k₁₀ + d₁.1 = swPtX G k₂₀ + d₂.1 at h1
        change swPtX G k₂₀ - swPtX G k₁₀ = d₁.1 - d₂.1; linear_combination -h1
      · have h2 := (Prod.mk.inj this).2; change k₁₀ • G + d₁.2 = k₂₀ • G + d₂.2 at h2
        change k₂₀ • G - k₁₀ • G = d₁.2 - d₂.2
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (k₂₀ • G), add_comm d₁.2, h2, add_comm])
    have hk_ne : k₁₀ ≠ k₂₀ := by
      intro heq; subst heq
      have h0 : d₁ - d₂ = 0 := by rw [← hdiff_eq]; simp
      exact hne (sub_eq_zero.mp h0)
    set s := (k₂₀ + n - k₁₀) % n
    have hs1 : 1 ≤ s := by
      by_contra h0
      have hdvd : n ∣ (k₂₀ + n - k₁₀) := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hdvd with ⟨q, hq⟩
      have hpos : 0 < k₂₀ + n - k₁₀ := by omega
      have hlt : k₂₀ + n - k₁₀ < 2 * n := by omega
      have hq1 : q = 1 := by nlinarith
      subst hq1; omega
    have hsn : s < n := Nat.mod_lt _ (by omega)
    have hsG : s • G = d₁.2 - d₂.2 := by
      have h2 : k₂₀ • G - k₁₀ • G = d₁.2 - d₂.2 := (Prod.mk.inj hdiff_eq).2
      rw [← h2]
      have hmod : s • G = (k₂₀ + n - k₁₀) • G := by
        conv_rhs => rw [← Nat.div_add_mod (k₂₀ + n - k₁₀) n]
        rw [add_nsmul, mul_nsmul, ← hord, addOrderOf_nsmul_eq_zero, smul_zero, zero_add]
        simp only [s, hord]
      rw [hmod]
      have hadd : (k₂₀ + n - k₁₀) • G + k₁₀ • G = k₂₀ • G := by
        rw [← add_nsmul, Nat.sub_add_cancel (by omega), add_nsmul, ← hord,
          addOrderOf_nsmul_eq_zero, add_zero]
      exact eq_sub_of_add_eq hadd
    set γ : ZMod p := d₁.1 - d₂.1
    set Sol := (Finset.Ico 1 n).filter (fun k =>
      k + s ≠ n ∧ swPtX G ((k + s) % n) = swPtX G k + γ)
    -- Inject Inter into Sol!
    let pickK : ZMod p × (swAffCurve p a b).Point → ℕ := fun z =>
      @dite _ (∃ k ∈ Finset.Ico 1 n, (swPtX G k, k • G) + d₁ = z) (Classical.propDecidable _)
        (fun h => Classical.choose h) (fun _ => 0)
    have hcard : Inter.card ≤ Sol.card := by
      refine Finset.card_le_card_of_injOn pickK ?_ ?_
      · intro z hz
        have h1 := (Finset.mem_inter.mp hz).1
        have h2 := (Finset.mem_inter.mp hz).2
        rcases Finset.mem_image.mp h1 with ⟨c, hc, hcz⟩
        rcases Finset.mem_image.mp hc with ⟨k, hk, rfl⟩
        have hex : ∃ k' ∈ Finset.Ico 1 n, (swPtX G k', k' • G) + d₁ = z := ⟨k, hk, hcz⟩
        dsimp only [pickK]
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        set k' := Classical.choose hex
        have hk'_spec := Classical.choose_spec hex
        have hr' := Finset.mem_Ico.mp hk'_spec.1
        rcases Finset.mem_image.mp h2 with ⟨c', hc', hc'z⟩
        rcases Finset.mem_image.mp hc' with ⟨m, hm, rfl⟩
        have hrm := Finset.mem_Ico.mp hm
        have heq_pts : (swPtX G k', k' • G) + d₁ = (swPtX G m, m • G) + d₂ :=
          hk'_spec.2.trans hc'z.symm
        have hx_eq : swPtX G m = swPtX G k' + γ := by
          have h1e := (Prod.mk.inj heq_pts).1
          change swPtX G k' + d₁.1 = swPtX G m + d₂.1 at h1e
          change swPtX G m = swPtX G k' + (d₁.1 - d₂.1)
          linear_combination -h1e
        have hpt_eq : m • G = (k' + s) • G := by
          have h2e := (Prod.mk.inj heq_pts).2
          change k' • G + d₁.2 = m • G + d₂.2 at h2e
          rw [add_nsmul, hsG]
          exact eq_of_sub_eq_zero (by
            have : k' • G + d₁.2 - (m • G + d₂.2) = 0 := sub_eq_zero.mpr h2e
            abel_nf at this ⊢; exact neg_eq_zero.mp (by abel_nf; simpa using this))
        have hks_ne : k' + s ≠ n := by
          intro hEq
          have h0 : m • G = 0 := by rw [hpt_eq, hEq, ← hord, addOrderOf_nsmul_eq_zero]
          have hdvd : n ∣ m := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
          have := Nat.le_of_dvd (by omega) hdvd; omega
        have hm_eq : m = (k' + s) % n := by
          apply swPt_inj_on_Ico hord hrm.2 (Nat.mod_lt _ (by omega))
          rw [hpt_eq]
          conv_lhs => rw [← Nat.div_add_mod (k' + s) n]
          rw [add_nsmul, mul_nsmul, ← hord, addOrderOf_nsmul_eq_zero, smul_zero, zero_add]
        refine Finset.mem_filter.mpr ⟨hk'_spec.1, hks_ne, ?_⟩
        rwa [← hm_eq]
      · intro z₁ hz₁ z₂ hz₂ hEq
        have h1 := (Finset.mem_inter.mp hz₁).1
        have h2 := (Finset.mem_inter.mp hz₂).1
        rcases Finset.mem_image.mp h1 with ⟨c₁, hc₁, hcz₁⟩
        rcases Finset.mem_image.mp hc₁ with ⟨k₁, hk₁, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨c₂, hc₂, hcz₂⟩
        rcases Finset.mem_image.mp hc₂ with ⟨k₂, hk₂, rfl⟩
        have hex₁ : ∃ k' ∈ Finset.Ico 1 n, (swPtX G k', k' • G) + d₁ = z₁ := ⟨k₁, hk₁, hcz₁⟩
        have hex₂ : ∃ k' ∈ Finset.Ico 1 n, (swPtX G k', k' • G) + d₁ = z₂ := ⟨k₂, hk₂, hcz₂⟩
        dsimp only [pickK] at hEq
        rw [dite_eq_left_of_eq_true (eq_true hex₁), dite_eq_left_of_eq_true (eq_true hex₂)] at hEq
        rw [← (Classical.choose_spec hex₁).2, ← (Classical.choose_spec hex₂).2, hEq]
    exact le_trans hcard (shift_add_cap_le_four hp5 hord hodd hs1 hsn γ)

/-- **`[ADVANCE 1D-ii]` — Unconditional `O(M^3)` Elimination of All In-`A` Translates (`t - a ∈ A`):**
For ANY finite sets `A, T ⊆ 𝔽_p × E(𝔽_p)` with `|T| ≤ |A|²` (for example `T = A + A`) on an
odd-order curve (`p ≥ 5`), the total weighted incidence of all translates `b ∈ A` satisfies
`∑_{b ∈ A} |A| · |T ∩ (C + b)| ≤ 3 · |A|³` — beating `M^4` by a full factor of `M` with zero
extra hypotheses! -/
theorem sum_J_inA_le_three_mul_cube {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} [DecidableEq (swAffCurve p a b).Point]
    {G : (swAffCurve p a b).Point}
    (hord : addOrderOf G = n) (hodd : Odd n)
    (A T : Finset (ZMod p × (swAffCurve p a b).Point))
    (hT_le : T.card ≤ A.card ^ 2) :
    ∑ d ∈ A, A.card * (T ∩ (curveGraph (n := n) G).image (fun z => z + d)).card ≤ 3 * A.card ^ 3 := by
  set C := curveGraph (n := n) G
  set M := A.card
  set S_N := ∑ d ∈ A, (T ∩ C.image (fun z => z + d)).card
  let deg : ZMod p × (swAffCurve p a b).Point → ℕ :=
    fun s => (A.filter (fun d => s ∈ C.image (fun z => z + d))).card
  have hS_eq : S_N = ∑ s ∈ T, deg s := by
    have h1 : ∀ d ∈ A, (T ∩ C.image (fun z => z + d)).card =
        ∑ s ∈ T, if s ∈ C.image (fun z => z + d) then 1 else 0 := by
      intro d _
      rw [← Finset.card_filter]
      congr 1
    change ∑ d ∈ A, (T ∩ C.image (fun z => z + d)).card = ∑ s ∈ T, deg s
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [deg, Finset.card_filter]
  have hdeg_sq : ∑ s ∈ T, (deg s) ^ 2 ≤ S_N + 4 * M ^ 2 := by
    have hsq_eq : ∀ s ∈ T, (deg s) ^ 2 =
        ((A ×ˢ A).filter (fun dd => s ∈ C.image (fun z => z + dd.1) ∧
          s ∈ C.image (fun z => z + dd.2))).card := by
      intro s _
      rw [sq, ← Finset.card_product]
      congr 1; ext ⟨d₁, d₂⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      tauto
    have hsum_swap : ∑ s ∈ T, (deg s) ^ 2 =
        ∑ dd ∈ A ×ˢ A, (T.filter (fun s => s ∈ C.image (fun z => z + dd.1) ∧
          s ∈ C.image (fun z => z + dd.2))).card := by
      rw [Finset.sum_congr rfl hsq_eq]
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hsum_swap]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (A ×ˢ A) (fun dd => dd.1 = dd.2)
      (fun dd => (T.filter (fun s => s ∈ C.image (fun z => z + dd.1) ∧
        s ∈ C.image (fun z => z + dd.2))).card)).symm
    rw [hsplit]
    have hdiag : ∑ dd ∈ (A ×ˢ A).filter (fun dd => dd.1 = dd.2),
        (T.filter (fun s => s ∈ C.image (fun z => z + dd.1) ∧
          s ∈ C.image (fun z => z + dd.2))).card = S_N := by
      have hEq : (A ×ˢ A).filter (fun dd => dd.1 = dd.2) = A.image (fun d => (d, d)) := by
        ext ⟨d₁, d₂⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hd₁, _⟩, rfl⟩; exact ⟨d₁, hd₁, rfl, rfl⟩
        · rintro ⟨d, hd, rfl, rfl⟩; exact ⟨⟨hd, hd⟩, rfl⟩
      rw [hEq, Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).1)]
      refine Finset.sum_congr rfl fun d _ => ?_
      congr 1; ext s; simp [Finset.mem_inter]
    have hoff : ∑ dd ∈ (A ×ˢ A).filter (fun dd => ¬ dd.1 = dd.2),
        (T.filter (fun s => s ∈ C.image (fun z => z + dd.1) ∧
          s ∈ C.image (fun z => z + dd.2))).card ≤ 4 * M ^ 2 := by
      have hterm : ∀ dd ∈ (A ×ˢ A).filter (fun dd => ¬ dd.1 = dd.2),
          (T.filter (fun s => s ∈ C.image (fun z => z + dd.1) ∧
            s ∈ C.image (fun z => z + dd.2))).card ≤ 4 := by
        intro dd hdd
        have hne : dd.1 ≠ dd.2 := (Finset.mem_filter.mp hdd).2
        have hsub : T.filter (fun s => s ∈ C.image (fun z => z + dd.1) ∧
            s ∈ C.image (fun z => z + dd.2)) ⊆
            (C.image (fun z => z + dd.1)) ∩ (C.image (fun z => z + dd.2)) := by
          intro s hs; exact Finset.mem_inter.mpr (Finset.mem_filter.mp hs).2
        exact le_trans (Finset.card_le_card hsub)
          (curve_translate_inter_le_four hp5 hord hodd dd.1 dd.2 hne)
      calc ∑ dd ∈ (A ×ˢ A).filter (fun dd => ¬ dd.1 = dd.2),
              (T.filter (fun s => s ∈ C.image (fun z => z + dd.1) ∧
                s ∈ C.image (fun z => z + dd.2))).card
          ≤ ∑ _dd ∈ (A ×ˢ A).filter (fun dd => ¬ dd.1 = dd.2), 4 := Finset.sum_le_sum hterm
        _ = ((A ×ˢ A).filter (fun dd => ¬ dd.1 = dd.2)).card * 4 := by simp
        _ ≤ (A ×ˢ A).card * 4 := Nat.mul_le_mul_right 4 (Finset.card_filter_le _ _)
        _ = 4 * M ^ 2 := by rw [Finset.card_product]; ring
    omega
  have hcs : S_N ^ 2 ≤ T.card * (S_N + 4 * M ^ 2) := by
    calc S_N ^ 2
        = (∑ s ∈ T, deg s) ^ 2 := by rw [hS_eq]
      _ ≤ T.card * ∑ s ∈ T, (deg s) ^ 2 := nat_sq_sum_le_card_mul_sum_sq T deg
      _ ≤ T.card * (S_N + 4 * M ^ 2) := Nat.mul_le_mul_left T.card hdeg_sq
  have hSN_le : S_N ≤ 3 * M ^ 2 := by
    by_contra hgt
    have h1 : 3 * M ^ 2 + 1 ≤ S_N := by omega
    have h2 : T.card * (S_N + 4 * M ^ 2) ≤ M ^ 2 * (S_N + 4 * M ^ 2) :=
      Nat.mul_le_mul_right _ hT_le
    nlinarith
  have hsum_mul : ∑ d ∈ A, M * (T ∩ C.image (fun z => z + d)).card = M * S_N := by
    rw [Finset.mul_sum]
  rw [hsum_mul]
  calc M * S_N ≤ M * (3 * M ^ 2) := Nat.mul_le_mul_left M hSN_le
    _ = 3 * M ^ 3 := by ring

/-- **`[ADVANCE 1D-iii]` — Exact Non-`A` Popular-Translate Reduction:**
If every non-`S` integer translate `δ ∈ (T - S) \ S` has multiplicity
`μ(δ) = #{(a, t) ∈ S × (S+S) : t - a = δ} ≤ μ_out`, then unconditionally
`E(S, S + S) ≤ M^3 + μ_out * M * |S + S|` and `E_3(S) ≤ 25 * (M^3 + μ_out * M^3)`.
Thus beating `μ_out ≪ M^{1 - 2ε}` for non-`S` translates immediately forces `E_3(S) ≪ M^{4 - 2ε}`! -/
theorem e3_le_25_mul_cube_plus_mu_out {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n) (hnp : n ≤ p)
    {c d : ZMod p} (hc : c ≠ 0) {S : Finset ℕ}
    (hS_lh : ∀ k ∈ S, 1 ≤ k ∧ 2 * k < n)
    (hS_line : ∀ k ∈ S, swPtX G k = c * (k : ZMod p) + d)
    (μ_out : ℕ)
    (hμ_out : ∀ δ : ℤ, (∀ k ∈ S, (k : ℤ) ≠ δ) →
      ((S ×ˢ pairSumSet S).filter (fun atp => (atp.2 : ℤ) - (atp.1 : ℤ) = δ)).card ≤ μ_out) :
    E3 S ≤ 25 * (S.card ^ 3 + μ_out * S.card * (pairSumSet S).card) ∧
    E3 S ≤ 25 * (S.card ^ 3 + μ_out * S.card ^ 3) := by
  set T := pairSumSet S
  set D : Finset ℤ := (S ×ˢ T).image (fun atp => (atp.2 : ℤ) - (atp.1 : ℤ))
  let μ : ℤ → ℕ := fun δ => ((S ×ˢ T).filter (fun atp => (atp.2 : ℤ) - (atp.1 : ℤ) = δ)).card
  have hE_eq : E_ST S T = ∑ δ ∈ D, (μ δ) ^ 2 := by
    unfold E_ST
    set DiffPairs := ((S ×ˢ T) ×ˢ (S ×ˢ T)).filter
      (fun q => (q.1.2 : ℤ) - (q.1.1 : ℤ) = (q.2.2 : ℤ) - (q.2.1 : ℤ))
    have hbij : (((S ×ˢ T) ×ˢ (S ×ˢ T)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card =
        DiffPairs.card := by
      refine Finset.card_bij (fun q _ => ((q.1.1, q.2.2), (q.2.1, q.1.2))) ?_ ?_ ?_
      · intro ⟨⟨a1, s1⟩, ⟨a2, s2⟩⟩ hq
        simp only [DiffPairs, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨⟨⟨hq.1.1.1, hq.1.2.2⟩, ⟨hq.1.2.1, hq.1.1.2⟩⟩, by omega⟩
      · intro ⟨⟨a1, s1⟩, ⟨a2, s2⟩⟩ _ ⟨⟨b1, t1⟩, ⟨b2, t2⟩⟩ _ h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        rfl
      · intro ⟨⟨a1, s2⟩, ⟨a2, s1⟩⟩ hq
        simp only [DiffPairs, Finset.mem_filter, Finset.mem_product] at hq
        refine ⟨((a1, s1), (a2, s2)), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨hq.1.1.1, hq.1.2.2⟩, ⟨hq.1.2.1, hq.1.1.2⟩⟩, by omega⟩
    rw [hbij]
    have hpart : DiffPairs = D.biUnion (fun δ =>
        ((S ×ˢ T).filter (fun atp => (atp.2 : ℤ) - (atp.1 : ℤ) = δ)) ×ˢ
        ((S ×ˢ T).filter (fun atp => (atp.2 : ℤ) - (atp.1 : ℤ) = δ))) := by
      ext ⟨p₁, p₂⟩
      simp only [DiffPairs, D, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨hp₁, hp₂⟩, heq⟩
        exact ⟨(p₁.2 : ℤ) - (p₁.1 : ℤ), ⟨p₁, hp₁, rfl⟩, ⟨hp₁, rfl⟩, ⟨hp₂, heq.symm⟩⟩
      · rintro ⟨δ, _, ⟨hp₁, h1⟩, ⟨hp₂, h2⟩⟩
        exact ⟨⟨hp₁, hp₂⟩, h1.trans h2.symm⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun δ _ => ?_
      rw [Finset.card_product, sq]
    · intro δ₁ _ δ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q h1 h2
      have hd1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
      have hd2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
      exact hne (hd1.symm.trans hd2)
  have hsum_μ : ∑ δ ∈ D, μ δ = S.card * T.card := by
    unfold μ
    rw [← Finset.card_biUnion]
    · have hEq : D.biUnion (fun δ => (S ×ˢ T).filter (fun atp => (atp.2 : ℤ) - (atp.1 : ℤ) = δ)) =
          S ×ˢ T := by
        ext p
        simp only [D, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨_, _, hp, _⟩; exact hp
        · intro hp; exact ⟨(p.2 : ℤ) - (p.1 : ℤ), ⟨p, hp, rfl⟩, hp, rfl⟩
      rw [hEq, Finset.card_product]
    · intro δ₁ _ δ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hμ_le_M : ∀ δ : ℤ, μ δ ≤ S.card := by
    intro δ
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro ⟨a1, t1⟩ h1 ⟨a2, t2⟩ h2 ha_eq
      dsimp only at ha_eq; subst ha_eq
      have hd1 := (Finset.mem_filter.mp h1).2
      have hd2 := (Finset.mem_filter.mp h2).2
      have ht : t1 = t2 := by omega
      subst ht; rfl
  classical
  set D_in := D.filter (fun δ => ∃ k ∈ S, (k : ℤ) = δ)
  set D_out := D.filter (fun δ => ¬ ∃ k ∈ S, (k : ℤ) = δ)
  have hsplit : ∑ δ ∈ D, (μ δ) ^ 2 = ∑ δ ∈ D_in, (μ δ) ^ 2 + ∑ δ ∈ D_out, (μ δ) ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not D (fun δ => ∃ k ∈ S, (k : ℤ) = δ)
      (fun δ => (μ δ) ^ 2)).symm
  have hDin_card : D_in.card ≤ S.card := by
    have hsub : D_in ⊆ S.image (fun k : ℕ => (k : ℤ)) := by
      intro δ hδ
      rcases (Finset.mem_filter.mp hδ).2 with ⟨k, hk, rfl⟩
      exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hsum_in : ∑ δ ∈ D_in, (μ δ) ^ 2 ≤ S.card ^ 3 := by
    calc ∑ δ ∈ D_in, (μ δ) ^ 2
        ≤ ∑ _δ ∈ D_in, S.card ^ 2 := Finset.sum_le_sum fun δ _ => Nat.pow_le_pow_left (hμ_le_M δ) 2
      _ = D_in.card * S.card ^ 2 := by simp
      _ ≤ S.card * S.card ^ 2 := Nat.mul_le_mul_right _ hDin_card
      _ = S.card ^ 3 := by ring
  have hsum_out : ∑ δ ∈ D_out, (μ δ) ^ 2 ≤ μ_out * S.card * T.card := by
    have hterm : ∀ δ ∈ D_out, (μ δ) ^ 2 ≤ μ_out * μ δ := by
      intro δ hδ
      have hnot : ∀ k ∈ S, (k : ℤ) ≠ δ := by
        intro k hk heq
        exact (Finset.mem_filter.mp hδ).2 ⟨k, hk, heq⟩
      rw [sq]
      exact Nat.mul_le_mul_right (μ δ) (hμ_out δ hnot)
    calc ∑ δ ∈ D_out, (μ δ) ^ 2
        ≤ ∑ δ ∈ D_out, μ_out * μ δ := Finset.sum_le_sum hterm
      _ = μ_out * ∑ δ ∈ D_out, μ δ := (Finset.mul_sum _ _ _).symm
      _ ≤ μ_out * ∑ δ ∈ D, μ δ :=
          Nat.mul_le_mul_left μ_out (Finset.sum_le_sum_of_subset (Finset.filter_subset _ D))
      _ = μ_out * (S.card * T.card) := by rw [hsum_μ]
      _ = μ_out * S.card * T.card := by ring
  have hE_bound : E_ST S T ≤ S.card ^ 3 + μ_out * S.card * T.card := by
    rw [hE_eq, hsplit]; exact Nat.add_le_add hsum_in hsum_out
  have hT_le : T.card ≤ S.card ^ 2 := by
    calc T.card ≤ (S ×ˢ S).card := Finset.card_image_le
      _ = S.card ^ 2 := by rw [Finset.card_product, sq]
  have h25 := e3_le_25_mul_E_ST hord hnp hc hS_lh hS_line
  refine ⟨le_trans h25 (Nat.mul_le_mul_left 25 hE_bound), ?_⟩
  have hmul : μ_out * S.card * T.card ≤ μ_out * S.card ^ 3 := by
    calc μ_out * S.card * T.card
        ≤ μ_out * S.card * S.card ^ 2 := Nat.mul_le_mul_left _ hT_le
      _ = μ_out * S.card ^ 3 := by ring
  exact le_trans h25 (Nat.mul_le_mul_left 25 (le_trans hE_bound (Nat.add_le_add_left hmul _)))

/-- **`[ADVANCE 1E]` — Exact Integer-Cleared Conditional `E_3(S) → M ≪ n^{1/(2+2ε)} → B ≫ n^{1-1/(2+2ε)}` Master Pipeline:**
1. **Single-line sub-`√n` cap:** Any saving `E3(S)^q ≤ C * M^{4q - r}` (`1 ≤ r < 2q`) on a lower-half
   set `S` forces `M^{2q + r} ≤ (3 n)^q * C` (exponent `q / (2q + r) < 1/2`).
2. **Unrestricted affine-bank super-`√n` branch floor:** Any bank of `B` affine functions of `x`
   covering the lower half `{1, ..., (n - 1)/2}` where every non-constant branch satisfies the saving
   forces `((n - 1)/2)^{2q + r} ≤ (3 n)^q * C * B^{2q + r}` (exponent `(q + r)/(2q + r) > 1/2`),
   since constant branches hit at most `1` lower-half scalar.
3. **Concrete `ε = 1/6` showcase (`q = 3, r = 1`):** `E3(S)^3 ≤ C * M^11` forces
   `M^7 ≤ 27 * C * n^3` (`M ≪ n^{3/7}`) and `((n - 1)/2)^7 ≤ 27 * C * n^3 * B^7` (`B ≫ n^{4/7}`). -/
theorem conditional_e3_saving_line_cap {n q r C : ℕ} (hq : 1 ≤ q) (hr : r ≤ 4 * q)
    {S : Finset ℕ} (hS_lh : ∀ k ∈ S, 1 ≤ k ∧ 2 * k < n)
    (hsaving : (E3 S) ^ q ≤ C * S.card ^ (4 * q - r)) :
    S.card ^ (2 * q + r) ≤ (3 * n) ^ q * C := by
  by_cases hM0 : S.card = 0
  · rw [hM0, zero_pow (by omega)]; exact Nat.zero_le _
  · have hcs := (e3_cauchy_lower_bound hS_lh).2
    have hpow : (S.card ^ 6) ^ q ≤ (3 * n * E3 S) ^ q := Nat.pow_le_pow_left hcs q
    rw [← pow_mul, mul_pow] at hpow
    have hcomb : S.card ^ (6 * q) ≤ (3 * n) ^ q * C * S.card ^ (4 * q - r) := by
      calc S.card ^ (6 * q)
          ≤ (3 * n) ^ q * (E3 S) ^ q := hpow
        _ ≤ (3 * n) ^ q * (C * S.card ^ (4 * q - r)) := Nat.mul_le_mul_left _ hsaving
        _ = (3 * n) ^ q * C * S.card ^ (4 * q - r) := by ring
    have hexp : 6 * q = (2 * q + r) + (4 * q - r) := by omega
    rw [hexp, pow_add] at hcomb
    exact Nat.le_of_mul_le_mul_right hcomb (Nat.pos_of_ne_zero (pow_ne_zero _ hM0))

theorem conditional_e3_saving_affine_bank_floor {p n B q r C : ℕ} [Fact p.Prime]
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    (hord : addOrderOf G = n) (hn3 : 3 ≤ n) (hC1 : 1 ≤ C)
    (hq : 1 ≤ q) (hr : r ≤ 4 * q)
    (route : ℕ → Fin B) (c_fn d_fn : Fin B → ZMod p)
    (hcover : ∀ k ∈ Finset.Ico 1 ((n + 1) / 2),
      swPtX G k = c_fn (route k) * (k : ZMod p) + d_fn (route k))
    (hsaving : ∀ j : Fin B, c_fn j ≠ 0 →
      let Sj := (Finset.Ico 1 ((n + 1) / 2)).filter (fun k => route k = j)
      (E3 Sj) ^ q ≤ C * Sj.card ^ (4 * q - r)) :
    ((n - 1) / 2) ^ (2 * q + r) ≤ (3 * n) ^ q * C * B ^ (2 * q + r) := by
  set LH := Finset.Ico 1 ((n + 1) / 2)
  have hLH_card : LH.card = (n - 1) / 2 := by simp [LH]; omega
  have hpart : LH.card = ∑ j : Fin B, (LH.filter (fun k => route k = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext k; simp
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact hne ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
  have hbucket : ∀ j : Fin B,
      ((LH.filter (fun k => route k = j)).card) ^ (2 * q + r) ≤ (3 * n) ^ q * C := by
    intro j
    set Sj := LH.filter (fun k => route k = j)
    by_cases hcj : c_fn j = 0
    · -- Constant branch: x(kG) = d_fn j hits at most 1 lower-half scalar!
      have hcard1 : Sj.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro k₁ hk₁ k₂ hk₂
        have h1 := Finset.mem_filter.mp hk₁
        have h2 := Finset.mem_filter.mp hk₂
        have hr1 := Finset.mem_Ico.mp h1.1
        have hr2 := Finset.mem_Ico.mp h2.1
        have hx1 := hcover k₁ h1.1; rw [h1.2, hcj, zero_mul, zero_add] at hx1
        have hx2 := hcover k₂ h2.1; rw [h2.2, hcj, zero_mul, zero_add] at hx2
        rcases swPtX_eq_iff hord hr1.1 (by omega) hr2.1 (by omega) (hx1.trans hx2.symm) with h | h
        · exact h
        · omega
      have hpow1 : Sj.card ^ (2 * q + r) ≤ 1 := by
        calc Sj.card ^ (2 * q + r) ≤ 1 ^ (2 * q + r) := Nat.pow_le_pow_left hcard1 _
          _ = 1 := one_pow _
      have h3n : 1 ≤ (3 * n) ^ q := Nat.one_le_pow q (3 * n) (by omega)
      exact le_trans hpow1 (by nlinarith)
    · have hSj_lh : ∀ k ∈ Sj, 1 ≤ k ∧ 2 * k < n := by
        intro k hk
        have hr := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
        omega
      exact conditional_e3_saving_line_cap hq hr hSj_lh (hsaving j hcj)
  -- Since each bucket satisfies M_j^(2q+r) ≤ K, M_j ≤ M_max where M_max^(2q+r) ≤ K!
  by_cases hB0 : B = 0
  · subst hB0
    have hLH0 : LH.card = 0 := by rw [hpart]; simp
    rw [← hLH_card, hLH0, zero_pow (by omega)]; exact Nat.zero_le _
  · have hne : (Finset.univ : Finset (Fin B)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hB0⟩⟩
    obtain ⟨jmax, _, hjmax⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin B => (LH.filter (fun k => route k = j)).card) hne
    set Mmax := (LH.filter (fun k => route k = jmax)).card
    have hsum_le : LH.card ≤ B * Mmax := by
      rw [hpart]
      calc ∑ j : Fin B, (LH.filter (fun k => route k = j)).card
          ≤ ∑ _j : Fin B, Mmax := Finset.sum_le_sum fun j _ => hjmax j (Finset.mem_univ j)
        _ = B * Mmax := by simp
    rw [hLH_card] at hsum_le
    calc ((n - 1) / 2) ^ (2 * q + r)
        ≤ (B * Mmax) ^ (2 * q + r) := Nat.pow_le_pow_left hsum_le _
      _ = B ^ (2 * q + r) * Mmax ^ (2 * q + r) := mul_pow _ _ _
      _ ≤ B ^ (2 * q + r) * ((3 * n) ^ q * C) := Nat.mul_le_mul_left _ (hbucket jmax)
      _ = (3 * n) ^ q * C * B ^ (2 * q + r) := by ring

/-- Concrete `ε = 1/6` showcase (`q = 3, r = 1`): `E_3(S)^3 ≤ C · M^{11}` forces
`M^7 ≤ 27 C n^3` (`M ≪ n^{3/7}`) and `((n - 1)/2)^7 ≤ 27 C n^3 B^7` (`B ≫ n^{4/7}`). -/
theorem conditional_e3_eps_one_sixth_showcase {p n B C : ℕ} [Fact p.Prime]
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    (hord : addOrderOf G = n) (hn3 : 3 ≤ n) (hC1 : 1 ≤ C)
    (route : ℕ → Fin B) (c_fn d_fn : Fin B → ZMod p)
    (hcover : ∀ k ∈ Finset.Ico 1 ((n + 1) / 2),
      swPtX G k = c_fn (route k) * (k : ZMod p) + d_fn (route k))
    (hsaving : ∀ j : Fin B, c_fn j ≠ 0 →
      let Sj := (Finset.Ico 1 ((n + 1) / 2)).filter (fun k => route k = j)
      (E3 Sj) ^ 3 ≤ C * Sj.card ^ 11) :
    (∀ j : Fin B, c_fn j ≠ 0 →
      ((Finset.Ico 1 ((n + 1) / 2)).filter (fun k => route k = j)).card ^ 7 ≤ 27 * C * n ^ 3) ∧
    ((n - 1) / 2) ^ 7 ≤ 27 * C * n ^ 3 * B ^ 7 := by
  constructor
  · intro j hcj
    have h := conditional_e3_saving_line_cap (n := n) (q := 3) (r := 1) (by omega) (by omega)
      (fun k hk => by have := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1; omega)
      (hsaving j hcj)
    have h27 : (3 * n) ^ 3 * C = 27 * C * n ^ 3 := by ring
    simpa [h27] using h
  · have h := conditional_e3_saving_affine_bank_floor hord hn3 hC1 (q := 3) (r := 1)
      (by omega) (by omega) route c_fn d_fn hcover hsaving
    have h27 : (3 * n) ^ 3 * C * B ^ 7 = 27 * C * n ^ 3 * B ^ 7 := by ring
    simpa [h27] using h

end Advance1Pipeline

/-! ## Section 2 (`[ADVANCE 2]`): Paul's Exact Triangle-Flip, Collinearity, Oriented Parabola
Determinant, & Universal Curvature-Slope Identities (Over ANY Field `K`) -/

section Advance2PaulTriangleGeometry

/-- The `3 × 3` triangle orientation determinant
`Δ(P₁, P₂, P₃) = det [[1, x₁, y₁], [1, x₂, y₂], [1, x₃, y₃]] = (x₂ - x₁)(y₃ - y₁) - (x₃ - x₁)(y₂ - y₁)`.
Over `ℝ`, its sign records which side of the chord (hypotenuse) `P₁ P₃` the middle point `P₂` sits on. -/
def triDet {K : Type*} [CommRing K] (x₁ y₁ x₂ y₂ x₃ y₃ : K) : K :=
  (x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁)

/-- The `3`-point Vandermonde product `V(x₁, x₂, x₃) = (x₂ - x₁)(x₃ - x₁)(x₃ - x₂)`. -/
def vand3 {K : Type*} [CommRing K] (x₁ x₂ x₃ : K) : K :=
  (x₂ - x₁) * (x₃ - x₁) * (x₃ - x₂)

/-- The `4 × 4` oriented parabola determinant `det [[1, xᵢ, xᵢ², yᵢ]]` in `ℒ(4 O) = span{1, x, x², y}`. -/
def parabolaDet4 {K : Type*} [CommRing K] (x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : K) : K :=
  Matrix.det (Matrix.of ![![(1 : K), x₁, x₁ ^ 2, y₁], ![1, x₂, x₂ ^ 2, y₂],
                          ![1, x₃, x₃ ^ 2, y₃], ![1, x₄, x₄ ^ 2, y₄]])

/-- `triDet` equals the `3 × 3` matrix determinant `det [[1, x₁, y₁], [1, x₂, y₂], [1, x₃, y₃]]`. -/
theorem triDet_eq_det3 {K : Type*} [CommRing K] (x₁ y₁ x₂ y₂ x₃ y₃ : K) :
    Matrix.det (Matrix.of ![![(1 : K), x₁, y₁], ![1, x₂, y₂], ![1, x₃, y₃]]) =
      triDet x₁ y₁ x₂ y₂ x₃ y₃ := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  unfold triDet
  ring

/-- Negating all three points (`yᵢ ↦ -yᵢ`, reflecting across the `x`-axis) negates `triDet`. -/
theorem triDet_neg_all {K : Type*} [CommRing K] (x₁ y₁ x₂ y₂ x₃ y₃ : K) :
    triDet x₁ (-y₁) x₂ (-y₂) x₃ (-y₃) = -triDet x₁ y₁ x₂ y₂ x₃ y₃ := by
  unfold triDet; ring

/-- Flipping a single vertex `P₁ ↦ -P₁` (`y₁ ↦ -y₁`) shifts `triDet` by `2 (x₂ - x₃) y₁`. -/
theorem triDet_flip_one {K : Type*} [CommRing K] (x₁ y₁ x₂ y₂ x₃ y₃ : K) :
    triDet x₁ (-y₁) x₂ y₂ x₃ y₃ - triDet x₁ y₁ x₂ y₂ x₃ y₃ = 2 * (x₂ - x₃) * y₁ := by
  unfold triDet; ring

/-- Whenever `char K ≠ 2`, `x₂ ≠ x₃`, and `y₁ ≠ 0`, flipping `P₁ ↦ -P₁` strictly changes `triDet`. -/
theorem triDet_flip_one_ne {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {x₁ y₁ x₂ y₂ x₃ y₃ : K} (hx23 : x₂ ≠ x₃) (hy1 : y₁ ≠ 0) :
    triDet x₁ (-y₁) x₂ y₂ x₃ y₃ ≠ triDet x₁ y₁ x₂ y₂ x₃ y₃ := by
  intro heq
  have h0 : 2 * (x₂ - x₃) * y₁ = 0 := by
    rw [← triDet_flip_one, heq, sub_self]
  have hne : 2 * (x₂ - x₃) * y₁ ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 (sub_ne_zero.mpr hx23)) hy1
  exact hne h0

/-- **`[ADVANCE 2A]` — Paul's Exact 3-Point Collinearity / Triangle-Flip Theorem (Any Field `K`):**
On ANY short Weierstrass curve `E : y² = x³ + a·x + b` over ANY field `K`, for ANY three affine
points `P₁, P₂, P₃ ∈ E(K)` with pairwise distinct `x`-coordinates, the triangle determinant
vanishes **if and only if** `P₁ + P₂ + P₃ = O`! Thus a non-degenerate triangle (`Δ ≠ 0`) NEVER
sums to `O`, and the exact moment a sliding triangle flips across its hypotenuse is `P₁ + P₂ + P₃ = O`. -/
theorem triDet_eq_zero_iff_add_eq_zero {K : Type*} [Field K] [DecidableEq K] {a b : K}
    {x₁ y₁ x₂ y₂ x₃ y₃ : K}
    (h₁ : (swAffCurveK K a b).Nonsingular x₁ y₁)
    (h₂ : (swAffCurveK K a b).Nonsingular x₂ y₂)
    (h₃ : (swAffCurveK K a b).Nonsingular x₃ y₃)
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃) :
    triDet x₁ y₁ x₂ y₂ x₃ y₃ = 0 ↔
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 := by
  have heq1 : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b := swAffCurveK_equation_iff.mp h₁.1
  have heq2 : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b := swAffCurveK_equation_iff.mp h₂.1
  have heq3 : y₃ ^ 2 = x₃ ^ 3 + a * x₃ + b := swAffCurveK_equation_iff.mp h₃.1
  have hadd12 := WeierstrassCurve.Affine.Point.add_some (fun hxy => hx12 hxy.1) (h₁ := h₁) (h₂ := h₂)
  set ℓ : K := (y₁ - y₂) / (x₁ - x₂)
  have hsl : (swAffCurveK K a b).slope x₁ x₂ y₁ y₂ = ℓ :=
    WeierstrassCurve.Affine.slope_of_X_ne hx12
  have h12_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
  have h21_ne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx12.symm
  have h31_ne : x₃ - x₁ ≠ 0 := sub_ne_zero.mpr hx13.symm
  have h32_ne : x₃ - x₂ ≠ 0 := sub_ne_zero.mpr hx23.symm
  constructor
  · intro hΔ
    have hℓ12 : y₂ - y₁ = ℓ * (x₂ - x₁) := by
      dsimp only [ℓ]; field_simp [h12_ne]; ring
    have hℓ13 : y₃ - y₁ = ℓ * (x₃ - x₁) := by
      have hmul : (x₂ - x₁) * (y₃ - y₁) = (x₃ - x₁) * (y₂ - y₁) := by
        unfold triDet at hΔ; linear_combination hΔ
      have hmul2 : (x₂ - x₁) * (y₃ - y₁ - ℓ * (x₃ - x₁)) = 0 := by
        linear_combination hmul + (x₃ - x₁) * hℓ12
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul2).resolve_left h21_ne)
    have hsec2 : 2 * y₁ * ℓ + ℓ ^ 2 * (x₂ - x₁) = x₂ ^ 2 + x₂ * x₁ + x₁ ^ 2 + a := by
      have hmul : (x₂ - x₁) * (2 * y₁ * ℓ + ℓ ^ 2 * (x₂ - x₁) - (x₂ ^ 2 + x₂ * x₁ + x₁ ^ 2 + a)) = 0 := by
        linear_combination heq2 - heq1 - (y₂ + y₁) * hℓ12 - ℓ * (x₂ - x₁) * hℓ12
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h21_ne)
    have hsec3 : 2 * y₁ * ℓ + ℓ ^ 2 * (x₃ - x₁) = x₃ ^ 2 + x₃ * x₁ + x₁ ^ 2 + a := by
      have hmul : (x₃ - x₁) * (2 * y₁ * ℓ + ℓ ^ 2 * (x₃ - x₁) - (x₃ ^ 2 + x₃ * x₁ + x₁ ^ 2 + a)) = 0 := by
        linear_combination heq3 - heq1 - (y₃ + y₁) * hℓ13 - ℓ * (x₃ - x₁) * hℓ13
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h31_ne)
    have hx3_eq : ℓ ^ 2 - x₁ - x₂ = x₃ := by
      have hmul : (x₃ - x₂) * (ℓ ^ 2 - (x₁ + x₂ + x₃)) = 0 := by
        linear_combination hsec3 - hsec2
      have := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h32_ne)
      linear_combination this
    have hy3_eq : ℓ * (x₁ - (ℓ ^ 2 - x₁ - x₂)) - y₁ = -y₃ := by
      rw [hx3_eq]; linear_combination hℓ13
    -- Therefore P₁ + P₂ = -P₃, hence P₁ + P₂ + P₃ = 0
    have hP12_neg : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
        -(WeierstrassCurve.Affine.Point.some x₃ y₃ h₃) := by
      rw [hadd12, WeierstrassCurve.Affine.Point.neg_some]
      congr 1
      · rw [swAffCurveK_addX, hsl, hx3_eq]
      · rw [swAffCurveK_addY, swAffCurveK_negY, hsl, hy3_eq]
    rw [hP12_neg, neg_add_cancel]
  · intro hsum0
    have hP12_neg : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
        -(WeierstrassCurve.Affine.Point.some x₃ y₃ h₃) :=
      eq_neg_of_add_eq_zero_left hsum0
    rw [hadd12, WeierstrassCurve.Affine.Point.neg_some] at hP12_neg
    injection hP12_neg with hx_eq hy_eq
    rw [swAffCurveK_addX, hsl] at hx_eq
    rw [swAffCurveK_addY, swAffCurveK_negY, hsl, hx_eq] at hy_eq
    have hℓ_mul : ℓ * (x₁ - x₂) = y₁ - y₂ := div_mul_cancel₀ _ h12_ne
    unfold triDet
    linear_combination (x₂ - x₁) * hy_eq + (x₁ - x₃) * hℓ_mul

/-- Explicit Lagrange parabola factorization of `parabolaDet4`:
for `x₁, x₂, x₃` with `V = vand3 x₁ x₂ x₃ ≠ 0`, let `(α, β, γ)` be the unique quadratic
interpolating `(x₁, y₁), (x₂, y₂), (x₃, y₃)`; then
`parabolaDet4 x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ = V * (y₄ - (α x₄² + β x₄ + γ))`. -/
theorem parabolaDet4_eq_vand3_mul_sub {K : Type*} [Field K]
    {x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : K} (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃) :
    let α : K := triDet x₁ y₁ x₂ y₂ x₃ y₃ / vand3 x₁ x₂ x₃
    let β : K := (y₂ - y₁) / (x₂ - x₁) - α * (x₁ + x₂)
    let γ : K := y₁ - α * x₁ ^ 2 - β * x₁
    parabolaDet4 x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ =
      vand3 x₁ x₂ x₃ * (y₄ - (α * x₄ ^ 2 + β * x₄ + γ)) := by
  have h21 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx12.symm
  have h31 : x₃ - x₁ ≠ 0 := sub_ne_zero.mpr hx13.symm
  have h32 : x₃ - x₂ ≠ 0 := sub_ne_zero.mpr hx23.symm
  have hV : vand3 x₁ x₂ x₃ ≠ 0 := mul_ne_zero (mul_ne_zero h21 h31) h32
  dsimp only
  unfold parabolaDet4
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hs0 : ∀ i : Fin 3, (0 : Fin 4).succAbove i = i.succ := fun i => congrFun Fin.succAbove_zero i
  have hs10 : (1 : Fin 4).succAbove 0 = 0 := by decide
  have hs11 : (1 : Fin 4).succAbove 1 = 2 := by decide
  have hs12 : (1 : Fin 4).succAbove 2 = 3 := by decide
  have hs20 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have hs21 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have hs22 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have hs30 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have hs31 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have hs32 : (3 : Fin 4).succAbove 2 = 2 := by decide
  have hfs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := by decide
  have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [hs0, hs10, hs11, hs12, hs20, hs21, hs22, hs30, hs31, hs32, hfs2, hval3,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  unfold triDet vand3 at hV ⊢
  field_simp [h21, h31, h32]
  ring

/-- Universal Euler–Lagrange Vieta lemma for ANY quartic `q(x) = A x⁴ + B x³ + C x² + D x + E`
vanishing at 4 pairwise distinct points `x₁, x₂, x₃, x₄` over ANY field `K`:
`A * (x₁ + x₂ + x₃ + x₄) + B = 0`. -/
private theorem quartic_vieta_sum_four_roots {K : Type*} [Field K]
    {A B C D E x₁ x₂ x₃ x₄ : K}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (hq1 : A * x₁ ^ 4 + B * x₁ ^ 3 + C * x₁ ^ 2 + D * x₁ + E = 0)
    (hq2 : A * x₂ ^ 4 + B * x₂ ^ 3 + C * x₂ ^ 2 + D * x₂ + E = 0)
    (hq3 : A * x₃ ^ 4 + B * x₃ ^ 3 + C * x₃ ^ 2 + D * x₃ + E = 0)
    (hq4 : A * x₄ ^ 4 + B * x₄ ^ 3 + C * x₄ ^ 2 + D * x₄ + E = 0) :
    A * (x₁ + x₂ + x₃ + x₄) + B = 0 := by
  set q : K → K := fun x => A * x ^ 4 + B * x ^ 3 + C * x ^ 2 + D * x + E
  have hid : (x₂ - x₁) * (x₃ - x₁) * (x₄ - x₁) * (x₃ - x₂) * (x₄ - x₂) * (x₄ - x₃) *
      (A * (x₁ + x₂ + x₃ + x₄) + B) =
    -(x₃ - x₂) * (x₄ - x₂) * (x₄ - x₃) * q x₁ +
     (x₃ - x₁) * (x₄ - x₁) * (x₄ - x₃) * q x₂ -
     (x₂ - x₁) * (x₄ - x₁) * (x₄ - x₂) * q x₃ +
     (x₂ - x₁) * (x₃ - x₁) * (x₃ - x₂) * q x₄ := by dsimp only [q]; ring
  have hzero : (x₂ - x₁) * (x₃ - x₁) * (x₄ - x₁) * (x₃ - x₂) * (x₄ - x₂) * (x₄ - x₃) *
      (A * (x₁ + x₂ + x₃ + x₄) + B) = 0 := by
    rw [hid, show q x₁ = 0 from hq1, show q x₂ = 0 from hq2,
        show q x₃ = 0 from hq3, show q x₄ = 0 from hq4]; ring
  have hV4 : (x₂ - x₁) * (x₃ - x₁) * (x₄ - x₁) * (x₃ - x₂) * (x₄ - x₂) * (x₄ - x₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr h13.symm)) (sub_ne_zero.mpr h14.symm))
      (sub_ne_zero.mpr h23.symm)) (sub_ne_zero.mpr h24.symm)) (sub_ne_zero.mpr h34.symm)
  exact (mul_eq_zero.mp hzero).resolve_left hV4

/-- Unified algebraic parabola construction for `P₁ + P₂ + P₃ = P_H` (handles ALL cases including
`P₂ + P₃ = P₁` and `P_H = -P₁` seamlessly via `L_A · L_B / (x - x_Q)`!). -/
private theorem exists_parabola_of_sum_eq {K : Type*} [Field K] [DecidableEq K] {a b : K}
    {x₁ y₁ x₂ y₂ x₃ y₃ xH yH : K}
    (h₁ : (swAffCurveK K a b).Nonsingular x₁ y₁)
    (h₂ : (swAffCurveK K a b).Nonsingular x₂ y₂)
    (h₃ : (swAffCurveK K a b).Nonsingular x₃ y₃)
    (hH : (swAffCurveK K a b).Nonsingular xH yH)
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hsum : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
            WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
            WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ =
            WeierstrassCurve.Affine.Point.some xH yH hH) :
    ∃ α β γ : K,
      α ≠ 0 ∧
      y₁ = α * x₁ ^ 2 + β * x₁ + γ ∧
      y₂ = α * x₂ ^ 2 + β * x₂ + γ ∧
      y₃ = α * x₃ ^ 2 + β * x₃ + γ ∧
      -yH = α * xH ^ 2 + β * xH + γ ∧
      α ^ 2 * (x₁ + x₂ + x₃ + xH) + 2 * α * β = 1 := by
  have heq1 : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b := swAffCurveK_equation_iff.mp h₁.1
  have heq2 : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b := swAffCurveK_equation_iff.mp h₂.1
  have heq3 : y₃ ^ 2 = x₃ ^ 3 + a * x₃ + b := swAffCurveK_equation_iff.mp h₃.1
  have heqH : yH ^ 2 = xH ^ 3 + a * xH + b := swAffCurveK_equation_iff.mp hH.1
  -- Let Q = P₂ + P₃ (affine since x₂ ≠ x₃)
  have hadd23 := WeierstrassCurve.Affine.Point.add_some (fun hxy => hx23 hxy.1) (h₁ := h₂) (h₂ := h₃)
  set ℓB : K := (y₂ - y₃) / (x₂ - x₃)
  have hslB : (swAffCurveK K a b).slope x₂ x₃ y₂ y₃ = ℓB :=
    WeierstrassCurve.Affine.slope_of_X_ne hx23
  set xQ : K := ℓB ^ 2 - x₂ - x₃
  set yQ : K := ℓB * (x₂ - xQ) - y₂
  have hxQ_def : (swAffCurveK K a b).addX x₂ x₃ ((swAffCurveK K a b).slope x₂ x₃ y₂ y₃) = xQ := by
    rw [swAffCurveK_addX, hslB]
  have hyQ_def : (swAffCurveK K a b).addY x₂ x₃ y₂ ((swAffCurveK K a b).slope x₂ x₃ y₂ y₃) = yQ := by
    rw [swAffCurveK_addY, hslB]
  have hnsQ : (swAffCurveK K a b).Nonsingular xQ yQ := by
    rw [← hxQ_def, ← hyQ_def]
    exact WeierstrassCurve.Affine.nonsingular_add h₂ h₃ (fun hxy => hx23 hxy.1)
  have hQ_eq : WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ =
      WeierstrassCurve.Affine.Point.some xQ yQ hnsQ := by
    rw [hadd23]; congr 1
  have hQ_curv : yQ ^ 2 = xQ ^ 3 + a * xQ + b := swAffCurveK_equation_iff.mp hnsQ.1
  -- Rearrange sum: P₁ + Q = P_H
  have h1Q : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some xQ yQ hnsQ =
      WeierstrassCurve.Affine.Point.some xH yH hH := by
    rw [← hQ_eq, ← add_assoc, hsum]
  -- Line B relations for P₂, P₃, -Q: y₂ + yQ = ℓB (x₂ - xQ), y₃ + yQ = ℓB (x₃ - xQ)
  have hLB2 : y₂ + yQ = ℓB * (x₂ - xQ) := by dsimp only [yQ]; ring
  have hLB3 : y₃ + yQ = ℓB * (x₃ - xQ) := by
    have hmul : ℓB * (x₂ - x₃) = y₂ - y₃ := div_mul_cancel₀ _ (sub_ne_zero.mpr hx23)
    linear_combination hLB2 + hmul
  -- Obtain slope ℓA for P₁ + Q = P_H (chord if x₁ ≠ xQ, tangent if x₁ = xQ!)
  have hA_exists : ∃ ℓA : K,
      xH = ℓA ^ 2 - x₁ - xQ ∧
      yH = ℓA * (x₁ - xH) - y₁ ∧
      y₁ - yQ = ℓA * (x₁ - xQ) ∧
      (x₁ = xQ → y₁ = yQ ∧ 2 * ℓA * yQ = 3 * xQ ^ 2 + a) := by
    by_cases h1Q_x : x₁ = xQ
    · by_cases h1Q_y : y₁ = (swAffCurveK K a b).negY xQ yQ
      · exfalso
        have h0 := WeierstrassCurve.Affine.Point.add_of_Y_eq h1Q_x h1Q_y (h₁ := h₁) (h₂ := hnsQ)
        rw [h0] at h1Q
        exact WeierstrassCurve.Affine.Point.some_ne_zero hH h1Q.symm
      · have hadd1Q := WeierstrassCurve.Affine.Point.add_of_Y_ne h1Q_y (h₁ := h₁) (h₂ := hnsQ)
        rw [hadd1Q] at h1Q
        injection h1Q with hxH_eq hyH_eq
        have hy1_eq_yQ : y₁ = yQ := by
          rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 hnsQ.1 h1Q_x with h | h
          · exact h
          · exact absurd h h1Q_y
        have h2y_ne : y₁ - (-yQ) ≠ 0 := by
          rw [swAffCurveK_negY] at h1Q_y; exact sub_ne_zero.mpr h1Q_y
        set ℓA := (swAffCurveK K a b).slope x₁ xQ y₁ yQ
        have hslA : ℓA = (3 * xQ ^ 2 + a) / (2 * yQ) := by
          dsimp only [ℓA]
          rw [WeierstrassCurve.Affine.slope_of_Y_ne h1Q_x h1Q_y, swAffCurveK_negY, h1Q_x, hy1_eq_yQ]
          change (3 * xQ ^ 2 + 2 * 0 * xQ + a - 0 * yQ) / (yQ - -yQ) = _
          congr 1 <;> ring
        have h2yQ_ne : 2 * yQ ≠ 0 := by
          have : 2 * yQ = y₁ - (-yQ) := by rw [hy1_eq_yQ]; ring
          rw [this]; exact h2y_ne
        refine ⟨ℓA, ?_, ?_, ?_, ?_⟩
        · rw [← hxH_eq, swAffCurveK_addX]
        · rw [← hyH_eq, swAffCurveK_addY, ← swAffCurveK_addX, hxH_eq]
        · rw [h1Q_x, hy1_eq_yQ]; ring
        · intro _; refine ⟨hy1_eq_yQ, ?_⟩
          rw [hslA]
          have : 2 * ((3 * xQ ^ 2 + a) / (2 * yQ)) * yQ =
              (3 * xQ ^ 2 + a) / (2 * yQ) * (2 * yQ) := by ring
          rw [this, div_mul_cancel₀ _ h2yQ_ne]
    · have hadd1Q := WeierstrassCurve.Affine.Point.add_some (fun hxy => h1Q_x hxy.1)
        (h₁ := h₁) (h₂ := hnsQ)
      rw [hadd1Q] at h1Q
      injection h1Q with hxH_eq hyH_eq
      set ℓA := (swAffCurveK K a b).slope x₁ xQ y₁ yQ
      have hslA : ℓA = (y₁ - yQ) / (x₁ - xQ) := WeierstrassCurve.Affine.slope_of_X_ne h1Q_x
      refine ⟨ℓA, ?_, ?_, ?_, fun h => absurd h h1Q_x⟩
      · rw [← hxH_eq, swAffCurveK_addX]
      · rw [← hyH_eq, swAffCurveK_addY, ← swAffCurveK_addX, hxH_eq]
      · rw [hslA]; exact (div_mul_cancel₀ _ (sub_ne_zero.mpr h1Q_x)).symm
  rcases hA_exists with ⟨ℓA, hxH_eq, hyH_eq, hLA1, htan⟩
  -- Define unified cleared parabola:
  -- F(x, y) := (x² + x·xQ + xQ² + a) - (ℓA + ℓB) y + (ℓB - ℓA) yQ + ℓA ℓB (x - xQ)
  let F : K → K → K := fun x y =>
    (x ^ 2 + x * xQ + xQ ^ 2 + a) - (ℓA + ℓB) * y + (ℓB - ℓA) * yQ + ℓA * ℓB * (x - xQ)
  have hF_fac : ∀ x y : K, y ^ 2 = x ^ 3 + a * x + b →
      (x - xQ) * F x y = (y - yQ - ℓA * (x - xQ)) * (y + yQ - ℓB * (x - xQ)) := by
    intro x y hEq
    change (x - xQ) * ((x ^ 2 + x * xQ + xQ ^ 2 + a) - (ℓA + ℓB) * y +
        (ℓB - ℓA) * yQ + ℓA * ℓB * (x - xQ)) =
      (y - yQ - ℓA * (x - xQ)) * (y + yQ - ℓB * (x - xQ))
    linear_combination -hEq + hQ_curv
  have hF1 : F x₁ y₁ = 0 := by
    by_cases h1Q_x : x₁ = xQ
    · rcases htan h1Q_x with ⟨hy1_eq, h2ℓ⟩
      dsimp only [F]; rw [h1Q_x, hy1_eq]; linear_combination -h2ℓ
    · have hm := hF_fac x₁ y₁ heq1
      have h0 : y₁ - yQ - ℓA * (x₁ - xQ) = 0 := sub_eq_zero.mpr hLA1
      rw [h0, zero_mul] at hm
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr h1Q_x)
  have hF2 : F x₂ y₂ = 0 := by
    by_cases h2Q_x : x₂ = xQ
    · have hy2_neg : y₂ + yQ = 0 := by rw [hLB2, h2Q_x]; ring
      have hℓB_mul : ℓB * (x₂ - x₃) = y₂ - y₃ := div_mul_cancel₀ _ (sub_ne_zero.mpr hx23)
      have htanB : 2 * ℓB * y₂ = 3 * x₂ ^ 2 + a := by
        have hmul : (x₂ - x₃) * (2 * ℓB * y₂ - (3 * x₂ ^ 2 + a)) = 0 := by
          have hx_rel : ℓB ^ 2 - 2 * x₂ - x₃ = 0 := by dsimp only [xQ] at h2Q_x; linear_combination -h2Q_x
          linear_combination (heq2 - heq3) + (y₂ + y₃) * hℓB_mul -
            ℓB * (x₂ - x₃) * hℓB_mul + (x₂ - x₃) ^ 2 * hx_rel
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hx23))
      dsimp only [F]; rw [← h2Q_x]; linear_combination -htanB + (ℓB - ℓA) * hy2_neg
    · have hm := hF_fac x₂ y₂ heq2
      have h0 : y₂ + yQ - ℓB * (x₂ - xQ) = 0 := sub_eq_zero.mpr hLB2
      rw [h0, mul_zero] at hm
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr h2Q_x)
  have hF3 : F x₃ y₃ = 0 := by
    by_cases h3Q_x : x₃ = xQ
    · have hy3_neg : y₃ + yQ = 0 := by rw [hLB3, h3Q_x]; ring
      have hℓB_mul : ℓB * (x₂ - x₃) = y₂ - y₃ := div_mul_cancel₀ _ (sub_ne_zero.mpr hx23)
      have htanB : 2 * ℓB * y₃ = 3 * x₃ ^ 2 + a := by
        have hmul : (x₂ - x₃) * (2 * ℓB * y₃ - (3 * x₃ ^ 2 + a)) = 0 := by
          have hx_rel : ℓB ^ 2 - x₂ - 2 * x₃ = 0 := by dsimp only [xQ] at h3Q_x; linear_combination -h3Q_x
          linear_combination (heq2 - heq3) + (y₂ + y₃) * hℓB_mul +
            ℓB * (x₂ - x₃) * hℓB_mul - (x₂ - x₃) ^ 2 * hx_rel
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hx23))
      dsimp only [F]; rw [← h3Q_x]; linear_combination -htanB + (ℓB - ℓA) * hy3_neg
    · have hm := hF_fac x₃ y₃ heq3
      have h0 : y₃ + yQ - ℓB * (x₃ - xQ) = 0 := sub_eq_zero.mpr hLB3
      rw [h0, mul_zero] at hm
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr h3Q_x)
  have hFH : F xH (-yH) = 0 := by
    have hLAH : -yH - yQ = ℓA * (xH - xQ) := by linear_combination -hyH_eq + hLA1
    by_cases hHQ_x : xH = xQ
    · have hyH_eq_yQ : -yH = yQ := by linear_combination hLAH + ℓA * hHQ_x
      have htanA : 2 * ℓA * (-yH) = 3 * xH ^ 2 + a := by
        by_cases h1Q_x : x₁ = xQ
        · rcases htan h1Q_x with ⟨_, h2ℓ⟩
          rw [hyH_eq_yQ, hHQ_x]; exact h2ℓ
        · have hmul : (x₁ - xQ) * (2 * ℓA * yQ - (3 * xQ ^ 2 + a)) = 0 := by
            have hx_rel : ℓA ^ 2 - x₁ - 2 * xQ = 0 := by linear_combination -hxH_eq + hHQ_x
            linear_combination (heq1 - hQ_curv) - (y₁ + yQ) * hLA1 -
              ℓA * (x₁ - xQ) * hLA1 - (x₁ - xQ) ^ 2 * hx_rel
          have h2ℓ := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h1Q_x))
          rw [hyH_eq_yQ, hHQ_x]; exact h2ℓ
      have hyQ_eq : yQ = -yH := hyH_eq_yQ.symm
      dsimp only [F]; rw [← hHQ_x, hyQ_eq]
      linear_combination -htanA
    · have heqH' : (-yH) ^ 2 = xH ^ 3 + a * xH + b := by linear_combination heqH
      have hm := hF_fac xH (-yH) heqH'
      have h0 : -yH - yQ - ℓA * (xH - xQ) = 0 := sub_eq_zero.mpr hLAH
      rw [h0, zero_mul] at hm
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hHQ_x)
  -- Show ℓA + ℓB ≠ 0 (otherwise F is a monic degree-2 polynomial in x with 3 distinct roots x₁, x₂, x₃!)
  have hsum_ne : ℓA + ℓB ≠ 0 := by
    intro h0
    have hV : vand3 x₁ x₂ x₃ = 0 := by
      unfold vand3
      have hid : (x₂ - x₁) * (x₃ - x₁) * (x₃ - x₂) =
          (x₃ - x₂) * F x₁ y₁ - (x₃ - x₁) * F x₂ y₂ + (x₂ - x₁) * F x₃ y₃ +
          (ℓA + ℓB) * ((x₃ - x₂) * y₁ - (x₃ - x₁) * y₂ + (x₂ - x₁) * y₃) := by
        dsimp only [F]; ring
      rw [hid, hF1, hF2, hF3, h0]; ring
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx12.symm) (sub_ne_zero.mpr hx13.symm))
      (sub_ne_zero.mpr hx23.symm) hV
  -- Divide F by (ℓA + ℓB) to extract explicit (α, β, γ)!
  set α : K := (ℓA + ℓB)⁻¹
  set β : K := (xQ + ℓA * ℓB) * α
  set γ : K := (xQ ^ 2 + a + (ℓB - ℓA) * yQ - ℓA * ℓB * xQ) * α
  have hα_ne : α ≠ 0 := inv_ne_zero hsum_ne
  have hα_mul : (ℓA + ℓB) * α = 1 := mul_inv_cancel₀ hsum_ne
  have hpar : ∀ x y : K, F x y = 0 → y = α * x ^ 2 + β * x + γ := by
    intro x y hFx
    dsimp only [F] at hFx
    dsimp only [β, γ]
    have hmul : (ℓA + ℓB) * (y - (α * x ^ 2 + (xQ + ℓA * ℓB) * α * x +
        (xQ ^ 2 + a + (ℓB - ℓA) * yQ - ℓA * ℓB * xQ) * α)) = 0 := by
      linear_combination -hFx - (x ^ 2 + (xQ + ℓA * ℓB) * x +
        (xQ ^ 2 + a + (ℓB - ℓA) * yQ - ℓA * ℓB * xQ)) * hα_mul
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsum_ne)
  refine ⟨α, β, γ, hα_ne, hpar x₁ y₁ hF1, hpar x₂ y₂ hF2, hpar x₃ y₃ hF3, hpar xH (-yH) hFH, ?_⟩
  -- Vieta identity α² (x₁ + x₂ + x₃ + xH) + 2 α β = 1 directly from xQ = ℓB² - x₂ - x₃ and xH = ℓA² - x₁ - xQ!
  dsimp only [β]
  have hxsum : x₁ + x₂ + x₃ + xH = ℓA ^ 2 + ℓB ^ 2 - 2 * xQ := by
    dsimp only [xQ] at hxH_eq ⊢; linear_combination hxH_eq
  rw [hxsum]
  linear_combination ((ℓA + ℓB) * α + 1) * hα_mul

/-- **`[ADVANCE 2B]` — Exact `4 × 4` Oriented Parabola Determinant Characterization (Any Field `K`):**
On ANY short Weierstrass curve `y² = x³ + a·x + b` over ANY field `K`, for ANY 4 affine points
`P₁, P₂, P₃, P_H ∈ E(K)` with pairwise distinct `x`-coordinates:
`parabolaDet4 x₁ y₁ x₂ y₂ x₃ y₃ xH (-yH) = 0 ↔ P₁ + P₂ + P₃ = P_H`!
Unlike `x`-only Semaev `f_4(x₁, x₂, x₃, x_H) = 0`, this determinant explicitly retains all four
`y`-orientations and rejects all sign-flipped echoes! -/
theorem parabolaDet4_eq_zero_iff_sum_eq {K : Type*} [Field K] [DecidableEq K] {a b : K}
    {x₁ y₁ x₂ y₂ x₃ y₃ xH yH : K}
    (h₁ : (swAffCurveK K a b).Nonsingular x₁ y₁)
    (h₂ : (swAffCurveK K a b).Nonsingular x₂ y₂)
    (h₃ : (swAffCurveK K a b).Nonsingular x₃ y₃)
    (hH : (swAffCurveK K a b).Nonsingular xH yH)
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx1H : x₁ ≠ xH)
    (hx23 : x₂ ≠ x₃) (hx2H : x₂ ≠ xH) (hx3H : x₃ ≠ xH) :
    parabolaDet4 x₁ y₁ x₂ y₂ x₃ y₃ xH (-yH) = 0 ↔
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ =
      WeierstrassCurve.Affine.Point.some xH yH hH := by
  have heq1 : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b := swAffCurveK_equation_iff.mp h₁.1
  have heq2 : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b := swAffCurveK_equation_iff.mp h₂.1
  have heq3 : y₃ ^ 2 = x₃ ^ 3 + a * x₃ + b := swAffCurveK_equation_iff.mp h₃.1
  have heqH : yH ^ 2 = xH ^ 3 + a * xH + b := swAffCurveK_equation_iff.mp hH.1
  have hV : vand3 x₁ x₂ x₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx12.symm) (sub_ne_zero.mpr hx13.symm))
      (sub_ne_zero.mpr hx23.symm)
  set α₀ : K := triDet x₁ y₁ x₂ y₂ x₃ y₃ / vand3 x₁ x₂ x₃
  set β₀ : K := (y₂ - y₁) / (x₂ - x₁) - α₀ * (x₁ + x₂)
  set γ₀ : K := y₁ - α₀ * x₁ ^ 2 - β₀ * x₁
  have hdet_eq := parabolaDet4_eq_vand3_mul_sub (y₁ := y₁) (y₂ := y₂) (y₃ := y₃)
    (x₄ := xH) (y₄ := -yH) hx12 hx13 hx23
  -- Uniqueness of quadratic interpolation through (x₁, y₁), (x₂, y₂), (x₃, y₃)
  have huniq : ∀ α β γ : K,
      y₁ = α * x₁ ^ 2 + β * x₁ + γ →
      y₂ = α * x₂ ^ 2 + β * x₂ + γ →
      y₃ = α * x₃ ^ 2 + β * x₃ + γ →
      α = α₀ ∧ β = β₀ ∧ γ = γ₀ := by
    intro α β γ hy1 hy2 hy3
    have hα : α = α₀ := by
      dsimp only [α₀, triDet, vand3]
      have hmul : (x₂ - x₁) * (x₃ - x₁) * (x₃ - x₂) * α =
          (x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁) := by
        linear_combination -(x₂ - x₁) * hy3 + (x₃ - x₁) * hy2 + (x₂ - x₃) * hy1
      field_simp [sub_ne_zero.mpr hx12.symm, sub_ne_zero.mpr hx13.symm, sub_ne_zero.mpr hx23.symm]
      linear_combination hmul
    have hβ : β = β₀ := by
      dsimp only [β₀]
      rw [← hα]
      have hmul : (x₂ - x₁) * (β + α * (x₁ + x₂)) = y₂ - y₁ := by
        linear_combination -hy2 + hy1
      field_simp [sub_ne_zero.mpr hx12.symm]
      linear_combination hmul
    have hγ : γ = γ₀ := by dsimp only [γ₀]; rw [← hα, ← hβ]; linear_combination -hy1
    exact ⟨hα, hβ, hγ⟩
  constructor
  · intro hdet0
    rw [hdet_eq] at hdet0
    have hyH_par : -yH = α₀ * xH ^ 2 + β₀ * xH + γ₀ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdet0).resolve_left hV)
    have hy1_par : y₁ = α₀ * x₁ ^ 2 + β₀ * x₁ + γ₀ := by dsimp only [γ₀]; ring
    have hy2_par : y₂ = α₀ * x₂ ^ 2 + β₀ * x₂ + γ₀ := by
      have h21 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx12.symm
      dsimp only [β₀, γ₀]; field_simp [h21]; ring
    have hy3_par : y₃ = α₀ * x₃ ^ 2 + β₀ * x₃ + γ₀ := by
      have h21 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx12.symm
      have h31 : x₃ - x₁ ≠ 0 := sub_ne_zero.mpr hx13.symm
      have h32 : x₃ - x₂ ≠ 0 := sub_ne_zero.mpr hx23.symm
      dsimp only [α₀, β₀, γ₀, triDet, vand3]; field_simp [h21, h31, h32]; ring
    -- Apply quartic Vieta to (α₀ x² + β₀ x + γ₀)² - (x³ + a x + b) = 0 at x₁, x₂, x₃, xH!
    have hq_at : ∀ x y : K, y ^ 2 = x ^ 3 + a * x + b → y = α₀ * x ^ 2 + β₀ * x + γ₀ →
        (α₀ ^ 2) * x ^ 4 + (2 * α₀ * β₀ - 1) * x ^ 3 + (β₀ ^ 2 + 2 * α₀ * γ₀) * x ^ 2 +
        (2 * β₀ * γ₀ - a) * x + (γ₀ ^ 2 - b) = 0 := by
      intro x y heq hpar; linear_combination heq - (y + (α₀ * x ^ 2 + β₀ * x + γ₀)) * hpar
    have hvieta := quartic_vieta_sum_four_roots hx12 hx13 hx1H hx23 hx2H hx3H
      (hq_at x₁ y₁ heq1 hy1_par) (hq_at x₂ y₂ heq2 hy2_par)
      (hq_at x₃ y₃ heq3 hy3_par) (hq_at xH (-yH) (by linear_combination heqH) hyH_par)
    -- Therefore α₀ ≠ 0 (since α₀ = 0 would give 0 - 1 = 0!)
    have hα₀_ne : α₀ ≠ 0 := by
      intro h0; rw [h0] at hvieta; norm_num at hvieta
    -- Therefore triDet ≠ 0, so P₁ + P₂ + P₃ ≠ 0!
    have hΔ_ne : triDet x₁ y₁ x₂ y₂ x₃ y₃ ≠ 0 := by
      intro h0; apply hα₀_ne; dsimp only [α₀]; rw [h0, zero_div]
    have hsum_ne : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
        WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ ≠ 0 := by
      intro h0; exact hΔ_ne ((triDet_eq_zero_iff_add_eq_zero h₁ h₂ h₃ hx12 hx13 hx23).mpr h0)
    -- Let P' = P₁ + P₂ + P₃ = .some x' y' h'
    cases hP' : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
        WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ with
    | zero => exact absurd hP' hsum_ne
    | some x' y' hns' =>
      rcases exists_parabola_of_sum_eq h₁ h₂ h₃ hns' hx12 hx13 hx23 hP' with
        ⟨α', β', γ', _, hy1', hy2', hy3', hyH', hvieta'⟩
      rcases huniq α' β' γ' hy1' hy2' hy3' with ⟨rfl, rfl, rfl⟩
      have hx_eq : x' = xH := by
        have hmul : α₀ ^ 2 * (x' - xH) = 0 := by linear_combination hvieta' - hvieta
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hα₀_ne))
      have hy_eq : y' = yH := by
        rw [hx_eq] at hyH'
        linear_combination -(hyH'.trans hyH_par.symm)
      congr 1
  · intro hsum
    rcases exists_parabola_of_sum_eq h₁ h₂ h₃ hH hx12 hx13 hx23 hsum with
      ⟨α', β', γ', _, hy1', hy2', hy3', hyH', _⟩
    rcases huniq α' β' γ' hy1' hy2' hy3' with ⟨rfl, rfl, rfl⟩
    rw [hdet_eq, ← hyH', sub_self, mul_zero]

/-- **`[ADVANCE 2C]` — Paul's Universal Triangle-Curvature / Chord-Slope Identity (Any Field `K`):**
Whenever `P₁ + P₂ + P₃ = P_H` on `y² = x³ + a·x + b` with pairwise distinct `x`-coordinates,
Paul's normalized triangle determinant `α = triDet(P₁, P₂, P₃) / vand3(x₁, x₂, x₃)` satisfies
the exact reciprocal chord-slope law:
`triDet(P₁, P₂, P₃) * (slope(P₁, -P_H) + slope(P₂, P₃)) = vand3(x₁, x₂, x₃)`! -/
theorem paul_triangle_curvature_slope_identity {K : Type*} [Field K] [DecidableEq K] {a b : K}
    {x₁ y₁ x₂ y₂ x₃ y₃ xH yH : K}
    (h₁ : (swAffCurveK K a b).Nonsingular x₁ y₁)
    (h₂ : (swAffCurveK K a b).Nonsingular x₂ y₂)
    (h₃ : (swAffCurveK K a b).Nonsingular x₃ y₃)
    (hH : (swAffCurveK K a b).Nonsingular xH yH)
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx1H : x₁ ≠ xH)
    (hx23 : x₂ ≠ x₃)
    (hsum : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
            WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
            WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ =
            WeierstrassCurve.Affine.Point.some xH yH hH) :
    triDet x₁ y₁ x₂ y₂ x₃ y₃ * (((-yH - y₁) / (xH - x₁)) + ((y₃ - y₂) / (x₃ - x₂))) =
      vand3 x₁ x₂ x₃ := by
  rcases exists_parabola_of_sum_eq h₁ h₂ h₃ hH hx12 hx13 hx23 hsum with
    ⟨α, β, γ, _, hy1, hy2, hy3, hyH, hvieta⟩
  have hH1 : xH - x₁ ≠ 0 := sub_ne_zero.mpr hx1H.symm
  have h32 : x₃ - x₂ ≠ 0 := sub_ne_zero.mpr hx23.symm
  have hlam1 : (-yH - y₁) / (xH - x₁) = α * (xH + x₁) + β := by
    rw [hyH, hy1]; field_simp [hH1]; ring
  have hlam2 : (y₃ - y₂) / (x₃ - x₂) = α * (x₃ + x₂) + β := by
    rw [hy3, hy2]; field_simp [h32]; ring
  have hΔ : triDet x₁ y₁ x₂ y₂ x₃ y₃ = α * vand3 x₁ x₂ x₃ := by
    unfold triDet vand3; rw [hy1, hy2, hy3]; ring
  rw [hΔ, hlam1, hlam2]
  linear_combination vand3 x₁ x₂ x₃ * hvieta

/-- **`[ADVANCE 2D]` — Paul's Line Curvature Quadratic & Hook-Injectivity Theorem:**
For any triple `P₁, P₂, P₃` on `y² = x³ + a·x + b` summing to `P_H` with pairwise distinct
`x`-coordinates and `x₁ + x₂ + x₃ = X_H`, the normalized curvature `α = triDet / vand3` satisfies
`(2 x₁ + x_H - X_H) α² - 2 ((-y_H - y₁)/(x_H - x₁)) α + 1 = 0`.
Moreover (when `char K ≠ 2`), for a FIXED hook `(P_H, X_H)`, `α` uniquely determines the entire
parabola `(α, β, γ)` — hence uniquely determines the unordered triple `{x₁, x₂, x₃}`! -/
theorem paul_parabola_curvature_quadratic {K : Type*} [Field K] [DecidableEq K] {a b : K}
    {x₁ y₁ x₂ y₂ x₃ y₃ xH yH XH : K}
    (h₁ : (swAffCurveK K a b).Nonsingular x₁ y₁)
    (h₂ : (swAffCurveK K a b).Nonsingular x₂ y₂)
    (h₃ : (swAffCurveK K a b).Nonsingular x₃ y₃)
    (hH : (swAffCurveK K a b).Nonsingular xH yH)
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx1H : x₁ ≠ xH) (hx23 : x₂ ≠ x₃)
    (hsum : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
            WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
            WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ =
            WeierstrassCurve.Affine.Point.some xH yH hH)
    (hXH : x₁ + x₂ + x₃ = XH) :
    let α : K := triDet x₁ y₁ x₂ y₂ x₃ y₃ / vand3 x₁ x₂ x₃
    (2 * x₁ + xH - XH) * α ^ 2 - 2 * ((-yH - y₁) / (xH - x₁)) * α + 1 = 0 := by
  rcases exists_parabola_of_sum_eq h₁ h₂ h₃ hH hx12 hx13 hx23 hsum with
    ⟨α, β, γ, _, hy1, hy2, hy3, hyH, hvieta⟩
  have hV : vand3 x₁ x₂ x₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx12.symm) (sub_ne_zero.mpr hx13.symm))
      (sub_ne_zero.mpr hx23.symm)
  have hα_eq : triDet x₁ y₁ x₂ y₂ x₃ y₃ / vand3 x₁ x₂ x₃ = α := by
    have hΔ : triDet x₁ y₁ x₂ y₂ x₃ y₃ = α * vand3 x₁ x₂ x₃ := by
      unfold triDet vand3; rw [hy1, hy2, hy3]; ring
    rw [hΔ, mul_div_cancel_right₀ α hV]
  have hH1 : xH - x₁ ≠ 0 := sub_ne_zero.mpr hx1H.symm
  have hlam : (-yH - y₁) / (xH - x₁) = α * (xH + x₁) + β := by
    rw [hyH, hy1]; field_simp [hH1]; ring
  dsimp only
  rw [hα_eq, hlam, ← hXH]
  linear_combination -hvieta

/-- Hook-injectivity of Paul's curvature `α = triDet / vand3`: when `char K ≠ 2`, if two
distinct-`x` triples `(P₁, P₂, P₃)` and `(Q₁, Q₂, Q₃)` sum to the SAME `P_H` with the SAME
`x`-sum `x₁ + x₂ + x₃ = u₁ + u₂ + u₃` AND the SAME curvature `α`, then `u₁ ∈ {x₁, x₂, x₃}`
(and symmetrically `{u₁, u₂, u₃} = {x₁, x₂, x₃}`)! -/
theorem paul_curvature_injective_on_hook {K : Type*} [Field K] [DecidableEq K] (h2 : (2 : K) ≠ 0) {a b : K}
    {x₁ y₁ x₂ y₂ x₃ y₃ u₁ v₁ u₂ v₂ u₃ v₃ xH yH : K}
    (hp₁ : (swAffCurveK K a b).Nonsingular x₁ y₁)
    (hp₂ : (swAffCurveK K a b).Nonsingular x₂ y₂)
    (hp₃ : (swAffCurveK K a b).Nonsingular x₃ y₃)
    (hq₁ : (swAffCurveK K a b).Nonsingular u₁ v₁)
    (hq₂ : (swAffCurveK K a b).Nonsingular u₂ v₂)
    (hq₃ : (swAffCurveK K a b).Nonsingular u₃ v₃)
    (hH : (swAffCurveK K a b).Nonsingular xH yH)
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hx1H : x₁ ≠ xH) (hx2H : x₂ ≠ xH) (hx3H : x₃ ≠ xH)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃) (hu1H : u₁ ≠ xH)
    (hsumP : WeierstrassCurve.Affine.Point.some x₁ y₁ hp₁ +
             WeierstrassCurve.Affine.Point.some x₂ y₂ hp₂ +
             WeierstrassCurve.Affine.Point.some x₃ y₃ hp₃ =
             WeierstrassCurve.Affine.Point.some xH yH hH)
    (hsumQ : WeierstrassCurve.Affine.Point.some u₁ v₁ hq₁ +
             WeierstrassCurve.Affine.Point.some u₂ v₂ hq₂ +
             WeierstrassCurve.Affine.Point.some u₃ v₃ hq₃ =
             WeierstrassCurve.Affine.Point.some xH yH hH)
    (hxsum : x₁ + x₂ + x₃ = u₁ + u₂ + u₃)
    (hα_eq : triDet x₁ y₁ x₂ y₂ x₃ y₃ / vand3 x₁ x₂ x₃ =
             triDet u₁ v₁ u₂ v₂ u₃ v₃ / vand3 u₁ u₂ u₃) :
    u₁ = x₁ ∨ u₁ = x₂ ∨ u₁ = x₃ := by
  rcases exists_parabola_of_sum_eq hp₁ hp₂ hp₃ hH hx12 hx13 hx23 hsumP with
    ⟨α₁, β₁, γ₁, hα₁, hy1, hy2, hy3, hyH1, hv1⟩
  rcases exists_parabola_of_sum_eq hq₁ hq₂ hq₃ hH hu12 hu13 hu23 hsumQ with
    ⟨α₂, β₂, γ₂, _, hv1', hv2', hv3', hyH2, hv2⟩
  have hVP : vand3 x₁ x₂ x₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx12.symm) (sub_ne_zero.mpr hx13.symm))
      (sub_ne_zero.mpr hx23.symm)
  have hVQ : vand3 u₁ u₂ u₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hu12.symm) (sub_ne_zero.mpr hu13.symm))
      (sub_ne_zero.mpr hu23.symm)
  have hα1_val : triDet x₁ y₁ x₂ y₂ x₃ y₃ / vand3 x₁ x₂ x₃ = α₁ := by
    have : triDet x₁ y₁ x₂ y₂ x₃ y₃ = α₁ * vand3 x₁ x₂ x₃ := by
      unfold triDet vand3; rw [hy1, hy2, hy3]; ring
    rw [this, mul_div_cancel_right₀ α₁ hVP]
  have hα2_val : triDet u₁ v₁ u₂ v₂ u₃ v₃ / vand3 u₁ u₂ u₃ = α₂ := by
    have : triDet u₁ v₁ u₂ v₂ u₃ v₃ = α₂ * vand3 u₁ u₂ u₃ := by
      unfold triDet vand3; rw [hv1', hv2', hv3']; ring
    rw [this, mul_div_cancel_right₀ α₂ hVQ]
  have hα_same : α₁ = α₂ := hα1_val.symm.trans (hα_eq.trans hα2_val)
  subst hα_same
  have hβ_same : β₁ = β₂ := by
    have hmul : 2 * α₁ * (β₁ - β₂) = 0 := by
      linear_combination hv1 - hv2 - α₁ ^ 2 * hxsum
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h2 hα₁))
  subst hβ_same
  have hγ_same : γ₁ = γ₂ := by linear_combination hyH2 - hyH1
  subst hγ_same
  -- Now (α₁ X² + β₁ X + γ₁)² - (X³ + a X + b) has leading coeff α₁² ≠ 0 and vanishes at x₁, x₂, x₃, xH, AND u₁!
  set P4 : K[X] :=
    (Polynomial.C α₁ * Polynomial.X ^ 2 + Polynomial.C β₁ * Polynomial.X + Polynomial.C γ₁) ^ 2 -
      swCubicK a b
  have hP4_ne : P4 ≠ 0 := by
    intro h0
    have hc4 : P4.coeff 4 = 0 := by rw [h0, Polynomial.coeff_zero]
    have hcoeff4 : P4.coeff 4 = α₁ ^ 2 := by
      unfold P4 swCubicK
      rw [Polynomial.coeff_sub]
      have hsq : (Polynomial.C α₁ * Polynomial.X ^ 2 + Polynomial.C β₁ * Polynomial.X +
          Polynomial.C γ₁ : K[X]) ^ 2 =
          Polynomial.C (α₁ ^ 2) * Polynomial.X ^ 4 +
          Polynomial.C (2 * α₁ * β₁) * Polynomial.X ^ 3 +
          Polynomial.C (β₁ ^ 2 + 2 * α₁ * γ₁) * Polynomial.X ^ 2 +
          Polynomial.C (2 * β₁ * γ₁) * Polynomial.X +
          Polynomial.C (γ₁ ^ 2) := by
        simp only [map_add, map_mul, map_pow, map_ofNat]; ring
      rw [hsq]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    exact pow_ne_zero 2 hα₁ (hcoeff4.symm.trans hc4)
  have hP4_deg : P4.natDegree ≤ 4 := by
    unfold P4 swCubicK
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans Polynomial.natDegree_pow_le ?_
      have hq : (Polynomial.C α₁ * Polynomial.X ^ 2 + Polynomial.C β₁ * Polynomial.X +
          Polynomial.C γ₁ : K[X]).natDegree ≤ 2 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_pow_le 2
        · refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, zero_add]; exact le_trans Polynomial.natDegree_X_le (by omega)
      omega
    · rw [show Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b = swCubicK a b from rfl,
          swCubicK_natDegree]; omega
  have hroot : ∀ x y : K, y ^ 2 = x ^ 3 + a * x + b → y = α₁ * x ^ 2 + β₁ * x + γ₁ →
      x ∈ P4.roots.toFinset := by
    intro x y heq hpar
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP4_ne, Polynomial.IsRoot.def]
    unfold P4
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, swCubicK_eval]
    linear_combination heq - (y + (α₁ * x ^ 2 + β₁ * x + γ₁)) * hpar
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hu1x1, hu1x2, hu1x3⟩
  have h5_sub : ({x₁, x₂, x₃, xH, u₁} : Finset K) ⊆ P4.roots.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h | h | h <;> rw [h]
    · exact hroot x₁ y₁ (swAffCurveK_equation_iff.mp hp₁.1) hy1
    · exact hroot x₂ y₂ (swAffCurveK_equation_iff.mp hp₂.1) hy2
    · exact hroot x₃ y₃ (swAffCurveK_equation_iff.mp hp₃.1) hy3
    · exact hroot xH (-yH) (by linear_combination swAffCurveK_equation_iff.mp hH.1) hyH1
    · exact hroot u₁ v₁ (swAffCurveK_equation_iff.mp hq₁.1) hv1'
  have h5_card : ({x₁, x₂, x₃, xH, u₁} : Finset K).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hu1H.symm]
    · simp [hx3H, hu1x3.symm]
    · simp [hx23, hx2H, hu1x2.symm]
    · simp [hx12, hx13, hx1H, hu1x1.symm]
  have hle4 : P4.roots.toFinset.card ≤ 4 :=
    le_trans (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)) hP4_deg
  have h5_le : 5 ≤ P4.roots.toFinset.card := by rw [← h5_card]; exact Finset.card_le_card h5_sub
  omega

/-- **`[ADVANCE 2E]` — Exact Real-Curve Inflection / Triangle-Flip Sign Theorem on `y² = x³ + b` (`b > 0`):**
On the upper real branch `y = √(x³ + b)` of `y² = x³ + b` (including `secp256k1`'s `y² = x³ + 7`),
the exact second-derivative numerator `y'' = 3 x (x³ + 4 b) / (4 y³)` changes sign at the unique
real inflection point (3-torsion flex) `x = 0`:
- `x < 0` (with `x³ + b > 0`): `3 x (x³ + 4 b) < 0` (strictly concave: middle point sits ABOVE chord, `Δ < 0`);
- `x = 0`: `3 x (x³ + 4 b) = 0` (inflection flex `(0, ±√b)`, where sliding triangles flip orientation);
- `x > 0`: `3 x (x³ + 4 b) > 0` (strictly convex: middle point sits BELOW chord, `Δ > 0`). -/
theorem real_secp_inflection_sign {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {b x : K} (hb : 0 < b) (hdom : 0 < x ^ 3 + b) :
    (x < 0 → 3 * x * (x ^ 3 + 4 * b) < 0) ∧
    (x = 0 → 3 * x * (x ^ 3 + 4 * b) = 0) ∧
    (0 < x → 0 < 3 * x * (x ^ 3 + 4 * b)) := by
  have hpos4 : 0 < x ^ 3 + 4 * b := by linarith
  refine ⟨fun hx => ?_, fun hx => by rw [hx]; ring, fun hx => ?_⟩
  · have h3x : 3 * x < 0 := by linarith
    exact mul_neg_of_neg_of_pos h3x hpos4
  · have h3x : 0 < 3 * x := by linarith
    exact mul_pos h3x hpos4

end Advance2PaulTriangleGeometry

/-! ## Section 3 (`[WALL 1]`): Kernel-Verified `E₄₃₃` Engine & Astra's Test 7 Disjoint Triple-Echo Wall
(`y² = x³ + 7` over `𝔽_433`, `n = 397`, `G = (1, 21)`, line `x = 331 k + 427`) -/

section Wall1DisjointTriple433

theorem prime_433 : Nat.Prime 433 := by norm_num

theorem prime_397 : Nat.Prime 397 := by norm_num

local instance instFactPrime433 : Fact (Nat.Prime 433) := ⟨prime_433⟩

/-- The elliptic curve `E₄₃₃ : y² = x³ + 7` over `𝔽_433`. -/
abbrev curve433 : WeierstrassCurve (ZMod 433) := swCurve 433 0 7

/-- The affine chart of `E₄₃₃`. -/
abbrev affCurve433 : WeierstrassCurve.Affine (ZMod 433) := swAffCurve 433 0 7

theorem curve433_Δ_ne_zero : curve433.Δ ≠ 0 := by
  have hΔ : curve433.Δ = -(21168 : ZMod 433) := by
    simp [curve433, swCurve, swCurveK, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  rw [hΔ]; decide

theorem G433_equation : affCurve433.Equation (1 : ZMod 433) (21 : ZMod 433) := by
  rw [swAffCurveK_equation_iff]; decide

theorem G433_nonsingular : affCurve433.Nonsingular (1 : ZMod 433) (21 : ZMod 433) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero curve433_Δ_ne_zero).mp
    G433_equation

/-- Generator `G₄₃₃ = (1, 21)` of `E₄₃₃(𝔽_433)` (`addOrderOf G₄₃₃ = 397`). -/
def G433 : affCurve433.Point := .some (1 : ZMod 433) (21 : ZMod 433) G433_nonsingular

theorem G433_ne_zero : G433 ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero G433_nonsingular

/-- Pure-`ℕ` modular subtraction modulo `433`. -/
def msub433 (a b : ℕ) : ℕ := (a % 433 + 433 - b % 433) % 433

private theorem msub433_cast (a b : ℕ) :
    ((msub433 a b : ℕ) : ZMod 433) = (a : ZMod 433) - (b : ZMod 433) := by
  unfold msub433
  have hbp : b % 433 ≤ 433 := le_of_lt (Nat.mod_lt b (by omega))
  have hle : b % 433 ≤ a % 433 + 433 := le_trans hbp (Nat.le_add_left 433 (a % 433))
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
    ZMod.natCast_self, add_zero]

private theorem zmod433_ne_zero_of_mod_ne_zero {a : ℕ} (h : a % 433 ≠ 0) :
    (a : ZMod 433) ≠ 0 := by
  intro h0
  exact h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a 433).mp h0))

/-- Pure-`ℕ` Jacobian point doubling for `y² = x³ + 7 (mod 433)`. -/
def jacDbl433 (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X, Y, Z) := P
  if Z % 433 = 0 ∨ Y % 433 = 0 then (1, 1, 0)
  else
    let Y2 := (Y * Y) % 433
    let S := (4 * X * Y2) % 433
    let M := (3 * X * X) % 433
    let X3 := msub433 (M * M) (2 * S)
    let Y3 := msub433 (M * msub433 S X3) (8 * Y2 * Y2)
    let Z3 := (2 * Y * Z) % 433
    (X3, Y3, Z3)

/-- Pure-`ℕ` Jacobian point addition for `y² = x³ + 7 (mod 433)`. -/
def jacAdd433 (P1 P2 : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X1, Y1, Z1) := P1
  let (X2, Y2, Z2) := P2
  if Z1 % 433 = 0 then P2
  else if Z2 % 433 = 0 then P1
  else
    let Z1_2 := (Z1 * Z1) % 433
    let Z2_2 := (Z2 * Z2) % 433
    let U1 := (X1 * Z2_2) % 433
    let U2 := (X2 * Z1_2) % 433
    let S1 := ((Y1 * Z2_2) % 433 * Z2) % 433
    let S2 := ((Y2 * Z1_2) % 433 * Z1) % 433
    if U1 = U2 then
      if S1 = S2 then jacDbl433 P1 else (1, 1, 0)
    else
      let H := msub433 U2 U1
      let R := msub433 S2 S1
      let H2 := (H * H) % 433
      let H3 := (H2 * H) % 433
      let U1H2 := (U1 * H2) % 433
      let X3 := msub433 (msub433 (R * R) H3) (2 * U1H2)
      let Y3 := msub433 (R * msub433 U1H2 X3) (S1 * H3)
      let Z3 := ((H * Z1) % 433 * Z2) % 433
      (X3, Y3, Z3)

/-- Binary double-and-add Jacobian scalar multiplication modulo `433` (exact for `k < 2 ^ fuel`). -/
def jacSMul433Fuel : ℕ → ℕ → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ)
  | 0, _, acc, _ => acc
  | fuel + 1, k, acc, cur =>
    if k = 0 then acc
    else
      let acc' := if k % 2 = 1 then jacAdd433 acc cur else acc
      let cur' := jacDbl433 cur
      jacSMul433Fuel fuel (k / 2) acc' cur'

def jacSMul433 (k : ℕ) : ℕ × ℕ × ℕ :=
  jacSMul433Fuel 9 k (1, 1, 0) (1, 21, 1)

/-- Fast pure-`ℕ` modular exponentiation modulo `433`. -/
def powMod433Fuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then (acc * b) % 433 else acc
      powMod433Fuel fuel ((b * b) % 433) (e / 2) acc'

/-- Pure-`ℕ` modular inverse modulo `433`: `a ^ 431 % 433`. -/
def invMod433 (a : ℕ) : ℕ := powMod433Fuel 9 (a % 433) 431 1

/-- Pure-`ℕ` affine `x`-coordinate of `k • G₄₃₃` modulo `433`. -/
def ecX433 (k : ℕ) : ℕ :=
  let J := jacSMul433 k
  (J.1 * invMod433 ((J.2.2 * J.2.2) % 433)) % 433

/-- Pure-`ℕ` affine `y`-coordinate of `k • G₄₃₃` modulo `433`. -/
def ecY433 (k : ℕ) : ℕ :=
  let J := jacSMul433 k
  (J.2.1 * invMod433 (((J.2.2 * J.2.2) % 433 * J.2.2) % 433)) % 433

/-- Jacobian representation relation on `affCurve433`. -/
def JacRep433 (J : ℕ × ℕ × ℕ) (P : affCurve433.Point) : Prop :=
  ((J.2.2 : ZMod 433) = 0 ∧ P = 0) ∨
  ∃ (x y : ZMod 433) (h : affCurve433.Nonsingular x y),
    (J.2.2 : ZMod 433) ≠ 0 ∧ P = .some x y h ∧
    (J.1 : ZMod 433) = x * (J.2.2 : ZMod 433) ^ 2 ∧
    (J.2.1 : ZMod 433) = y * (J.2.2 : ZMod 433) ^ 3

private theorem two_ne_zero_433 : (2 : ZMod 433) ≠ 0 := by decide

private theorem jacRep433_dbl {J : ℕ × ℕ × ℕ} {P : affCurve433.Point} (h : JacRep433 J P) :
    JacRep433 (jacDbl433 J) (P + P) := by
  rcases J with ⟨X, Y, Z⟩
  rcases h with ⟨hZ0, rfl⟩ | ⟨x, y, hns, hZne, rfl, hX, hY⟩
  · have hZm : Z % 433 = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Z 433).mp hZ0)
    simp only [jacDbl433, hZm, true_or, ↓reduceIte, add_zero]
    left; exact ⟨by simp, rfl⟩
  · have hZmn : Z % 433 ≠ 0 := by
      intro h0; exact hZne ((ZMod.natCast_eq_zero_iff Z 433).mpr (Nat.dvd_of_mod_eq_zero h0))
    by_cases hYm : Y % 433 = 0
    · have hY0 : (Y : ZMod 433) = 0 :=
        (ZMod.natCast_eq_zero_iff Y 433).mpr (Nat.dvd_of_mod_eq_zero hYm)
      have hy0 : y = 0 := by
        rw [hY0] at hY
        exact (mul_eq_zero.mp hY.symm).resolve_right (pow_ne_zero 3 hZne)
      simp only [jacDbl433, hYm, or_true, ↓reduceIte]
      left
      refine ⟨by simp, WeierstrassCurve.Affine.Point.add_of_Y_eq rfl ?_⟩
      rw [swAffCurveK_negY, hy0, neg_zero]
    · have hYne : (Y : ZMod 433) ≠ 0 := zmod433_ne_zero_of_mod_ne_zero hYm
      have hyne : y ≠ 0 := by intro hy0; rw [hy0, zero_mul] at hY; exact hYne hY
      have hyneg : y ≠ affCurve433.negY x y := by
        rw [swAffCurveK_negY]
        intro heq
        have h2y : (2 : ZMod 433) * y = 0 := by linear_combination heq
        exact hyne ((mul_eq_zero.mp h2y).resolve_left two_ne_zero_433)
      have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne hyneg (h₁ := hns) (h₂ := hns)
      rw [hadd]
      have hsl : affCurve433.slope x x y y = 3 * x ^ 2 / (2 * y) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg, swAffCurveK_negY]
        change (3 * x ^ 2 + 2 * 0 * x + 0 - 0 * y) / (y - -y) = 3 * x ^ 2 / (2 * y)
        congr 1 <;> ring
      simp only [jacDbl433, hZmn, hYm, or_self, ↓reduceIte]
      right
      refine ⟨_, _, _, ?_, rfl, ?_, ?_⟩
      · simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]
        exact mul_ne_zero (mul_ne_zero two_ne_zero_433 hYne) hZne
      · rw [swAffCurveK_addX, hsl]
        simp only [msub433_cast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hX, hY]
        field_simp [two_ne_zero_433, hyne, hZne]; ring
      · rw [swAffCurveK_addY, hsl]
        simp only [msub433_cast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hX, hY]
        field_simp [two_ne_zero_433, hyne, hZne]; ring

private theorem jacRep433_add {J1 J2 : ℕ × ℕ × ℕ} {P1 P2 : affCurve433.Point}
    (h1 : JacRep433 J1 P1) (h2 : JacRep433 J2 P2) :
    JacRep433 (jacAdd433 J1 J2) (P1 + P2) := by
  rcases J1 with ⟨X1, Y1, Z1⟩
  rcases J2 with ⟨X2, Y2, Z2⟩
  rcases h1 with ⟨hZ1_0, rfl⟩ | ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩
  · have hZ1m : Z1 % 433 = 0 :=
      Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Z1 433).mp hZ1_0)
    simp only [jacAdd433, hZ1m, ↓reduceIte, zero_add]; exact h2
  · have hZ1mn : Z1 % 433 ≠ 0 := by
      intro h0; exact hZ1ne ((ZMod.natCast_eq_zero_iff Z1 433).mpr (Nat.dvd_of_mod_eq_zero h0))
    rcases h2 with ⟨hZ2_0, rfl⟩ | ⟨x2, y2, hns2, hZ2ne, rfl, hX2, hY2⟩
    · have hZ2m : Z2 % 433 = 0 :=
        Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Z2 433).mp hZ2_0)
      simp only [jacAdd433, hZ1mn, hZ2m, ↓reduceIte, add_zero]
      right; exact ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩
    · have hZ2mn : Z2 % 433 ≠ 0 := by
        intro h0; exact hZ2ne ((ZMod.natCast_eq_zero_iff Z2 433).mpr (Nat.dvd_of_mod_eq_zero h0))
      simp only [jacAdd433, hZ1mn, hZ2mn, ↓reduceIte]
      set Z1_2 := (Z1 * Z1) % 433
      set Z2_2 := (Z2 * Z2) % 433
      set U1 := (X1 * Z2_2) % 433
      set U2 := (X2 * Z1_2) % 433
      set S1 := ((Y1 * Z2_2) % 433 * Z2) % 433
      set S2 := ((Y2 * Z1_2) % 433 * Z1) % 433
      have hU1c : (U1 : ZMod 433) = x1 * (Z1 : ZMod 433) ^ 2 * (Z2 : ZMod 433) ^ 2 := by
        simp only [U1, Z2_2, ZMod.natCast_mod, Nat.cast_mul, hX1]; ring
      have hU2c : (U2 : ZMod 433) = x2 * (Z1 : ZMod 433) ^ 2 * (Z2 : ZMod 433) ^ 2 := by
        simp only [U2, Z1_2, ZMod.natCast_mod, Nat.cast_mul, hX2]; ring
      have hS1c : (S1 : ZMod 433) = y1 * (Z1 : ZMod 433) ^ 3 * (Z2 : ZMod 433) ^ 3 := by
        simp only [S1, Z2_2, ZMod.natCast_mod, Nat.cast_mul, hY1]; ring
      have hS2c : (S2 : ZMod 433) = y2 * (Z1 : ZMod 433) ^ 3 * (Z2 : ZMod 433) ^ 3 := by
        simp only [S2, Z1_2, ZMod.natCast_mod, Nat.cast_mul, hY2]; ring
      have hZ12_sq_ne : (Z1 : ZMod 433) ^ 2 * (Z2 : ZMod 433) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hZ1ne) (pow_ne_zero 2 hZ2ne)
      have hZ12_cu_ne : (Z1 : ZMod 433) ^ 3 * (Z2 : ZMod 433) ^ 3 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 3 hZ1ne) (pow_ne_zero 3 hZ2ne)
      by_cases hU : U1 = U2
      · simp only [hU, ↓reduceIte]
        have hx_eq : x1 = x2 := by
          have hUc : (U1 : ZMod 433) = (U2 : ZMod 433) := congrArg Nat.cast hU
          rw [hU1c, hU2c] at hUc
          exact mul_right_cancel₀ hZ12_sq_ne (by linear_combination hUc)
        by_cases hS : S1 = S2
        · simp only [hS, ↓reduceIte]
          have hy_eq : y1 = y2 := by
            have hSc : (S1 : ZMod 433) = (S2 : ZMod 433) := congrArg Nat.cast hS
            rw [hS1c, hS2c] at hSc
            exact mul_right_cancel₀ hZ12_cu_ne (by linear_combination hSc)
          have hpt : WeierstrassCurve.Affine.Point.some x2 y2 hns2 =
              WeierstrassCurve.Affine.Point.some x1 y1 hns1 := by subst hx_eq; subst hy_eq; rfl
          rw [hpt]; exact jacRep433_dbl (Or.inr ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩)
        · simp only [hS, ↓reduceIte]
          have hy_ne : y1 ≠ y2 := by
            intro hy_eq
            have hSc : (S1 : ZMod 433) = (S2 : ZMod 433) := by rw [hS1c, hS2c, hy_eq]
            have hval := congrArg ZMod.val hSc
            rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
                ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))] at hval
            exact hS hval
          have hy_neg : y1 = affCurve433.negY x2 y2 := by
            rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hns1.1 hns2.1 hx_eq with heq | hneg
            · exact absurd heq hy_ne
            · exact hneg
          left; exact ⟨by simp, WeierstrassCurve.Affine.Point.add_of_Y_eq hx_eq hy_neg⟩
      · simp only [hU, ↓reduceIte]
        have hx_ne : x1 ≠ x2 := by
          intro hx_eq
          have hUc : (U1 : ZMod 433) = (U2 : ZMod 433) := by rw [hU1c, hU2c, hx_eq]
          have hval := congrArg ZMod.val hUc
          rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
              ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))] at hval
          exact hU hval
        have hadd := WeierstrassCurve.Affine.Point.add_some (fun hxy => hx_ne hxy.1)
          (h₁ := hns1) (h₂ := hns2)
        rw [hadd]
        have hxsub_ne : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx_ne
        have hH_cast : ((msub433 U2 U1 : ℕ) : ZMod 433) =
            (x2 - x1) * (Z1 : ZMod 433) ^ 2 * (Z2 : ZMod 433) ^ 2 := by
          rw [msub433_cast, hU2c, hU1c]; ring
        have hR_cast : ((msub433 S2 S1 : ℕ) : ZMod 433) =
            (y2 - y1) * (Z1 : ZMod 433) ^ 3 * (Z2 : ZMod 433) ^ 3 := by
          rw [msub433_cast, hS2c, hS1c]; ring
        have hsl : affCurve433.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) :=
          WeierstrassCurve.Affine.slope_of_X_ne hx_ne
        right
        refine ⟨_, _, _, ?_, rfl, ?_, ?_⟩
        · simp only [ZMod.natCast_mod, Nat.cast_mul, hH_cast]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx_ne.symm)
            (pow_ne_zero 2 hZ1ne)) (pow_ne_zero 2 hZ2ne)) hZ1ne) hZ2ne
        · rw [swAffCurveK_addX, hsl]
          simp only [msub433_cast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hH_cast, hR_cast, hU1c]
          field_simp [hxsub_ne, hZ1ne, hZ2ne]; ring
        · rw [swAffCurveK_addY, hsl]
          simp only [msub433_cast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hH_cast, hR_cast, hU1c, hS1c]
          field_simp [hxsub_ne, hZ1ne, hZ2ne]; ring

private theorem jacRep433_smulFuel (fuel k : ℕ) (hk : k < 2 ^ fuel)
    (Jacc Jcur : ℕ × ℕ × ℕ) (A C : affCurve433.Point)
    (hA : JacRep433 Jacc A) (hC : JacRep433 Jcur C) :
    JacRep433 (jacSMul433Fuel fuel k Jacc Jcur) (A + k • C) := by
  induction fuel generalizing k Jacc Jcur A C with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simpa [jacSMul433Fuel] using hA
  | succ fuel ih =>
    unfold jacSMul433Fuel
    by_cases hk0 : k = 0
    · subst hk0; simpa using hA
    · simp only [hk0, ↓reduceIte]
      have hlt : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
      have hC2 : JacRep433 (jacDbl433 Jcur) (C + C) := jacRep433_dbl hC
      by_cases hodd : k % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hA' : JacRep433 (jacAdd433 Jacc Jcur) (A + C) := jacRep433_add hA hC
        have hrec := ih (k / 2) hlt (jacAdd433 Jacc Jcur) (jacDbl433 Jcur) (A + C) (C + C) hA' hC2
        have heq : (A + C) + (k / 2) • (C + C) = A + k • C := by
          rw [← two_nsmul, smul_smul, add_assoc, ← succ_nsmul']; congr 2; omega
        rwa [heq] at hrec
      · simp only [hodd, ↓reduceIte]
        have hrec := ih (k / 2) hlt Jacc (jacDbl433 Jcur) A (C + C) hA hC2
        have heq : A + (k / 2) • (C + C) = A + k • C := by
          rw [← two_nsmul, smul_smul]; congr 2; omega
        rwa [heq] at hrec

theorem jacRep433_smul_G433 (k : ℕ) (hk : k < 512) :
    JacRep433 (jacSMul433 k) (k • G433) := by
  have h0 : JacRep433 (1, 1, 0) (0 : affCurve433.Point) := Or.inl ⟨by simp, rfl⟩
  have hG : JacRep433 (1, 21, 1) G433 := Or.inr ⟨(1 : ZMod 433), (21 : ZMod 433), G433_nonsingular,
    by simp, rfl, by simp, by simp⟩
  simpa [jacSMul433] using jacRep433_smulFuel 9 k hk (1, 1, 0) (1, 21, 1) 0 G433 h0 hG

/-- Exact group order of `G₄₃₃ = (1, 21)` on `y² = x³ + 7` over `𝔽_433`: `addOrderOf G₄₃₃ = 397`. -/
theorem order_G433 : addOrderOf G433 = 397 := by
  have hrep := jacRep433_smul_G433 397 (by decide)
  have hZ : (jacSMul433 397).2.2 % 433 = 0 := by decide
  have hZ0 : ((jacSMul433 397).2.2 : ZMod 433) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 433).mpr (Nat.dvd_of_mod_eq_zero hZ)
  have h397 : 397 • G433 = 0 := by
    rcases hrep with ⟨_, h0⟩ | ⟨_, _, _, hne, _⟩
    · exact h0
    · exact absurd hZ0 hne
  have hdvd : addOrderOf G433 ∣ 397 := addOrderOf_dvd_of_nsmul_eq_zero h397
  rcases (Nat.dvd_prime prime_397).mp hdvd with h1 | hEq
  · exfalso
    have hg0 : G433 = 0 := by
      have := addOrderOf_nsmul_eq_zero G433; rwa [h1, one_nsmul] at this
    exact G433_ne_zero hg0
  · exact hEq

private theorem invMod433_mul_eq_one_fin :
    ∀ a : Fin 433, a.val ≠ 0 → (a.val * invMod433 a.val) % 433 = 1 := by
  decide

private theorem invMod433_cast {a : ℕ} (ha : (a : ZMod 433) ≠ 0) :
    (a : ZMod 433) * (invMod433 a : ZMod 433) = 1 := by
  have hmod_ne : a % 433 ≠ 0 := by
    intro h0; exact ha ((ZMod.natCast_eq_zero_iff a 433).mpr (Nat.dvd_of_mod_eq_zero h0))
  have hinv_mod : invMod433 a = invMod433 (a % 433) := by simp [invMod433]
  have hfin := invMod433_mul_eq_one_fin ⟨a % 433, Nat.mod_lt a (by omega)⟩ hmod_ne
  rw [← hinv_mod] at hfin
  have hcast : (((a % 433) * invMod433 a : ℕ) : ZMod 433) = 1 := by
    rw [← ZMod.natCast_mod, hfin]; rfl
  simpa only [Nat.cast_mul, ZMod.natCast_mod] using hcast

/-- Universal computable coordinate bridge on `E₄₃₃`: for EVERY `1 ≤ k < 397`,
`(swPtX G433 k, swPtY G433 k) = (ecX433 k, ecY433 k)` in `ZMod 433`. -/
theorem curve433_swPt_eq_ec {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < 397) :
    swPtX G433 k = (ecX433 k : ZMod 433) ∧ swPtY G433 k = (ecY433 k : ZMod 433) := by
  have hrep := jacRep433_smul_G433 k (by omega)
  rcases swPt_spec order_G433 hk1 hkn with ⟨hns, hP⟩
  rcases hrep with ⟨_, h0⟩ | ⟨x, y, hns', hZne, hP', hX, hY⟩
  · exfalso; rw [hP] at h0; exact WeierstrassCurve.Affine.Point.some_ne_zero hns h0
  · rw [hP] at hP'; injection hP' with hx hy; subst hx; subst hy
    set J := jacSMul433 k
    have hZ2_ne : (((J.2.2 * J.2.2) % 433 : ℕ) : ZMod 433) ≠ 0 := by
      rw [ZMod.natCast_mod, Nat.cast_mul]; exact mul_ne_zero hZne hZne
    have hZ3_ne : ((((J.2.2 * J.2.2) % 433 * J.2.2) % 433 : ℕ) : ZMod 433) ≠ 0 := by
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul]
      exact mul_ne_zero (mul_ne_zero hZne hZne) hZne
    have hinv2 := invMod433_cast hZ2_ne
    have hinv3 := invMod433_cast hZ3_ne
    constructor
    · change swPtX G433 k = (((J.1 * invMod433 ((J.2.2 * J.2.2) % 433)) % 433 : ℕ) : ZMod 433)
      rw [ZMod.natCast_mod, Nat.cast_mul, hX]
      have hz2 : (((J.2.2 * J.2.2) % 433 : ℕ) : ZMod 433) = (J.2.2 : ZMod 433) ^ 2 := by
        rw [ZMod.natCast_mod, Nat.cast_mul, sq]
      rw [hz2] at hinv2; rw [mul_assoc, hinv2, mul_one]
    · change swPtY G433 k =
        (((J.2.1 * invMod433 (((J.2.2 * J.2.2) % 433 * J.2.2) % 433)) % 433 : ℕ) : ZMod 433)
      rw [ZMod.natCast_mod, Nat.cast_mul, hY]
      have hz3 : ((((J.2.2 * J.2.2) % 433 * J.2.2) % 433 : ℕ) : ZMod 433) =
          (J.2.2 : ZMod 433) ^ 3 := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul]; ring
      rw [hz3] at hinv3; rw [mul_assoc, hinv3, mul_one]

/-- The 6-point lower-half witness `S₄₃₃ = {15, 26, 119, 129, 139, 140}` on `x = 331 k + 427` over `𝔽_433`. -/
def wall1S : Finset ℕ := {15, 26, 119, 129, 139, 140}

/-- Helper: fast kernel evaluation of `E3 S` via `E3_eq_sum_r3_sq` on `(S × S × S).image sum`. -/
theorem E3_eq_sum_image_r3_sq (S : Finset ℕ) :
    E3 S = ∑ H ∈ (S ×ˢ S ×ˢ S).image (fun t => t.1 + t.2.1 + t.2.2), (r3 S H) ^ 2 :=
  E3_eq_sum_r3_sq S _ fun a ha b hb c hc =>
    Finset.mem_image.mpr ⟨(a, b, c), Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hc⟩⟩, rfl⟩

/-- Helper: fast kernel evaluation of `E_ST S T` via sum of squared difference multiplicities. -/
theorem E_ST_eq_sum_diff_sq (S T : Finset ℕ) :
    E_ST S T = ∑ δ ∈ (S ×ˢ T).image (fun p => (p.2 : ℤ) - (p.1 : ℤ)),
      (((S ×ˢ T).filter (fun p => (p.2 : ℤ) - (p.1 : ℤ) = δ)).card) ^ 2 := by
  unfold E_ST
  set D := (S ×ˢ T).image (fun p => (p.2 : ℤ) - (p.1 : ℤ))
  set DiffPairs := ((S ×ˢ T) ×ˢ (S ×ˢ T)).filter
    (fun q => (q.1.2 : ℤ) - (q.1.1 : ℤ) = (q.2.2 : ℤ) - (q.2.1 : ℤ))
  have hbij : (((S ×ˢ T) ×ˢ (S ×ˢ T)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card =
      DiffPairs.card := by
    refine Finset.card_bij (fun q _ => ((q.1.1, q.2.2), (q.2.1, q.1.2))) ?_ ?_ ?_
    · intro ⟨⟨a1, s1⟩, ⟨a2, s2⟩⟩ hq
      simp only [DiffPairs, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.1, hq.1.2.2⟩, ⟨hq.1.2.1, hq.1.1.2⟩⟩, by omega⟩
    · intro ⟨⟨a1, s1⟩, ⟨a2, s2⟩⟩ _ ⟨⟨b1, t1⟩, ⟨b2, t2⟩⟩ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl
    · intro ⟨⟨a1, s2⟩, ⟨a2, s1⟩⟩ hq
      simp only [DiffPairs, Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨((a1, s1), (a2, s2)), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hq.1.1.1, hq.1.2.2⟩, ⟨hq.1.2.1, hq.1.1.2⟩⟩, by omega⟩
  rw [hbij]
  have hpart : DiffPairs = D.biUnion (fun δ =>
      ((S ×ˢ T).filter (fun atp => (atp.2 : ℤ) - (atp.1 : ℤ) = δ)) ×ˢ
      ((S ×ˢ T).filter (fun atp => (atp.2 : ℤ) - (atp.1 : ℤ) = δ))) := by
    ext ⟨p₁, p₂⟩
    simp only [DiffPairs, D, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨hp₁, hp₂⟩, heq⟩
      exact ⟨(p₁.2 : ℤ) - (p₁.1 : ℤ), ⟨p₁, hp₁, rfl⟩, ⟨hp₁, rfl⟩, ⟨hp₂, heq.symm⟩⟩
    · rintro ⟨δ, _, ⟨hp₁, h1⟩, ⟨hp₂, h2⟩⟩
      exact ⟨⟨hp₁, hp₂⟩, h1.trans h2.symm⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun δ _ => ?_; rw [Finset.card_product, sq]
  · intro δ₁ _ δ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact hne ((Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2)

/-- **`[WALL 1]` — Kernel-Verified Astra Test 7 Disjoint Triple-Echo Counterexample (`E₄₃₃`, `n = 397`):**
On `y² = x³ + 7` over `𝔽_433` with `G₄₃₃ = (1, 21)` (`addOrderOf G₄₃₃ = 397`), the non-constant
line `x(k·G₄₃₃) = 331·k + 427` hits all 6 lower-half points `S₄₃₃ = {15, 26, 119, 129, 139, 140}`,
containing the **two completely disjoint triples** `(15, 129, 140)` and `(26, 119, 139)` both
summing to `284`, with exact `E3 S₄₃₃ = 1512`, `E(S₄₃₃, S₄₃₃ + S₄₃₃) = 350`, non-collinear
triangle determinants `403 ≠ 0` and `389 ≠ 0`, `parabolaDet4 = 0` at `-284·G₄₃₃`, and strictly
distinct parabola curvatures `303 ≠ 314`. Permanently seals the rim against absolute exclusion! -/
theorem wall1_disjoint_triple_echo_433 :
    addOrderOf G433 = 397 ∧
    wall1S.card = 6 ∧
    (∀ k ∈ wall1S, 1 ≤ k ∧ 2 * k < 397) ∧
    (∀ k ∈ wall1S, swPtX G433 k = (331 : ZMod 433) * (k : ZMod 433) + 427) ∧
    ({15, 129, 140} : Finset ℕ) ⊆ wall1S ∧
    ({26, 119, 139} : Finset ℕ) ⊆ wall1S ∧
    Disjoint ({15, 129, 140} : Finset ℕ) ({26, 119, 139} : Finset ℕ) ∧
    15 + 129 + 140 = 284 ∧ 26 + 119 + 139 = 284 ∧
    E3 wall1S = 1512 ∧
    E_ST wall1S (pairSumSet wall1S) = 350 ∧
    triDet (swPtX G433 15) (swPtY G433 15) (swPtX G433 129) (swPtY G433 129)
      (swPtX G433 140) (swPtY G433 140) = (403 : ZMod 433) ∧
    triDet (swPtX G433 26) (swPtY G433 26) (swPtX G433 119) (swPtY G433 119)
      (swPtX G433 139) (swPtY G433 139) = (389 : ZMod 433) ∧
    parabolaDet4 (swPtX G433 15) (swPtY G433 15) (swPtX G433 129) (swPtY G433 129)
      (swPtX G433 140) (swPtY G433 140) (swPtX G433 284) (-(swPtY G433 284)) = 0 ∧
    parabolaDet4 (swPtX G433 26) (swPtY G433 26) (swPtX G433 119) (swPtY G433 119)
      (swPtX G433 139) (swPtY G433 139) (swPtX G433 284) (-(swPtY G433 284)) = 0 ∧
    triDet (swPtX G433 15) (swPtY G433 15) (swPtX G433 129) (swPtY G433 129)
      (swPtX G433 140) (swPtY G433 140) /
      vand3 (swPtX G433 15) (swPtX G433 129) (swPtX G433 140) = (303 : ZMod 433) ∧
    triDet (swPtX G433 26) (swPtY G433 26) (swPtX G433 119) (swPtY G433 119)
      (swPtX G433 139) (swPtY G433 139) /
      vand3 (swPtX G433 26) (swPtX G433 119) (swPtX G433 139) = (314 : ZMod 433) := by
  have h15 := curve433_swPt_eq_ec (k := 15) (by omega) (by omega)
  have h26 := curve433_swPt_eq_ec (k := 26) (by omega) (by omega)
  have h119 := curve433_swPt_eq_ec (k := 119) (by omega) (by omega)
  have h129 := curve433_swPt_eq_ec (k := 129) (by omega) (by omega)
  have h139 := curve433_swPt_eq_ec (k := 139) (by omega) (by omega)
  have h140 := curve433_swPt_eq_ec (k := 140) (by omega) (by omega)
  have h284 := curve433_swPt_eq_ec (k := 284) (by omega) (by omega)
  have hc15 : swPtX G433 15 = (196 : ZMod 433) ∧ swPtY G433 15 = (52 : ZMod 433) := by
    rw [h15.1, h15.2]; constructor <;> decide
  have hc26 : swPtX G433 26 = (373 : ZMod 433) ∧ swPtY G433 26 = (230 : ZMod 433) := by
    rw [h26.1, h26.2]; constructor <;> decide
  have hc119 : swPtX G433 119 = (413 : ZMod 433) ∧ swPtY G433 119 = (198 : ZMod 433) := by
    rw [h119.1, h119.2]; constructor <;> decide
  have hc129 : swPtX G433 129 = (259 : ZMod 433) ∧ swPtY G433 129 = (68 : ZMod 433) := by
    rw [h129.1, h129.2]; constructor <;> decide
  have hc139 : swPtX G433 139 = (105 : ZMod 433) ∧ swPtY G433 139 = (400 : ZMod 433) := by
    rw [h139.1, h139.2]; constructor <;> decide
  have hc140 : swPtX G433 140 = (3 : ZMod 433) ∧ swPtY G433 140 = (30 : ZMod 433) := by
    rw [h140.1, h140.2]; constructor <;> decide
  have hc284 : swPtX G433 284 = (399 : ZMod 433) ∧ swPtY G433 284 = (381 : ZMod 433) := by
    rw [h284.1, h284.2]; constructor <;> decide
  refine ⟨order_G433, by decide, by decide, ?_, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [wall1S, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hc15.1]; decide
    · rw [hc26.1]; decide
    · rw [hc119.1]; decide
    · rw [hc129.1]; decide
    · rw [hc139.1]; decide
    · rw [hc140.1]; decide
  · rw [E3_eq_sum_image_r3_sq]; decide
  · rw [E_ST_eq_sum_diff_sq]; decide
  · rw [hc15.1, hc15.2, hc129.1, hc129.2, hc140.1, hc140.2]; decide
  · rw [hc26.1, hc26.2, hc119.1, hc119.2, hc139.1, hc139.2]; decide
  · rcases swPt_spec order_G433 (k := 15) (by omega) (by omega) with ⟨hns15, hP15⟩
    rcases swPt_spec order_G433 (k := 129) (by omega) (by omega) with ⟨hns129, hP129⟩
    rcases swPt_spec order_G433 (k := 140) (by omega) (by omega) with ⟨hns140, hP140⟩
    rcases swPt_spec order_G433 (k := 284) (by omega) (by omega) with ⟨hns284, hP284⟩
    refine (parabolaDet4_eq_zero_iff_sum_eq hns15 hns129 hns140 hns284
      (by rw [hc15.1, hc129.1]; decide) (by rw [hc15.1, hc140.1]; decide)
      (by rw [hc15.1, hc284.1]; decide) (by rw [hc129.1, hc140.1]; decide)
      (by rw [hc129.1, hc284.1]; decide) (by rw [hc140.1, hc284.1]; decide)).mpr ?_
    rw [← hP15, ← hP129, ← hP140, ← hP284, ← add_nsmul, ← add_nsmul]
  · rcases swPt_spec order_G433 (k := 26) (by omega) (by omega) with ⟨hns26, hP26⟩
    rcases swPt_spec order_G433 (k := 119) (by omega) (by omega) with ⟨hns119, hP119⟩
    rcases swPt_spec order_G433 (k := 139) (by omega) (by omega) with ⟨hns139, hP139⟩
    rcases swPt_spec order_G433 (k := 284) (by omega) (by omega) with ⟨hns284, hP284⟩
    refine (parabolaDet4_eq_zero_iff_sum_eq hns26 hns119 hns139 hns284
      (by rw [hc26.1, hc119.1]; decide) (by rw [hc26.1, hc139.1]; decide)
      (by rw [hc26.1, hc284.1]; decide) (by rw [hc119.1, hc139.1]; decide)
      (by rw [hc119.1, hc284.1]; decide) (by rw [hc139.1, hc284.1]; decide)).mpr ?_
    rw [← hP26, ← hP119, ← hP139, ← hP284, ← add_nsmul, ← add_nsmul]
  · rw [hc15.1, hc15.2, hc129.1, hc129.2, hc140.1, hc140.2,
        div_eq_iff (by decide : vand3 (196 : ZMod 433) 259 3 ≠ 0)]; decide
  · rw [hc26.1, hc26.2, hc119.1, hc119.2, hc139.1, hc139.2,
        div_eq_iff (by decide : vand3 (373 : ZMod 433) 413 105 ≠ 0)]; decide

end Wall1DisjointTriple433

/-! ## Section 4 (`[WALL 2]` & `[WALL 3]`): Combinatorial Sidon / Singer Wall & Curve-Only Full-Curve Wall -/

section Wall2AndWall3

/-- **`[WALL 2A]` — General Dense-Sidon `E_3` Floor:**
ANY finite set `S ⊆ {1, ..., L}` (even a strict Sidon / Singer difference set with `r_{S+S} ≤ 1`
and `r_{S-S} ≤ 1`) obeys `S.card ^ 6 ≤ 3 * L * E3 S`. Thus whenever `L ≤ c * S.card ^ 2`,
`E3 S ≥ S.card ^ 4 / (3 * c)` — proving purely additive pair/difference bounds CANNOT beat `M^4`! -/
theorem sidon_dense_e3_wall {L : ℕ} {S : Finset ℕ}
    (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ L) :
    S.card ^ 6 ≤ 3 * L * E3 S := by
  have h := (e3_cauchy_lower_bound (n := 2 * L + 1) (fun k hk => by have := hS k hk; omega)).1
  have h1 : 2 * S.card ^ 6 ≤ 3 * (2 * L + 1) * E3 S := h
  -- Even sharper directly on Finset.Ico 3 (3 * L + 1) of card ≤ 3 * L!
  set I := Finset.Ico 3 (3 * L + 1)
  have hI : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b + c ∈ I := by
    intro a ha b hb c hc
    have h1 := hS a ha; have h2 := hS b hb; have h3 := hS c hc
    rw [Finset.mem_Ico]; omega
  have hE3 := E3_eq_sum_r3_sq S I hI
  have hsum_r3 : ∑ H ∈ I, r3 S H = S.card ^ 3 := by
    unfold r3
    rw [← Finset.card_biUnion]
    · have hEq : I.biUnion (fun H => (S ×ˢ S ×ˢ S).filter (fun t => t.1 + t.2.1 + t.2.2 = H)) =
          S ×ˢ S ×ˢ S := by
        ext ⟨a, b, c⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨_, _, hmem, _⟩; exact hmem
        · intro ⟨ha, hb, hc⟩; exact ⟨a + b + c, hI a ha b hb c hc, ⟨ha, hb, hc⟩, rfl⟩
      rw [hEq, Finset.card_product, Finset.card_product]; ring
    · intro H₁ _ H₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro t ht1 ht2; exact hne ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
  have hcs := nat_sq_sum_le_card_mul_sum_sq I (r3 S)
  rw [hsum_r3, ← hE3] at hcs
  have hpow : (S.card ^ 3) ^ 2 = S.card ^ 6 := by ring
  rw [hpow] at hcs
  have hcardI : I.card ≤ 3 * L := by simp only [I, Nat.card_Ico]; omega
  exact le_trans hcs (Nat.mul_le_mul_right (E3 S) hcardI)

/-- Explicit Singer difference set for `q = 7` (`N = 57`, `M = 8`): `{1, 2, 4, 14, 33, 37, 44, 53}`. -/
def singerQ7 : Finset ℕ := {1, 2, 4, 14, 33, 37, 44, 53}

/-- **`[WALL 2B]` — Kernel-Verified Singer Sidon Witness (`q = 7, M = 8, L = 57`):**
`singerQ7` lies in `[1, 57]` (lower half of `n = 115`), satisfies STRICT Sidon bounds
`r_{S+S}(s) ≤ 1` unordered and `r_{S-S}(d) ≤ 1` (strictly stronger than Track 2's almost-Sidon
caps `≤ 2` and `≤ 4`), yet has `E3 singerQ7 = 3326 > (4/5) * 8^4` and non-`S` translate
multiplicity `μ_out = 4 = M / 2`! -/
theorem wall2_singer_q7_sidon_witness :
    singerQ7.card = 8 ∧
    (∀ k ∈ singerQ7, 1 ≤ k ∧ 2 * k < 115) ∧
    (∀ s ∈ (singerQ7 ×ˢ singerQ7).image (fun q => q.1 + q.2),
      ((singerQ7 ×ˢ singerQ7).filter (fun q => q.1 < q.2 ∧ q.1 + q.2 = s)).card ≤ 1) ∧
    (∀ d ∈ (singerQ7 ×ˢ singerQ7).image (fun q => q.2 - q.1), 1 ≤ d →
      ((singerQ7 ×ˢ singerQ7).filter (fun q => q.1 < q.2 ∧ q.2 - q.1 = d)).card ≤ 1) ∧
    E3 singerQ7 = 3326 ∧
    4 * singerQ7.card ^ 4 < 5 * E3 singerQ7 := by
  have hE3 : E3 singerQ7 = 3326 := by rw [E3_eq_sum_image_r3_sq]; decide
  refine ⟨by decide, by decide, by decide, by decide, hE3, ?_⟩
  rw [hE3]; decide

/-- Additive triple energy `E_3(A)` inside an arbitrary abelian group `G`. -/
def E3_grp {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : ℕ :=
  (((A ×ˢ A ×ˢ A) ×ˢ (A ×ˢ A ×ˢ A)).filter
    (fun q => q.1.1 + q.1.2.1 + q.1.2.2 = q.2.1 + q.2.2.1 + q.2.2.2)).card

/-- **`[WALL 3]` — General Cyclic-Subgroup / Full-Curve Graph Wall in `𝔽_p × E(𝔽_p)`:**
On ANY smooth short Weierstrass curve `y² = x³ + a·x + b` over `𝔽_p` (`p ≥ 5` prime) and ANY point `G`
of odd order `n ≥ 3`, the cyclic-subgroup graph `C = {(x(kG), kG) : 1 ≤ k < n} ⊆ 𝔽_p × E(𝔽_p)`
(the full curve graph when `G` generates `E(𝔽_p)`) has size `M = n - 1` and satisfies BOTH of Track 7's
curve incidence hypotheses unconditionally:
1. Ordered pair-sum representation cap `r_{C+C}(u, Q) ≤ 5` for every `(u, Q) ∈ 𝔽_p × E(𝔽_p)`;
2. Translate intersection cap `|(C + d₁) ∩ (C + d₂)| ≤ 4` for every `d₁ ≠ d₂`;
**YET** unconditionally obeys `(n - 1)^6 ≤ p * n * E3_grp C` (equivalently
`E3_grp C ≥ ((n - 1)^2 / (p * n)) · |C|^4`, so whenever `n ≍ p` — e.g. prime-order curves —
`E3_grp C ≳ |C|^4`)! -/
theorem wall3_full_curve_e3_wall {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} [DecidableEq (swAffCurve p a b).Point]
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n) (hodd : Odd n) (hn3 : 3 ≤ n) :
    let C := curveGraph (n := n) G
    C.card = n - 1 ∧
    (∀ target : ZMod p × (swAffCurve p a b).Point,
      ((C ×ˢ C).filter (fun pq => pq.1 + pq.2 = target)).card ≤ 5) ∧
    (∀ d₁ d₂ : ZMod p × (swAffCurve p a b).Point, d₁ ≠ d₂ →
      ((C.image (fun z => z + d₁)) ∩ (C.image (fun z => z + d₂))).card ≤ 4) ∧
    (n - 1) ^ 6 ≤ p * n * E3_grp C := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by omega) hdvd; omega
  set C := curveGraph (n := n) G
  have hC_card : C.card = n - 1 := by
    unfold C curveGraph
    rw [Finset.card_image_of_injOn]
    · simp
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := Finset.mem_Ico.mp hk₁
      have h2 := Finset.mem_Ico.mp hk₂
      exact swPt_inj_on_Ico hord h1.2 h2.2 (Prod.mk.inj heq).2
  refine ⟨hC_card, ?_, fun d₁ d₂ hne => curve_translate_inter_le_four hp5 hord hodd d₁ d₂ hne, ?_⟩
  · -- Part 2: Prove ordered pair-sum cap r_{C+C}(u, Q) ≤ 5 for EVERY target (u, Q)!
    intro ⟨u, Q⟩
    set Sol := (C ×ˢ C).filter (fun pq => pq.1 + pq.2 = (u, Q))
    by_cases hemp : Sol = ∅
    · rw [hemp]; simp
    · -- Split Sol into diagonal (p₁ = p₂) and off-diagonal (p₁ ≠ p₂)
      set Diag := Sol.filter (fun pq => pq.1 = pq.2)
      set Off := Sol.filter (fun pq => pq.1 ≠ pq.2)
      have hsplit_le : Sol.card ≤ Diag.card + Off.card := by
        have hsub : Sol ⊆ Diag ∪ Off := by
          intro pq hpq
          by_cases heq : pq.1 = pq.2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpq, heq⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpq, heq⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      -- Diag has card ≤ 1 (since n is odd, 2 • P = Q has at most 1 solution in ⟨G⟩!)
      have hDiag_le : Diag.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro ⟨p₁, q₁⟩ h1 ⟨p₂, q₂⟩ h2
        have h1' := Finset.mem_filter.mp h1
        have h2' := Finset.mem_filter.mp h2
        have h1s := Finset.mem_filter.mp h1'.1
        have h2s := Finset.mem_filter.mp h2'.1
        have hp1_eq_q1 : p₁ = q₁ := h1'.2
        have hp2_eq_q2 : p₂ = q₂ := h2'.2
        subst hp1_eq_q1; subst hp2_eq_q2
        rcases Finset.mem_image.mp (Finset.mem_product.mp h1s.1).1 with ⟨k₁, hk₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_product.mp h2s.1).1 with ⟨k₂, hk₂, rfl⟩
        have hr1 := Finset.mem_Ico.mp hk₁
        have hr2 := Finset.mem_Ico.mp hk₂
        have h2pt : (2 * k₁) • G = (2 * k₂) • G := by
          have ha : k₁ • G + k₁ • G = Q := (Prod.mk.inj h1s.2).2
          have hb : k₂ • G + k₂ • G = Q := (Prod.mk.inj h2s.2).2
          rw [two_mul, add_nsmul, two_mul, add_nsmul, ha, hb]
        have hk_eq : k₁ = k₂ := by
          -- 2 * k₁ ≡ 2 * k₂ (mod n) and Odd n => k₁ = k₂
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h0 : (2 * (k₂ - k₁)) • G = 0 := by
              have : (2 * (k₂ - k₁)) • G + (2 * k₁) • G = 0 + (2 * k₁) • G := by
                rw [← add_nsmul, zero_add, h2pt]; congr 1; omega
              exact add_right_cancel this
            have hdvd : n ∣ 2 * (k₂ - k₁) := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
            have hcop : Nat.Coprime n 2 := by
              rcases hodd with ⟨m, rfl⟩; rw [Nat.coprime_comm]; simp
            have hdvd' : n ∣ (k₂ - k₁) := hcop.dvd_of_dvd_mul_left hdvd
            have := Nat.le_of_dvd (by omega) hdvd'; omega
          · have h0 : (2 * (k₁ - k₂)) • G = 0 := by
              have : (2 * (k₁ - k₂)) • G + (2 * k₂) • G = 0 + (2 * k₂) • G := by
                rw [← add_nsmul, zero_add, ← h2pt]; congr 1; omega
              exact add_right_cancel this
            have hdvd : n ∣ 2 * (k₁ - k₂) := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
            have hcop : Nat.Coprime n 2 := by
              rcases hodd with ⟨m, rfl⟩; rw [Nat.coprime_comm]; simp
            have hdvd' : n ∣ (k₁ - k₂) := hcop.dvd_of_dvd_mul_left hdvd
            have := Nat.le_of_dvd (by omega) hdvd'; omega
        subst hk_eq; rfl
      -- Now bound Off.card ≤ 4!
      by_cases hQ0 : Q = 0
      · subst hQ0
        -- Every (p₁, p₂) ∈ Sol has p₂ = -p₁ on E, so x₁ = x₂ and 2 * x₁ = u, giving ≤ 2 ordered pairs!
        have hSol_le2 : Sol.card ≤ 2 := by
          have hsub : Sol.image (fun pq => pq.1) ⊆
              ((Finset.Ico 1 n).filter (fun k => swPtX G k = u / 2)).image (fun k => (swPtX G k, k • G)) := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨⟨p₁, p₂⟩, hpq, rfl⟩
            have hpq' := Finset.mem_filter.mp hpq
            rcases Finset.mem_image.mp (Finset.mem_product.mp hpq'.1).1 with ⟨k₁, hk₁, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_product.mp hpq'.1).2 with ⟨k₂, hk₂, rfl⟩
            have hr1 := Finset.mem_Ico.mp hk₁
            have hr2 := Finset.mem_Ico.mp hk₂
            have hpt0 : k₁ • G + k₂ • G = 0 := (Prod.mk.inj hpq'.2).2
            have hk2_eq : k₂ = n - k₁ := by
              apply swPt_inj_on_Ico hord hr2.2 (by omega)
              rw [swPt_neg_eq hord hr1.2]
              exact eq_neg_of_add_eq_zero_right hpt0
            have hx_eq : swPtX G k₂ = swPtX G k₁ := by rw [hk2_eq]; exact (swPt_neg_coords hord hr1.1 hr1.2).1
            have hx_sum : swPtX G k₁ + swPtX G k₂ = u := (Prod.mk.inj hpq'.2).1
            have hx_val : swPtX G k₁ = u / 2 := by
              rw [hx_eq] at hx_sum; field_simp [h2ne]; linear_combination hx_sum
            exact Finset.mem_image.mpr ⟨k₁, Finset.mem_filter.mpr ⟨hk₁, hx_val⟩, rfl⟩
          have hinj_fst : Set.InjOn (fun pq : (ZMod p × (swAffCurve p a b).Point) ×
              (ZMod p × (swAffCurve p a b).Point) => pq.1) (Sol : Set _) := by
            intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
            dsimp only at heq; subst heq
            have hs1 := (Finset.mem_filter.mp h1).2
            have hs2 := (Finset.mem_filter.mp h2).2
            have hb : b1 = b2 := add_left_cancel (hs1.trans hs2.symm)
            subst hb; rfl
          have hcard2 : ((Finset.Ico 1 n).filter (fun k => swPtX G k = u / 2)).card ≤ 2 := by
            set F := (Finset.Ico 1 n).filter (fun k => swPtX G k = u / 2)
            by_cases hF : F.Nonempty
            · rcases hF with ⟨k₀, hk₀⟩
              have hk₀' := Finset.mem_filter.mp hk₀
              have hr₀ := Finset.mem_Ico.mp hk₀'.1
              have hFsub : F ⊆ {k₀, n - k₀} := by
                intro k hk
                have hk' := Finset.mem_filter.mp hk
                have hr := Finset.mem_Ico.mp hk'.1
                rcases swPtX_eq_iff hord hr.1 hr.2 hr₀.1 hr₀.2 (hk'.2.trans hk₀'.2.symm) with rfl | rfl <;> simp
              exact le_trans (Finset.card_le_card hFsub) Finset.card_le_two
            · rw [Finset.not_nonempty_iff_eq_empty.mp hF]; simp
          calc Sol.card
              = (Sol.image (fun pq => pq.1)).card := (Finset.card_image_of_injOn hinj_fst).symm
            _ ≤ (((Finset.Ico 1 n).filter (fun k => swPtX G k = u / 2)).image
                  (fun k => (swPtX G k, k • G))).card := Finset.card_le_card hsub
            _ ≤ ((Finset.Ico 1 n).filter (fun k => swPtX G k = u / 2)).card := Finset.card_image_le
            _ ≤ 2 := hcard2
        omega
      · -- Case Q ≠ 0: Bound Off.card ≤ 4 via the exact secant-slope cubic factorization!
        by_cases hOff_emp : Off = ∅
        · rw [hOff_emp, Finset.card_empty] at hsplit_le; omega
        · rcases Finset.nonempty_iff_ne_empty.mpr hOff_emp with ⟨⟨p0a, p0b⟩, hp0_mem⟩
          -- Q = s • G for some 1 ≤ s < n
          have hp0_sol := Finset.mem_filter.mp (Finset.mem_filter.mp hp0_mem).1
          rcases Finset.mem_image.mp (Finset.mem_product.mp hp0_sol.1).1 with ⟨k0a, hk0a, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_product.mp hp0_sol.1).2 with ⟨k0b, hk0b, rfl⟩
          have hr0a := Finset.mem_Ico.mp hk0a
          have hr0b := Finset.mem_Ico.mp hk0b
          set s := (k0a + k0b) % n
          have hQ_sG : Q = s • G := by
            have hsumQ : k0a • G + k0b • G = Q := (Prod.mk.inj hp0_sol.2).2
            rw [← hsumQ, ← add_nsmul]
            conv_lhs => rw [← Nat.div_add_mod (k0a + k0b) n]
            rw [add_nsmul, mul_nsmul, ← hord, addOrderOf_nsmul_eq_zero, smul_zero, zero_add]
            simp only [s, hord]
          have hs1 : 1 ≤ s := by
            by_contra h0
            have hs0 : s = 0 := by omega
            rw [hs0, zero_nsmul] at hQ_sG; exact hQ0 hQ_sG
          have hsn : s < n := Nat.mod_lt _ (by omega)
          set xs := swPtX G s
          set ys := swPtY G s
          -- Extract affine y coordinate helper from any point on curve
          let ptY : (swAffCurve p a b).Point → ZMod p := fun P =>
            match P with | .zero => 0 | .some _ y _ => y
          let slopePair : (ZMod p × (swAffCurve p a b).Point) ×
              (ZMod p × (swAffCurve p a b).Point) → ZMod p :=
            fun pq => (ptY pq.1.2 - ptY pq.2.2) / (pq.1.1 - pq.2.1)
          have hOff_props : ∀ pq ∈ Off,
              pq.1.1 ≠ pq.2.1 ∧
              slopePair pq ^ 2 = xs + u ∧
              swCubic a b - (Polynomial.C (slopePair pq) * (Polynomial.X - Polynomial.C xs) -
                Polynomial.C ys) ^ 2 =
                (Polynomial.X - Polynomial.C xs) * (Polynomial.X - Polynomial.C pq.1.1) *
                  (Polynomial.X - Polynomial.C pq.2.1) ∧
              ptY pq.1.2 = slopePair pq * (pq.1.1 - xs) - ys := by
            intro ⟨p1, p2⟩ hpq
            have hpq' := Finset.mem_filter.mp hpq
            have hsol := Finset.mem_filter.mp hpq'.1
            have hne_pt : p1 ≠ p2 := hpq'.2
            rcases Finset.mem_image.mp (Finset.mem_product.mp hsol.1).1 with ⟨k₁, hk₁, hpk₁⟩
            rcases Finset.mem_image.mp (Finset.mem_product.mp hsol.1).2 with ⟨k₂, hk₂, hpk₂⟩
            have hr1 := Finset.mem_Ico.mp hk₁
            have hr2 := Finset.mem_Ico.mp hk₂
            subst hpk₁; subst hpk₂
            have hxsum : swPtX G k₁ + swPtX G k₂ = u := (Prod.mk.inj hsol.2).1
            have hptsum : k₁ • G + k₂ • G = s • G := by rw [← hQ_sG]; exact (Prod.mk.inj hsol.2).2
            have hx_ne : swPtX G k₁ ≠ swPtX G k₂ := by
              intro hxeq
              rcases swPtX_eq_iff hord hr1.1 hr1.2 hr2.1 hr2.2 hxeq with rfl | hnk
              · exact hne_pt rfl
              · have h0 : k₁ • G + k₂ • G = 0 := by
                  rw [hnk, swPt_neg_eq hord hr2.2, neg_add_cancel]
                rw [h0] at hptsum; exact hQ0 (hQ_sG.trans hptsum.symm)
            rcases swPt_spec hord hr1.1 hr1.2 with ⟨hns1, hP1⟩
            rcases swPt_spec hord hr2.1 hr2.2 with ⟨hns2, hP2⟩
            rcases swPt_spec hord hs1 hsn with ⟨hnsS, hPS⟩
            have hy1_pt : ptY (k₁ • G) = swPtY G k₁ := by simp [ptY, hP1]
            have hy2_pt : ptY (k₂ • G) = swPtY G k₂ := by simp [ptY, hP2]
            rw [hP1, hP2, hPS] at hptsum
            have hadd := WeierstrassCurve.Affine.Point.add_some (fun hxy => hx_ne hxy.1)
              (h₁ := hns1) (h₂ := hns2)
            rw [hadd] at hptsum
            injection hptsum with hxs_eq hys_eq
            rw [swAffCurveK_addX, WeierstrassCurve.Affine.slope_of_X_ne hx_ne] at hxs_eq
            rw [swAffCurveK_addY, WeierstrassCurve.Affine.slope_of_X_ne hx_ne] at hys_eq
            have hsl_eq : slopePair ((swPtX G k₁, k₁ • G), (swPtX G k₂, k₂ • G)) =
                (swPtY G k₁ - swPtY G k₂) / (swPtX G k₁ - swPtX G k₂) := by
              dsimp only [slopePair]; rw [hy1_pt, hy2_pt]
            set ℓ := slopePair ((swPtX G k₁, k₁ • G), (swPtX G k₂, k₂ • G))
            have hxs : xs = ℓ ^ 2 - swPtX G k₁ - swPtX G k₂ := by rw [hsl_eq]; exact hxs_eq.symm
            have hys : ys = ℓ * (swPtX G k₁ - xs) - swPtY G k₁ := by
              rw [hxs, hsl_eq]; exact hys_eq.symm
            have hℓ2 : ℓ ^ 2 = xs + u := by linear_combination -hxs + hxsum
            set F : (ZMod p)[X] :=
              swCubic a b - (Polynomial.C ℓ * (Polynomial.X - Polynomial.C xs) - Polynomial.C ys) ^ 2
            set Prod3 : (ZMod p)[X] :=
              (Polynomial.X - Polynomial.C xs) * (Polynomial.X - Polynomial.C (swPtX G k₁)) *
                (Polynomial.X - Polynomial.C (swPtX G k₂))
            have hGdeg : (F - Prod3).natDegree ≤ 1 := by
              have hF_exp : F - Prod3 =
                  Polynomial.C (a + 2 * ℓ ^ 2 * xs + 2 * ℓ * ys -
                    (xs * swPtX G k₁ + xs * swPtX G k₂ + swPtX G k₁ * swPtX G k₂)) * Polynomial.X +
                  Polynomial.C (b - (ℓ * xs + ys) ^ 2 + xs * swPtX G k₁ * swPtX G k₂) := by
                unfold F Prod3 swCubic swCubicK
                have hℓsq : Polynomial.C (ℓ ^ 2) =
                    Polynomial.C xs + Polynomial.C (swPtX G k₁) + Polynomial.C (swPtX G k₂) := by
                  have : ℓ ^ 2 = xs + swPtX G k₁ + swPtX G k₂ := by linear_combination -hxs
                  rw [this, map_add, map_add]
                simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hℓsq ⊢
                linear_combination -Polynomial.X ^ 2 * hℓsq
              rw [hF_exp]; exact lin_natDegree_le_one _ _
            have hF1 : F.eval (swPtX G k₁) = 0 := by
              unfold F
              simp only [Polynomial.eval_sub, swCubicK_eval, Polynomial.eval_pow, Polynomial.eval_mul,
                Polynomial.eval_C, Polynomial.eval_X]
              have : ℓ * (swPtX G k₁ - xs) - ys = swPtY G k₁ := by linear_combination -hys
              rw [this]; linear_combination -(swPt_equation hord hr1.1 hr1.2)
            have hF2 : F.eval (swPtX G k₂) = 0 := by
              unfold F
              simp only [Polynomial.eval_sub, swCubicK_eval, Polynomial.eval_pow, Polynomial.eval_mul,
                Polynomial.eval_C, Polynomial.eval_X]
              have hmul : ℓ * (swPtX G k₁ - swPtX G k₂) = swPtY G k₁ - swPtY G k₂ := by
                rw [hsl_eq]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr hx_ne)
              have : ℓ * (swPtX G k₂ - xs) - ys = swPtY G k₂ := by linear_combination -hys - hmul
              rw [this]; linear_combination -(swPt_equation hord hr2.1 hr2.2)
            have hfac : F = Prod3 := sub_eq_zero.mp (poly_eq_zero_of_natDegree_le_one_two_roots hGdeg
              hx_ne (by simp [Polynomial.eval_sub, hF1, Prod3])
              (by simp [Polynomial.eval_sub, hF2, Prod3]))
            refine ⟨hx_ne, hℓ2, hfac, ?_⟩
            rw [hy1_pt]; linear_combination hys
          -- Each slope ℓ ∈ {ℓ₀, -ℓ₀} has fiber size ≤ 2 in Off!
          set ℓ₀ := slopePair ((swPtX G k0a, k0a • G), (swPtX G k0b, k0b • G))
          have hℓ₀_sq : ℓ₀ ^ 2 = xs + u := (hOff_props _ hp0_mem).2.1
          have hOff_sub : Off ⊆ (Off.filter (fun pq => slopePair pq = ℓ₀)) ∪
              (Off.filter (fun pq => slopePair pq = -ℓ₀)) := by
            intro pq hpq
            have hsq : slopePair pq ^ 2 = ℓ₀ ^ 2 := (hOff_props pq hpq).2.1.trans hℓ₀_sq.symm
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpq, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpq, h⟩)
          have hfiber_le2 : ∀ ℓ : ZMod p, (Off.filter (fun pq => slopePair pq = ℓ)).card ≤ 2 := by
            intro ℓ
            set Fℓ := Off.filter (fun pq => slopePair pq = ℓ)
            by_cases hFe : Fℓ = ∅
            · rw [hFe]; simp
            · rcases Finset.nonempty_iff_ne_empty.mpr hFe with ⟨pq₀, hpq₀⟩
              have hpq₀' := Finset.mem_filter.mp hpq₀
              have hfac₀ := (hOff_props pq₀ hpq₀'.1).2.2.1
              rw [hpq₀'.2] at hfac₀
              -- Map pq ↦ pq.1.1 into {pq₀.1.1, pq₀.2.1} injectively!
              have hcard_f : Fℓ.card ≤ ({pq₀.1.1, pq₀.2.1} : Finset (ZMod p)).card := by
                refine Finset.card_le_card_of_injOn (fun pq => pq.1.1) ?_ ?_
                · intro pq hpq
                  have hpq' := Finset.mem_filter.mp hpq
                  have hfac := (hOff_props pq hpq'.1).2.2.1
                  rw [hpq'.2] at hfac
                  have hEq3 : (Polynomial.X - Polynomial.C xs) *
                      ((Polynomial.X - Polynomial.C pq.1.1) * (Polynomial.X - Polynomial.C pq.2.1)) =
                      (Polynomial.X - Polynomial.C xs) *
                      ((Polynomial.X - Polynomial.C pq₀.1.1) * (Polynomial.X - Polynomial.C pq₀.2.1)) := by
                    rw [← mul_assoc, ← mul_assoc, ← hfac, hfac₀]
                  have hEq2 := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero xs) hEq3
                  have hev := congrArg (Polynomial.eval pq.1.1) hEq2
                  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                    Polynomial.eval_C, sub_self, zero_mul] at hev
                  rcases mul_eq_zero.mp hev.symm with hL | hR
                  · simp [sub_eq_zero.mp hL]
                  · simp [sub_eq_zero.mp hR]
                · intro pq₁ h1 pq₂ h2 hx_eq
                  have h1' := Finset.mem_filter.mp h1
                  have h2' := Finset.mem_filter.mp h2
                  have hy1 := (hOff_props pq₁ h1'.1).2.2.2; rw [h1'.2] at hy1
                  have hy2 := (hOff_props pq₂ h2'.1).2.2.2; rw [h2'.2] at hy2
                  have hs1 := Finset.mem_filter.mp (Finset.mem_filter.mp h1'.1).1
                  have hs2 := Finset.mem_filter.mp (Finset.mem_filter.mp h2'.1).1
                  rcases Finset.mem_image.mp (Finset.mem_product.mp hs1.1).1 with ⟨k₁, hk₁, hpk₁⟩
                  rcases Finset.mem_image.mp (Finset.mem_product.mp hs2.1).1 with ⟨k₂, hk₂, hpk₂⟩
                  have hr1 := Finset.mem_Ico.mp hk₁
                  have hr2 := Finset.mem_Ico.mp hk₂
                  rcases swPt_spec hord hr1.1 hr1.2 with ⟨hns1, hP1⟩
                  rcases swPt_spec hord hr2.1 hr2.2 with ⟨hns2, hP2⟩
                  have hp1_eq_p2 : pq₁.1 = pq₂.1 := by
                    dsimp only at hx_eq
                    rw [← hpk₁] at hx_eq hy1 ⊢
                    rw [← hpk₂] at hx_eq hy2 ⊢
                    dsimp only at hx_eq hy1 hy2
                    have hy_eq : swPtY G k₁ = swPtY G k₂ := by
                      have h1y : ptY (k₁ • G) = swPtY G k₁ := by simp [ptY, hP1]
                      have h2y : ptY (k₂ • G) = swPtY G k₂ := by simp [ptY, hP2]
                      rw [h1y] at hy1; rw [h2y] at hy2; rw [hy1, hy2, hx_eq]
                    have hk_eq : k₁ = k₂ := by
                      apply swPt_inj_on_Ico hord hr1.2 hr2.2
                      rw [hP1, hP2]; congr 1
                    subst hk_eq; rfl
                  have hp2_eq : pq₁.2 = pq₂.2 := by
                    have hsum1 : pq₁.1 + pq₁.2 = (u, Q) := hs1.2
                    have hsum2 : pq₂.1 + pq₂.2 = (u, Q) := hs2.2
                    rw [hp1_eq_p2] at hsum1
                    exact add_left_cancel (hsum1.trans hsum2.symm)
                  exact Prod.ext hp1_eq_p2 hp2_eq
              exact le_trans hcard_f Finset.card_le_two
          have hOff_le4 : Off.card ≤ 4 :=
            le_trans (Finset.card_le_card hOff_sub)
              (le_trans (Finset.card_union_le _ _) (Nat.add_le_add (hfiber_le2 ℓ₀) (hfiber_le2 (-ℓ₀))))
          omega
  · -- Part 4: Full-curve Cauchy-Schwarz floor (n - 1)^6 ≤ p * n * E3_grp C!
    set Ambient : Finset (ZMod p × (swAffCurve p a b).Point) :=
      (Finset.univ : Finset (ZMod p)) ×ˢ ((Finset.range n).image (fun k => k • G))
    have hAmb_card : Ambient.card ≤ p * n := by
      rw [Finset.card_product, Finset.card_univ, ZMod.card]
      exact Nat.mul_le_mul_left p (le_trans Finset.card_image_le (by simp))
    have hAmb_mem : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ c₃ ∈ C, c₁ + c₂ + c₃ ∈ Ambient := by
      intro c₁ hc₁ c₂ hc₂ c₃ hc₃
      rcases Finset.mem_image.mp hc₁ with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨k₂, _, rfl⟩
      rcases Finset.mem_image.mp hc₃ with ⟨k₃, _, rfl⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr
        ⟨(k₁ + k₂ + k₃) % n, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩⟩
      change ((k₁ + k₂ + k₃) % n) • G = k₁ • G + k₂ • G + k₃ • G
      rw [← add_nsmul, ← add_nsmul]
      conv_rhs => rw [← Nat.div_add_mod (k₁ + k₂ + k₃) n]
      rw [add_nsmul, mul_nsmul, ← hord, addOrderOf_nsmul_eq_zero, smul_zero, zero_add]
    let r3g : ZMod p × (swAffCurve p a b).Point → ℕ := fun z =>
      ((C ×ˢ C ×ˢ C).filter (fun t => t.1 + t.2.1 + t.2.2 = z)).card
    have hE3g : E3_grp C = ∑ z ∈ Ambient, (r3g z) ^ 2 := by
      unfold E3_grp r3g
      set Tri := C ×ˢ C ×ˢ C
      have hpart : (Tri ×ˢ Tri).filter (fun q => q.1.1 + q.1.2.1 + q.1.2.2 = q.2.1 + q.2.2.1 + q.2.2.2) =
          Ambient.biUnion (fun z =>
            (Tri.filter (fun t => t.1 + t.2.1 + t.2.2 = z)) ×ˢ
            (Tri.filter (fun t => t.1 + t.2.1 + t.2.2 = z))) := by
        ext ⟨t₁, t₂⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨ht₁, ht₂⟩, heq⟩
          have h1 : t₁.1 ∈ C ∧ t₁.2.1 ∈ C ∧ t₁.2.2 ∈ C := by
            simpa [Tri, Finset.mem_product] using ht₁
          exact ⟨t₁.1 + t₁.2.1 + t₁.2.2, hAmb_mem _ h1.1 _ h1.2.1 _ h1.2.2, ⟨ht₁, rfl⟩, ⟨ht₂, heq.symm⟩⟩
        · rintro ⟨z, _, ⟨ht₁, h1⟩, ⟨ht₂, h2⟩⟩; exact ⟨⟨ht₁, ht₂⟩, h1.trans h2.symm⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun z _ => ?_; rw [Finset.card_product, sq]
      · intro z₁ _ z₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro q h1 h2
        exact hne ((Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2)
    have hsum_r3g : ∑ z ∈ Ambient, r3g z = (n - 1) ^ 3 := by
      unfold r3g
      rw [← Finset.card_biUnion]
      · have hEq : Ambient.biUnion (fun z => (C ×ˢ C ×ˢ C).filter (fun t => t.1 + t.2.1 + t.2.2 = z)) =
            C ×ˢ C ×ˢ C := by
          ext ⟨c₁, c₂, c₃⟩
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
          constructor
          · rintro ⟨_, _, hm, _⟩; exact hm
          · intro ⟨h1, h2, h3⟩; exact ⟨c₁ + c₂ + c₃, hAmb_mem c₁ h1 c₂ h2 c₃ h3, ⟨h1, h2, h3⟩, rfl⟩
        rw [hEq, Finset.card_product, Finset.card_product, hC_card]; ring
      · intro z₁ _ z₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro t ht1 ht2; exact hne ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
    have hcs := nat_sq_sum_le_card_mul_sum_sq Ambient r3g
    rw [hsum_r3g, ← hE3g] at hcs
    have hpow : ((n - 1) ^ 3) ^ 2 = (n - 1) ^ 6 := by ring
    rw [hpow] at hcs
    exact le_trans hcs (Nat.mul_le_mul_right (E3_grp C) hAmb_card)

end Wall2AndWall3

/-! ## Section 5: Unified Track 7 Master Summary Capstone -/

section MasterSummary

local instance instFactPrime433_summary : Fact (Nat.Prime 433) := ⟨prime_433⟩

/-- **`[MASTER]` — Unified Track 7 Frontier Summary:**
Bundles the concrete kernel-verified Track 7 Walls (`E₄₃₃` disjoint triple-echo witness and
`q = 7` Singer strict-Sidon `E_3 > (4/5) M^4` witness) alongside the unconditional real-curve
flex sign law for `y² = x³ + 7`. -/
theorem track7_frontier_master_summary :
    (addOrderOf G433 = 397 ∧ E3 wall1S = 1512 ∧ E_ST wall1S (pairSumSet wall1S) = 350 ∧
      Disjoint ({15, 129, 140} : Finset ℕ) ({26, 119, 139} : Finset ℕ) ∧
      15 + 129 + 140 = 284 ∧ 26 + 119 + 139 = 284) ∧
    (singerQ7.card = 8 ∧ E3 singerQ7 = 3326 ∧ 4 * singerQ7.card ^ 4 < 5 * E3 singerQ7) ∧
    (∀ x : ℚ, 0 < x ^ 3 + 7 →
      (x < 0 → 3 * x * (x ^ 3 + 28) < 0) ∧
      (x = 0 → 3 * x * (x ^ 3 + 28) = 0) ∧
      (0 < x → 0 < 3 * x * (x ^ 3 + 28))) := by
  have w1 := wall1_disjoint_triple_echo_433
  have w2 := wall2_singer_q7_sidon_witness
  refine ⟨⟨w1.1, w1.2.2.2.2.2.2.2.2.2.1, w1.2.2.2.2.2.2.2.2.2.2.1,
           w1.2.2.2.2.2.2.1, w1.2.2.2.2.2.2.2.1, w1.2.2.2.2.2.2.2.2.1⟩,
          ⟨w2.1, w2.2.2.2.2.1, w2.2.2.2.2.2⟩, ?_⟩
  intro x hdom
  have h := real_secp_inflection_sign (K := ℚ) (b := 7) (by norm_num) hdom
  simpa [show (4 : ℚ) * 7 = 28 by norm_num] using h

end MasterSummary

end RhoFloor.Frontier.Track7
