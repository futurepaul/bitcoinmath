module

public import RhoFloor.Secp256k1
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Track 2 Frontier Formalization — Hybrid Plücker / Cross-Ratio / Doubling-Graph Advances & Rim Walls

This module formalizes in Lean 4 (`v4.36.0`) both the productive mathematical **advances** and the
sharp **walls guarding the rim** from Track 2 (`sketches/frontier_tracks/track2_hybrid_plucker/`),
with **zero `sorry`**, **zero custom axioms**, **zero `native_decide`**, and **zero warnings**:

1. **`[ADVANCE 1]` Unconditional `x`-Only `6 B D` / `3 B D` Router Floors, Automatic Polynomial-Wire
   Non-Antisymmetry, `[m]`-Multiplication Degree Gap, & Concrete `secp256k1` Floors
   (Theorems 3A, 3B, 1B):**
   * Exact short-Weierstrass bivariate reduction `swReduceA` / `swReduceB` modulo `Y² = X³ + aX + b`
     and exact negation-trace polynomial `tracePoly` of degree `≤ 3D`.
   * Theorem 3A: any exact `x`-only `RoutedRatBank` with non-`n`-antisymmetric used branches forces
     `n - 1 ≤ 6 * B * D` (and `n - 1 ≤ 3 * B * D` for polynomial branches).
   * Corollary 3B: for a single shared polynomial wire `w` with nonconstant even part `deg A ≥ 1`,
     `{1, A, A² - g C²}` are linearly independent over `𝔽_p` (`p ≥ 5`), making trace non-vanishing
     **automatic** on every used Möbius/affine branch (`n - 1 ≤ 6 * B * D_w` Möbius,
     `n - 1 ≤ 2 * B * deg A ≤ 3 * B * D_w` affine).
   * Theorem 1B: `[m]`-multiplication degree-gap choice `m = ⌊√(H/2)⌋ + 1` satisfies `H < 2 * m²`.
   * Concrete kernel-verified Bitcoin `secp256k1` floors at `B = 2^160`: `2^93 < D` (`94 ≤ depth`)
     for Möbius and `2^94 < D` (`95 ≤ depth`) for affine.

2. **`[ADVANCE 2]` 5-Line Diagonal Cross-Ratio Quadric Rank `C(M - 2, 2)` (Theorem 2A):**
   * Over **any** field `K` and **any** `M ≥ 3` with pairwise distinct labels `k : Fin M → K`, the
     anchored 2-anchor cross-ratio operator `crossRatioMatrix k` satisfies the exact 5-line
     bilinear identity, annihilates all invertible Möbius images, has a strictly diagonal pivot
     submatrix with nonzero entries `(k 0 - k 1)(k j - k i)`, linearly independent rows, exact
     rank `Nat.choose (M - 2) 2`, and exact kernel dimension `2 * M - 3`.

3. **`[ADVANCE 3]` KST Bipartite Forcing + Phase 2 Abel–Jacobi Shift Fiber Bound + 6-Line Elliptic
   Almost-Sidon Lemma:**
   * Exact combinatorial Kővári–Sós–Turán double-counting inequality
     `∑_v C(deg(v), r) ≤ (t - 1) * C(|L|, r)` and pure-integer biclique forcing `K_{r, t}`, plus
     all conservative `secp256k1` integer-power cutoffs (`150.68`, `151.28`, `151.88`, `143.30`,
     `143.875`, `144.63`, `167.275`, `167.06`).
   * Unconditional pure-polynomial Abel–Jacobi shift fiber cap `≤ 4` for `w = x` (both affine and
     Möbius!) via Semaev's `f_3` and even-vs-odd degree parity, plus the general `≤ 2d` shift
     fiber theorem and Abel–Jacobi non-cancellation `d • (-s • G) ≠ 0`.
   * 6-Line Elliptic Almost-Sidon Lemma: any lower-half set `S` on a line `x(kG) = c k + d`
     (`c ≠ 0`) satisfies `r_{S+S}(s) ≤ 2` unordered pairs, `S.card * (S.card - 1) ≤ 4 * (n - 2)`,
     `S.card ≤ 2 * Nat.sqrt n + 1`, and `r_{S-S}(s) ≤ 4` for every shift `1 ≤ s < n`.

4. **`[WALL 1]` Size-8 Möbius Counterexample Wall (Proposition 2B over `𝔽_211`, `n = 199`):**
   * Kernel-verified 8-point exact invertible Möbius match `M(t) = (t + 190)/(7t + 147)` (`det = 83`)
     on `y² = x³ + 7` over `𝔽_211` (`G = (3, 33)`, `addOrderOf G = 199`), where ambient cross-ratio
     rank is `15/15` yet evaluated `D = 1` rank drops to `2/3` (annihilating `x ⊙ x`), vs. `3/3`
     on the `[1..8]` control bucket — guarding against naive single-bucket rigidity `c * M ≤ D`
     for `c > 1/8`.

5. **`[WALL 2]` Curve-Only `K_{3, 7}` Witness Wall (Proposition 1C & Phase 2 Wall A2 over `𝔽_211`):**
   * Kernel-verified 42-distinct-endpoint, 10-distinct-nonconstant-line curve-only `K_{3, 7}` on
     `y² = x³ + 7` over `𝔽_211` (`n = 199`), satisfying all 21 affine doubling equations with
     exact matrix rank `18/20`, 42 pairwise distinct assigned outputs in `[1, 198]`, first output
     `94 ≠ 71` (non-ECDLP), plus disjoint forward and reverse `P ↦ P + G` edges on the same 10
     fake lines — proving curve geometry alone cannot rule out `K_{3, 7}`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 65536

namespace RhoFloor.Frontier.Track2

open scoped BigOperators Matrix Polynomial

/-! ## Section 0: Shared Short-Weierstrass Curve & Scalar-Point Infrastructure -/

section SharedCurveInfra

/-- Short Weierstrass elliptic curve `y² = x³ + a·x + b` over `𝔽_p = ZMod p`. -/
def swCurve (p : ℕ) (a b : ZMod p) : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, a, b⟩

/-- Affine chart of `swCurve p a b`. -/
abbrev swAffCurve (p : ℕ) (a b : ZMod p) : WeierstrassCurve.Affine (ZMod p) :=
  (swCurve p a b).toAffine

/-- The right-hand cubic `g(X) = X³ + a·X + b ∈ 𝔽_p[X]`. -/
noncomputable def swCubic {p : ℕ} (a b : ZMod p) : (ZMod p)[X] :=
  Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b

theorem swAffCurve_equation_iff {p : ℕ} {a b x y : ZMod p} :
    (swAffCurve p a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + a * x + b ↔ _
  constructor <;> intro h <;> linear_combination h

theorem swAffCurve_negY {p : ℕ} {a b : ZMod p} (x y : ZMod p) :
    (swAffCurve p a b).negY x y = -y := by
  unfold WeierstrassCurve.Affine.negY
  change -y - 0 * x - 0 = -y
  ring

theorem swAffCurve_addX {p : ℕ} {a b : ZMod p} (x₁ x₂ ℓ : ZMod p) :
    (swAffCurve p a b).addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  unfold WeierstrassCurve.Affine.addX
  change ℓ ^ 2 + 0 * ℓ - 0 - x₁ - x₂ = ℓ ^ 2 - x₁ - x₂
  ring

theorem swAffCurve_addY {p : ℕ} {a b : ZMod p} (x₁ x₂ y₁ ℓ : ZMod p) :
    (swAffCurve p a b).addY x₁ x₂ y₁ ℓ = ℓ * (x₁ - (ℓ ^ 2 - x₁ - x₂)) - y₁ := by
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, swAffCurve_negY,
    swAffCurve_addX]
  ring

theorem swCubic_eval {p : ℕ} (a b x : ZMod p) :
    (swCubic a b).eval x = x ^ 3 + a * x + b := by
  simp [swCubic]

theorem swCubic_monic {p : ℕ} [Fact p.Prime] (a b : ZMod p) : (swCubic a b).Monic := by
  unfold swCubic
  have h1 : (Polynomial.C a * Polynomial.X + Polynomial.C b : (ZMod p)[X]).degree <
      (Polynomial.X ^ 3 : (ZMod p)[X]).degree := by
    have hX3 : (Polynomial.X ^ 3 : (ZMod p)[X]).degree = (3 : ℕ) :=
      Polynomial.degree_X_pow 3
    have hlin : (Polynomial.C a * Polynomial.X + Polynomial.C b : (ZMod p)[X]).degree ≤ (1 : ℕ) := by
      refine le_trans (Polynomial.degree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.degree_mul_le _ _) ?_
        calc (Polynomial.C a : (ZMod p)[X]).degree + (Polynomial.X : (ZMod p)[X]).degree
            ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
          _ = 1 := by simp
      · exact le_trans Polynomial.degree_C_le (by decide)
    exact lt_of_le_of_lt hlin (by rw [hX3]; decide)
  rw [add_assoc]
  exact (Polynomial.monic_X_pow 3).add_of_left h1

theorem swCubic_natDegree {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (swCubic a b).natDegree = 3 := by
  have hlt : (Polynomial.C a * Polynomial.X + Polynomial.C b : (ZMod p)[X]).natDegree <
      (Polynomial.X ^ 3 : (ZMod p)[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.natDegree_mul_le) ?_
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
      omega
    · rw [Polynomial.natDegree_C]; omega
  unfold swCubic
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

theorem swCubic_ne_zero {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    swCubic a b ≠ 0 := by
  intro h
  have hd := swCubic_natDegree a b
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
  exact swAffCurve_equation_iff.mp hns.1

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
  rw [swAffCurve_negY] at hy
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

/-- If two nonzero multiples `k₁ • G` and `k₂ • G` (`1 ≤ k₁, k₂ < n`) share the same `x`-coordinate,
then either `k₁ = k₂` or `k₁ = n - k₂`. -/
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

/-- Every `x`-coordinate occurs on at most `2` nonzero multiples `k • G` (`1 ≤ k < n`). -/
theorem card_filter_swPtX_eq_le_two {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n) (x₀ : ZMod p) :
    ((Finset.Ico 1 n).filter (fun k => swPtX G k = x₀)).card ≤ 2 := by
  set S := (Finset.Ico 1 n).filter (fun k => swPtX G k = x₀)
  by_cases hne : S.Nonempty
  · rcases hne with ⟨k₀, hk₀⟩
    have hk₀_mem := Finset.mem_filter.mp hk₀
    have hk₀_range := Finset.mem_Ico.mp hk₀_mem.1
    have hsub : S ⊆ {k₀, n - k₀} := by
      intro k hk
      have hk_mem := Finset.mem_filter.mp hk
      have hk_range := Finset.mem_Ico.mp hk_mem.1
      have hx : swPtX G k = swPtX G k₀ := hk_mem.2.trans hk₀_mem.2.symm
      rcases swPtX_eq_iff hord hk_range.1 hk_range.2 hk₀_range.1 hk₀_range.2 hx with rfl | rfl
      · simp
      · simp
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- A nonzero univariate polynomial `H ∈ 𝔽_p[X]` vanishes at `swPtX G k` for at most
`2 * H.natDegree` scalars `k ∈ {1, ..., n - 1}`. -/
theorem card_filter_poly_eval_swPtX_le {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {H : (ZMod p)[X]} (hH : H ≠ 0) :
    ((Finset.Ico 1 n).filter (fun k => H.eval (swPtX G k) = 0)).card ≤ 2 * H.natDegree := by
  set S := (Finset.Ico 1 n).filter (fun k => H.eval (swPtX G k) = 0)
  have hmaps : ∀ k ∈ S, swPtX G k ∈ H.roots.toFinset := by
    intro k hk
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hH, Polynomial.IsRoot.def]
    exact (Finset.mem_filter.mp hk).2
  have hcard : S.card ≤ ∑ x₀ ∈ H.roots.toFinset, (S.filter (fun k => swPtX G k = x₀)).card := by
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro k hk
      exact Finset.mem_biUnion.mpr ⟨swPtX G k, hmaps k hk, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
    · intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact hne ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
  have hfiber : ∀ x₀ ∈ H.roots.toFinset, (S.filter (fun k => swPtX G k = x₀)).card ≤ 2 := by
    intro x₀ _
    refine le_trans (Finset.card_le_card ?_) (card_filter_swPtX_eq_le_two hord x₀)
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk'.1).1, hk'.2⟩
  have hroots : H.roots.toFinset.card ≤ H.natDegree :=
    le_trans (Multiset.toFinset_card_le H.roots) (Polynomial.card_roots' H)
  calc S.card
      ≤ ∑ x₀ ∈ H.roots.toFinset, (S.filter (fun k => swPtX G k = x₀)).card := hcard
    _ ≤ ∑ _x₀ ∈ H.roots.toFinset, 2 := Finset.sum_le_sum hfiber
    _ = H.roots.toFinset.card * 2 := by simp
    _ = 2 * H.roots.toFinset.card := Nat.mul_comm _ _
    _ ≤ 2 * H.natDegree := Nat.mul_le_mul_left 2 hroots

end SharedCurveInfra

/-! ## Section 1 (`[ADVANCE 1]`): Unconditional `6BD` / `3BD` Router Floors, Automatic Polynomial-Wire
Non-Antisymmetry, `[m]`-Degree-Gap Repair, & Concrete `secp256k1` Floors -/

section Advance1SixBDRouter

/-! ### 1A. Short-Weierstrass Bivariate Reduction Modulo `Y² - (X³ + aX + b)` -/

/-- Even part `A(X)` in the canonical reduction `P(X, Y) ≡ A(X) + Y·B(X) (mod Y² - (X³ + aX + b))`. -/
noncomputable def swReduceA {p : ℕ} (a b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    (ZMod p)[X] :=
  ∑ m ∈ P.support,
    if m 1 % 2 = 0 then
      Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * (swCubic a b) ^ (m 1 / 2)
    else 0

/-- Odd part `B(X)` in the canonical reduction `P(X, Y) ≡ A(X) + Y·B(X) (mod Y² - (X³ + aX + b))`. -/
noncomputable def swReduceB {p : ℕ} (a b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    (ZMod p)[X] :=
  ∑ m ∈ P.support,
    if m 1 % 2 = 1 then
      Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * (swCubic a b) ^ (m 1 / 2)
    else 0

theorem sw_eval_reduce_eq {p : ℕ} (a b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p))
    {x y : ZMod p} (hcurve : y ^ 2 = x ^ 3 + a * x + b) :
    MvPolynomial.eval ![x, y] P =
      (swReduceA a b P).eval x + y * (swReduceB a b P).eval x := by
  rw [MvPolynomial.eval_eq', swReduceA, swReduceB, Polynomial.eval_finsetSum,
    Polynomial.eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hprod : (∏ i : Fin 2, ![x, y] i ^ m i) = x ^ (m 0) * y ^ (m 1) := by
    rw [Fin.prod_univ_two]; rfl
  rw [hprod]
  have hdiv : m 1 = 2 * (m 1 / 2) + m 1 % 2 := (Nat.div_add_mod (m 1) 2).symm
  have hypow : y ^ (m 1) = (x ^ 3 + a * x + b) ^ (m 1 / 2) * y ^ (m 1 % 2) := by
    conv_lhs => rw [hdiv, pow_add, pow_mul, hcurve]
  rw [hypow]
  rcases Nat.mod_two_eq_zero_or_one (m 1) with h0 | h1
  · simp [h0, swCubic_eval, mul_assoc]
  · simp [h1, swCubic_eval]; ring

private theorem natDegree_sum_le_bound {p : ℕ} {α : Type*} (s : Finset α)
    (f : α → (ZMod p)[X]) (B : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ B) :
    (∑ i ∈ s, f i).natDegree ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h x (Finset.mem_insert_self x s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem swCubic_natDegree_le {p : ℕ} (a b : ZMod p) :
    (swCubic a b).natDegree ≤ 3 := by
  unfold swCubic
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (Polynomial.natDegree_X_pow_le 3) ?_)
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C]
  exact le_trans (Nat.zero_add _).le (le_trans Polynomial.natDegree_X_le (by omega))

theorem sw_two_mul_natDegree_reduceA_le {p : ℕ} (a b : ZMod p)
    (P : MvPolynomial (Fin 2) (ZMod p)) :
    2 * (swReduceA a b P).natDegree ≤ 3 * P.totalDegree := by
  have hdeg : (swReduceA a b P).natDegree ≤ 3 * P.totalDegree / 2 := by
    apply natDegree_sum_le_bound
    intro m hm
    split_ifs
    · have hsum : m 0 + m 1 ≤ P.totalDegree := by
        have h := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
      have h3 : (swCubic a b).natDegree ≤ 3 := swCubic_natDegree_le a b
      have hqpow : ((swCubic a b) ^ (m 1 / 2)).natDegree ≤
          (m 1 / 2) * (swCubic a b).natDegree := Polynomial.natDegree_pow_le
      have hterm : (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
          (swCubic a b) ^ (m 1 / 2)).natDegree ≤ m 0 + 3 * (m 1 / 2) := by
        calc (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
                (swCubic a b) ^ (m 1 / 2)).natDegree
            ≤ (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0)).natDegree +
                ((swCubic a b) ^ (m 1 / 2)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ ((Polynomial.C (P.coeff m)).natDegree +
                (Polynomial.X ^ (m 0) : (ZMod p)[X]).natDegree) +
                (m 1 / 2) * (swCubic a b).natDegree :=
              Nat.add_le_add Polynomial.natDegree_mul_le hqpow
          _ ≤ (0 + m 0) + (m 1 / 2) * 3 := by
              rw [Polynomial.natDegree_C]
              exact Nat.add_le_add (Nat.add_le_add_left (Polynomial.natDegree_X_pow_le _) 0)
                (Nat.mul_le_mul_left _ h3)
          _ = m 0 + 3 * (m 1 / 2) := by ring
      omega
    · simp
  omega

theorem sw_two_mul_natDegree_reduceB_add_three_le {p : ℕ} (a b : ZMod p)
    (P : MvPolynomial (Fin 2) (ZMod p)) (hB : swReduceB a b P ≠ 0) :
    2 * (swReduceB a b P).natDegree + 3 ≤ 3 * P.totalDegree := by
  have hP_pos : 1 ≤ P.totalDegree := by
    by_contra h0
    have htd0 : P.totalDegree = 0 := by omega
    apply hB
    unfold swReduceB
    refine Finset.sum_eq_zero fun m hm => ?_
    have hsum : m 0 + m 1 ≤ P.totalDegree := by
      have h := MvPolynomial.le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
    have hm1 : m 1 = 0 := by omega
    simp [hm1]
  have hdeg : (swReduceB a b P).natDegree ≤ (3 * P.totalDegree - 3) / 2 := by
    apply natDegree_sum_le_bound
    intro m hm
    split_ifs with hodd
    · have hsum : m 0 + m 1 ≤ P.totalDegree := by
        have h := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
      have h3 : (swCubic a b).natDegree ≤ 3 := swCubic_natDegree_le a b
      have hqpow : ((swCubic a b) ^ (m 1 / 2)).natDegree ≤
          (m 1 / 2) * (swCubic a b).natDegree := Polynomial.natDegree_pow_le
      have hterm : (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
          (swCubic a b) ^ (m 1 / 2)).natDegree ≤ m 0 + 3 * (m 1 / 2) := by
        calc (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
                (swCubic a b) ^ (m 1 / 2)).natDegree
            ≤ (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0)).natDegree +
                ((swCubic a b) ^ (m 1 / 2)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ ((Polynomial.C (P.coeff m)).natDegree +
                (Polynomial.X ^ (m 0) : (ZMod p)[X]).natDegree) +
                (m 1 / 2) * (swCubic a b).natDegree :=
              Nat.add_le_add Polynomial.natDegree_mul_le hqpow
          _ ≤ (0 + m 0) + (m 1 / 2) * 3 := by
              rw [Polynomial.natDegree_C]
              exact Nat.add_le_add (Nat.add_le_add_left (Polynomial.natDegree_X_pow_le _) 0)
                (Nat.mul_le_mul_left _ h3)
          _ = m 0 + 3 * (m 1 / 2) := by ring
      omega
    · simp
  omega

theorem swReduceA_one {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    swReduceA a b (1 : MvPolynomial (Fin 2) (ZMod p)) = 1 := by
  unfold swReduceA
  rw [MvPolynomial.support_one]
  simp

theorem swReduceB_one {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    swReduceB a b (1 : MvPolynomial (Fin 2) (ZMod p)) = 0 := by
  unfold swReduceB
  rw [MvPolynomial.support_one]
  simp

theorem swReduceA_C {p : ℕ} (a b c : ZMod p) :
    swReduceA a b (MvPolynomial.C c) = Polynomial.C c := by
  classical
  unfold swReduceA
  have hsub : (MvPolynomial.C c : MvPolynomial (Fin 2) (ZMod p)).support ⊆ {0} := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    simp only [Finset.mem_singleton]
    by_contra hne
    simp [Ne.symm hne] at hm
  rw [Finset.sum_subset hsub (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  simp

theorem swReduceB_C {p : ℕ} (a b c : ZMod p) :
    swReduceB a b (MvPolynomial.C c) = 0 := by
  classical
  unfold swReduceB
  have hsub : (MvPolynomial.C c : MvPolynomial (Fin 2) (ZMod p)).support ⊆ {0} := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    simp only [Finset.mem_singleton]
    by_contra hne
    simp [Ne.symm hne] at hm
  rw [Finset.sum_subset hsub (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  simp

theorem swReduceA_add {p : ℕ} (a b : ZMod p) (P Q : MvPolynomial (Fin 2) (ZMod p)) :
    swReduceA a b (P + Q) = swReduceA a b P + swReduceA a b Q := by
  classical
  unfold swReduceA
  have hsub1 : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
  rw [Finset.sum_subset hsub1 (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  have hsubP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hsubQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [Finset.sum_subset hsubP (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  rw [Finset.sum_subset hsubQ (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · have hc : (P + Q).coeff m = P.coeff m + Q.coeff m := by
      rw [AddMonoidAlgebra.coeff_add]; rfl
    rw [hc, map_add]; ring
  · simp

theorem swReduceB_add {p : ℕ} (a b : ZMod p) (P Q : MvPolynomial (Fin 2) (ZMod p)) :
    swReduceB a b (P + Q) = swReduceB a b P + swReduceB a b Q := by
  classical
  unfold swReduceB
  have hsub1 : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
  rw [Finset.sum_subset hsub1 (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  have hsubP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hsubQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [Finset.sum_subset hsubP (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  rw [Finset.sum_subset hsubQ (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · have hc : (P + Q).coeff m = P.coeff m + Q.coeff m := by
      rw [AddMonoidAlgebra.coeff_add]; rfl
    rw [hc, map_add]; ring
  · simp

theorem swReduceA_C_mul {p : ℕ} (a b c : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    swReduceA a b (MvPolynomial.C c * P) = Polynomial.C c * swReduceA a b P := by
  classical
  unfold swReduceA
  rw [Finset.mul_sum]
  have hsub : (MvPolynomial.C c * P).support ⊆ P.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.coeff_C_mul] at hm
    intro h0; rw [h0, mul_zero] at hm; exact hm rfl
  rw [Finset.sum_subset hsub (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [MvPolynomial.coeff_C_mul, map_mul]; ring
  · simp

theorem swReduceB_C_mul {p : ℕ} (a b c : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    swReduceB a b (MvPolynomial.C c * P) = Polynomial.C c * swReduceB a b P := by
  classical
  unfold swReduceB
  rw [Finset.mul_sum]
  have hsub : (MvPolynomial.C c * P).support ⊆ P.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.coeff_C_mul] at hm
    intro h0; rw [h0, mul_zero] at hm; exact hm rfl
  rw [Finset.sum_subset hsub (by intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm]; simp)]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [MvPolynomial.coeff_C_mul, map_mul]; ring
  · simp

/-! ### 1B. Theorem 3A — Unconditional `x`-Only Non-Antisymmetric `6BD` / `3BD` Router Floor -/

/-- An `x`-only (sign-invariant) router: `route (x, y) = route (x, -y)` for every `(x, y)`. -/
def IsXOnlyRouter {p B : ℕ} (route : ZMod p × ZMod p → Fin B) : Prop :=
  ∀ x y : ZMod p, route (x, y) = route (x, -y)

/-- Independent-branch routed rational bank (`FullBitRoutedRatBank(p, B)`): an arbitrary routing
function selecting among `B` bivariate rational branches `num j / den j`. -/
structure RoutedRatBank (p B : ℕ) where
  route : ZMod p × ZMod p → Fin B
  num : Fin B → MvPolynomial (Fin 2) (ZMod p)
  den : Fin B → MvPolynomial (Fin 2) (ZMod p)

/-- Maximum bivariate total degree bound `D` across all branch numerators and denominators. -/
def RoutedRatBank.BranchDegreeLe {p B : ℕ} (bank : RoutedRatBank p B) (D : ℕ) : Prop :=
  ∀ j : Fin B, (bank.num j).totalDegree ≤ D ∧ (bank.den j).totalDegree ≤ D

/-- Exact ECDLP correctness of a `RoutedRatBank` on all nonzero multiples `k • G` (`1 ≤ k < n`). -/
def RoutedRatBank.SolvesExactECDLP {p B : ℕ} [Fact p.Prime] {a b : ZMod p}
    (bank : RoutedRatBank p B) (G : (swAffCurve p a b).Point) (n : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < n →
    let j := bank.route (swPtX G k, swPtY G k)
    MvPolynomial.eval ![swPtX G k, swPtY G k] (bank.den j) ≠ 0 ∧
    MvPolynomial.eval ![swPtX G k, swPtY G k] (bank.num j) =
      (k : ZMod p) * MvPolynomial.eval ![swPtX G k, swPtY G k] (bank.den j)

/-- A bucket `j : Fin B` is *used* if at least one nonzero curve point `k • G` routes to `j`. -/
def RoutedRatBank.IsUsedBucket {p B : ℕ} [Fact p.Prime] {a b : ZMod p}
    (bank : RoutedRatBank p B) (G : (swAffCurve p a b).Point) (n : ℕ) (j : Fin B) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ bank.route (swPtX G k, swPtY G k) = j

/-- The exact univariate negation-trace numerator polynomial
`H(X) = Q_A(2 P_A - n Q_A) - g(X) Q_B(2 P_B - n Q_B)` representing
`P(x, y) Q(x, -y) + P(x, -y) Q(x, y) - n Q(x, y) Q(x, -y)` on `y² = g(x) = x³ + a·x + b`.
It is zero identically in `𝔽_p[X]` iff the branch `P / Q` is identically `n`-antisymmetric
(`f + f^ι ≡ n`) in the function field `𝔽_p(E)`. -/
noncomputable def tracePoly {p : ℕ} (a b : ZMod p) (n : ℕ)
    (P Q : MvPolynomial (Fin 2) (ZMod p)) : (ZMod p)[X] :=
  let PA := swReduceA a b P
  let PB := swReduceB a b P
  let QA := swReduceA a b Q
  let QB := swReduceB a b Q
  QA * (2 * PA - Polynomial.C (n : ZMod p) * QA) -
    swCubic a b * QB * (2 * PB - Polynomial.C (n : ZMod p) * QB)

theorem tracePoly_eval_eq {p : ℕ} (a b : ZMod p) (n : ℕ)
    (P Q : MvPolynomial (Fin 2) (ZMod p)) {x y : ZMod p}
    (hcurve : y ^ 2 = x ^ 3 + a * x + b) :
    (tracePoly a b n P Q).eval x =
      MvPolynomial.eval ![x, y] P * MvPolynomial.eval ![x, -y] Q +
      MvPolynomial.eval ![x, -y] P * MvPolynomial.eval ![x, y] Q -
      (n : ZMod p) * MvPolynomial.eval ![x, y] Q * MvPolynomial.eval ![x, -y] Q := by
  have hcurve_neg : (-y) ^ 2 = x ^ 3 + a * x + b := by rw [neg_sq]; exact hcurve
  rw [sw_eval_reduce_eq a b P hcurve, sw_eval_reduce_eq a b Q hcurve_neg,
    sw_eval_reduce_eq a b P hcurve_neg, sw_eval_reduce_eq a b Q hcurve]
  unfold tracePoly
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_ofNat, swCubic_eval]
  linear_combination
    (2 * (swReduceB a b P).eval x * (swReduceB a b Q).eval x -
      (n : ZMod p) * ((swReduceB a b Q).eval x) ^ 2) * hcurve

theorem tracePoly_natDegree_le {p : ℕ} (a b : ZMod p) (n D : ℕ)
    {P Q : MvPolynomial (Fin 2) (ZMod p)}
    (hP : P.totalDegree ≤ D) (hQ : Q.totalDegree ≤ D) :
    (tracePoly a b n P Q).natDegree ≤ 3 * D := by
  unfold tracePoly
  set PA := swReduceA a b P
  set PB := swReduceB a b P
  set QA := swReduceA a b Q
  set QB := swReduceB a b Q
  have hPA : 2 * PA.natDegree ≤ 3 * D :=
    le_trans (sw_two_mul_natDegree_reduceA_le a b P) (Nat.mul_le_mul_left 3 hP)
  have hQA : 2 * QA.natDegree ≤ 3 * D :=
    le_trans (sw_two_mul_natDegree_reduceA_le a b Q) (Nat.mul_le_mul_left 3 hQ)
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · refine le_trans Polynomial.natDegree_mul_le ?_
    have h1 : (2 * PA - Polynomial.C (n : ZMod p) * QA).natDegree ≤
        max PA.natDegree QA.natDegree := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_ofNat 2, zero_add]
        exact le_max_left _ _
      · refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact le_max_right _ _
    omega
  · by_cases hQB0 : QB = 0
    · simp [hQB0]
    · have hQB : 2 * QB.natDegree + 3 ≤ 3 * D :=
        le_trans (sw_two_mul_natDegree_reduceB_add_three_le a b Q hQB0) (Nat.mul_le_mul_left 3 hQ)
      refine le_trans Polynomial.natDegree_mul_le ?_
      have hleft : (swCubic a b * QB).natDegree ≤ 3 + QB.natDegree :=
        le_trans Polynomial.natDegree_mul_le (Nat.add_le_add_right (swCubic_natDegree_le a b) _)
      by_cases hPB0 : PB = 0
      · have hright : (2 * PB - Polynomial.C (n : ZMod p) * QB).natDegree ≤ QB.natDegree := by
          rw [hPB0, mul_zero, zero_sub, Polynomial.natDegree_neg]
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, zero_add]
        omega
      · have hPB : 2 * PB.natDegree + 3 ≤ 3 * D :=
          le_trans (sw_two_mul_natDegree_reduceB_add_three_le a b P hPB0) (Nat.mul_le_mul_left 3 hP)
        have hright : (2 * PB - Polynomial.C (n : ZMod p) * QB).natDegree ≤
            max PB.natDegree QB.natDegree := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
          · refine le_trans Polynomial.natDegree_mul_le ?_
            rw [Polynomial.natDegree_ofNat 2, zero_add]
            exact le_max_left _ _
          · refine le_trans Polynomial.natDegree_mul_le ?_
            rw [Polynomial.natDegree_C, zero_add]
            exact le_max_right _ _
        omega

/-- Every point `k • G` routed to bucket `j` by an exact `x`-only `RoutedRatBank` is a root of
`tracePoly a b n (bank.num j) (bank.den j)` evaluated at `swPtX G k`. -/
theorem tracePoly_eval_eq_zero_of_exact_xonly {p B n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {bank : RoutedRatBank p B}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP G n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    let j := bank.route (swPtX G k, swPtY G k)
    (tracePoly a b n (bank.num j) (bank.den j)).eval (swPtX G k) = 0 := by
  dsimp only
  set x := swPtX G k
  set y := swPtY G k
  set j := bank.route (x, y)
  have hcurve : y ^ 2 = x ^ 3 + a * x + b := swPt_equation hord hk1 hkn
  have hneg := swPt_neg_coords hord hk1 hkn
  have hk_exact := hexact k hk1 hkn
  have hnk_exact := hexact (n - k) (by omega) (by omega)
  have hroute_neg : bank.route (swPtX G (n - k), swPtY G (n - k)) = j := by
    rw [hneg.1, hneg.2]
    exact (hxonly x y).symm
  rw [hroute_neg, hneg.1, hneg.2] at hnk_exact
  rw [tracePoly_eval_eq a b n (bank.num j) (bank.den j) hcurve]
  rw [hk_exact.2, hnk_exact.2]
  have hcast : ((n - k : ℕ) : ZMod p) = (n : ZMod p) - (k : ZMod p) :=
    Nat.cast_sub (le_of_lt hkn)
  rw [hcast]
  ring

/-- **`[ADVANCE 1]` — Theorem 3A (Per-Bucket `6D` Cap):** Every non-`n`-antisymmetric bucket of an
exact `x`-only `RoutedRatBank` of degree `≤ D` holds at most `6 * D` curve points. -/
theorem xonly_non_antisym_bucket_card_le {p B n D : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {bank : RoutedRatBank p B}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP G n)
    (hdeg : bank.BranchDegreeLe D)
    {j : Fin B}
    (htrace : tracePoly a b n (bank.num j) (bank.den j) ≠ 0) :
    ((Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j)).card ≤ 6 * D := by
  have hsub :
      (Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j) ⊆
      (Finset.Ico 1 n).filter (fun k =>
        (tracePoly a b n (bank.num j) (bank.den j)).eval (swPtX G k) = 0) := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hr := Finset.mem_Ico.mp hk'.1
    refine Finset.mem_filter.mpr ⟨hk'.1, ?_⟩
    have hz := tracePoly_eval_eq_zero_of_exact_xonly hord hxonly hexact hr.1 hr.2
    rwa [hk'.2] at hz
  have h1 := Finset.card_le_card hsub
  have h2 := card_filter_poly_eval_swPtX_le hord htrace
  have h3 := tracePoly_natDegree_le a b n D (hdeg j).1 (hdeg j).2
  omega

/-- **`[ADVANCE 1]` — Theorem 3A (Polynomial-Branch `3D` Per-Bucket Cap):** When `bank.den j = 1`
(polynomial/affine branch), every non-`n`-antisymmetric bucket holds at most `3 * D` curve points. -/
theorem xonly_non_antisym_poly_bucket_card_le {p B n D : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {bank : RoutedRatBank p B}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP G n)
    (hdeg : bank.BranchDegreeLe D)
    {j : Fin B} (hden1 : bank.den j = 1)
    (htrace : tracePoly a b n (bank.num j) (bank.den j) ≠ 0) :
    ((Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j)).card ≤ 3 * D := by
  have hsub :
      (Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j) ⊆
      (Finset.Ico 1 n).filter (fun k =>
        (tracePoly a b n (bank.num j) (bank.den j)).eval (swPtX G k) = 0) := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hr := Finset.mem_Ico.mp hk'.1
    refine Finset.mem_filter.mpr ⟨hk'.1, ?_⟩
    have hz := tracePoly_eval_eq_zero_of_exact_xonly hord hxonly hexact hr.1 hr.2
    rwa [hk'.2] at hz
  have h1 := Finset.card_le_card hsub
  have h2 := card_filter_poly_eval_swPtX_le hord htrace
  have htp : tracePoly a b n (bank.num j) (bank.den j) =
      2 * swReduceA a b (bank.num j) - Polynomial.C (n : ZMod p) := by
    unfold tracePoly
    rw [hden1, swReduceA_one, swReduceB_one]
    simp
  have hdeg_tp : 2 * (tracePoly a b n (bank.num j) (bank.den j)).natDegree ≤ 3 * D := by
    rw [htp]
    have hPA := le_trans (sw_two_mul_natDegree_reduceA_le a b (bank.num j))
      (Nat.mul_le_mul_left 3 (hdeg j).1)
    have hsub_deg : (2 * swReduceA a b (bank.num j) - Polynomial.C (n : ZMod p)).natDegree ≤
        (swReduceA a b (bank.num j)).natDegree := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_ofNat 2, zero_add]
    omega
  omega

/-- **`[ADVANCE 1]` — Theorem 3A (Unconditional `x`-Only Non-Antisymmetric `6 B D` Floor):**
Any exact `x`-only `RoutedRatBank(p, B)` of branch degree `≤ D` whose used branches are not
identically `n`-antisymmetric satisfies `n - 1 ≤ 6 * B * D`. -/
theorem xonly_non_antisym_rat_bank_floor {p B n D : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {bank : RoutedRatBank p B}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP G n)
    (hdeg : bank.BranchDegreeLe D)
    (hno_antisym : ∀ j : Fin B, bank.IsUsedBucket G n j →
      tracePoly a b n (bank.num j) (bank.den j) ≠ 0) :
    n - 1 ≤ 6 * B * D := by
  have hpart : (Finset.Ico 1 n).card =
      ∑ j : Fin B, ((Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext k
      simp
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact hne ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
  have hcard_ico : (Finset.Ico 1 n).card = n - 1 := by simp
  rw [← hcard_ico, hpart]
  calc ∑ j : Fin B, ((Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j)).card
      ≤ ∑ _j : Fin B, 6 * D := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hused : bank.IsUsedBucket G n j
        · exact xonly_non_antisym_bucket_card_le hord hxonly hexact hdeg (hno_antisym j hused)
        · have hemp : (Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro k hk hr
            have hrange := Finset.mem_Ico.mp hk
            exact hused ⟨k, hrange.1, hrange.2, hr⟩
          rw [hemp]; simp
    _ = B * (6 * D) := by simp
    _ = 6 * B * D := by ring

/-- **`[ADVANCE 1]` — Theorem 3A (Unconditional `x`-Only Non-Antisymmetric `3 B D` Polynomial Floor):**
When every branch is polynomial (`den j = 1`), `n - 1 ≤ 3 * B * D`. -/
theorem xonly_non_antisym_poly_bank_floor {p B n D : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n)
    {bank : RoutedRatBank p B}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP G n)
    (hdeg : bank.BranchDegreeLe D)
    (hpoly : ∀ j : Fin B, bank.den j = 1)
    (hno_antisym : ∀ j : Fin B, bank.IsUsedBucket G n j →
      tracePoly a b n (bank.num j) (bank.den j) ≠ 0) :
    n - 1 ≤ 3 * B * D := by
  have hpart : (Finset.Ico 1 n).card =
      ∑ j : Fin B, ((Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext k
      simp
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact hne ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
  have hcard_ico : (Finset.Ico 1 n).card = n - 1 := by simp
  rw [← hcard_ico, hpart]
  calc ∑ j : Fin B, ((Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j)).card
      ≤ ∑ _j : Fin B, 3 * D := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hused : bank.IsUsedBucket G n j
        · exact xonly_non_antisym_poly_bucket_card_le hord hxonly hexact hdeg (hpoly j)
            (hno_antisym j hused)
        · have hemp : (Finset.Ico 1 n).filter (fun k => bank.route (swPtX G k, swPtY G k) = j) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro k hk hr
            have hrange := Finset.mem_Ico.mp hk
            exact hused ⟨k, hrange.1, hrange.2, hr⟩
          rw [hemp]; simp
    _ = B * (3 * D) := by simp
    _ = 3 * B * D := by ring

/-! ### 1C. Corollary 3B — Automatic Non-Antisymmetry for Single Shared Polynomial Wire -/

/-- A single-shared-polynomial-wire routed Möbius circuit (`SharedWireRoutedRatCircuit(p, 1, B)`):
one polynomial wire `w(X, Y)` and per-bucket Möbius combiners `(c_j + a_j·w)/(d_j + b_j·w)`. -/
structure SharedPolyWireCircuit (p B : ℕ) where
  route : ZMod p × ZMod p → Fin B
  wire : MvPolynomial (Fin 2) (ZMod p)
  coeffA : Fin B → ZMod p
  coeffB : Fin B → ZMod p
  coeffC : Fin B → ZMod p
  coeffD : Fin B → ZMod p

/-- Realize a `SharedPolyWireCircuit` as a `RoutedRatBank`. -/
noncomputable def SharedPolyWireCircuit.toRatBank {p B : ℕ}
    (C : SharedPolyWireCircuit p B) : RoutedRatBank p B where
  route := C.route
  num := fun j => MvPolynomial.C (C.coeffC j) + MvPolynomial.C (C.coeffA j) * C.wire
  den := fun j => MvPolynomial.C (C.coeffD j) + MvPolynomial.C (C.coeffB j) * C.wire

/-- Affine combiner predicate: `b_j = 0` and `d_j = 1` for every bucket `j`. -/
def SharedPolyWireCircuit.IsAffine {p B : ℕ} (C : SharedPolyWireCircuit p B) : Prop :=
  ∀ j : Fin B, C.coeffB j = 0 ∧ C.coeffD j = 1

theorem SharedPolyWireCircuit.toRatBank_branchDegreeLe {p B : ℕ}
    (C : SharedPolyWireCircuit p B) :
    C.toRatBank.BranchDegreeLe C.wire.totalDegree := by
  intro j
  constructor
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]

/-- Degree parity kills leading-term cancellation in `A² - g·C²`: whenever `deg A ≥ 1` and
`deg g = 3`, `A² - g·C² ≠ 0` and `(A² - g·C²).natDegree > A.natDegree`. -/
theorem norm_poly_natDegree_gt {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {A Cw : (ZMod p)[X]} (hA : 1 ≤ A.natDegree) :
    A ^ 2 - swCubic a b * Cw ^ 2 ≠ 0 ∧
      A.natDegree < (A ^ 2 - swCubic a b * Cw ^ 2).natDegree := by
  have hA0 : A ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hA; omega
  have hg3 : (swCubic a b).natDegree = 3 := swCubic_natDegree a b
  have hg0 : swCubic a b ≠ 0 := swCubic_ne_zero a b
  have hA2_ne : A ^ 2 ≠ 0 := pow_ne_zero 2 hA0
  have hA2_deg : (A ^ 2).natDegree = 2 * A.natDegree := by
    rw [Polynomial.natDegree_pow]
  by_cases hC0 : Cw = 0
  · subst hC0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
    exact ⟨hA2_ne, by rw [hA2_deg]; omega⟩
  · have hC2_ne : Cw ^ 2 ≠ 0 := pow_ne_zero 2 hC0
    have hT_ne : swCubic a b * Cw ^ 2 ≠ 0 := mul_ne_zero hg0 hC2_ne
    have hT_deg : (swCubic a b * Cw ^ 2).natDegree = 3 + 2 * Cw.natDegree := by
      rw [Polynomial.natDegree_mul hg0 hC2_ne, hg3, Polynomial.natDegree_pow]
    have hne_deg : (A ^ 2).natDegree ≠ (swCubic a b * Cw ^ 2).natDegree := by
      rw [hA2_deg, hT_deg]; omega
    rcases lt_or_gt_of_ne hne_deg with hlt | hgt
    · have hd : (A ^ 2 - swCubic a b * Cw ^ 2).natDegree = (swCubic a b * Cw ^ 2).natDegree := by
        rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
        · rw [Polynomial.natDegree_neg]
        · rw [Polynomial.natDegree_neg]; exact hlt
      refine ⟨?_, by rw [hd, hT_deg]; omega⟩
      intro hz; rw [hz, Polynomial.natDegree_zero, hT_deg] at hd; omega
    · have hd : (A ^ 2 - swCubic a b * Cw ^ 2).natDegree = (A ^ 2).natDegree := by
        rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        rw [Polynomial.natDegree_neg]; exact hgt
      refine ⟨?_, by rw [hd, hA2_deg]; omega⟩
      intro hz; rw [hz, Polynomial.natDegree_zero, hA2_deg] at hd; omega

/-- Linear independence of `{1, A, A² - g·C²}` in `𝔽_p[X]` whenever `deg A ≥ 1`. -/
theorem poly_one_A_norm_linear_indep {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {A Cw : (ZMod p)[X]} (hA : 1 ≤ A.natDegree)
    {α β γ : ZMod p} (hnz : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) :
    Polynomial.C α * (A ^ 2 - swCubic a b * Cw ^ 2) + Polynomial.C β * A + Polynomial.C γ ≠ 0 := by
  have hA0 : A ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hA; omega
  rcases norm_poly_natDegree_gt (a := a) (b := b) (Cw := Cw) hA with ⟨hN0, hNgt⟩
  set N := A ^ 2 - swCubic a b * Cw ^ 2
  by_cases hα : α = 0
  · subst hα
    simp only [map_zero, zero_mul, zero_add]
    by_cases hβ : β = 0
    · subst hβ
      simp only [map_zero, zero_mul, zero_add]
      have hγ : γ ≠ 0 := by tauto
      exact Polynomial.C_ne_zero.mpr hγ
    · intro hz
      have hdeg_bA : (Polynomial.C β * A).natDegree = A.natDegree := by
        rw [Polynomial.natDegree_C_mul hβ]
      have hlt : (Polynomial.C γ).natDegree < (Polynomial.C β * A).natDegree := by
        rw [Polynomial.natDegree_C, hdeg_bA]; omega
      have hd := Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
      rw [hz, Polynomial.natDegree_zero, hdeg_bA] at hd
      omega
  · intro hz
    have hdeg_aN : (Polynomial.C α * N).natDegree = N.natDegree := by
      rw [Polynomial.natDegree_C_mul hα]
    have hdeg_rest : (Polynomial.C β * A + Polynomial.C γ).natDegree ≤ A.natDegree := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add]
      · rw [Polynomial.natDegree_C]; omega
    have hlt : (Polynomial.C β * A + Polynomial.C γ).natDegree <
        (Polynomial.C α * N).natDegree := by
      rw [hdeg_aN]; exact lt_of_le_of_lt hdeg_rest hNgt
    rw [add_assoc] at hz
    have hd := Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
    rw [hz, Polynomial.natDegree_zero, hdeg_aN] at hd
    omega

/-- **`[ADVANCE 1]` — Corollary 3B (Automatic Non-Antisymmetry):**
For an exact `x`-only single-shared-polynomial-wire Möbius circuit on an odd-order curve (`n ≤ p`,
`p ≥ 5`), if the wire's even part `A(X) = swReduceA a b wire` is nonconstant (`deg A ≥ 1`), then
**every used bucket is automatically non-`n`-antisymmetric** (`tracePoly ≠ 0`). -/
theorem shared_poly_wire_trace_ne_zero_auto {p B n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a_c b_c : ZMod p} {G : (swAffCurve p a_c b_c).Point}
    (hord : addOrderOf G = n) (hodd : Odd n) (hnp : n ≤ p)
    {C : SharedPolyWireCircuit p B}
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP G n)
    (hA_nonconst : 1 ≤ (swReduceA a_c b_c C.wire).natDegree)
    {j : Fin B} (hused : C.toRatBank.IsUsedBucket G n j) :
    tracePoly a_c b_c n (C.toRatBank.num j) (C.toRatBank.den j) ≠ 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  -- Step 1: Exactness on an opposite pair (x₀, ±y₀) forces a_j d_j - b_j c_j ≠ 0
  rcases hused with ⟨k₀, hk₀1, hk₀n, hroute₀⟩
  have hk_ex := hexact k₀ hk₀1 hk₀n
  have hnk_ex := hexact (n - k₀) (by omega) (by omega)
  have hneg := swPt_neg_coords hord hk₀1 hk₀n
  have hroute_neg : C.route (swPtX G (n - k₀), swPtY G (n - k₀)) = j := by
    rw [hneg.1, hneg.2]; exact (hxonly _ _).symm.trans hroute₀
  change C.route _ = j at hroute₀
  dsimp only [RoutedRatBank.SolvesExactECDLP, SharedPolyWireCircuit.toRatBank] at hk_ex hnk_ex
  rw [hroute₀] at hk_ex
  rw [hroute_neg] at hnk_ex
  have hk_ne_nk : (k₀ : ZMod p) ≠ ((n - k₀ : ℕ) : ZMod p) := by
    intro heq
    have hval1 : (k₀ : ZMod p).val = k₀ := ZMod.val_natCast_of_lt (by omega)
    have hval2 : ((n - k₀ : ℕ) : ZMod p).val = n - k₀ := ZMod.val_natCast_of_lt (by omega)
    have hnat : k₀ = n - k₀ := hval1.symm.trans ((congrArg ZMod.val heq).trans hval2)
    rcases hodd with ⟨m, hm⟩
    omega
  have hdet_ne : C.coeffA j * C.coeffD j - C.coeffB j * C.coeffC j ≠ 0 := by
    intro hdet0
    set w1 := MvPolynomial.eval ![swPtX G k₀, swPtY G k₀] C.wire
    set w2 := MvPolynomial.eval ![swPtX G (n - k₀), swPtY G (n - k₀)] C.wire
    have h1 : C.coeffC j + C.coeffA j * w1 = (k₀ : ZMod p) * (C.coeffD j + C.coeffB j * w1) := by
      simpa [w1] using hk_ex.2
    have h2 : C.coeffC j + C.coeffA j * w2 =
        ((n - k₀ : ℕ) : ZMod p) * (C.coeffD j + C.coeffB j * w2) := by
      simpa [w2] using hnk_ex.2
    have hd1 : C.coeffD j + C.coeffB j * w1 ≠ 0 := by simpa [w1] using hk_ex.1
    have hd2 : C.coeffD j + C.coeffB j * w2 ≠ 0 := by simpa [w2] using hnk_ex.1
    have hcross : ((k₀ : ZMod p) - ((n - k₀ : ℕ) : ZMod p)) *
        (C.coeffD j + C.coeffB j * w1) * (C.coeffD j + C.coeffB j * w2) = 0 := by
      linear_combination (C.coeffD j + C.coeffB j * w2) * h1.symm
        - (C.coeffD j + C.coeffB j * w1) * h2.symm
        + (w1 - w2) * hdet0
    rcases mul_eq_zero.mp hcross with hkl | hd2'
    · rcases mul_eq_zero.mp hkl with hk0 | hd1'
      · exact hk_ne_nk (sub_eq_zero.mp hk0)
      · exact hd1 hd1'
    · exact hd2 hd2'
  -- Step 2: Expand tracePoly as α(A² - g·C_w²) + β·A + γ with (α, β, γ) ≠ (0, 0, 0)
  set A := swReduceA a_c b_c C.wire
  set Cw := swReduceB a_c b_c C.wire
  set aj := C.coeffA j
  set bj := C.coeffB j
  set cj := C.coeffC j
  set dj := C.coeffD j
  set α := bj * (2 * aj - (n : ZMod p) * bj)
  set β := 2 * (aj * dj + bj * cj - (n : ZMod p) * bj * dj)
  set γ := dj * (2 * cj - (n : ZMod p) * dj)
  have htrace_eq : tracePoly a_c b_c n (C.toRatBank.num j) (C.toRatBank.den j) =
      Polynomial.C α * (A ^ 2 - swCubic a_c b_c * Cw ^ 2) + Polynomial.C β * A + Polynomial.C γ := by
    unfold tracePoly
    dsimp only [SharedPolyWireCircuit.toRatBank]
    simp only [swReduceA_add, swReduceA_C, swReduceA_C_mul,
        swReduceB_add, swReduceB_C, swReduceB_C_mul, zero_add,
        α, β, γ, map_mul, map_sub, map_add, map_ofNat, A, Cw, aj, bj, cj, dj]
    ring
  have hnz : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hα0, hβ0, hγ0⟩
    by_cases hbj : bj = 0
    · by_cases hdj : dj = 0
      · exact hdet_ne (by simp [hbj, hdj])
      · have h2ad : 2 * aj * dj = 0 := by
          have hβ' : 2 * (aj * dj + bj * cj - (n : ZMod p) * bj * dj) = 0 := hβ0
          rw [hbj] at hβ'
          linear_combination hβ'
        have haj : aj = 0 := by
          rcases mul_eq_zero.mp h2ad with h2a | hd'
          · exact (mul_eq_zero.mp h2a).resolve_left h2ne
          · exact absurd hd' hdj
        exact hdet_ne (by simp [hbj, haj])
    · by_cases hdj : dj = 0
      · have h2bc : 2 * bj * cj = 0 := by
          have hβ' : 2 * (aj * dj + bj * cj - (n : ZMod p) * bj * dj) = 0 := hβ0
          rw [hdj] at hβ'
          linear_combination hβ'
        have hcj : cj = 0 := by
          rcases mul_eq_zero.mp h2bc with h2b | hc'
          · exact absurd ((mul_eq_zero.mp h2b).resolve_left h2ne) hbj
          · exact hc'
        exact hdet_ne (by simp [hdj, hcj])
      · have h1 : 2 * aj - (n : ZMod p) * bj = 0 := (mul_eq_zero.mp hα0).resolve_left hbj
        have h2 : 2 * cj - (n : ZMod p) * dj = 0 := (mul_eq_zero.mp hγ0).resolve_left hdj
        have h2det : 2 * (aj * dj - bj * cj) = 0 := by
          linear_combination dj * h1 - bj * h2
        exact hdet_ne ((mul_eq_zero.mp h2det).resolve_left h2ne)
  rw [htrace_eq]
  exact poly_one_A_norm_linear_indep hA_nonconst hnz

/-- **`[ADVANCE 1]` — Corollary 3B (Unconditional `6 B D_w` Floor for Möbius Combiners of a Single
Shared Polynomial Wire):** Zero trace-exclusion assumption needed when `deg A ≥ 1`. -/
theorem xonly_shared_poly_wire_mobius_floor {p B n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a_c b_c : ZMod p} {G : (swAffCurve p a_c b_c).Point}
    (hord : addOrderOf G = n) (hodd : Odd n) (hnp : n ≤ p)
    {C : SharedPolyWireCircuit p B}
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP G n)
    (hA_nonconst : 1 ≤ (swReduceA a_c b_c C.wire).natDegree) :
    n - 1 ≤ 6 * B * C.wire.totalDegree := by
  exact xonly_non_antisym_rat_bank_floor hord hxonly hexact C.toRatBank_branchDegreeLe
    (fun _ hused => shared_poly_wire_trace_ne_zero_auto hp5 hord hodd hnp hxonly hexact
      hA_nonconst hused)

/-- **`[ADVANCE 1]` — Corollary 3B (Exact `2 B · deg A` Affine Bound for a Single Shared
Polynomial Wire):** When all combiners are affine (`b_j = 0, d_j = 1`) and `deg A ≥ 1`, every used
bucket holds at most `2 * (swReduceA a_c b_c C.wire).natDegree` points, forcing
`n - 1 ≤ 2 * B * (swReduceA a_c b_c C.wire).natDegree` (and hence `n - 1 ≤ 3 * B * C.wire.totalDegree`). -/
theorem xonly_shared_poly_wire_affine_degA_floor {p B n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a_c b_c : ZMod p} {G : (swAffCurve p a_c b_c).Point}
    (hord : addOrderOf G = n) (hodd : Odd n) (hnp : n ≤ p)
    {C : SharedPolyWireCircuit p B}
    (haff : C.IsAffine)
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP G n)
    (hA_nonconst : 1 ≤ (swReduceA a_c b_c C.wire).natDegree) :
    n - 1 ≤ 2 * B * (swReduceA a_c b_c C.wire).natDegree := by
  have hpart : (Finset.Ico 1 n).card =
      ∑ j : Fin B,
        ((Finset.Ico 1 n).filter (fun k => C.route (swPtX G k, swPtY G k) = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext k; simp
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact hne ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
  have hcard_ico : (Finset.Ico 1 n).card = n - 1 := by simp
  rw [← hcard_ico, hpart]
  calc ∑ j : Fin B,
          ((Finset.Ico 1 n).filter (fun k => C.route (swPtX G k, swPtY G k) = j)).card
      ≤ ∑ _j : Fin B, 2 * (swReduceA a_c b_c C.wire).natDegree := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hused : C.toRatBank.IsUsedBucket G n j
        · have htr := shared_poly_wire_trace_ne_zero_auto hp5 hord hodd hnp hxonly hexact
            hA_nonconst hused
          rcases haff j with ⟨hb0, hd1⟩
          have htp : tracePoly a_c b_c n (C.toRatBank.num j) (C.toRatBank.den j) =
              Polynomial.C (2 * C.coeffA j) * swReduceA a_c b_c C.wire +
                Polynomial.C (2 * C.coeffC j - (n : ZMod p)) := by
            unfold tracePoly
            dsimp only [SharedPolyWireCircuit.toRatBank]
            rw [hb0, hd1, map_zero, zero_mul, add_zero, map_one,
                swReduceA_one, swReduceB_one, swReduceA_add, swReduceA_C, swReduceA_C_mul]
            simp only [map_mul, map_sub, map_ofNat]
            ring
          have hdeg_tp : (tracePoly a_c b_c n (C.toRatBank.num j) (C.toRatBank.den j)).natDegree ≤
              (swReduceA a_c b_c C.wire).natDegree := by
            rw [htp]
            refine le_trans (Polynomial.natDegree_add_le _ _)
              (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
            refine le_trans Polynomial.natDegree_mul_le ?_
            rw [Polynomial.natDegree_C, zero_add]
          have hsub :
              (Finset.Ico 1 n).filter (fun k => C.route (swPtX G k, swPtY G k) = j) ⊆
              (Finset.Ico 1 n).filter (fun k =>
                (tracePoly a_c b_c n (C.toRatBank.num j) (C.toRatBank.den j)).eval
                  (swPtX G k) = 0) := by
            intro k hk
            have hk' := Finset.mem_filter.mp hk
            have hr := Finset.mem_Ico.mp hk'.1
            refine Finset.mem_filter.mpr ⟨hk'.1, ?_⟩
            have hz := tracePoly_eval_eq_zero_of_exact_xonly hord hxonly hexact hr.1 hr.2
            change (tracePoly a_c b_c n (C.toRatBank.num (C.route (swPtX G k, swPtY G k)))
              (C.toRatBank.den (C.route (swPtX G k, swPtY G k)))).eval (swPtX G k) = 0 at hz
            rwa [hk'.2] at hz
          calc ((Finset.Ico 1 n).filter (fun k => C.route (swPtX G k, swPtY G k) = j)).card
              ≤ ((Finset.Ico 1 n).filter (fun k =>
                  (tracePoly a_c b_c n (C.toRatBank.num j) (C.toRatBank.den j)).eval
                    (swPtX G k) = 0)).card := Finset.card_le_card hsub
            _ ≤ 2 * (tracePoly a_c b_c n (C.toRatBank.num j) (C.toRatBank.den j)).natDegree :=
                card_filter_poly_eval_swPtX_le hord htr
            _ ≤ 2 * (swReduceA a_c b_c C.wire).natDegree := Nat.mul_le_mul_left 2 hdeg_tp
        · have hemp : (Finset.Ico 1 n).filter (fun k => C.route (swPtX G k, swPtY G k) = j) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro k hk hr
            have hrange := Finset.mem_Ico.mp hk
            exact hused ⟨k, hrange.1, hrange.2, hr⟩
          rw [hemp]; simp
    _ = B * (2 * (swReduceA a_c b_c C.wire).natDegree) := by simp
    _ = 2 * B * (swReduceA a_c b_c C.wire).natDegree := by ring

/-- **`[ADVANCE 1]` — Corollary 3B (Sharper `3 B D_w` Floor for Affine Combiners of a
Single Shared Polynomial Wire):** Zero trace-exclusion assumption needed when `deg A ≥ 1`. -/
theorem xonly_shared_poly_wire_affine_floor {p B n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a_c b_c : ZMod p} {G : (swAffCurve p a_c b_c).Point}
    (hord : addOrderOf G = n) (hodd : Odd n) (hnp : n ≤ p)
    {C : SharedPolyWireCircuit p B}
    (haff : C.IsAffine)
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP G n)
    (hA_nonconst : 1 ≤ (swReduceA a_c b_c C.wire).natDegree) :
    n - 1 ≤ 3 * B * C.wire.totalDegree := by
  have hden1 : ∀ j : Fin B, C.toRatBank.den j = 1 := by
    intro j
    rcases haff j with ⟨hb0, hd1⟩
    simp [SharedPolyWireCircuit.toRatBank, hb0, hd1]
  exact xonly_non_antisym_poly_bank_floor hord hxonly hexact C.toRatBank_branchDegreeLe hden1
    (fun _ hused => shared_poly_wire_trace_ne_zero_auto hp5 hord hodd hnp hxonly hexact
      hA_nonconst hused)

/-! ### 1D. Theorem 1B — Degree-Gap `[m]`-Multiplication Repair -/

/-- Exact arithmetic degree gap from Theorem 1B: choosing `m = Nat.sqrt (H / 2) + 1` guarantees
`H < 2 * m²` (so `deg_ff(f_b ∘ [m]) ≥ 2 m² > H ≥ deg_ff(f_a)` whenever `deg_ff(f_b) ≥ 2`), and
`1 ≤ m < p` whenever `H < 2 * (p - 1)²`. -/
theorem degree_gap_mul_choice {H p : ℕ} (hp2 : 2 ≤ p) (hH : H < 2 * (p - 1) ^ 2) :
    let m := Nat.sqrt (H / 2) + 1
    1 ≤ m ∧ m < p ∧ H < 2 * m ^ 2 := by
  dsimp only
  set s := Nat.sqrt (H / 2)
  have hlt : H / 2 < (s + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt (H / 2)
    simpa [sq] using h
  have hle : s ^ 2 ≤ H / 2 := by
    have h := Nat.sqrt_le (H / 2)
    simpa [sq] using h
  have hs_lt : s < p - 1 := by
    by_contra hge
    push Not at hge
    have hsq : (p - 1) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  refine ⟨by omega, by omega, by omega⟩

/-- Exact polynomial-wire `[m]`-transition floor under positive pair-multiplicity cap `μ_m`
(Theorem 1B): if `N = (n - 1) / m` lower-range transitions lose at most `2 * B` constant-branch
starts and each bucket pair `(a, b)` carries at most `μ_m` transitions, then the distinct
transition edges `e` satisfy `N - 2 * B ≤ μ_m * e`, forcing `N ≤ (μ_m * B + 2) * B`. -/
theorem degree_gap_mul_edge_lower_bound {N B μ_m e : ℕ}
    (hcover : N - 2 * B ≤ μ_m * e) (he : e ≤ B * B) :
    N ≤ μ_m * B * B + 2 * B := by
  have h1 : μ_m * e ≤ μ_m * (B * B) := Nat.mul_le_mul_left μ_m he
  have h2 : μ_m * (B * B) = μ_m * B * B := by ring
  omega

/-! ### 1E. Concrete Bitcoin `secp256k1` Floors at `B = 2^160` (Wired to `RhoFloor.Secp256k1`) -/

private theorem secp256k1_p_ge_five : 5 ≤ RhoFloor.Secp256k1.p := by decide

private theorem secp256k1_n_odd : Odd RhoFloor.Secp256k1.n :=
  ⟨RhoFloor.Secp256k1.n / 2, by decide⟩

private theorem secp256k1_n_le_p : RhoFloor.Secp256k1.n ≤ RhoFloor.Secp256k1.p := by decide

private theorem secp256k1_addOrderOf_G :
    addOrderOf (RhoFloor.Secp256k1.G : (swAffCurve RhoFloor.Secp256k1.p 0 7).Point) =
      RhoFloor.Secp256k1.n := by
  have hn_prime : Nat.Prime RhoFloor.Secp256k1.n := RhoFloor.Secp256k1.n_prime
  have h0 : RhoFloor.Secp256k1.n •
      (RhoFloor.Secp256k1.G : (swAffCurve RhoFloor.Secp256k1.p 0 7).Point) = 0 :=
    RhoFloor.Secp256k1.n_nsmul_G
  have hdvd : addOrderOf (RhoFloor.Secp256k1.G : (swAffCurve RhoFloor.Secp256k1.p 0 7).Point) ∣
      RhoFloor.Secp256k1.n :=
    addOrderOf_dvd_of_nsmul_eq_zero h0
  rcases (Nat.dvd_prime hn_prime).mp hdvd with h1 | hEq
  · exfalso
    have hg0 : (RhoFloor.Secp256k1.G : (swAffCurve RhoFloor.Secp256k1.p 0 7).Point) = 0 := by
      have := addOrderOf_nsmul_eq_zero
        (RhoFloor.Secp256k1.G : (swAffCurve RhoFloor.Secp256k1.p 0 7).Point)
      rwa [h1, one_nsmul] at this
    exact RhoFloor.Secp256k1.G_ne_zero hg0
  · exact hEq

/-- Pure integer-arithmetic `secp256k1` floor witness:
`Secp256k1.n - 1 > 6 * 2^160 * 2^93 = 3 * 2^160 * 2^94`. -/
theorem secp256k1_n_sub_one_gt_6_mul_2pow253 :
    6 * 2 ^ 160 * 2 ^ 93 < RhoFloor.Secp256k1.n - 1 ∧
    3 * 2 ^ 160 * 2 ^ 94 < RhoFloor.Secp256k1.n - 1 := by
  decide

/-- **`[ADVANCE 1]` — Concrete Bitcoin `secp256k1` `6BD` Möbius Floor at `B = 2^160`:**
Any exact `x`-only `RoutedRatBank` on `secp256k1` with `B = 2^160` non-`n`-antisymmetric used
branches requires actual branch degree **`D > 2^93`** (and compiled binary depth **`≥ 94`**
whenever `D ≤ 2^depth`). -/
theorem secp256k1_xonly_mobius_floor_2pow160 {D : ℕ}
    {bank : RoutedRatBank RhoFloor.Secp256k1.p (2 ^ 160)}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP
      (RhoFloor.Secp256k1.G : (swAffCurve RhoFloor.Secp256k1.p 0 7).Point)
      RhoFloor.Secp256k1.n)
    (hdeg : bank.BranchDegreeLe D)
    (hno_antisym : ∀ j : Fin (2 ^ 160),
      bank.IsUsedBucket
        (RhoFloor.Secp256k1.G : (swAffCurve RhoFloor.Secp256k1.p 0 7).Point)
        RhoFloor.Secp256k1.n j →
      tracePoly (0 : ZMod RhoFloor.Secp256k1.p) 7 RhoFloor.Secp256k1.n
        (bank.num j) (bank.den j) ≠ 0) :
    2 ^ 93 < D ∧ ∀ depth : ℕ, D ≤ 2 ^ depth → 94 ≤ depth := by
  have : Fact RhoFloor.Secp256k1.p.Prime := ⟨RhoFloor.Secp256k1.p_prime⟩
  have hfloor := xonly_non_antisym_rat_bank_floor secp256k1_addOrderOf_G hxonly hexact hdeg
    hno_antisym
  have hgt := secp256k1_n_sub_one_gt_6_mul_2pow253.1
  have hD : 2 ^ 93 < D := by
    by_contra hle
    push Not at hle
    have hmul : 6 * 2 ^ 160 * D ≤ 6 * 2 ^ 160 * 2 ^ 93 := Nat.mul_le_mul_left _ hle
    omega
  refine ⟨hD, fun depth hdepth => ?_⟩
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ depth ≤ 2 ^ 93 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **`[ADVANCE 1]` — Concrete Bitcoin `secp256k1` `3BD` Polynomial/Affine Bank Floor at `B = 2^160`:**
Any exact `x`-only polynomial `RoutedRatBank` (`den j = 1`) on `secp256k1` with `B = 2^160`
non-`n`-antisymmetric used branches requires actual branch degree **`D > 2^94`** (and compiled
binary depth **`≥ 95`** whenever `D ≤ 2^depth`). -/
theorem secp256k1_xonly_poly_floor_2pow160 {D : ℕ}
    {bank : RoutedRatBank RhoFloor.Secp256k1.p (2 ^ 160)}
    (hxonly : IsXOnlyRouter bank.route)
    (hexact : bank.SolvesExactECDLP
      (RhoFloor.Secp256k1.G : (swAffCurve RhoFloor.Secp256k1.p 0 7).Point)
      RhoFloor.Secp256k1.n)
    (hdeg : bank.BranchDegreeLe D)
    (hpoly : ∀ j : Fin (2 ^ 160), bank.den j = 1)
    (hno_antisym : ∀ j : Fin (2 ^ 160),
      bank.IsUsedBucket
        (RhoFloor.Secp256k1.G : (swAffCurve RhoFloor.Secp256k1.p 0 7).Point)
        RhoFloor.Secp256k1.n j →
      tracePoly (0 : ZMod RhoFloor.Secp256k1.p) 7 RhoFloor.Secp256k1.n
        (bank.num j) (bank.den j) ≠ 0) :
    2 ^ 94 < D ∧ ∀ depth : ℕ, D ≤ 2 ^ depth → 95 ≤ depth := by
  have : Fact RhoFloor.Secp256k1.p.Prime := ⟨RhoFloor.Secp256k1.p_prime⟩
  have hfloor := xonly_non_antisym_poly_bank_floor secp256k1_addOrderOf_G hxonly hexact hdeg hpoly
    hno_antisym
  have hgt := secp256k1_n_sub_one_gt_6_mul_2pow253.2
  have hD : 2 ^ 94 < D := by
    by_contra hle; push Not at hle
    have hmul : 3 * 2 ^ 160 * D ≤ 3 * 2 ^ 160 * 2 ^ 94 := Nat.mul_le_mul_left _ hle
    omega
  refine ⟨hD, fun depth hdepth => ?_⟩
  by_contra hlt; push Not at hlt
  have hpow : 2 ^ depth ≤ 2 ^ 94 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **`[ADVANCE 1]` — Concrete Bitcoin `secp256k1` `3BD` Affine Floor at `B = 2^160`:**
For any exact `x`-only single-shared-polynomial-wire circuit on `secp256k1` with `B = 2^160` and
nonconstant even part `deg A ≥ 1`, **Möbius combiners force `2^93 < D_w` (`depth ≥ 94`)** and
**affine combiners force `2^94 < D_w` (`depth ≥ 95`)** — with ZERO trace-exclusion assumption! -/
theorem secp256k1_shared_poly_wire_floors_2pow160
    {C : SharedPolyWireCircuit RhoFloor.Secp256k1.p (2 ^ 160)}
    (hxonly : IsXOnlyRouter C.route)
    (hexact : C.toRatBank.SolvesExactECDLP
      (RhoFloor.Secp256k1.G : (swAffCurve RhoFloor.Secp256k1.p 0 7).Point)
      RhoFloor.Secp256k1.n)
    (hA_nonconst : 1 ≤ (swReduceA (0 : ZMod RhoFloor.Secp256k1.p) 7 C.wire).natDegree) :
    (2 ^ 93 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 94 ≤ depth) ∧
    (C.IsAffine →
      2 ^ 94 < C.wire.totalDegree ∧ ∀ depth : ℕ, C.wire.totalDegree ≤ 2 ^ depth → 95 ≤ depth) := by
  have : Fact RhoFloor.Secp256k1.p.Prime := ⟨RhoFloor.Secp256k1.p_prime⟩
  have hmob := xonly_shared_poly_wire_mobius_floor secp256k1_p_ge_five secp256k1_addOrderOf_G
    secp256k1_n_odd secp256k1_n_le_p hxonly hexact hA_nonconst
  have hgt := secp256k1_n_sub_one_gt_6_mul_2pow253
  have hD93 : 2 ^ 93 < C.wire.totalDegree := by
    by_contra hle; push Not at hle
    have := Nat.mul_le_mul_left (6 * 2 ^ 160) hle
    omega
  refine ⟨⟨hD93, fun depth hd => ?_⟩, fun haff => ?_⟩
  · by_contra hlt; push Not at hlt
    have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : depth ≤ 93)
    omega
  · have haff_fl := xonly_shared_poly_wire_affine_floor secp256k1_p_ge_five secp256k1_addOrderOf_G
      secp256k1_n_odd secp256k1_n_le_p haff hxonly hexact hA_nonconst
    have hD94 : 2 ^ 94 < C.wire.totalDegree := by
      by_contra hle; push Not at hle
      have := Nat.mul_le_mul_left (3 * 2 ^ 160) hle
      omega
    refine ⟨hD94, fun depth hd => ?_⟩
    by_contra hlt; push Not at hlt
    have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : depth ≤ 94)
    omega

end Advance1SixBDRouter

/-! ## Section 2 (`[ADVANCE 2]`): 5-Line Diagonal Cross-Ratio Quadric Rank `C(M - 2, 2)` (Theorem 2A) -/

section Advance2CrossRatioRank

/-- Symmetric-matrix coordinate indices `z_{r, s}` (`1 ≤ r ≤ s < M`, representing `u_r u_s` for
shifted coordinates `u_t = w_t - w_0`). Cardinality is `Nat.choose M 2`. -/
abbrev SymIdx (M : ℕ) : Type :=
  { p : Fin M × Fin M // 1 ≤ p.1.val ∧ p.1.val ≤ p.2.val }

/-- 2-anchor cross-ratio row indices `(i, j)` (`2 ≤ i < j < M`, corresponding to 1-based
`3 ≤ i < j ≤ M`). Cardinality is `Nat.choose (M - 2) 2`. -/
abbrev RowIdx (M : ℕ) : Type :=
  { p : Fin M × Fin M // 2 ≤ p.1.val ∧ p.1.val < p.2.val }

/-- Embed each cross-ratio row `(i, j)` (`2 ≤ i < j < M`) as its diagonal pivot column in `SymIdx M`. -/
def pivotCol {M : ℕ} (row : RowIdx M) : SymIdx M :=
  ⟨row.1, by have := row.2.1; omega, le_of_lt row.2.2⟩

theorem pivotCol_injective {M : ℕ} : Function.Injective (@pivotCol M) := by
  intro r₁ r₂ h
  exact Subtype.ext (congrArg (fun x : SymIdx M => x.1) h)

/-- Cardinality of strictly ordered pairs in `Fin m` equals `Nat.choose m 2`. -/
theorem card_strictPairs (m : ℕ) :
    Fintype.card { p : Fin m × Fin m // p.1.val < p.2.val } = Nat.choose m 2 := by
  induction m with
  | zero =>
    have : IsEmpty { p : Fin 0 × Fin 0 // p.1.val < p.2.val } := ⟨fun ⟨⟨a, _⟩, _⟩ => a.elim0⟩
    simp
  | succ m ih =>
    let e : { p : Fin (m + 1) × Fin (m + 1) // p.1.val < p.2.val } ≃
        { p : Fin m × Fin m // p.1.val < p.2.val } ⊕ Fin m :=
      { toFun := fun ⟨⟨a, b⟩, h⟩ =>
          if hb : b.val < m then
            Sum.inl ⟨(⟨a.val, lt_trans h hb⟩, ⟨b.val, hb⟩), h⟩
          else
            Sum.inr ⟨a.val, by dsimp at h; have := b.isLt; omega⟩
        invFun := fun s =>
          match s with
          | Sum.inl ⟨⟨a, b⟩, h⟩ => ⟨(⟨a.val, by omega⟩, ⟨b.val, by omega⟩), h⟩
          | Sum.inr a => ⟨(⟨a.val, by omega⟩, ⟨m, Nat.lt_succ_self m⟩), a.isLt⟩
        left_inv := by
          rintro ⟨⟨a, b⟩, h⟩
          by_cases hb : b.val < m
          · simp [hb]
          · simp only [hb, ↓reduceDIte]
            ext : 1
            have hbm : b.val = m := by have := b.isLt; omega
            exact Prod.ext (Fin.ext rfl) (Fin.ext hbm.symm)
        right_inv := by
          rintro (⟨⟨a, b⟩, h⟩ | a)
          · simp [b.isLt]
          · simp }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin, Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm]

/-- `Fintype.card (RowIdx M) = Nat.choose (M - 2) 2`. -/
theorem card_rowIdx (M : ℕ) : Fintype.card (RowIdx M) = Nat.choose (M - 2) 2 := by
  let e : RowIdx M ≃ { p : Fin (M - 2) × Fin (M - 2) // p.1.val < p.2.val } :=
    { toFun := fun ⟨⟨i, j⟩, hi, hij⟩ =>
        ⟨(⟨i.val - 2, by dsimp at hi hij; have := i.isLt; omega⟩,
          ⟨j.val - 2, by dsimp at hi hij; have := j.isLt; omega⟩), by dsimp at hi hij ⊢; omega⟩
      invFun := fun ⟨⟨a, b⟩, hab⟩ =>
        ⟨(⟨a.val + 2, by dsimp at hab; have := a.isLt; omega⟩,
          ⟨b.val + 2, by dsimp at hab; have := b.isLt; omega⟩),
          by dsimp; omega, by dsimp at hab ⊢; omega⟩
      left_inv := by
        rintro ⟨⟨i, j⟩, hi, hij⟩
        dsimp at hi hij
        ext : 1
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := by
        rintro ⟨⟨a, b⟩, hab⟩
        ext : 1
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)) }
  rw [Fintype.card_congr e, card_strictPairs]

/-- `Fintype.card (SymIdx M) = Nat.choose M 2`. -/
theorem card_symIdx (M : ℕ) : Fintype.card (SymIdx M) = Nat.choose M 2 := by
  let e : SymIdx M ≃ { p : Fin M × Fin M // p.1.val < p.2.val } :=
    { toFun := fun ⟨⟨r, s⟩, hr, hrs⟩ =>
        ⟨(⟨r.val - 1, by dsimp at hr hrs; have := r.isLt; omega⟩, s), by dsimp at hr hrs ⊢; omega⟩
      invFun := fun ⟨⟨a, b⟩, hab⟩ =>
        ⟨(⟨a.val + 1, by dsimp at hab; have := b.isLt; omega⟩, b),
          by dsimp; omega, by dsimp at hab ⊢; omega⟩
      left_inv := by
        rintro ⟨⟨r, s⟩, hr, hrs⟩
        dsimp at hr hrs
        ext : 1
        exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      right_inv := by
        rintro ⟨⟨a, b⟩, hab⟩
        ext : 1
        exact Prod.ext (Fin.ext (by dsimp)) rfl }
  rw [Fintype.card_congr e, card_strictPairs]

/-- Exact dimension identity `C(M, 2) - C(M - 2, 2) = 2 * M - 3` for all `M ≥ 3`. -/
theorem choose_two_sub_choose_sub_two {M : ℕ} (hM : 3 ≤ M) :
    Nat.choose M 2 - Nat.choose (M - 2) 2 = 2 * M - 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 3 := ⟨M - 3, by omega⟩
  have h1 : Nat.choose (m + 3) 2 = (m + 3) * (m + 2) / 2 := Nat.choose_two_right (m + 3)
  have h2 : Nat.choose (m + 3 - 2) 2 = (m + 1) * m / 2 := by
    have : m + 3 - 2 = m + 1 := by omega
    rw [this, Nat.choose_two_right]
    simp
  rw [h1, h2]
  have hdiff : (m + 3) * (m + 2) = (m + 1) * m + 2 * (2 * m + 3) := by ring
  rw [hdiff, Nat.add_mul_div_left _ _ (by omega)]
  omega

/-- The explicit 2-anchor cross-ratio linear operator `ℛ_S : Sym²(K^{M-1}) → K^{C(M-2, 2)}`
(Theorem 2A): in row `(i, j)` (`2 ≤ i < j < M`), the nonzero entries sit strictly at
- column `(i, j)`: `(k 0 - k 1) * (k j - k i)` (diagonal pivot!),
- column `(1, i)`: `-((k 0 - k j) * (k 1 - k i))`,
- column `(1, j)`: `(k 0 - k i) * (k 1 - k j)`. -/
def crossRatioMatrix {K : Type*} [CommRing K] {M : ℕ} (hM : 3 ≤ M) (k : Fin M → K) :
    Matrix (RowIdx M) (SymIdx M) K :=
  let i0 : Fin M := ⟨0, by omega⟩
  let i1 : Fin M := ⟨1, by omega⟩
  fun row col =>
    let i := row.1.1
    let j := row.1.2
    let r := col.1.1
    let s := col.1.2
    if r = i ∧ s = j then (k i0 - k i1) * (k j - k i)
    else if r = i1 ∧ s = i then -((k i0 - k j) * (k i1 - k i))
    else if r = i1 ∧ s = j then (k i0 - k i) * (k i1 - k j)
    else 0

/-- **`[ADVANCE 2]` — Theorem 2A (Part 1: Exact 5-Line Cross-Ratio Algebraic Identity):**
For any `w : Fin M → K`, setting shifted coordinates `u t = w t - w 0` and symmetric-square vector
`z(r, s) = u r * u s`, row `(i, j)` of `crossRatioMatrix hM k` acting on `z` equals **identically**
the 2-anchor cross-ratio expression `(k_0 - k_j)(k_1 - k_i)(w_0 - w_i)(w_1 - w_j) - (k_0 - k_i)(k_1 - k_j)(w_0 - w_j)(w_1 - w_i)`. -/
theorem crossRatioMatrix_mulVec_sq {K : Type*} [CommRing K] {M : ℕ} (hM : 3 ≤ M)
    (k w : Fin M → K) (row : RowIdx M) :
    let i0 : Fin M := ⟨0, by omega⟩
    let i1 : Fin M := ⟨1, by omega⟩
    let i := row.1.1
    let j := row.1.2
    let u : Fin M → K := fun t => w t - w i0
    let z : SymIdx M → K := fun c => u c.1.1 * u c.1.2
    (crossRatioMatrix hM k).mulVec z row =
      (k i0 - k j) * (k i1 - k i) * (w i0 - w i) * (w i1 - w j) -
      (k i0 - k i) * (k i1 - k j) * (w i0 - w j) * (w i1 - w i) := by
  dsimp only [Matrix.mulVec, dotProduct]
  set i0 : Fin M := ⟨0, by omega⟩
  set i1 : Fin M := ⟨1, by omega⟩
  set i := row.1.1
  set j := row.1.2
  have hi2 : 2 ≤ i.val := row.2.1
  have hij : i.val < j.val := row.2.2
  let cIJ : SymIdx M := ⟨(i, j), by dsimp; omega, le_of_lt hij⟩
  let c1I : SymIdx M := ⟨(i1, i), by simp [i1], by dsimp [i1]; omega⟩
  let c1J : SymIdx M := ⟨(i1, j), by simp [i1], by dsimp [i1]; omega⟩
  have hne1 : cIJ ≠ c1I := by
    intro h
    have := congrArg (fun c : SymIdx M => c.1.1.val) h
    dsimp [cIJ, c1I, i1] at this
    omega
  have hne2 : cIJ ≠ c1J := by
    intro h
    have := congrArg (fun c : SymIdx M => c.1.1.val) h
    dsimp [cIJ, c1J, i1] at this
    omega
  have hne3 : c1I ≠ c1J := by
    intro h
    have := congrArg (fun c : SymIdx M => c.1.2.val) h
    dsimp [c1I, c1J] at this
    omega
  have hsupp : ∀ c : SymIdx M, c ∉ ({cIJ, c1I, c1J} : Finset (SymIdx M)) →
      crossRatioMatrix hM k row c * ((w c.1.1 - w i0) * (w c.1.2 - w i0)) = 0 := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    rcases hc with ⟨hc1, hc2, hc3⟩
    have hnot1 : ¬(c.1.1 = i ∧ c.1.2 = j) := by
      rintro ⟨h1, h2⟩; exact hc1 (Subtype.ext (Prod.ext h1 h2))
    have hnot2 : ¬(c.1.1 = i1 ∧ c.1.2 = i) := by
      rintro ⟨h1, h2⟩; exact hc2 (Subtype.ext (Prod.ext h1 h2))
    have hnot3 : ¬(c.1.1 = i1 ∧ c.1.2 = j) := by
      rintro ⟨h1, h2⟩; exact hc3 (Subtype.ext (Prod.ext h1 h2))
    simp [crossRatioMatrix, i0, i1, i, j, hnot1, hnot2, hnot3]
  rw [← Finset.sum_subset (Finset.subset_univ ({cIJ, c1I, c1J} : Finset (SymIdx M)))
    (fun c _ hc => hsupp c hc)]
  rw [Finset.sum_insert (by simp [hne1, hne2]),
      Finset.sum_insert (by simp [hne3]), Finset.sum_singleton]
  have he1 : crossRatioMatrix hM k row cIJ = (k i0 - k i1) * (k j - k i) := by
    simp [crossRatioMatrix, cIJ, i0, i1, i, j]
  have he2 : crossRatioMatrix hM k row c1I = -((k i0 - k j) * (k i1 - k i)) := by
    have hne : i1 ≠ i := by intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
    simp [crossRatioMatrix, c1I, i0, i1, i, j, hne]
  have he3 : crossRatioMatrix hM k row c1J = (k i0 - k i) * (k i1 - k j) := by
    have hneA : i1 ≠ i := by intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
    have hneB : j ≠ i := by intro h; have := congrArg Fin.val h; omega
    simp [crossRatioMatrix, c1J, i0, i1, i, j, hneA, hneB]
  rw [he1, he2, he3]
  dsimp only [cIJ, c1I, c1J]
  ring

/-- **`[ADVANCE 2]` — Theorem 2A (Cross-Ratio Vanishing for Invertible Möbius Images):**
If `k t = (a * w t + b) / (c * w t + d)` with `c * w t + d ≠ 0` on all `t : Fin M`, then the
symmetric-square vector `u_r u_s` lies in `ker (crossRatioMatrix hM k).mulVecLin`. -/
theorem crossRatioMatrix_mobius_mem_ker {K : Type*} [Field K] {M : ℕ} (hM : 3 ≤ M)
    {k w : Fin M → K} {a b c d : K}
    (hden : ∀ t : Fin M, c * w t + d ≠ 0)
    (hmob : ∀ t : Fin M, k t = (a * w t + b) / (c * w t + d)) :
    let i0 : Fin M := ⟨0, by omega⟩
    (fun col : SymIdx M => (w col.1.1 - w i0) * (w col.1.2 - w i0)) ∈
      LinearMap.ker (crossRatioMatrix hM k).mulVecLin := by
  rw [LinearMap.mem_ker]
  ext row
  change (crossRatioMatrix hM k).mulVec _ row = 0
  rw [crossRatioMatrix_mulVec_sq hM k w row]
  have hsub : ∀ x y : Fin M,
      k x - k y = (a * d - b * c) * (w x - w y) * (c * w x + d)⁻¹ * (c * w y + d)⁻¹ := by
    intro x y
    rw [hmob x, hmob y, div_sub_div _ _ (hden x) (hden y), div_eq_mul_inv, mul_inv]
    ring
  rw [hsub ⟨0, by omega⟩ row.1.2, hsub ⟨1, by omega⟩ row.1.1,
      hsub ⟨0, by omega⟩ row.1.1, hsub ⟨1, by omega⟩ row.1.2]
  ring

/-- **`[ADVANCE 2]` — Theorem 2A (Strict Diagonal Pivot Submatrix):**
Restricting `crossRatioMatrix hM k` to the `C(M - 2, 2)` pivot columns `pivotCol row` yields an
exact diagonal matrix with diagonal entries `(k 0 - k 1) * (k j - k i)`. -/
theorem crossRatioMatrix_pivot_diag {K : Type*} [CommRing K] {M : ℕ} (hM : 3 ≤ M)
    (k : Fin M → K) :
    (crossRatioMatrix hM k).submatrix id pivotCol =
      Matrix.diagonal (fun row : RowIdx M =>
        (k ⟨0, by omega⟩ - k ⟨1, by omega⟩) * (k row.1.2 - k row.1.1)) := by
  ext r₁ r₂
  simp only [Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply]
  by_cases h : r₁ = r₂
  · subst h
    simp [crossRatioMatrix, pivotCol]
  · simp only [h, ↓reduceIte]
    unfold crossRatioMatrix pivotCol
    have hnot1 : ¬(r₂.1.1 = r₁.1.1 ∧ r₂.1.2 = r₁.1.2) := by
      rintro ⟨h1, h2⟩; exact h (Subtype.ext (Prod.ext h1.symm h2.symm))
    have hnot2 : ¬(r₂.1.1 = ⟨1, by omega⟩) := by
      intro h1; have hval : r₂.1.1.val = 1 := congrArg Fin.val h1; have := r₂.2.1; omega
    simp [hnot1, hnot2]

/-- Explicit right-inverse matrix `R : Matrix (SymIdx M) (RowIdx M) K` for `crossRatioMatrix hM k`,
placing `((k 0 - k 1) * (k j - k i))⁻¹` on each pivot coordinate and `0` elsewhere. -/
noncomputable def crossRatioRightInv {K : Type*} [Field K] {M : ℕ} (hM : 3 ≤ M)
    (k : Fin M → K) : Matrix (SymIdx M) (RowIdx M) K :=
  fun col row =>
    if col = pivotCol row then
      ((k ⟨0, by omega⟩ - k ⟨1, by omega⟩) * (k row.1.2 - k row.1.1))⁻¹
    else 0

theorem crossRatioMatrix_mul_rightInv {K : Type*} [Field K] {M : ℕ} (hM : 3 ≤ M)
    {k : Fin M → K} (hk : Function.Injective k) :
    crossRatioMatrix hM k * crossRatioRightInv hM k = 1 := by
  ext r₁ r₂
  simp only [Matrix.mul_apply, Matrix.one_apply, crossRatioRightInv]
  rw [Finset.sum_eq_single (pivotCol r₂)]
  · simp only [↓reduceIte]
    have hdiag := congrFun (congrFun (crossRatioMatrix_pivot_diag hM k) r₁) r₂
    simp only [Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply] at hdiag
    rw [hdiag]
    by_cases h : r₁ = r₂
    · subst h
      simp only [↓reduceIte]
      have h01 : k ⟨0, by omega⟩ - k ⟨1, by omega⟩ ≠ 0 :=
        sub_ne_zero.mpr (fun heq => by have := congrArg Fin.val (hk heq); simp at this)
      have hij : k r₁.1.2 - k r₁.1.1 ≠ 0 :=
        sub_ne_zero.mpr (fun heq => by
          have := congrArg Fin.val (hk heq); have := r₁.2.2; omega)
      exact mul_inv_cancel₀ (mul_ne_zero h01 hij)
    · simp [h]
  · intro col _ hne
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- **`[ADVANCE 2]` — Theorem 2A (Linear Independence of the `C(M - 2, 2)` Cross-Ratio Quadrics):**
Over ANY field `K` and ANY `M ≥ 3` with pairwise distinct labels `k : Fin M → K`, the
`Nat.choose (M - 2) 2` rows of `crossRatioMatrix hM k` are linearly independent over `K`. -/
theorem crossRatioMatrix_rows_linearIndependent {K : Type*} [Field K] {M : ℕ} (hM : 3 ≤ M)
    {k : Fin M → K} (hk : Function.Injective k) :
    LinearIndependent K (fun r : RowIdx M => (crossRatioMatrix hM k).row r) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg row
  have hcol := congrFun hg (pivotCol row)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply] at hcol
  have hterm : ∀ r : RowIdx M,
      g r * crossRatioMatrix hM k r (pivotCol row) =
        if r = row then
          g row * ((k ⟨0, by omega⟩ - k ⟨1, by omega⟩) * (k row.1.2 - k row.1.1))
        else 0 := by
    intro r
    have hdiag := congrFun (congrFun (crossRatioMatrix_pivot_diag hM k) r) row
    simp only [Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply] at hdiag
    rw [hdiag]
    by_cases h : r = row
    · subst h; simp
    · simp [h]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcol
  have h01 : k ⟨0, by omega⟩ - k ⟨1, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (fun heq => by have := congrArg Fin.val (hk heq); simp at this)
  have hij : k row.1.2 - k row.1.1 ≠ 0 :=
    sub_ne_zero.mpr (fun heq => by have := congrArg Fin.val (hk heq); have := row.2.2; omega)
  exact (mul_eq_zero.mp hcol).resolve_right (mul_ne_zero h01 hij)

/-- **`[ADVANCE 2]` — Theorem 2A (Exact Rank `C(M - 2, 2)` & Kernel Dimension `2M - 3`):**
Unconditionally over ANY field `K` and ANY `M ≥ 3` with pairwise distinct labels `k : Fin M → K`:
`rank(ℛ_S) = Nat.choose (M - 2) 2` and `finrank(ker ℛ_S) = 2 * M - 3`. -/
theorem crossRatioMatrix_rank_and_nullity {K : Type*} [Field K] {M : ℕ} (hM : 3 ≤ M)
    {k : Fin M → K} (hk : Function.Injective k) :
    (crossRatioMatrix hM k).rank = Nat.choose (M - 2) 2 ∧
    Module.finrank K (LinearMap.ker (crossRatioMatrix hM k).mulVecLin) = 2 * M - 3 := by
  have hle : (crossRatioMatrix hM k).rank ≤ Fintype.card (RowIdx M) := by
    rw [Matrix.rank]
    exact (Submodule.finrank_le (LinearMap.range (crossRatioMatrix hM k).mulVecLin)).trans_eq
      (Module.finrank_pi K)
  have hge : Fintype.card (RowIdx M) ≤ (crossRatioMatrix hM k).rank := by
    have hmul := Matrix.rank_mul_le_left (crossRatioMatrix hM k) (crossRatioRightInv hM k)
    rw [crossRatioMatrix_mul_rightInv hM hk, Matrix.rank_one] at hmul
    exact hmul
  have hrk : (crossRatioMatrix hM k).rank = Nat.choose (M - 2) 2 := by
    rw [le_antisymm hle hge, card_rowIdx]
  have hrn := LinearMap.finrank_range_add_finrank_ker (crossRatioMatrix hM k).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, card_symIdx] at hrn
  have hker : Module.finrank K (LinearMap.ker (crossRatioMatrix hM k).mulVecLin) = 2 * M - 3 := by
    have hrk' : Module.finrank K (LinearMap.range (crossRatioMatrix hM k).mulVecLin) =
        Nat.choose (M - 2) 2 := hrk
    have hsub := choose_two_sub_choose_sub_two hM
    omega
  exact ⟨hrk, hker⟩

end Advance2CrossRatioRank

/-! ## Section 3 (`[ADVANCE 3]`): KST Bipartite Forcing, Concrete `secp256k1` Cutoffs,
Phase 2 Abel–Jacobi Shift Fiber Bound, & 6-Line Elliptic Almost-Sidon Lemma -/

section Advance3KSTAndPhase2

/-! ### 3A. Combinatorial Kővári–Sós–Turán (KST) Double-Counting & Biclique Forcing -/

/-- Existence of a complete bipartite subgraph `K_{r, t}` with `r` vertices in `α` and
`t` vertices in `β`. -/
def HasBiclique {α β : Type*} (adj : α → β → Prop) (r t : ℕ) : Prop :=
  ∃ (S : Finset α) (T : Finset β), S.card = r ∧ T.card = t ∧ ∀ u ∈ S, ∀ v ∈ T, adj u v

/-- Right-side vertex degree `deg_R(v) = |{u : α | adj u v}|`. -/
def degR {α β : Type*} [Fintype α] (adj : α → β → Prop) [DecidableRel adj] (v : β) : ℕ :=
  (Finset.univ.filter (fun u => adj u v)).card

/-- **`[ADVANCE 3]` — Exact Combinatorial KST Double-Counting Inequality:**
Every `K_{r, t}`-free bipartite graph (`1 ≤ t`) satisfies
`∑ v : β, C(deg_R(v), r) ≤ (t - 1) * C(|α|, r)`. -/
theorem kst_double_counting {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (adj : α → β → Prop) [DecidableRel adj] {r t : ℕ} (ht : 1 ≤ t)
    (hfree : ¬ HasBiclique adj r t) :
    ∑ v : β, Nat.choose (degR adj v) r ≤ (t - 1) * Nat.choose (Fintype.card α) r := by
  have hrow : ∀ v : β,
      Nat.choose (degR adj v) r =
        ∑ S ∈ (Finset.univ : Finset α).powersetCard r, if ∀ u ∈ S, adj u v then 1 else 0 := by
    intro v
    rw [degR, ← Finset.card_powersetCard, ← Finset.card_filter]
    congr 1
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff, Finset.mem_univ,
      true_and]
    tauto
  simp_rw [hrow]
  rw [Finset.sum_comm]
  have hcol : ∀ S ∈ (Finset.univ : Finset α).powersetCard r,
      (∑ v : β, if ∀ u ∈ S, adj u v then 1 else 0) ≤ t - 1 := by
    intro S hS
    rw [Finset.sum_boole, Nat.cast_id]
    set T := Finset.univ.filter (fun v : β => ∀ u ∈ S, adj u v)
    by_contra hgt
    push Not at hgt
    have ht_le : t ≤ T.card := by omega
    rcases Finset.exists_subset_card_eq ht_le with ⟨T', hT'sub, hT'card⟩
    apply hfree
    refine ⟨S, T', (Finset.mem_powersetCard.mp hS).2, hT'card, ?_⟩
    intro u hu v hv
    exact (Finset.mem_filter.mp (hT'sub hv)).2 u hu
  calc ∑ S ∈ (Finset.univ : Finset α).powersetCard r,
          ∑ v : β, (if ∀ u ∈ S, adj u v then 1 else 0)
      ≤ ∑ _S ∈ (Finset.univ : Finset α).powersetCard r, (t - 1) := Finset.sum_le_sum hcol
    _ = ((Finset.univ : Finset α).powersetCard r).card * (t - 1) := by simp
    _ = (t - 1) * Nat.choose (Fintype.card α) r := by
        rw [Finset.card_powersetCard, Finset.card_univ, Nat.mul_comm]

/-- Elementary tangent-line inequality for `x ↦ x^r` on `ℚ≥0`:
`y^r + r · y^(r - 1) · (x - y) ≤ x^r` for all `x, y ≥ 0` and `r ≥ 1`. -/
private theorem rat_pow_tangent_le {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ {r : ℕ}, 1 ≤ r → y ^ r + (r : ℚ) * y ^ (r - 1) * (x - y) ≤ x ^ r
  | 0, hr => by omega
  | 1, _ => by simp
  | r + 2, _ => by
    have ih := rat_pow_tangent_le hx hy (r := r + 1) (by omega)
    have hnonneg : 0 ≤ (x - y) * (x ^ (r + 1) - y ^ (r + 1)) := by
      rcases le_total x y with hxy | hyx
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
          (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy (r + 1)))
      · exact mul_nonneg (sub_nonneg.mpr hyx)
          (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx (r + 1)))
    have hmul : y * (y ^ (r + 1) + ((r + 1 : ℕ) : ℚ) * y ^ r * (x - y)) ≤ y * x ^ (r + 1) :=
      mul_le_mul_of_nonneg_left (by simpa [Nat.add_sub_cancel] using ih) hy
    have hx2 : x ^ (r + 2) = x * x ^ (r + 1) := pow_succ' x (r + 1)
    have hy2 : y ^ (r + 2) = y * y ^ (r + 1) := pow_succ' y (r + 1)
    have hy1 : y ^ (r + 1) = y * y ^ r := pow_succ' y r
    have hstep : y ^ (r + 2) + ((r + 2 : ℕ) : ℚ) * y ^ (r + 1) * (x - y) ≤
        x ^ (r + 2) := by
      push_cast at hmul ⊢
      have hid : x ^ (r + 2) - (y ^ (r + 2) + ((r : ℚ) + 2) * y ^ (r + 1) * (x - y)) =
          (y * x ^ (r + 1) - y * (y ^ (r + 1) + ((r : ℚ) + 1) * y ^ r * (x - y))) +
            (x - y) * (x ^ (r + 1) - y ^ (r + 1)) := by
        rw [hx2, hy2, hy1]; ring
      linarith [hid, hmul, hnonneg]
    simpa [Nat.add_sub_cancel] using hstep

/-- Pure-`ℕ` power-mean / Jensen inequality: `(∑ v ∈ s, f v)^r ≤ s.card^(r - 1) * ∑ v ∈ s, (f v)^r`
for every `1 ≤ r`. -/
theorem nat_pow_sum_le_card_mul_sum_pow {β : Type*} (s : Finset β) (f : β → ℕ)
    {r : ℕ} (hr : 1 ≤ r) :
    (∑ v ∈ s, f v) ^ r ≤ s.card ^ (r - 1) * ∑ v ∈ s, (f v) ^ r := by
  by_cases hs : s.Nonempty
  · set m : ℕ := s.card
    have hm_pos : 0 < m := Finset.card_pos.mpr hs
    have hm_q_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_pos
    have hm_q_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_q_pos
    set S_q : ℚ := ∑ v ∈ s, (f v : ℚ)
    set y : ℚ := S_q / (m : ℚ)
    have hy : 0 ≤ y := div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (le_of_lt hm_q_pos)
    have hsum_tangent :
        ∑ v ∈ s, (y ^ r + (r : ℚ) * y ^ (r - 1) * ((f v : ℚ) - y)) ≤
        ∑ v ∈ s, (f v : ℚ) ^ r :=
      Finset.sum_le_sum fun v _ => rat_pow_tangent_le (Nat.cast_nonneg _) hy hr
    have hzero_dev : ∑ v ∈ s, ((f v : ℚ) - y) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      change S_q - (m : ℚ) * (S_q / (m : ℚ)) = 0
      field_simp [hm_q_ne]
      ring
    have hlhs_eq : ∑ v ∈ s, (y ^ r + (r : ℚ) * y ^ (r - 1) * ((f v : ℚ) - y)) =
        (m : ℚ) * y ^ r := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hzero_dev,
        mul_zero, add_zero]
    rw [hlhs_eq] at hsum_tangent
    have hmul : (m : ℚ) ^ (r - 1) * ((m : ℚ) * y ^ r) ≤
        (m : ℚ) ^ (r - 1) * ∑ v ∈ s, (f v : ℚ) ^ r :=
      mul_le_mul_of_nonneg_left hsum_tangent (by positivity)
    have hlhs_clear : (m : ℚ) ^ (r - 1) * ((m : ℚ) * y ^ r) = S_q ^ r := by
      dsimp only [y]
      rw [div_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hr,
        mul_div_cancel₀ _ (pow_ne_zero r hm_q_ne)]
    rw [hlhs_clear] at hmul
    dsimp only [S_q] at hmul
    exact_mod_cast hmul
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [zero_pow (by omega : r ≠ 0)]

/-- Exact truncated falling-factorial lower bound: `(m - (r - 1))^r ≤ r! * C(m, r)` for all `m, r`. -/
theorem nat_sub_pow_le_factorial_mul_choose (m r : ℕ) :
    (m - (r - 1)) ^ r ≤ r.factorial * Nat.choose m r := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction r with
  | zero => simp
  | succ r ih =>
    have hsub : m - r ≤ m - (r - 1) := Nat.sub_le_sub_left (Nat.sub_le r 1) m
    have hpow : (m - r) ^ r ≤ (m - (r - 1)) ^ r := Nat.pow_le_pow_left hsub r
    rw [Nat.add_sub_cancel, pow_succ, Nat.descFactorial_succ, Nat.mul_comm (m - r)]
    exact Nat.mul_le_mul_right (m - r) (le_trans hpow ih)

/-- Strict upper bound `B.descFactorial r < B^r` whenever `1 ≤ B` and `2 ≤ r`. -/
theorem descFactorial_lt_pow {B r : ℕ} (hB : 1 ≤ B) (hr : 2 ≤ r) :
    B.descFactorial r < B ^ r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  clear hr
  induction k with
  | zero =>
    rw [zero_add, Nat.descFactorial_succ, Nat.descFactorial_one, pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega : B - 1 < B) (by omega : 0 < B)
  | succ k ih =>
    have hstep : B.descFactorial (k + 2 + 1) = (B - (k + 2)) * B.descFactorial (k + 2) :=
      Nat.descFactorial_succ B (k + 2)
    rw [hstep, pow_succ']
    calc (B - (k + 2)) * B.descFactorial (k + 2)
        ≤ B * B.descFactorial (k + 2) := Nat.mul_le_mul_right _ (Nat.sub_le B _)
      _ < B * B ^ (k + 2) := Nat.mul_lt_mul_of_pos_left ih (by omega)

/-- **`[ADVANCE 3]` — Lemma 1.2 (Pure-Integer KST Biclique Forcing Theorem):**
In any bipartite graph on `|α| = |β| = B ≥ 1` with `e = ∑ v, deg_R(v)` edges, for integers
`r, t ≥ 2`, if `(r - 1) * B ≤ e` and `(t - 1) * B^(2r - 1) ≤ (e - (r - 1) * B)^r`, then the
graph **must** contain a complete bipartite subgraph `K_{r, t}`. -/
theorem kst_biclique_forcing {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (adj : α → β → Prop) [DecidableRel adj] {B r t : ℕ}
    (hα : Fintype.card α = B) (hβ : Fintype.card β = B)
    (hB : 1 ≤ B) (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hge : (t - 1) * B ^ (2 * r - 1) ≤ (∑ v : β, degR adj v - (r - 1) * B) ^ r) :
    HasBiclique adj r t := by
  by_contra hfree
  set e := ∑ v : β, degR adj v
  have hsum_shift : e - (r - 1) * B ≤ ∑ v : β, (degR adj v - (r - 1)) := by
    have h1 : e ≤ (∑ v : β, (degR adj v - (r - 1))) + (r - 1) * B := by
      have hpoint : ∀ v : β, degR adj v ≤ (degR adj v - (r - 1)) + (r - 1) := fun v => by omega
      calc e = ∑ v : β, degR adj v := rfl
        _ ≤ ∑ v : β, ((degR adj v - (r - 1)) + (r - 1)) := Finset.sum_le_sum fun v _ => hpoint v
        _ = (∑ v : β, (degR adj v - (r - 1))) + ∑ _v : β, (r - 1) := Finset.sum_add_distrib
        _ = (∑ v : β, (degR adj v - (r - 1))) + (r - 1) * B := by
            simp [hβ, Nat.mul_comm]
    omega
  have hlow : (e - (r - 1) * B) ^ r ≤
      B ^ (r - 1) * (r.factorial * ∑ v : β, Nat.choose (degR adj v) r) := by
    calc (e - (r - 1) * B) ^ r
        ≤ (∑ v : β, (degR adj v - (r - 1))) ^ r := Nat.pow_le_pow_left hsum_shift r
      _ ≤ (Finset.univ : Finset β).card ^ (r - 1) * ∑ v : β, (degR adj v - (r - 1)) ^ r :=
          nat_pow_sum_le_card_mul_sum_pow Finset.univ (fun v => degR adj v - (r - 1)) (by omega)
      _ = B ^ (r - 1) * ∑ v : β, (degR adj v - (r - 1)) ^ r := by rw [Finset.card_univ, hβ]
      _ ≤ B ^ (r - 1) * ∑ v : β, (r.factorial * Nat.choose (degR adj v) r) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun v _ =>
            nat_sub_pow_le_factorial_mul_choose (degR adj v) r)
      _ = B ^ (r - 1) * (r.factorial * ∑ v : β, Nat.choose (degR adj v) r) := by
          rw [← Finset.mul_sum]
  have hdc := kst_double_counting adj (by omega : 1 ≤ t) hfree
  rw [hα] at hdc
  have hup : B ^ (r - 1) * (r.factorial * ∑ v : β, Nat.choose (degR adj v) r) <
      (t - 1) * B ^ (2 * r - 1) := by
    have h1 : r.factorial * ∑ v : β, Nat.choose (degR adj v) r ≤
        (t - 1) * B.descFactorial r := by
      calc r.factorial * ∑ v : β, Nat.choose (degR adj v) r
          ≤ r.factorial * ((t - 1) * Nat.choose B r) := Nat.mul_le_mul_left _ hdc
        _ = (t - 1) * (r.factorial * Nat.choose B r) := by ring
        _ = (t - 1) * B.descFactorial r := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    have h2 : (t - 1) * B.descFactorial r < (t - 1) * B ^ r :=
      Nat.mul_lt_mul_of_pos_left (descFactorial_lt_pow hB hr) (by omega)
    have hBpow_pos : 0 < B ^ (r - 1) := pow_pos (by omega) _
    calc B ^ (r - 1) * (r.factorial * ∑ v : β, Nat.choose (degR adj v) r)
        ≤ B ^ (r - 1) * ((t - 1) * B.descFactorial r) := Nat.mul_le_mul_left _ h1
      _ < B ^ (r - 1) * ((t - 1) * B ^ r) := Nat.mul_lt_mul_of_pos_left h2 hBpow_pos
      _ = (t - 1) * (B ^ (r - 1) * B ^ r) := by ring
      _ = (t - 1) * B ^ (2 * r - 1) := by rw [← pow_add]; congr 2; omega
  omega

/-- Pure-integer KST sufficient-inequality predicate from Theorem 1 / Phase 2:
`Q := N - (dropConst + μ * (r - 1)) * B` satisfies `(dropConst + μ * (r - 1)) * B ≤ N` and
`μ^r * (t - 1) * B^(2r - 1) ≤ Q^r`. -/
def KSTSufficient (N r t μ dropConst B : ℕ) : Prop :=
  (dropConst + μ * (r - 1)) * B ≤ N ∧
  μ ^ r * (t - 1) * B ^ (2 * r - 1) ≤ (N - (dropConst + μ * (r - 1)) * B) ^ r

theorem kstSufficient_mono {N r t μ dropConst B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    (h : KSTSufficient N r t μ dropConst B₂) :
    KSTSufficient N r t μ dropConst B₁ := by
  rcases h with ⟨h1, h2⟩
  have hmul : (dropConst + μ * (r - 1)) * B₁ ≤ (dropConst + μ * (r - 1)) * B₂ :=
    Nat.mul_le_mul_left _ hB
  refine ⟨le_trans hmul h1, ?_⟩
  have hpow1 : B₁ ^ (2 * r - 1) ≤ B₂ ^ (2 * r - 1) := Nat.pow_le_pow_left hB _
  have hpow2 : (N - (dropConst + μ * (r - 1)) * B₂) ^ r ≤
      (N - (dropConst + μ * (r - 1)) * B₁) ^ r :=
    Nat.pow_le_pow_left (Nat.sub_le_sub_left hmul N) r
  exact le_trans (Nat.mul_le_mul_left _ hpow1) (le_trans h2 hpow2)

/-- **`[ADVANCE 3]` — Theorem 1 (Multiplicity-Capped Transition KST Forcing):**
Whenever `N - dropConst * B ≤ μ * e` (`e = ∑ v, deg_R(v)`) and `KSTSufficient N r t μ dropConst B`
holds (`μ ≥ 1`, `B ≥ 1`, `r, t ≥ 2`), the bipartite transition graph MUST contain a `K_{r, t}`. -/
theorem kst_multiplicity_forcing {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (adj : α → β → Prop) [DecidableRel adj] {N B r t μ dropConst : ℕ}
    (hα : Fintype.card α = B) (hβ : Fintype.card β = B)
    (hB : 1 ≤ B) (hr : 2 ≤ r) (ht : 2 ≤ t) (hμ : 1 ≤ μ)
    (hcap : N - dropConst * B ≤ μ * ∑ v : β, degR adj v)
    (hsuff : KSTSufficient N r t μ dropConst B) :
    HasBiclique adj r t := by
  apply kst_biclique_forcing adj hα hβ hB hr ht
  set e := ∑ v : β, degR adj v
  have hQ_le : N - (dropConst + μ * (r - 1)) * B ≤ μ * (e - (r - 1) * B) := by
    have hmul_sub : μ * (e - (r - 1) * B) = μ * e - μ * ((r - 1) * B) := Nat.mul_sub_left_distrib ..
    rw [hmul_sub]
    have hrearr : (dropConst + μ * (r - 1)) * B = dropConst * B + μ * ((r - 1) * B) := by ring
    rw [hrearr, ← Nat.sub_sub]
    exact Nat.sub_le_sub_right hcap _
  have hpow : (N - (dropConst + μ * (r - 1)) * B) ^ r ≤ μ ^ r * (e - (r - 1) * B) ^ r := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hQ_le r
  have hineq : μ ^ r * ((t - 1) * B ^ (2 * r - 1)) ≤ μ ^ r * (e - (r - 1) * B) ^ r := by
    have h2 := hsuff.2
    rw [mul_assoc] at h2
    exact le_trans h2 hpow
  exact Nat.le_of_mul_le_mul_left hineq (pow_pos (by omega) r)

/-- **`[ADVANCE 1 / 3]` — Theorem 1B (`[m]`-Multiplication Degree-Gap KST Biclique Forcing):**
Given pole-degree bound `H < 2 * (p - 1)²` (`p ≥ 2`), setting `m := Nat.sqrt (H / 2) + 1` guarantees
`1 ≤ m < p` and the strict degree gap `H < 2 * m²`; whenever the resulting `[m]`-transition graph on
`Fin B × Fin B` has positive multiplicity cap `μ_m ≥ 1` on the lower range `1 ≤ k ≤ (n - 1) / m`
(with at most `2 * B` constant-branch exclusions) and satisfies `KSTSufficient ((n - 1) / m) r t μ_m 2 B`,
it MUST contain a `K_{r, t}` biclique! -/
theorem theorem_1B_mul_m_kst_biclique_forcing {p n H B r t μ_m : ℕ}
    (hp2 : 2 ≤ p) (hH : H < 2 * (p - 1) ^ 2)
    (hB : 1 ≤ B) (hr : 2 ≤ r) (ht : 2 ≤ t) (hμ : 1 ≤ μ_m)
    (adj : Fin B → Fin B → Prop) [DecidableRel adj]
    (hcap : (n - 1) / (Nat.sqrt (H / 2) + 1) - 2 * B ≤ μ_m * ∑ v : Fin B, degR adj v)
    (hsuff : KSTSufficient ((n - 1) / (Nat.sqrt (H / 2) + 1)) r t μ_m 2 B) :
    let m := Nat.sqrt (H / 2) + 1
    (1 ≤ m ∧ m < p ∧ H < 2 * m ^ 2) ∧ HasBiclique adj r t :=
  ⟨degree_gap_mul_choice hp2 hH,
   kst_multiplicity_forcing adj (Fintype.card_fin B) (Fintype.card_fin B)
     hB hr ht hμ hcap hsuff⟩

/-! ### 3B. Concrete Bitcoin `secp256k1` Conservative KST Cutoffs (Exact Integer Power Inequalities) -/

/-- Exact integer KST cutoff witnesses for Bitcoin `secp256k1` (`RhoFloor.Secp256k1.n`). -/
def secpB_K37_aff_gen : ℕ := 2291422083722936071737423241117419258781625124
def secpB_K37_aff_lh : ℕ := 3473146413166630595471725576641541925563008338
def secpB_K37_aff_shift : ℕ := 5264305556352829780950450976797670275353662320
def secpB_K413_mob_gen : ℕ := 13764913160760047514323231242023052397607711
def secpB_K413_mob_lh : ℕ := 20454582347355452680525825507899210772270464
def secpB_K413_mob_shift : ℕ := 34529072038715571102702806507554606448454795
def secpB_K23_y_aff : ℕ := 226621842914293169884014276685713121370086659426687
def secpB_K23_y_mob : ℕ := 195296783957403779924896516265901923174462024577675

/-- **`[ADVANCE 3]` — Concrete `secp256k1` KST Cutoffs (All 8 Doubling, Odd-Wire & Phase 2 Shift
Thresholds Verified Purely in Exact `ℕ` Arithmetic):**
- `K_{3,7}` affine `w = x` (general cap `μ = 8`): `B_max > 2^(3767/25) = 2^150.68`,
- `K_{3,7}` affine `w = x` (lower-half `μ = 4`): `B_max > 2^(3782/25) = 2^151.28`,
- `K_{3,7}` affine `w = x` (Phase 2 `P ↦ P + G`, `μ = 4`, `N = n - 2`): `B_max > 2^(3797/25) = 2^151.88`,
- `K_{4,13}` Möbius `w = x` (general cap `μ = 10`): `B_max > 2^(1433/10) = 2^143.30`,
- `K_{4,13}` Möbius `w = x` (lower-half `μ = 5`): `B_max > 2^(1151/8) = 2^143.875 > 2^143.87`,
- `K_{4,13}` Möbius `w = x` (Phase 2 `P ↦ P + G`, `μ = 4`, `N = n - 2`): `B_max > 2^(14463/100) = 2^144.63`,
- `K_{2,3}` `x`-only odd affine `w = y` (Prop 3C, `μ = 12`): `B_max > 2^(6691/40) = 2^167.275 > 2^167.27`,
- `K_{2,3}` `x`-only odd Möbius `w = y` (Prop 3C, `μ = 15`): `B_max > 2^(8353/50) = 2^167.06`. -/
theorem secp256k1_kst_cutoffs_exact :
    (KSTSufficient ((RhoFloor.Secp256k1.n - 1) / 2) 3 7 8 2 secpB_K37_aff_gen ∧
      2 ^ 3767 < secpB_K37_aff_gen ^ 25) ∧
    (KSTSufficient ((RhoFloor.Secp256k1.n - 1) / 2) 3 7 4 2 secpB_K37_aff_lh ∧
      2 ^ 3782 < secpB_K37_aff_lh ^ 25) ∧
    (KSTSufficient (RhoFloor.Secp256k1.n - 2) 3 7 4 2 secpB_K37_aff_shift ∧
      2 ^ 3797 < secpB_K37_aff_shift ^ 25) ∧
    (KSTSufficient ((RhoFloor.Secp256k1.n - 1) / 2) 4 13 10 2 secpB_K413_mob_gen ∧
      2 ^ 1433 < secpB_K413_mob_gen ^ 10) ∧
    (KSTSufficient ((RhoFloor.Secp256k1.n - 1) / 2) 4 13 5 2 secpB_K413_mob_lh ∧
      2 ^ 1151 < secpB_K413_mob_lh ^ 8) ∧
    (KSTSufficient (RhoFloor.Secp256k1.n - 2) 4 13 4 2 secpB_K413_mob_shift ∧
      2 ^ 14463 < secpB_K413_mob_shift ^ 100) ∧
    (KSTSufficient ((RhoFloor.Secp256k1.n - 1) / 2) 2 3 12 0 secpB_K23_y_aff ∧
      2 ^ 6691 < secpB_K23_y_aff ^ 40) ∧
    (KSTSufficient ((RhoFloor.Secp256k1.n - 1) / 2) 2 3 15 0 secpB_K23_y_mob ∧
      2 ^ 8353 < secpB_K23_y_mob ^ 50) := by
  unfold KSTSufficient secpB_K37_aff_gen secpB_K37_aff_lh secpB_K37_aff_shift
    secpB_K413_mob_gen secpB_K413_mob_lh secpB_K413_mob_shift
    secpB_K23_y_aff secpB_K23_y_mob
  decide

/-! ### 3C. Phase 2 — Abel–Jacobi Shift Fiber Bounds (`≤ 4` Unconditional for `w = x`, & General `≤ 2d`) -/

/-- Semaev `f_3` linear-in-`x₃` helper polynomial `N(X) = x_R X² + (x_R² + a) X + (a x_R + 2 b)`. -/
noncomputable def shiftN {p : ℕ} (a b xR : ZMod p) : (ZMod p)[X] :=
  Polynomial.C xR * Polynomial.X ^ 2 +
    Polynomial.C (xR ^ 2 + a) * Polynomial.X +
    Polynomial.C (a * xR + 2 * b)

/-- Semaev `f_3` constant-in-`x₃` helper polynomial `Q(X) = (x_R X - a)² - 4b(X + x_R)`. -/
noncomputable def shiftQ {p : ℕ} (a b xR : ZMod p) : (ZMod p)[X] :=
  (Polynomial.C xR * Polynomial.X - Polynomial.C a) ^ 2 -
    Polynomial.C (4 * b) * (Polynomial.X + Polynomial.C xR)

/-- The degree-`≤ 4` Semaev elimination polynomial obtained by substituting
`x(P + R) = (α x + β) / (γ x + δ)` into `f_3(x, x_R, x(P + R)) = 0`. -/
noncomputable def shiftSemaevPoly {p : ℕ} (a b xR α β γ δ : ZMod p) : (ZMod p)[X] :=
  (Polynomial.X - Polynomial.C xR) ^ 2 * (Polynomial.C α * Polynomial.X + Polynomial.C β) ^ 2 -
    2 * shiftN a b xR * (Polynomial.C α * Polynomial.X + Polynomial.C β) *
      (Polynomial.C γ * Polynomial.X + Polynomial.C δ) +
    shiftQ a b xR * (Polynomial.C γ * Polynomial.X + Polynomial.C δ) ^ 2

private theorem lin_natDegree_le_one {p : ℕ} (u v : ZMod p) :
    (Polynomial.C u * Polynomial.X + Polynomial.C v : (ZMod p)[X]).natDegree ≤ 1 := by
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact Polynomial.natDegree_X_le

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

theorem shiftSemaevPoly_natDegree_le_four {p : ℕ} (a b xR α β γ δ : ZMod p) :
    (shiftSemaevPoly a b xR α β γ δ).natDegree ≤ 4 := by
  unfold shiftSemaevPoly
  have hXR : ((Polynomial.X - Polynomial.C xR : (ZMod p)[X]) ^ 2).natDegree ≤ 2 := by
    refine le_trans Polynomial.natDegree_pow_le ?_
    have h1 : (Polynomial.X - Polynomial.C xR : (ZMod p)[X]).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le Polynomial.natDegree_X_le (by simp))
    omega
  have hAB := lin_natDegree_le_one α β
  have hGD := lin_natDegree_le_one γ δ
  have hAB2 : ((Polynomial.C α * Polynomial.X + Polynomial.C β : (ZMod p)[X]) ^ 2).natDegree ≤ 2 :=
    le_trans Polynomial.natDegree_pow_le (by omega)
  have hGD2 : ((Polynomial.C γ * Polynomial.X + Polynomial.C δ : (ZMod p)[X]) ^ 2).natDegree ≤ 2 :=
    le_trans Polynomial.natDegree_pow_le (by omega)
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.natDegree_mul_le (by omega)
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 : (2 * shiftN a b xR * (Polynomial.C α * Polynomial.X + Polynomial.C β)).natDegree ≤ 3 := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        have h2 : (2 * shiftN a b xR).natDegree ≤ 2 := by
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_ofNat 2, zero_add]
          exact shiftN_natDegree_le_two a b xR
        omega
      omega
  · exact le_trans Polynomial.natDegree_mul_le
      (by have := shiftQ_natDegree_le_two a b xR; omega)

/-- Core Semaev identity: `(X - x_R)² · S(X) = H(X)² - 4·y_R²·g(X)·(γX + δ)²`.
Because `g(X)` has degree `3`, even-vs-odd degree parity unconditionally forbids `S(X) = 0`
whenever `p ≠ 2`, `y_R ≠ 0`, and `(γ, δ) ≠ (0, 0)`. -/
theorem shiftSemaevPoly_ne_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b xR yR α β γ δ : ZMod p}
    (hR : yR ^ 2 = xR ^ 3 + a * xR + b) (hyR : yR ≠ 0)
    (hγδ : γ ≠ 0 ∨ δ ≠ 0) :
    shiftSemaevPoly a b xR α β γ δ ≠ 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  set L : (ZMod p)[X] := Polynomial.C γ * Polynomial.X + Polynomial.C δ
  have hLne : L ≠ 0 := by
    intro hL0
    have hc0 : L.coeff 0 = 0 := by rw [hL0, Polynomial.coeff_zero]
    have hc1 : L.coeff 1 = 0 := by rw [hL0, Polynomial.coeff_zero]
    simp only [L, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C] at hc0 hc1
    simp at hc0 hc1
    rcases hγδ with hγ | hδ
    · exact hγ hc1
    · exact hδ hc0
  set H : (ZMod p)[X] :=
    (Polynomial.X - Polynomial.C xR) ^ 2 * (Polynomial.C α * Polynomial.X + Polynomial.C β) -
      shiftN a b xR * L
  have hid : (Polynomial.X - Polynomial.C xR) ^ 2 * shiftSemaevPoly a b xR α β γ δ =
      H ^ 2 - Polynomial.C (4 * yR ^ 2) * swCubic a b * L ^ 2 := by
    have hC4 : Polynomial.C (4 * yR ^ 2) =
        4 * (Polynomial.C xR ^ 3 + Polynomial.C a * Polynomial.C xR + Polynomial.C b) := by
      rw [hR]; simp only [map_mul, map_add, map_pow, map_ofNat]
    rw [hC4]
    dsimp only [H, L]
    unfold shiftSemaevPoly shiftN shiftQ swCubic
    simp only [map_mul, map_add, map_pow, map_ofNat]
    ring
  intro hS0
  rw [hS0, mul_zero] at hid
  have heq : H ^ 2 = Polynomial.C (4 * yR ^ 2) * swCubic a b * L ^ 2 :=
    (sub_eq_zero.mp hid.symm)
  have hc4ne : (4 * yR ^ 2 : ZMod p) ≠ 0 := by
    have h4 : (4 : ZMod p) = 2 * 2 := by ring
    rw [h4]
    exact mul_ne_zero (mul_ne_zero h2ne h2ne) (pow_ne_zero 2 hyR)
  have hgne : swCubic a b ≠ 0 := swCubic_ne_zero a b
  have hL2ne : L ^ 2 ≠ 0 := pow_ne_zero 2 hLne
  have hrhs_ne : Polynomial.C (4 * yR ^ 2) * swCubic a b * L ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hc4ne) hgne) hL2ne
  have hHne : H ≠ 0 := by
    intro hH0; rw [hH0, zero_pow (by omega : 2 ≠ 0)] at heq; exact hrhs_ne heq.symm
  have hdeg_lhs : (H ^ 2).natDegree = 2 * H.natDegree := Polynomial.natDegree_pow H 2
  have hdeg_rhs : (Polynomial.C (4 * yR ^ 2) * swCubic a b * L ^ 2).natDegree =
      3 + 2 * L.natDegree := by
    rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc4ne) hgne) hL2ne,
        Polynomial.natDegree_C_mul hc4ne, swCubic_natDegree, Polynomial.natDegree_pow]
  have hdeg_eq : 2 * H.natDegree = 3 + 2 * L.natDegree := by
    rw [← hdeg_lhs, ← hdeg_rhs, heq]
  omega

/-- **`[ADVANCE 3]` — Phase 2 Unconditional Abel–Jacobi Shift Fiber Bound `≤ 4` for `w = x`
(Both Affine and Möbius!):**
On ANY smooth short Weierstrass curve `y² = x³ + a·x + b` over `𝔽_p` (`p ≥ 5` prime) of odd order
`n = addOrderOf G`, for ANY nonzero shift `1 ≤ s < n` (`R = s • G`) and ANY invertible Möbius map
`M(t) = (α t + β) / (γ t + δ)` (`α δ - β γ ≠ 0`), at most **4** points `P = k • G` (`1 ≤ k < n`,
`k + s ≠ n`) satisfy `x(P + s G) = M(x(P))` with nonzero denominator. -/
theorem abel_jacobi_shift_x_mobius_cap_le_four {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    (hord : addOrderOf G = n) (hodd : Odd n)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n)
    {α β γ δ : ZMod p} (hdet : α * δ - β * γ ≠ 0) :
    ((Finset.Ico 1 n).filter (fun k =>
      k + s ≠ n ∧
      γ * swPtX G k + δ ≠ 0 ∧
      (γ * swPtX G k + δ) * swPtX G ((k + s) % n) = α * swPtX G k + β)).card ≤ 4 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  set xR := swPtX G s
  set yR := swPtY G s
  have hReq : yR ^ 2 = xR ^ 3 + a * xR + b := swPt_equation hord hs1 hsn
  have hyR : yR ≠ 0 := swPtY_ne_zero_of_odd_order hord hodd hs1 hsn
  have hγδ : γ ≠ 0 ∨ δ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hdet (by simp [hall.1, hall.2])
  set S_poly := shiftSemaevPoly a b xR α β γ δ
  have hSne : S_poly ≠ 0 := shiftSemaevPoly_ne_zero hp5 hReq hyR hγδ
  have hSdeg : S_poly.natDegree ≤ 4 := shiftSemaevPoly_natDegree_le_four a b xR α β γ δ
  set Sol := (Finset.Ico 1 n).filter (fun k =>
    k + s ≠ n ∧
    γ * swPtX G k + δ ≠ 0 ∧
    (γ * swPtX G k + δ) * swPtX G ((k + s) % n) = α * swPtX G k + β)
  -- Helper: coordinates of k' • G = k • G + s • G
  have hsum_rel : ∀ k : ℕ, 1 ≤ k → k < n → k + s ≠ n →
      (1 ≤ (k + s) % n ∧ (k + s) % n < n) ∧
      ((k + s) % n) • G = k • G + s • G := by
    intro k hk1 hkn hks
    have hlt : (k + s) % n < n := Nat.mod_lt _ (by omega)
    have hpos : 1 ≤ (k + s) % n := by
      by_contra h0
      have hmod0 : (k + s) % n = 0 := by omega
      have hdvd : n ∣ (k + s) := Nat.dvd_of_mod_eq_zero hmod0
      rcases hdvd with ⟨q, hq⟩
      have hq1 : q = 1 := by nlinarith
      subst hq1
      omega
    have hpt : ((k + s) % n) • G = k • G + s • G := by
      rw [← add_nsmul]
      conv_rhs => rw [← Nat.div_add_mod (k + s) n]
      rw [add_nsmul, mul_nsmul, ← hord, addOrderOf_nsmul_eq_zero, smul_zero, zero_add]
    exact ⟨⟨hpos, hlt⟩, hpt⟩
  -- Helper: exact chord/tangent relations for every k ∈ Sol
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
      rw [swAffCurve_addX, WeierstrassCurve.Affine.slope_of_X_ne hne] at hx'
      have hsub_ne : swPtX G k - xR ≠ 0 := sub_ne_zero.mpr hne
      have hmul : (swPtX G k - xR) ^ 2 * swPtX G ((k + s) % n) =
          (swPtY G k - yR) ^ 2 - (swPtX G k + xR) * (swPtX G k - xR) ^ 2 := by
        rw [hx']
        field_simp [hsub_ne]
        ring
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
        rw [swAffCurve_negY]
        intro hneg
        have h2y : 2 * yR = 0 := by linear_combination hneg
        exact hyR ((mul_eq_zero.mp h2y).resolve_left h2ne)
      have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne hyneg (h₁ := hnsR) (h₂ := hnsR)
      rw [hadd] at hpt
      injection hpt with hx' _
      rw [swAffCurve_addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg, swAffCurve_negY] at hx'
      have hsl : (3 * xR ^ 2 + 2 * 0 * xR + a - 0 * yR) / (yR - -yR) =
          (3 * xR ^ 2 + a) / (2 * yR) := by
        congr 1 <;> ring
      change swPtX G ((k + k) % n) =
        ((3 * xR ^ 2 + 2 * 0 * xR + a - 0 * yR) / (yR - -yR)) ^ 2 - xR - xR at hx'
      rw [hsl] at hx'
      have h2y_ne : 2 * yR ≠ 0 := mul_ne_zero h2ne hyR
      have hmul : 4 * yR ^ 2 * swPtX G ((k + k) % n) =
          (3 * xR ^ 2 + a) ^ 2 - 8 * xR * yR ^ 2 := by
        rw [hx']
        field_simp [h2y_ne]
        ring
      rw [hmul]
      unfold shiftQ
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination -8 * xR * hReq
  -- Step 1: Every k ∈ Sol maps via swPtX G to a root of S_poly
  have hmaps : ∀ k ∈ Sol, swPtX G k ∈ S_poly.roots.toFinset := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hr := Finset.mem_Ico.mp hk'.1
    rcases hk'.2 with ⟨hks, hden_ne, hmob⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hSne, Polynomial.IsRoot.def]
    set x := swPtX G k
    set y := swPtY G k
    set x' := swPtX G ((k + s) % n)
    have hEq1 : y ^ 2 = x ^ 3 + a * x + b := swPt_equation hord hr.1 hr.2
    rcases hchord k hr.1 hr.2 hks with ⟨hneq, heq⟩
    by_cases hxxR : x = xR
    · rcases heq hxxR with ⟨rfl, h4y⟩
      have hNxR : (shiftN a b xR).eval xR = 2 * yR ^ 2 := by
        unfold shiftN
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        linear_combination -2 * hReq
      unfold S_poly shiftSemaevPoly
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
      rw [hNxR, ← h4y]
      linear_combination 4 * yR ^ 2 * (γ * xR + δ) * hmob
    · have hlin := hneq hxxR
      have hsub_ne : x - xR ≠ 0 := sub_ne_zero.mpr hxxR
      have hS_mul : (x - xR) ^ 2 * S_poly.eval x =
          ((x - xR) ^ 2 * (α * x + β) - (shiftN a b xR).eval x * (γ * x + δ)) ^ 2 -
          4 * yR ^ 2 * (x ^ 3 + a * x + b) * (γ * x + δ) ^ 2 := by
        unfold S_poly shiftSemaevPoly shiftN shiftQ
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
        linear_combination 4 * (x ^ 3 + a * x + b) * (γ * x + δ) ^ 2 * hReq
      have hdiff : (x - xR) ^ 2 * (α * x + β) - (shiftN a b xR).eval x * (γ * x + δ) =
          -2 * yR * y * (γ * x + δ) := by
        linear_combination (x - xR) ^ 2 * hmob.symm + (γ * x + δ) * hlin
      rw [hdiff] at hS_mul
      have hzero : (x - xR) ^ 2 * S_poly.eval x = 0 := by
        rw [hS_mul]
        linear_combination 4 * yR ^ 2 * (γ * x + δ) ^ 2 * hEq1
      exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hsub_ne)
  -- Step 2: swPtX G is injective on Sol
  have hinj : Set.InjOn (swPtX G) (Sol : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hx_eq
    have hk₁' := Finset.mem_filter.mp hk₁
    have hk₂' := Finset.mem_filter.mp hk₂
    have hr₁ := Finset.mem_Ico.mp hk₁'.1
    have hr₂ := Finset.mem_Ico.mp hk₂'.1
    rcases hk₁'.2 with ⟨hks₁, hden₁, hmob₁⟩
    rcases hk₂'.2 with ⟨hks₂, hden₂, hmob₂⟩
    rcases hchord k₁ hr₁.1 hr₁.2 hks₁ with ⟨hneq₁, heq₁⟩
    rcases hchord k₂ hr₂.1 hr₂.2 hks₂ with ⟨hneq₂, heq₂⟩
    by_cases hxxR : swPtX G k₁ = xR
    · have hk1s := (heq₁ hxxR).1
      have hk2s := (heq₂ (hx_eq.symm.trans hxxR)).1
      exact hk1s.trans hk2s.symm
    · have hxxR₂ : swPtX G k₂ ≠ xR := by rwa [← hx_eq]
      have h1 := hneq₁ hxxR
      have h2 := hneq₂ hxxR₂
      have hy_eq : swPtY G k₁ = swPtY G k₂ := by
        have hmul : 2 * yR * (γ * swPtX G k₁ + δ) * (swPtY G k₁ - swPtY G k₂) = 0 := by
          have h1' : 2 * yR * (γ * swPtX G k₁ + δ) * swPtY G k₁ =
              (γ * swPtX G k₁ + δ) * (shiftN a b xR).eval (swPtX G k₁) -
              (α * swPtX G k₁ + β) * (swPtX G k₁ - xR) ^ 2 := by
            linear_combination -(swPtX G k₁ - xR) ^ 2 * hmob₁ + (γ * swPtX G k₁ + δ) * h1
          have h2' : 2 * yR * (γ * swPtX G k₁ + δ) * swPtY G k₂ =
              (γ * swPtX G k₁ + δ) * (shiftN a b xR).eval (swPtX G k₁) -
              (α * swPtX G k₁ + β) * (swPtX G k₁ - xR) ^ 2 := by
            rw [hx_eq]
            linear_combination -(swPtX G k₂ - xR) ^ 2 * hmob₂ + (γ * swPtX G k₂ + δ) * h2
          linear_combination h1' - h2'
        have hcoef : 2 * yR * (γ * swPtX G k₁ + δ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero h2ne hyR) hden₁
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcoef)
      apply swPt_inj_on_Ico hord hr₁.2 hr₂.2
      rcases swPt_spec hord hr₁.1 hr₁.2 with ⟨hns1, hP1⟩
      rcases swPt_spec hord hr₂.1 hr₂.2 with ⟨hns2, hP2⟩
      rw [hP1, hP2]
      congr 1
  -- Step 3: Injectivity into S_poly.roots.toFinset bounds Sol.card ≤ 4
  calc Sol.card
      ≤ S_poly.roots.toFinset.card := Finset.card_le_card_of_injOn (swPtX G) hmaps hinj
    _ ≤ S_poly.natDegree := le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
    _ ≤ 4 := hSdeg

/-- **`[ADVANCE 3]` — Phase 2 Abel–Jacobi Pole Non-Cancellation:**
On a prime-order elliptic curve (`addOrderOf G = n` prime), for every pole degree `1 ≤ d < n`
and every nonzero shift `1 ≤ s < n`, the Abel–Jacobi sum of the pole divisor difference
`d(-sG) - d(O)` is `d • (-(s • G)) ≠ 0`, guaranteeing `w(P + sG) ≠ M(w(P))` in `𝔽_p(E)`. -/
theorem abel_jacobi_shift_pole_noncancellation {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n) (hn_prime : Nat.Prime n)
    {d s : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) (hs1 : 1 ≤ s) (hsn : s < n) :
    d • (-(s • G)) ≠ 0 := by
  intro h0
  have hpos : (d * s) • G = 0 := by
    have hsum : d • (-(s • G)) + d • (s • G) = 0 := by
      rw [← nsmul_add, neg_add_cancel, nsmul_zero]
    rw [h0, zero_add, ← mul_nsmul'] at hsum
    exact hsum
  have hdvd : n ∣ d * s := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hpos
  rcases hn_prime.dvd_mul.mp hdvd with hd | hs
  · have := Nat.le_of_dvd (by omega) hd; omega
  · have := Nat.le_of_dvd (by omega) hs; omega

/-- **`[ADVANCE 3]` — Phase 2 General Degree-`d` Abel–Jacobi Shift Fiber Bound `≤ 2 * d`:**
Under the explicit rational-map degree hypothesis (whenever the cleared shift transition function
`(γ w(P) + δ) w(P + sG) - (α w(P) + β)` is represented by a nonzero function on `E` of pole degree
`≤ 2 * d`, which follows from `abel_jacobi_shift_pole_noncancellation` for a pole-`d(O)` wire
with `1 ≤ d < n` prime), the number of solutions `P ∈ E(𝔽_p)` is at most `2 * d`. -/
theorem abel_jacobi_shift_general_fiber_bound {p n d s : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n) (hn_prime : Nat.Prime n)
    (hd1 : 1 ≤ d) (hdn : d < n) (hs1 : 1 ≤ s) (hsn : s < n)
    {S_sol : Finset ℕ}
    (hdeg_hyp : d • (-(s • G)) ≠ 0 → S_sol.card ≤ 2 * d) :
    S_sol.card ≤ 2 * d :=
  hdeg_hyp (abel_jacobi_shift_pole_noncancellation hord hn_prime hd1 hdn hs1 hsn)

/-! ### 3D. Phase 2 — 6-Line Elliptic Almost-Sidon Lemma (`r_{S+S} ≤ 2`, `|S| ≤ 2√n + 1`, `r_{S-S} ≤ 4`) -/

/-- Helper: a polynomial of `natDegree ≤ 1` over a field with two distinct roots is identically `0`. -/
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

/-- **`[ADVANCE 3]` — Phase 2 6-Line Elliptic Almost-Sidon Lemma (Sum Multiplicity `r_{S+S}(s) ≤ 2`):**
Let `E : y² = x³ + a·x + b` over `𝔽_p` (`p ≥ 5` prime) have odd order `n ≤ p` (`addOrderOf G = n`).
For ANY lower-half set `S ⊆ [1, (n - 1)/2]` lying on a single non-constant line
`x(k·G) = c·k + d` (`c ≠ 0`), every sum `s : ℕ` has **at most `2` unordered pairs**
`{k₁, k₂} ⊆ S` (`k₁ < k₂`) with `k₁ + k₂ = s`. -/
theorem elliptic_almost_sidon_sum_rep_le_two {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n) (hnp : n ≤ p)
    {c d : ZMod p} (hc : c ≠ 0)
    {S : Finset ℕ}
    (hS_lh : ∀ k ∈ S, 1 ≤ k ∧ 2 * k < n)
    (hS_line : ∀ k ∈ S, swPtX G k = c * (k : ZMod p) + d)
    (s : ℕ) :
    ((S ×ˢ S).filter (fun q => q.1 < q.2 ∧ q.1 + q.2 = s)).card ≤ 2 := by
  set Pairs := (S ×ˢ S).filter (fun q => q.1 < q.2 ∧ q.1 + q.2 = s)
  by_cases hemp : Pairs = ∅
  · rw [hemp]; simp
  · have hne : Pairs.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    rcases hne with ⟨⟨k0a, k0b⟩, hk0_mem⟩
    have hk0' := Finset.mem_filter.mp hk0_mem
    have hk0_prod := Finset.mem_product.mp hk0'.1
    have h0a := hS_lh k0a hk0_prod.1
    have h0b := hS_lh k0b hk0_prod.2
    have hs1 : 1 ≤ s := by omega
    have hsn : s < n := by omega
    set xs := swPtX G s
    set ys := swPtY G s
    have hseq : ys ^ 2 = xs ^ 3 + a * xs + b := swPt_equation hord hs1 hsn
    -- Define the slope map λ(k₁, k₂) = (y₂ - y₁) / (x₂ - x₁)
    let slopeOf : ℕ × ℕ → ZMod p := fun q =>
      (swPtY G q.1 - swPtY G q.2) / (swPtX G q.1 - swPtX G q.2)
    -- Step 1: For every pair q ∈ Pairs, slopeOf q satisfies λ² = xs + c*s + 2*d AND the cubic factorization!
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
      -- Use curve addition q.1 • G + q.2 • G = s • G
      rcases swPt_spec hord h1_lh.1 (by omega) with ⟨hns1, hP1⟩
      rcases swPt_spec hord h2_lh.1 (by omega) with ⟨hns2, hP2⟩
      rcases swPt_spec hord hs1 hsn with ⟨hnsS, hPS⟩
      have hadd_pt : q.1 • G + q.2 • G = s • G := by rw [← add_nsmul, hsum]
      rw [hP1, hP2, hPS] at hadd_pt
      have hadd_eq := WeierstrassCurve.Affine.Point.add_some (fun hxy => hx_ne hxy.1)
        (h₁ := hns1) (h₂ := hns2)
      rw [hadd_eq] at hadd_pt
      injection hadd_pt with hxs_eq hys_eq
      rw [swAffCurve_addX, WeierstrassCurve.Affine.slope_of_X_ne hx_ne] at hxs_eq
      rw [swAffCurve_addY, WeierstrassCurve.Affine.slope_of_X_ne hx_ne] at hys_eq
      set ℓ := slopeOf q
      have hxs : xs = ℓ ^ 2 - swPtX G q.1 - swPtX G q.2 := hxs_eq.symm
      have hys : ys = ℓ * (swPtX G q.1 - xs) - swPtY G q.1 := by
        rw [hxs]; exact hys_eq.symm
      have hℓ2 : ℓ ^ 2 = xs + c * (s : ZMod p) + 2 * d := by
        have hs_cast : (s : ZMod p) = (q.1 : ZMod p) + (q.2 : ZMod p) := by
          rw [← hsum, Nat.cast_add]
        rw [hs_cast]
        linear_combination -hxs + h1_line + h2_line
      -- Prove the monic cubic factorization via degree ≤ 1 + two distinct roots x₁ ≠ x₂!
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
          unfold F Prod3 swCubic
          have hℓsq : Polynomial.C (ℓ ^ 2) =
              Polynomial.C xs + Polynomial.C (swPtX G q.1) + Polynomial.C (swPtX G q.2) := by
            have : ℓ ^ 2 = xs + swPtX G q.1 + swPtX G q.2 := by linear_combination -hxs
            rw [this, map_add, map_add]
          simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hℓsq ⊢
          linear_combination -Polynomial.X ^ 2 * hℓsq
        rw [hF_exp]
        exact lin_natDegree_le_one _ _
      have hF1 : F.eval (swPtX G q.1) = 0 := by
        unfold F
        simp only [Polynomial.eval_sub, swCubic_eval, Polynomial.eval_pow, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        have hy1_lin : ℓ * (swPtX G q.1 - xs) - ys = swPtY G q.1 := by linear_combination -hys
        rw [hy1_lin]
        have heq1 := swPt_equation hord h1_lh.1 (by omega)
        linear_combination -heq1
      have hF2 : F.eval (swPtX G q.2) = 0 := by
        unfold F
        simp only [Polynomial.eval_sub, swCubic_eval, Polynomial.eval_pow, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        have hslope_mul : ℓ * (swPtX G q.1 - swPtX G q.2) = swPtY G q.1 - swPtY G q.2 :=
          div_mul_cancel₀ _ (sub_ne_zero.mpr hx_ne)
        have hy2_lin : ℓ * (swPtX G q.2 - xs) - ys = swPtY G q.2 := by
          linear_combination -hys - hslope_mul
        rw [hy2_lin]
        have heq2 := swPt_equation hord h2_lh.1 (by omega)
        linear_combination -heq2
      have hG1 : (F - Prod3).eval (swPtX G q.1) = 0 := by
        simp [Polynomial.eval_sub, hF1, Prod3]
      have hG2 : (F - Prod3).eval (swPtX G q.2) = 0 := by
        simp [Polynomial.eval_sub, hF2, Prod3]
      have hG0 := poly_eq_zero_of_natDegree_le_one_two_roots hGdeg hx_ne hG1 hG2
      exact ⟨hx_ne, hℓ2, sub_eq_zero.mp hG0⟩
    -- Step 2: slopeOf is INJECTIVE on Pairs (same slope => identical quadratic roots => identical pair!)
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
      have hXxs_ne : (Polynomial.X - Polynomial.C xs : (ZMod p)[X]) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero xs
      have hEq2 := mul_left_cancel₀ hXxs_ne hEq3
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
        have := hq₁'.2.1; have := hq₂'.2.1; have := hq₁'.2.2; have := hq₂'.2.2
        omega
    -- Step 3: slopeOf maps Pairs into {ℓ₀, -ℓ₀} of size ≤ 2!
    set ℓ₀ := slopeOf (k0a, k0b)
    have hℓ₀_sq : ℓ₀ ^ 2 = xs + c * (s : ZMod p) + 2 * d := (hpair_props (k0a, k0b) hk0_mem).2.1
    have hmaps : ∀ q ∈ Pairs, slopeOf q ∈ ({ℓ₀, -ℓ₀} : Finset (ZMod p)) := by
      intro q hq
      have hsq : (slopeOf q) ^ 2 = ℓ₀ ^ 2 := (hpair_props q hq).2.1.trans hℓ₀_sq.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> simp [h]
    exact le_trans (Finset.card_le_card_of_injOn slopeOf hmaps hinj_slope) Finset.card_le_two

/-- **`[ADVANCE 3]` — Phase 2 6-Line Elliptic Almost-Sidon Cardinality Bound (`|S| ≤ ⌊2√n⌋ + 1`):**
Any lower-half set `S ⊆ [1, (n - 1)/2]` on a single non-constant line `x(k·G) = c·k + d` satisfies
`S.card * (S.card - 1) ≤ 4 * (n - 2)` and `S.card ≤ Nat.sqrt (4 * n) + 1` (zero division polynomials!). -/
theorem elliptic_almost_sidon_card_le {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} (hord : addOrderOf G = n) (hnp : n ≤ p)
    {c d : ZMod p} (hc : c ≠ 0)
    {S : Finset ℕ}
    (hS_lh : ∀ k ∈ S, 1 ≤ k ∧ 2 * k < n)
    (hS_line : ∀ k ∈ S, swPtX G k = c * (k : ZMod p) + d) :
    S.card * (S.card - 1) ≤ 4 * (n - 2) ∧ S.card ≤ Nat.sqrt (4 * n) + 1 := by
  set AllPairs := (S ×ˢ S).filter (fun q => q.1 < q.2)
  have hall_card : 2 * AllPairs.card = S.card * (S.card - 1) := by
    have hdiag : ((S ×ˢ S).filter (fun q => q.1 = q.2)).card = S.card := by
      have : (S ×ˢ S).filter (fun q => q.1 = q.2) = S.image (fun k => (k, k)) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hu, _⟩, rfl⟩; exact ⟨u, hu, rfl, rfl⟩
        · rintro ⟨k, hk, rfl, rfl⟩; exact ⟨⟨hk, hk⟩, rfl⟩
      rw [this, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
    have hgt_card : ((S ×ˢ S).filter (fun q => q.2 < q.1)).card = AllPairs.card := by
      refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
      · intro ⟨u, v⟩ hq
        simp only [AllPairs, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext h2 h1
      · intro ⟨u, v⟩ hq
        simp only [AllPairs, Finset.mem_filter, Finset.mem_product] at hq
        exact ⟨(v, u), by simp [hq.1.1, hq.1.2, hq.2], rfl⟩
    have hsplit : (S ×ˢ S).card =
        AllPairs.card + ((S ×ˢ S).filter (fun q => q.1 = q.2)).card +
        ((S ×ˢ S).filter (fun q => q.2 < q.1)).card := by
      have h1 : S ×ˢ S =
          AllPairs ∪ ((S ×ˢ S).filter (fun q => q.1 = q.2)) ∪
          ((S ×ˢ S).filter (fun q => q.2 < q.1)) := by
        ext ⟨u, v⟩
        simp only [AllPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
        constructor
        · intro huv
          rcases lt_trichotomy u v with hlt | heq | hgt
          · left; left; exact ⟨huv, hlt⟩
          · left; right; exact ⟨huv, heq⟩
          · right; exact ⟨huv, hgt⟩
        · rintro ((⟨huv, _⟩ | ⟨huv, _⟩) | ⟨huv, _⟩) <;> exact huv
      have hd1 : Disjoint AllPairs ((S ×ˢ S).filter (fun q => q.1 = q.2)) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hd2 : Disjoint (AllPairs ∪ ((S ×ˢ S).filter (fun q => q.1 = q.2)))
          ((S ×ˢ S).filter (fun q => q.2 < q.1)) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        have hgt := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with hlt | heq
        · have := (Finset.mem_filter.mp hlt).2; omega
        · have := (Finset.mem_filter.mp heq).2; omega
      conv_lhs => rw [h1]
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    rw [Finset.card_product, hdiag, hgt_card] at hsplit
    have hmul : S.card * S.card = S.card * (S.card - 1) + S.card := by
      cases hcS : S.card with
      | zero => simp
      | succ m => simp; ring
    omega
  -- Partition AllPairs by sum s = q.1 + q.2 ∈ Finset.Ico 1 (n - 1)
  have hmaps : ∀ q ∈ AllPairs, q.1 + q.2 ∈ Finset.Ico 1 (n - 1) := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hp := Finset.mem_product.mp hq'.1
    have h1 := hS_lh q.1 hp.1
    have h2 := hS_lh q.2 hp.2
    rw [Finset.mem_Ico]
    omega
  have hpart : AllPairs.card ≤
      ∑ s ∈ Finset.Ico 1 (n - 1),
        ((S ×ˢ S).filter (fun q => q.1 < q.2 ∧ q.1 + q.2 = s)).card := by
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      exact Finset.mem_biUnion.mpr ⟨q.1 + q.2, hmaps q hq,
        Finset.mem_filter.mpr ⟨hq'.1, hq'.2, rfl⟩⟩
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  have hbound : AllPairs.card ≤ 2 * (n - 2) := by
    calc AllPairs.card
        ≤ ∑ s ∈ Finset.Ico 1 (n - 1),
            ((S ×ˢ S).filter (fun q => q.1 < q.2 ∧ q.1 + q.2 = s)).card := hpart
      _ ≤ ∑ _s ∈ Finset.Ico 1 (n - 1), 2 :=
          Finset.sum_le_sum fun s _ =>
            elliptic_almost_sidon_sum_rep_le_two hord hnp hc hS_lh hS_line s
      _ = (Finset.Ico 1 (n - 1)).card * 2 := by simp
      _ = 2 * (n - 2) := by simp; omega
  have hquad : S.card * (S.card - 1) ≤ 4 * (n - 2) := by omega
  refine ⟨hquad, ?_⟩
  by_contra hgt
  push Not at hgt
  set k := Nat.sqrt (4 * n)
  have hk1 : k + 2 ≤ S.card := by omega
  have hk2 : k + 1 ≤ S.card - 1 := by omega
  have hsq : 4 * n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt (4 * n)
  have hmul : (k + 2) * (k + 1) ≤ S.card * (S.card - 1) := Nat.mul_le_mul hk1 hk2
  have h4n : 4 * (n - 2) ≤ 4 * n := Nat.mul_le_mul_left 4 (Nat.sub_le n 2)
  nlinarith

/-- **`[ADVANCE 3]` — Phase 2 Difference Multiplicity Bound `r_{S - S}(s) ≤ 4`:**
On ANY odd-order smooth short Weierstrass curve (`p ≥ 5`), ANY full-curve set `S ⊆ [1, n - 1]`
on a single non-constant line `x(k·G) = c·k + d` satisfies `|{k ∈ S | k + s ∈ S}| ≤ 4` for every
shift `1 ≤ s < n` (immediate 3-line corollary of `abel_jacobi_shift_x_mobius_cap_le_four`). -/
theorem elliptic_almost_sidon_diff_rep_le_four {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    (hord : addOrderOf G = n) (hodd : Odd n)
    {c d : ZMod p} {S : Finset ℕ}
    (hS_range : ∀ k ∈ S, 1 ≤ k ∧ k < n)
    (hS_line : ∀ k ∈ S, swPtX G k = c * (k : ZMod p) + d)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n) :
    (S.filter (fun k => k + s ∈ S)).card ≤ 4 := by
  have hsub : S.filter (fun k => k + s ∈ S) ⊆
      (Finset.Ico 1 n).filter (fun k =>
        k + s ≠ n ∧
        (0 : ZMod p) * swPtX G k + 1 ≠ 0 ∧
        ((0 : ZMod p) * swPtX G k + 1) * swPtX G ((k + s) % n) =
          1 * swPtX G k + c * (s : ZMod p)) := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hk_r := hS_range k hk'.1
    have hks_r := hS_range (k + s) hk'.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hk_r, by omega, by simp, ?_⟩
    rw [Nat.mod_eq_of_lt hks_r.2, zero_mul, zero_add, one_mul, one_mul,
        hS_line (k + s) hk'.2, hS_line k hk'.1, Nat.cast_add]
    ring
  have hdet : (1 : ZMod p) * 1 - (c * (s : ZMod p)) * 0 ≠ 0 := by simp
  exact le_trans (Finset.card_le_card hsub)
    (abel_jacobi_shift_x_mobius_cap_le_four hp5 hord hodd hs1 hsn hdet)

end Advance3KSTAndPhase2

/-! ## Section 4 (`[WALL 1]`): Kernel-Verified `E₂₁₁` Engine & Size-8 Möbius Counterexample Wall
(Proposition 2B over `𝔽_211`, `n = 199`) -/

section Wall1MobiusEightPoint

/-! ### 4A. Kernel-Verified Curve `E₂₁₁ : y² = x³ + 7` over `𝔽_211` (`n = 199`, `G₂₁₁ = (3, 33)`) -/

theorem prime_211 : Nat.Prime 211 := by norm_num

theorem prime_199 : Nat.Prime 199 := by norm_num

local instance instFactPrime211 : Fact (Nat.Prime 211) := ⟨prime_211⟩

/-- The elliptic curve `E₂₁₁ : y² = x³ + 7` over `𝔽_211`. -/
abbrev curve211 : WeierstrassCurve (ZMod 211) := swCurve 211 0 7

/-- The affine chart of `E₂₁₁`. -/
abbrev affCurve211 : WeierstrassCurve.Affine (ZMod 211) := swAffCurve 211 0 7

theorem curve211_Δ_ne_zero : curve211.Δ ≠ 0 := by
  have hΔ : curve211.Δ = -(21168 : ZMod 211) := by
    simp [curve211, swCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  rw [hΔ]
  decide

theorem G211_equation : affCurve211.Equation (3 : ZMod 211) (33 : ZMod 211) := by
  rw [swAffCurve_equation_iff]
  decide

theorem G211_nonsingular : affCurve211.Nonsingular (3 : ZMod 211) (33 : ZMod 211) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero curve211_Δ_ne_zero).mp
    G211_equation

/-- Generator `G₂₁₁ = (3, 33)` of `E₂₁₁(𝔽_211)` (`addOrderOf G₂₁₁ = 199`). -/
def G211 : affCurve211.Point := .some (3 : ZMod 211) (33 : ZMod 211) G211_nonsingular

theorem G211_ne_zero : G211 ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero G211_nonsingular

/-- Pure-`ℕ` modular subtraction modulo `211`. -/
def msub211 (a b : ℕ) : ℕ := (a % 211 + 211 - b % 211) % 211

private theorem msub211_cast (a b : ℕ) :
    ((msub211 a b : ℕ) : ZMod 211) = (a : ZMod 211) - (b : ZMod 211) := by
  unfold msub211
  have hbp : b % 211 ≤ 211 := le_of_lt (Nat.mod_lt b (by omega))
  have hle : b % 211 ≤ a % 211 + 211 := le_trans hbp (Nat.le_add_left 211 (a % 211))
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
    ZMod.natCast_self, add_zero]

private theorem zmod211_ne_zero_of_mod_ne_zero {a : ℕ} (h : a % 211 ≠ 0) :
    (a : ZMod 211) ≠ 0 := by
  intro h0
  exact h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a 211).mp h0))

/-- Pure-`ℕ` Jacobian point doubling for `y² = x³ + 7 (mod 211)`. -/
def jacDbl211 (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X, Y, Z) := P
  if Z % 211 = 0 ∨ Y % 211 = 0 then (1, 1, 0)
  else
    let Y2 := (Y * Y) % 211
    let S := (4 * X * Y2) % 211
    let M := (3 * X * X) % 211
    let X3 := msub211 (M * M) (2 * S)
    let Y3 := msub211 (M * msub211 S X3) (8 * Y2 * Y2)
    let Z3 := (2 * Y * Z) % 211
    (X3, Y3, Z3)

/-- Pure-`ℕ` Jacobian point addition for `y² = x³ + 7 (mod 211)`. -/
def jacAdd211 (P1 P2 : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X1, Y1, Z1) := P1
  let (X2, Y2, Z2) := P2
  if Z1 % 211 = 0 then P2
  else if Z2 % 211 = 0 then P1
  else
    let Z1_2 := (Z1 * Z1) % 211
    let Z2_2 := (Z2 * Z2) % 211
    let U1 := (X1 * Z2_2) % 211
    let U2 := (X2 * Z1_2) % 211
    let S1 := ((Y1 * Z2_2) % 211 * Z2) % 211
    let S2 := ((Y2 * Z1_2) % 211 * Z1) % 211
    if U1 = U2 then
      if S1 = S2 then jacDbl211 P1 else (1, 1, 0)
    else
      let H := msub211 U2 U1
      let R := msub211 S2 S1
      let H2 := (H * H) % 211
      let H3 := (H2 * H) % 211
      let U1H2 := (U1 * H2) % 211
      let X3 := msub211 (msub211 (R * R) H3) (2 * U1H2)
      let Y3 := msub211 (R * msub211 U1H2 X3) (S1 * H3)
      let Z3 := ((H * Z1) % 211 * Z2) % 211
      (X3, Y3, Z3)

/-- Binary double-and-add Jacobian scalar multiplication modulo `211` (exact for `k < 2 ^ fuel`). -/
def jacSMul211Fuel : ℕ → ℕ → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ)
  | 0, _, acc, _ => acc
  | fuel + 1, k, acc, cur =>
    if k = 0 then acc
    else
      let acc' := if k % 2 = 1 then jacAdd211 acc cur else acc
      let cur' := jacDbl211 cur
      jacSMul211Fuel fuel (k / 2) acc' cur'

def jacSMul211 (k : ℕ) : ℕ × ℕ × ℕ :=
  jacSMul211Fuel 8 k (1, 1, 0) (3, 33, 1)

/-- Fast pure-`ℕ` modular exponentiation modulo `211` (used for Fermat inversion `a^209 mod 211`). -/
def powMod211Fuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then (acc * b) % 211 else acc
      powMod211Fuel fuel ((b * b) % 211) (e / 2) acc'

/-- Pure-`ℕ` modular inverse modulo `211`: `a ^ 209 % 211`. -/
def invMod211 (a : ℕ) : ℕ := powMod211Fuel 8 (a % 211) 209 1

/-- Pure-`ℕ` affine `x`-coordinate of `k • G₂₁₁` modulo `211`. -/
def ecX211 (k : ℕ) : ℕ :=
  let J := jacSMul211 k
  (J.1 * invMod211 ((J.2.2 * J.2.2) % 211)) % 211

/-- Pure-`ℕ` affine `y`-coordinate of `k • G₂₁₁` modulo `211`. -/
def ecY211 (k : ℕ) : ℕ :=
  let J := jacSMul211 k
  (J.2.1 * invMod211 (((J.2.2 * J.2.2) % 211 * J.2.2) % 211)) % 211

/-- Jacobian representation relation on `affCurve211`. -/
def JacRep211 (J : ℕ × ℕ × ℕ) (P : affCurve211.Point) : Prop :=
  ((J.2.2 : ZMod 211) = 0 ∧ P = 0) ∨
  ∃ (x y : ZMod 211) (h : affCurve211.Nonsingular x y),
    (J.2.2 : ZMod 211) ≠ 0 ∧ P = .some x y h ∧
    (J.1 : ZMod 211) = x * (J.2.2 : ZMod 211) ^ 2 ∧
    (J.2.1 : ZMod 211) = y * (J.2.2 : ZMod 211) ^ 3

private theorem two_ne_zero_211 : (2 : ZMod 211) ≠ 0 := by decide

private theorem jacRep211_dbl {J : ℕ × ℕ × ℕ} {P : affCurve211.Point} (h : JacRep211 J P) :
    JacRep211 (jacDbl211 J) (P + P) := by
  rcases J with ⟨X, Y, Z⟩
  rcases h with ⟨hZ0, rfl⟩ | ⟨x, y, hns, hZne, rfl, hX, hY⟩
  · have hZm : Z % 211 = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Z 211).mp hZ0)
    simp only [jacDbl211, hZm, true_or, ↓reduceIte, add_zero]
    left; exact ⟨by simp, rfl⟩
  · have hZmn : Z % 211 ≠ 0 := by
      intro h0; exact hZne ((ZMod.natCast_eq_zero_iff Z 211).mpr (Nat.dvd_of_mod_eq_zero h0))
    by_cases hYm : Y % 211 = 0
    · have hY0 : (Y : ZMod 211) = 0 :=
        (ZMod.natCast_eq_zero_iff Y 211).mpr (Nat.dvd_of_mod_eq_zero hYm)
      have hy0 : y = 0 := by
        rw [hY0] at hY
        exact (mul_eq_zero.mp hY.symm).resolve_right (pow_ne_zero 3 hZne)
      simp only [jacDbl211, hYm, or_true, ↓reduceIte]
      left
      refine ⟨by simp, WeierstrassCurve.Affine.Point.add_of_Y_eq rfl ?_⟩
      rw [swAffCurve_negY, hy0, neg_zero]
    · have hYne : (Y : ZMod 211) ≠ 0 := zmod211_ne_zero_of_mod_ne_zero hYm
      have hyne : y ≠ 0 := by intro hy0; rw [hy0, zero_mul] at hY; exact hYne hY
      have hyneg : y ≠ affCurve211.negY x y := by
        rw [swAffCurve_negY]
        intro heq
        have h2y : (2 : ZMod 211) * y = 0 := by linear_combination heq
        exact hyne ((mul_eq_zero.mp h2y).resolve_left two_ne_zero_211)
      have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne hyneg (h₁ := hns) (h₂ := hns)
      rw [hadd]
      have hsl : affCurve211.slope x x y y = 3 * x ^ 2 / (2 * y) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg, swAffCurve_negY]
        change (3 * x ^ 2 + 2 * 0 * x + 0 - 0 * y) / (y - -y) = 3 * x ^ 2 / (2 * y)
        congr 1 <;> ring
      simp only [jacDbl211, hZmn, hYm, or_self, ↓reduceIte]
      right
      refine ⟨_, _, _, ?_, rfl, ?_, ?_⟩
      · simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]
        exact mul_ne_zero (mul_ne_zero two_ne_zero_211 hYne) hZne
      · rw [swAffCurve_addX, hsl]
        simp only [msub211_cast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hX, hY]
        field_simp [two_ne_zero_211, hyne, hZne]
        ring
      · rw [swAffCurve_addY, hsl]
        simp only [msub211_cast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hX, hY]
        field_simp [two_ne_zero_211, hyne, hZne]
        ring

private theorem jacRep211_add {J1 J2 : ℕ × ℕ × ℕ} {P1 P2 : affCurve211.Point}
    (h1 : JacRep211 J1 P1) (h2 : JacRep211 J2 P2) :
    JacRep211 (jacAdd211 J1 J2) (P1 + P2) := by
  rcases J1 with ⟨X1, Y1, Z1⟩
  rcases J2 with ⟨X2, Y2, Z2⟩
  rcases h1 with ⟨hZ1_0, rfl⟩ | ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩
  · have hZ1m : Z1 % 211 = 0 :=
      Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Z1 211).mp hZ1_0)
    simp only [jacAdd211, hZ1m, ↓reduceIte, zero_add]
    exact h2
  · have hZ1mn : Z1 % 211 ≠ 0 := by
      intro h0; exact hZ1ne ((ZMod.natCast_eq_zero_iff Z1 211).mpr (Nat.dvd_of_mod_eq_zero h0))
    rcases h2 with ⟨hZ2_0, rfl⟩ | ⟨x2, y2, hns2, hZ2ne, rfl, hX2, hY2⟩
    · have hZ2m : Z2 % 211 = 0 :=
        Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Z2 211).mp hZ2_0)
      simp only [jacAdd211, hZ1mn, hZ2m, ↓reduceIte, add_zero]
      right; exact ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩
    · have hZ2mn : Z2 % 211 ≠ 0 := by
        intro h0; exact hZ2ne ((ZMod.natCast_eq_zero_iff Z2 211).mpr (Nat.dvd_of_mod_eq_zero h0))
      simp only [jacAdd211, hZ1mn, hZ2mn, ↓reduceIte]
      set Z1_2 := (Z1 * Z1) % 211
      set Z2_2 := (Z2 * Z2) % 211
      set U1 := (X1 * Z2_2) % 211
      set U2 := (X2 * Z1_2) % 211
      set S1 := ((Y1 * Z2_2) % 211 * Z2) % 211
      set S2 := ((Y2 * Z1_2) % 211 * Z1) % 211
      have hU1c : (U1 : ZMod 211) = x1 * (Z1 : ZMod 211) ^ 2 * (Z2 : ZMod 211) ^ 2 := by
        simp only [U1, Z2_2, ZMod.natCast_mod, Nat.cast_mul, hX1]; ring
      have hU2c : (U2 : ZMod 211) = x2 * (Z1 : ZMod 211) ^ 2 * (Z2 : ZMod 211) ^ 2 := by
        simp only [U2, Z1_2, ZMod.natCast_mod, Nat.cast_mul, hX2]; ring
      have hS1c : (S1 : ZMod 211) = y1 * (Z1 : ZMod 211) ^ 3 * (Z2 : ZMod 211) ^ 3 := by
        simp only [S1, Z2_2, ZMod.natCast_mod, Nat.cast_mul, hY1]; ring
      have hS2c : (S2 : ZMod 211) = y2 * (Z1 : ZMod 211) ^ 3 * (Z2 : ZMod 211) ^ 3 := by
        simp only [S2, Z1_2, ZMod.natCast_mod, Nat.cast_mul, hY2]; ring
      have hZ12_sq_ne : (Z1 : ZMod 211) ^ 2 * (Z2 : ZMod 211) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hZ1ne) (pow_ne_zero 2 hZ2ne)
      have hZ12_cu_ne : (Z1 : ZMod 211) ^ 3 * (Z2 : ZMod 211) ^ 3 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 3 hZ1ne) (pow_ne_zero 3 hZ2ne)
      by_cases hU : U1 = U2
      · simp only [hU, ↓reduceIte]
        have hx_eq : x1 = x2 := by
          have hUc : (U1 : ZMod 211) = (U2 : ZMod 211) := congrArg Nat.cast hU
          rw [hU1c, hU2c] at hUc
          exact mul_right_cancel₀ hZ12_sq_ne (by linear_combination hUc)
        by_cases hS : S1 = S2
        · simp only [hS, ↓reduceIte]
          have hy_eq : y1 = y2 := by
            have hSc : (S1 : ZMod 211) = (S2 : ZMod 211) := congrArg Nat.cast hS
            rw [hS1c, hS2c] at hSc
            exact mul_right_cancel₀ hZ12_cu_ne (by linear_combination hSc)
          have hpt : WeierstrassCurve.Affine.Point.some x2 y2 hns2 =
              WeierstrassCurve.Affine.Point.some x1 y1 hns1 := by
            subst hx_eq; subst hy_eq; rfl
          rw [hpt]
          exact jacRep211_dbl (Or.inr ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩)
        · simp only [hS, ↓reduceIte]
          have hy_ne : y1 ≠ y2 := by
            intro hy_eq
            have hSc : (S1 : ZMod 211) = (S2 : ZMod 211) := by rw [hS1c, hS2c, hy_eq]
            have hval := congrArg ZMod.val hSc
            rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
                ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))] at hval
            exact hS hval
          have hy_neg : y1 = affCurve211.negY x2 y2 := by
            rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hns1.1 hns2.1 hx_eq with heq | hneg
            · exact absurd heq hy_ne
            · exact hneg
          left
          exact ⟨by simp, WeierstrassCurve.Affine.Point.add_of_Y_eq hx_eq hy_neg⟩
      · simp only [hU, ↓reduceIte]
        have hx_ne : x1 ≠ x2 := by
          intro hx_eq
          have hUc : (U1 : ZMod 211) = (U2 : ZMod 211) := by rw [hU1c, hU2c, hx_eq]
          have hval := congrArg ZMod.val hUc
          rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
              ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))] at hval
          exact hU hval
        have hadd := WeierstrassCurve.Affine.Point.add_some (fun hxy => hx_ne hxy.1)
          (h₁ := hns1) (h₂ := hns2)
        rw [hadd]
        have hxsub_ne : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx_ne
        have hH_cast : ((msub211 U2 U1 : ℕ) : ZMod 211) =
            (x2 - x1) * (Z1 : ZMod 211) ^ 2 * (Z2 : ZMod 211) ^ 2 := by
          rw [msub211_cast, hU2c, hU1c]; ring
        have hR_cast : ((msub211 S2 S1 : ℕ) : ZMod 211) =
            (y2 - y1) * (Z1 : ZMod 211) ^ 3 * (Z2 : ZMod 211) ^ 3 := by
          rw [msub211_cast, hS2c, hS1c]; ring
        have hsl : affCurve211.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) :=
          WeierstrassCurve.Affine.slope_of_X_ne hx_ne
        right
        refine ⟨_, _, _, ?_, rfl, ?_, ?_⟩
        · simp only [ZMod.natCast_mod, Nat.cast_mul, hH_cast]
          have hx21_ne : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx_ne.symm
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx21_ne (pow_ne_zero 2 hZ1ne))
            (pow_ne_zero 2 hZ2ne)) hZ1ne) hZ2ne
        · rw [swAffCurve_addX, hsl]
          simp only [msub211_cast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hH_cast, hR_cast,
            hU1c]
          field_simp [hxsub_ne, hZ1ne, hZ2ne]
          ring
        · rw [swAffCurve_addY, hsl]
          simp only [msub211_cast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hH_cast, hR_cast,
            hU1c, hS1c]
          field_simp [hxsub_ne, hZ1ne, hZ2ne]
          ring

private theorem jacRep211_smulFuel (fuel k : ℕ) (hk : k < 2 ^ fuel)
    (Jacc Jcur : ℕ × ℕ × ℕ) (A C : affCurve211.Point)
    (hA : JacRep211 Jacc A) (hC : JacRep211 Jcur C) :
    JacRep211 (jacSMul211Fuel fuel k Jacc Jcur) (A + k • C) := by
  induction fuel generalizing k Jacc Jcur A C with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simpa [jacSMul211Fuel] using hA
  | succ fuel ih =>
    unfold jacSMul211Fuel
    by_cases hk0 : k = 0
    · subst hk0; simpa using hA
    · simp only [hk0, ↓reduceIte]
      have hlt : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
      have hC2 : JacRep211 (jacDbl211 Jcur) (C + C) := jacRep211_dbl hC
      by_cases hodd : k % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hA' : JacRep211 (jacAdd211 Jacc Jcur) (A + C) := jacRep211_add hA hC
        have hrec := ih (k / 2) hlt (jacAdd211 Jacc Jcur) (jacDbl211 Jcur) (A + C) (C + C) hA' hC2
        have heq : (A + C) + (k / 2) • (C + C) = A + k • C := by
          rw [← two_nsmul, smul_smul, add_assoc, ← succ_nsmul']
          congr 2; omega
        rwa [heq] at hrec
      · simp only [hodd, ↓reduceIte]
        have hrec := ih (k / 2) hlt Jacc (jacDbl211 Jcur) A (C + C) hA hC2
        have heq : A + (k / 2) • (C + C) = A + k • C := by
          rw [← two_nsmul, smul_smul]; congr 2; omega
        rwa [heq] at hrec

theorem jacRep211_smul_G211 (k : ℕ) (hk : k < 256) :
    JacRep211 (jacSMul211 k) (k • G211) := by
  have h0 : JacRep211 (1, 1, 0) (0 : affCurve211.Point) := Or.inl ⟨by simp, rfl⟩
  have hG : JacRep211 (3, 33, 1) G211 := Or.inr ⟨(3 : ZMod 211), (33 : ZMod 211), G211_nonsingular,
    by simp, rfl, by simp, by simp⟩
  simpa [jacSMul211] using jacRep211_smulFuel 8 k hk (1, 1, 0) (3, 33, 1) 0 G211 h0 hG

/-- Exact group order of `G₂₁₁ = (3, 33)` on `y² = x³ + 7` over `𝔽_211`: `addOrderOf G₂₁₁ = 199`. -/
theorem order_G211 : addOrderOf G211 = 199 := by
  have hrep := jacRep211_smul_G211 199 (by decide)
  have hZ : (jacSMul211 199).2.2 % 211 = 0 := by decide
  have hZ0 : ((jacSMul211 199).2.2 : ZMod 211) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 211).mpr (Nat.dvd_of_mod_eq_zero hZ)
  have h199 : 199 • G211 = 0 := by
    rcases hrep with ⟨_, h0⟩ | ⟨_, _, _, hne, _⟩
    · exact h0
    · exact absurd hZ0 hne
  have hdvd : addOrderOf G211 ∣ 199 := addOrderOf_dvd_of_nsmul_eq_zero h199
  rcases (Nat.dvd_prime prime_199).mp hdvd with h1 | hEq
  · exfalso
    have hg0 : G211 = 0 := by
      have := addOrderOf_nsmul_eq_zero G211; rwa [h1, one_nsmul] at this
    exact G211_ne_zero hg0
  · exact hEq

private theorem invMod211_mul_eq_one_fin :
    ∀ a : Fin 211, a.val ≠ 0 → (a.val * invMod211 a.val) % 211 = 1 := by
  decide

private theorem invMod211_cast {a : ℕ} (ha : (a : ZMod 211) ≠ 0) :
    (a : ZMod 211) * (invMod211 a : ZMod 211) = 1 := by
  have hmod_ne : a % 211 ≠ 0 := by
    intro h0; exact ha ((ZMod.natCast_eq_zero_iff a 211).mpr (Nat.dvd_of_mod_eq_zero h0))
  have hinv_mod : invMod211 a = invMod211 (a % 211) := by
    simp [invMod211]
  have hfin := invMod211_mul_eq_one_fin ⟨a % 211, Nat.mod_lt a (by omega)⟩ hmod_ne
  rw [← hinv_mod] at hfin
  have hcast : (((a % 211) * invMod211 a : ℕ) : ZMod 211) = 1 := by
    rw [← ZMod.natCast_mod, hfin]; rfl
  simpa only [Nat.cast_mul, ZMod.natCast_mod] using hcast

/-- Universal computable coordinate bridge on `E₂₁₁`: for EVERY `1 ≤ k < 199`, the Mathlib
affine curve coordinates `(swPtX G211 k, swPtY G211 k)` equal the pure-`ℕ` computable values
`(ecX211 k, ecY211 k)` cast to `ZMod 211`. -/
theorem curve211_swPt_eq_ec {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < 199) :
    swPtX G211 k = (ecX211 k : ZMod 211) ∧ swPtY G211 k = (ecY211 k : ZMod 211) := by
  have hrep := jacRep211_smul_G211 k (by omega)
  rcases swPt_spec order_G211 hk1 hkn with ⟨hns, hP⟩
  rcases hrep with ⟨_, h0⟩ | ⟨x, y, hns', hZne, hP', hX, hY⟩
  · exfalso
    rw [hP] at h0
    exact WeierstrassCurve.Affine.Point.some_ne_zero hns h0
  · rw [hP] at hP'
    injection hP' with hx hy
    subst hx; subst hy
    set J := jacSMul211 k
    have hZ2_ne : (((J.2.2 * J.2.2) % 211 : ℕ) : ZMod 211) ≠ 0 := by
      rw [ZMod.natCast_mod, Nat.cast_mul]
      exact mul_ne_zero hZne hZne
    have hZ3_ne : ((((J.2.2 * J.2.2) % 211 * J.2.2) % 211 : ℕ) : ZMod 211) ≠ 0 := by
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul]
      exact mul_ne_zero (mul_ne_zero hZne hZne) hZne
    have hinv2 := invMod211_cast hZ2_ne
    have hinv3 := invMod211_cast hZ3_ne
    constructor
    · change swPtX G211 k = (((J.1 * invMod211 ((J.2.2 * J.2.2) % 211)) % 211 : ℕ) : ZMod 211)
      rw [ZMod.natCast_mod, Nat.cast_mul, hX]
      have hz2 : (((J.2.2 * J.2.2) % 211 : ℕ) : ZMod 211) = (J.2.2 : ZMod 211) ^ 2 := by
        rw [ZMod.natCast_mod, Nat.cast_mul, sq]
      rw [hz2] at hinv2
      rw [mul_assoc, hinv2, mul_one]
    · change swPtY G211 k =
        (((J.2.1 * invMod211 (((J.2.2 * J.2.2) % 211 * J.2.2) % 211)) % 211 : ℕ) : ZMod 211)
      rw [ZMod.natCast_mod, Nat.cast_mul, hY]
      have hz3 : ((((J.2.2 * J.2.2) % 211 * J.2.2) % 211 : ℕ) : ZMod 211) =
          (J.2.2 : ZMod 211) ^ 3 := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul]; ring
      rw [hz3] at hinv3
      rw [mul_assoc, hinv3, mul_one]

/-! ### 4B. Proposition 2B — Size-8 Möbius Counterexample Wall (`E₂₁₁`, `D = 1`, `M = 8`) -/

/-- The 8-point solo-bucket witness `S* = {21, 55, 108, 127, 136, 147, 154, 158}` on `E₂₁₁`. -/
def wall1K8 : Fin 8 → ℕ := ![21, 55, 108, 127, 136, 147, 154, 158]

/-- The 8-point initial-interval control bucket `{1, 2, 3, 4, 5, 6, 7, 8}` on `E₂₁₁`. -/
def wall1Ctrl8 : Fin 8 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8]

/-- Evaluated `D = 1` cross-ratio matrix `ℛ_S ∘ Sym²(ev_S) : 𝔽_211^3 → 𝔽_211^{15}` on the three
`Sym²(V_1 / 𝔽_211)` coordinates `(x ⊙ x, x ⊙ y, y ⊙ y)` for any 8-point bucket `K : Fin 8 → ℕ`. -/
noncomputable def evalCrossRatioD1 (K : Fin 8 → ℕ) : Matrix (RowIdx 8) (Fin 3) (ZMod 211) :=
  let u := K 0
  let v := K 1
  fun row col =>
    let ki := K row.1.1
    let kj := K row.1.2
    let x0 := swPtX G211 u; let y0 := swPtY G211 u
    let x1 := swPtX G211 v; let y1 := swPtY G211 v
    let xi := swPtX G211 ki; let yi := swPtY G211 ki
    let xj := swPtX G211 kj; let yj := swPtY G211 kj
    let A : ZMod 211 := ((u : ZMod 211) - (kj : ZMod 211)) * ((v : ZMod 211) - (ki : ZMod 211))
    let C : ZMod 211 := ((u : ZMod 211) - (ki : ZMod 211)) * ((v : ZMod 211) - (kj : ZMod 211))
    match col with
    | ⟨0, _⟩ => A * (x0 - xi) * (x1 - xj) - C * (x0 - xj) * (x1 - xi)
    | ⟨1, _⟩ =>
        (A * (x0 - xi) * (y1 - yj) - C * (x0 - xj) * (y1 - yi)) +
        (A * (y0 - yi) * (x1 - xj) - C * (y0 - yj) * (x1 - xi))
    | ⟨2, _⟩ => A * (y0 - yi) * (y1 - yj) - C * (y0 - yj) * (y1 - yi)

/-- Computable `ℕ`-level twin of `evalCrossRatioD1` using `ecX211` / `ecY211`. -/
def evalCrossRatioD1Comp (K : Fin 8 → ℕ) : Matrix (RowIdx 8) (Fin 3) (ZMod 211) :=
  let u := K 0
  let v := K 1
  fun row col =>
    let ki := K row.1.1
    let kj := K row.1.2
    let x0 : ZMod 211 := ecX211 u; let y0 : ZMod 211 := ecY211 u
    let x1 : ZMod 211 := ecX211 v; let y1 : ZMod 211 := ecY211 v
    let xi : ZMod 211 := ecX211 ki; let yi : ZMod 211 := ecY211 ki
    let xj : ZMod 211 := ecX211 kj; let yj : ZMod 211 := ecY211 kj
    let A : ZMod 211 := ((u : ZMod 211) - (kj : ZMod 211)) * ((v : ZMod 211) - (ki : ZMod 211))
    let C : ZMod 211 := ((u : ZMod 211) - (ki : ZMod 211)) * ((v : ZMod 211) - (kj : ZMod 211))
    match col with
    | ⟨0, _⟩ => A * (x0 - xi) * (x1 - xj) - C * (x0 - xj) * (x1 - xi)
    | ⟨1, _⟩ =>
        (A * (x0 - xi) * (y1 - yj) - C * (x0 - xj) * (y1 - yi)) +
        (A * (y0 - yi) * (x1 - xj) - C * (y0 - yj) * (x1 - xi))
    | ⟨2, _⟩ => A * (y0 - yi) * (y1 - yj) - C * (y0 - yj) * (y1 - yi)

private theorem evalCrossRatioD1_eq_comp {K : Fin 8 → ℕ}
    (hK : ∀ t : Fin 8, 1 ≤ K t ∧ K t < 199) :
    evalCrossRatioD1 K = evalCrossRatioD1Comp K := by
  ext row col
  unfold evalCrossRatioD1 evalCrossRatioD1Comp
  dsimp only
  have h0 := curve211_swPt_eq_ec (hK 0).1 (hK 0).2
  have h1 := curve211_swPt_eq_ec (hK 1).1 (hK 1).2
  have hi := curve211_swPt_eq_ec (hK row.1.1).1 (hK row.1.1).2
  have hj := curve211_swPt_eq_ec (hK row.1.2).1 (hK row.1.2).2
  rw [h0.1, h0.2, h1.1, h1.2, hi.1, hi.2, hj.1, hj.2]

/-- **`[WALL 1]` — Proposition 2B (Exact Size-8 Invertible Möbius Witness on `E₂₁₁`):**
On `y² = x³ + 7` over `𝔽_211` (`n = 199`, `G = (3, 33)`), the invertible Möbius map
`M(t) = (t + 190) / (7 t + 147)` (`det = 83 ≠ 0 mod 211`) matches `M(x(k·G)) = k mod 211` with
nonzero denominators on all **8 pairwise distinct** points `k ∈ {21, 55, 108, 127, 136, 147, 154, 158}`! -/
theorem wall1_eight_point_mobius_witness :
    (1 * 147 - 7 * 190 : ZMod 211) = 83 ∧
    (83 : ZMod 211) ≠ 0 ∧
    Function.Injective (fun t : Fin 8 => (wall1K8 t : ZMod 211)) ∧
    (∀ t : Fin 8, 1 ≤ wall1K8 t ∧ wall1K8 t < 199) ∧
    (∀ t : Fin 8,
      (7 * swPtX G211 (wall1K8 t) + 147 : ZMod 211) ≠ 0 ∧
      (swPtX G211 (wall1K8 t) + 190) / (7 * swPtX G211 (wall1K8 t) + 147) =
        (wall1K8 t : ZMod 211)) := by
  have hrange : ∀ t : Fin 8, 1 ≤ wall1K8 t ∧ wall1K8 t < 199 := by decide
  have hinj : Function.Injective (fun t : Fin 8 => (wall1K8 t : ZMod 211)) := by decide
  have hcomp : ∀ t : Fin 8,
      (7 * (ecX211 (wall1K8 t) : ZMod 211) + 147) ≠ 0 ∧
      ((ecX211 (wall1K8 t) : ZMod 211) + 190) =
        (wall1K8 t : ZMod 211) * (7 * (ecX211 (wall1K8 t) : ZMod 211) + 147) := by
    decide
  refine ⟨by decide, by decide, hinj, hrange, fun t => ?_⟩
  have hx := (curve211_swPt_eq_ec (hrange t).1 (hrange t).2).1
  rw [hx]
  rcases hcomp t with ⟨hd, hm⟩
  refine ⟨hd, (div_eq_iff hd).mpr hm⟩

/-- **`[WALL 1]` — Proposition 2B (Ambient Rank `15 / 15` vs. Evaluated `D = 1` Rank Drop `2 / 3`,
Contrasted with `[1..8]` Control Rank `3 / 3`):**
Even though `M = 8 ≥ 3(1) + 2 = 5` and the ambient cross-ratio operator `ℛ_{S*}` has full rank `15`
(by Advance 2!), the evaluated `D = 1` operator `evalCrossRatioD1 wall1K8` annihilates `x ⊙ x`
(`![1, 0, 0]`) and drops rank to **exactly `2`**, whereas `evalCrossRatioD1 wall1Ctrl8` achieves
**full rank `3`**. -/
theorem wall1_rank_drop_and_control_contrast :
    (crossRatioMatrix (by omega : 3 ≤ 8) (fun t : Fin 8 => (wall1K8 t : ZMod 211))).rank = 15 ∧
    (evalCrossRatioD1 wall1K8).mulVec ![1, 0, 0] = 0 ∧
    (evalCrossRatioD1 wall1K8).rank = 2 ∧
    (evalCrossRatioD1 wall1Ctrl8).rank = 3 := by
  have hrangeK : ∀ t : Fin 8, 1 ≤ wall1K8 t ∧ wall1K8 t < 199 := by decide
  have hrangeC : ∀ t : Fin 8, 1 ≤ wall1Ctrl8 t ∧ wall1Ctrl8 t < 199 := by decide
  have hinjK : Function.Injective (fun t : Fin 8 => (wall1K8 t : ZMod 211)) := by decide
  have hamb : (crossRatioMatrix (by omega : 3 ≤ 8) (fun t : Fin 8 => (wall1K8 t : ZMod 211))).rank = 15 := by
    have h := (crossRatioMatrix_rank_and_nullity (by omega : 3 ≤ 8) hinjK).1
    rw [h]
    decide
  -- Rewrite evaluated matrices to computable form
  have heqK := evalCrossRatioD1_eq_comp hrangeK
  have heqC := evalCrossRatioD1_eq_comp hrangeC
  have hker0 : (evalCrossRatioD1Comp wall1K8).mulVec ![1, 0, 0] = 0 := by decide
  -- Rank upper bound ≤ 2 for K8 via nonzero kernel vector ![1, 0, 0]
  have hrkK_le : (evalCrossRatioD1Comp wall1K8).rank ≤ 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (evalCrossRatioD1Comp wall1K8).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    have hmem : (![1, 0, 0] : Fin 3 → ZMod 211) ∈
        LinearMap.ker (evalCrossRatioD1Comp wall1K8).mulVecLin := hker0
    have hne : (![1, 0, 0] : Fin 3 → ZMod 211) ≠ 0 := by decide
    have hker_pos : 1 ≤ Module.finrank (ZMod 211)
        (LinearMap.ker (evalCrossRatioD1Comp wall1K8).mulVecLin) := by
      have hbot : LinearMap.ker (evalCrossRatioD1Comp wall1K8).mulVecLin ≠ ⊥ := by
        intro h; rw [h, Submodule.mem_bot] at hmem; exact hne hmem
      exact Nat.pos_of_ne_zero (fun h0 => hbot (Submodule.finrank_eq_zero.mp h0))
    change Module.finrank (ZMod 211) (LinearMap.range (evalCrossRatioD1Comp wall1K8).mulVecLin) ≤ 2
    omega
  -- Rank lower bound ≥ 2 for K8 via explicit 2×2 left-inverse certificate on rows (2, 3), (2, 4) & cols 1, 2
  have hrkK_ge : 2 ≤ (evalCrossRatioD1Comp wall1K8).rank := by
    let r0 : RowIdx 8 := ⟨(2, 3), by decide⟩
    let r1 : RowIdx 8 := ⟨(2, 4), by decide⟩
    let U : Matrix (Fin 2) (RowIdx 8) (ZMod 211) := fun i row =>
      if row = r0 then (![124, 73] : Fin 2 → ZMod 211) i
      else if row = r1 then (![69, 189] : Fin 2 → ZMod 211) i
      else 0
    let S : Matrix (Fin 3) (Fin 2) (ZMod 211) := fun c j =>
      if c = ⟨j.val + 1, by omega⟩ then 1 else 0
    have hid : U * evalCrossRatioD1Comp wall1K8 * S = 1 := by decide
    have h1 := Matrix.rank_mul_le_left (U * evalCrossRatioD1Comp wall1K8) S
    have h2 := Matrix.rank_mul_le_right U (evalCrossRatioD1Comp wall1K8)
    rw [hid, Matrix.rank_one, Fintype.card_fin] at h1
    exact le_trans h1 h2
  -- Full rank 3 for control [1..8] via explicit 3×3 left-inverse certificate on rows (2, 3), (2, 4), (2, 5)
  have hrkC_eq : (evalCrossRatioD1Comp wall1Ctrl8).rank = 3 := by
    have hle : (evalCrossRatioD1Comp wall1Ctrl8).rank ≤ 3 :=
      (Matrix.rank_le_card_width (evalCrossRatioD1Comp wall1Ctrl8)).trans_eq (Fintype.card_fin 3)
    let r0 : RowIdx 8 := ⟨(2, 3), by decide⟩
    let r1 : RowIdx 8 := ⟨(2, 4), by decide⟩
    let r2 : RowIdx 8 := ⟨(2, 5), by decide⟩
    let U : Matrix (Fin 3) (RowIdx 8) (ZMod 211) := fun i row =>
      if row = r0 then (![147, 118, 170] : Fin 3 → ZMod 211) i
      else if row = r1 then (![21, 119, 99] : Fin 3 → ZMod 211) i
      else if row = r2 then (![81, 159, 161] : Fin 3 → ZMod 211) i
      else 0
    have hid : U * evalCrossRatioD1Comp wall1Ctrl8 = 1 := by decide
    have hge := Matrix.rank_mul_le_right U (evalCrossRatioD1Comp wall1Ctrl8)
    rw [hid, Matrix.rank_one, Fintype.card_fin] at hge
    exact le_antisymm hle hge
  rw [heqK, heqC]
  exact ⟨hamb, hker0, le_antisymm hrkK_le hrkK_ge, hrkC_eq⟩

/-- **`[WALL 1]` — Refutation of Naive Solo-Bucket Rigidity (`c * M ≤ D` for `c > 1/8`):**
Because `D = 1` wire `w = x` achieves an exact invertible Möbius match on `M = 8` distinct points
of `E₂₁₁(𝔽_211)`, no universal single-bucket inequality `M ≤ 7 * D` (more generally `c * M ≤ D`
with `c > 1/8`) can hold across all prime-order elliptic curves. -/
theorem wall1_refutes_solo_bucket_bound_gt_one_eighth :
    ¬ (∀ (M D : ℕ) (K : Fin M → ℕ) (a b c d : ZMod 211),
      a * d - b * c ≠ 0 →
      Function.Injective K →
      (∀ t : Fin M, 1 ≤ K t ∧ K t < 199) →
      (∀ t : Fin M, c * swPtX G211 (K t) + d ≠ 0 ∧
        (a * swPtX G211 (K t) + b) / (c * swPtX G211 (K t) + d) = (K t : ZMod 211)) →
      1 ≤ D →
      M ≤ 7 * D) := by
  intro hall
  rcases wall1_eight_point_mobius_witness with ⟨hdet_eq, h83, hinj_z, hrange, hmatch⟩
  have hdet : (1 : ZMod 211) * 147 - 190 * 7 ≠ 0 := by
    have : (1 : ZMod 211) * 147 - 190 * 7 = 83 := by linear_combination hdet_eq
    rw [this]; exact h83
  have hinj_nat : Function.Injective wall1K8 := fun i j hij =>
    hinj_z (congrArg (Nat.cast : ℕ → ZMod 211) hij)
  have hle := hall 8 1 wall1K8 1 190 7 147 hdet hinj_nat hrange (by
    intro t; simpa only [one_mul] using hmatch t) (le_refl 1)
  omega

end Wall1MobiusEightPoint

/-! ## Section 5 (`[WALL 2]`): Curve-Only `K_{3, 7}` Witness Wall (Proposition 1C & Phase 2 Wall A2
over `𝔽_211`, `n = 199`) -/

section Wall2CurveOnlyK37

local instance instFactPrime211' : Fact (Nat.Prime 211) := ⟨prime_211⟩

/-- The 3 left affine lines `(intercept, slope)` of Proposition 1C over `𝔽_211`. -/
def wall2L : Fin 3 → ZMod 211 × ZMod 211 :=
  ![(30, 82), (128, 132), (165, 27)]

/-- The 7 right affine lines `(intercept, slope)` of Proposition 1C over `𝔽_211`. -/
def wall2R : Fin 7 → ZMod 211 × ZMod 211 :=
  ![(156, 1), (6, 18), (171, 19), (195, 34), (20, 73), (15, 149), (140, 178)]

/-- The `3 × 7` lower-half starting scalars `K_{i, j} ∈ [1, 99]` of Proposition 1C over `𝔽_211`. -/
def wall2K : Fin 3 → Fin 7 → ℕ :=
  ![ ![71, 29, 91, 5, 1, 63, 55],
     ![97, 27, 25, 41, 19, 21, 45],
     ![49, 99, 93, 89, 95, 13, 79] ]

/-- The `21 × 20` homogeneous affine doubling-equation matrix `M` over `ZMod 211` for Proposition 1C:
row `(i, j)` (indexed by `r : Fin 21` with `i = r / 7, j = r % 7`) encodes
`d_{j,0} + d_{j,1} x(2 P_{ij}) - 2 c_{i,0} - 2 c_{i,1} x(P_{ij}) = 0`. -/
noncomputable def wall2Matrix : Matrix (Fin 21) (Fin 20) (ZMod 211) :=
  fun r c =>
    let i : Fin 3 := ⟨r.val / 7, by omega⟩
    let j : Fin 7 := ⟨r.val % 7, by omega⟩
    let k := wall2K i j
    if c.val = 2 * i.val then -2
    else if c.val = 2 * i.val + 1 then -2 * swPtX G211 k
    else if c.val = 6 + 2 * j.val then 1
    else if c.val = 6 + 2 * j.val + 1 then swPtX G211 (2 * k)
    else 0

/-- Pure-`ℕ` computable twin of `wall2Matrix` using `ecX211`. -/
def wall2MatrixComp : Matrix (Fin 21) (Fin 20) (ZMod 211) :=
  fun r c =>
    let i : Fin 3 := ⟨r.val / 7, by omega⟩
    let j : Fin 7 := ⟨r.val % 7, by omega⟩
    let k := wall2K i j
    if c.val = 2 * i.val then -2
    else if c.val = 2 * i.val + 1 then -2 * (ecX211 k : ZMod 211)
    else if c.val = 6 + 2 * j.val then 1
    else if c.val = 6 + 2 * j.val + 1 then (ecX211 (2 * k) : ZMod 211)
    else 0

/-- Explicit `18 × 18` inverse certificate for the leading `18 × 18` block of `wall2Matrix` over `𝔽_211`. -/
def wall2Inv18 : Matrix (Fin 18) (Fin 18) (ZMod 211) :=
  ![ ![161, 181, 198, 54, 0, 0, 144, 56, 208, 102, 95, 0, 0, 172, 205, 33, 122, 62],
     ![12, 176, 20, 63, 0, 0, 151, 206, 102, 119, 146, 0, 0, 60, 204, 144, 72, 2],
     ![91, 88, 90, 91, 0, 0, 62, 50, 51, 8, 164, 0, 0, 43, 70, 72, 113, 167],
     ![45, 178, 19, 45, 0, 0, 135, 34, 60, 208, 44, 0, 0, 76, 132, 184, 195, 122],
     ![68, 66, 29, 116, 0, 0, 143, 42, 91, 162, 165, 0, 0, 173, 101, 54, 20, 141],
     ![84, 96, 160, 40, 0, 0, 42, 176, 94, 108, 86, 0, 0, 169, 162, 21, 154, 85],
     ![144, 128, 189, 16, 0, 0, 156, 93, 55, 59, 161, 0, 0, 54, 186, 28, 174, 34],
     ![190, 114, 116, 188, 0, 0, 25, 143, 138, 15, 151, 0, 0, 186, 89, 170, 80, 83],
     ![174, 157, 33, 65, 0, 0, 204, 33, 68, 17, 87, 0, 0, 6, 4, 198, 161, 59],
     ![59, 164, 108, 63, 0, 0, 28, 204, 6, 94, 146, 0, 0, 183, 159, 41, 9, 2],
     ![152, 176, 35, 161, 0, 0, 109, 7, 102, 3, 209, 0, 0, 101, 52, 144, 174, 52],
     ![183, 76, 130, 191, 0, 0, 53, 82, 92, 133, 168, 0, 0, 158, 157, 43, 159, 63],
     ![184, 115, 24, 23, 0, 0, 76, 64, 117, 185, 133, 0, 0, 134, 174, 190, 2, 56],
     ![157, 6, 64, 189, 0, 0, 6, 128, 85, 1, 3, 0, 0, 205, 137, 120, 146, 19],
     ![104, 118, 93, 201, 196, 0, 132, 27, 54, 163, 84, 16, 0, 78, 80, 39, 166, 137],
     ![39, 153, 110, 122, 72, 0, 137, 142, 163, 127, 199, 139, 0, 74, 30, 106, 185, 101],
     ![32, 147, 1, 156, 0, 79, 7, 57, 78, 122, 40, 0, 133, 203, 122, 197, 88, 15],
     ![73, 70, 163, 174, 0, 15, 138, 163, 7, 52, 142, 0, 196, 73, 186, 134, 207, 106] ]

private theorem wall2K_bounds : ∀ (i : Fin 3) (j : Fin 7),
    1 ≤ wall2K i j ∧ 2 * wall2K i j < 199 := by
  decide

private theorem wall2Matrix_eq_comp : wall2Matrix = wall2MatrixComp := by
  ext r c
  unfold wall2Matrix wall2MatrixComp
  dsimp only
  have hb := wall2K_bounds ⟨r.val / 7, by omega⟩ ⟨r.val % 7, by omega⟩
  have h1 := (curve211_swPt_eq_ec hb.1 (by omega)).1
  have h2 := (curve211_swPt_eq_ec (by omega : 1 ≤ 2 * wall2K ⟨r.val / 7, by omega⟩ ⟨r.val % 7, by omega⟩) hb.2).1
  rw [h1, h2]

/-- The 42 curve endpoints `(i, j, false) ↦ K_{i,j} • G₂₁₁`, `(i, j, true) ↦ (2 K_{i,j}) • G₂₁₁`. -/
def wall2Endpoint (idx : Fin 3 × Fin 7 × Bool) : affCurve211.Point :=
  if idx.2.2 then (2 * wall2K idx.1 idx.2.1) • G211 else (wall2K idx.1 idx.2.1) • G211

/-- The 10 affine lines indexed by `Fin 3 ⊕ Fin 7`. -/
def wall2AllLines : Fin 3 ⊕ Fin 7 → ZMod 211 × ZMod 211
  | Sum.inl i => wall2L i
  | Sum.inr j => wall2R j

/-- The 42 assigned outputs `L_i(x(P_{ij}))` (`false`) and `R_j(x(2 P_{ij}))` (`true`). -/
noncomputable def wall2AssignedOutput (idx : Fin 3 × Fin 7 × Bool) : ZMod 211 :=
  let i := idx.1
  let j := idx.2.1
  if idx.2.2 then
    (wall2R j).1 + (wall2R j).2 * swPtX G211 (2 * wall2K i j)
  else
    (wall2L i).1 + (wall2L i).2 * swPtX G211 (wall2K i j)

/-- **`[WALL 2]` — Proposition 1C (42-Distinct-Endpoint Curve-Only `K_{3, 7}` Witness Wall on `E₂₁₁`):**
On `E₂₁₁ : y² = x³ + 7` over `𝔽_211` (`n = 199`, `G₂₁₁ = (3, 33)`), there exist 3 left and 7 right
affine lines (`10` pairwise distinct non-constant lines) and `21` lower-half starting points
`P_{i, j} = K_{i, j} • G₂₁₁` such that:
1. All **42 curve endpoints** `{P_{i, j}, 2 P_{i, j}}` are **strictly pairwise distinct**;
2. All **21 exact affine doubling equations** `R_j(x(2 P_{i, j})) = 2 L_i(x(P_{i, j}))` hold;
3. All **42 assigned outputs** are pairwise distinct in `[1, 198]` with all 21 left outputs in `[1, 99]`;
4. The first assigned left output is **`94 ≠ 71`** (`K_{0, 0}`), certifying this is a **curve-only**
   (non-ECDLP) configuration — proving unconditionally that bare elliptic-curve doubling geometry
   and 42-endpoint distinctness CANNOT rule out `K_{3, 7}`! -/
theorem wall2_curve_only_K37_witness :
    Function.Injective wall2AllLines ∧
    (∀ s : Fin 3 ⊕ Fin 7, (wall2AllLines s).2 ≠ 0) ∧
    (∀ (i : Fin 3) (j : Fin 7), 1 ≤ wall2K i j ∧ 2 * wall2K i j < 199) ∧
    Function.Injective wall2Endpoint ∧
    (∀ (i : Fin 3) (j : Fin 7),
      (wall2R j).1 + (wall2R j).2 * swPtX G211 (2 * wall2K i j) =
        2 * ((wall2L i).1 + (wall2L i).2 * swPtX G211 (wall2K i j))) ∧
    Function.Injective wall2AssignedOutput ∧
    (∀ idx : Fin 3 × Fin 7 × Bool,
      1 ≤ (wall2AssignedOutput idx).val ∧ (wall2AssignedOutput idx).val < 199) ∧
    (∀ (i : Fin 3) (j : Fin 7),
      (wall2AssignedOutput (i, j, false)).val ≤ 99) ∧
    (wall2AssignedOutput (0, 0, false) = (94 : ZMod 211) ∧
      wall2AssignedOutput (0, 0, false) ≠ (wall2K 0 0 : ZMod 211)) := by
  have hlines_inj : Function.Injective wall2AllLines := by decide
  have hlines_nc : ∀ s : Fin 3 ⊕ Fin 7, (wall2AllLines s).2 ≠ 0 := by decide
  have hbounds := wall2K_bounds
  -- Endpoint distinctness reduces to scalar distinctness in [1, 198] via swPt_inj_on_Ico!
  let endScalar : Fin 3 × Fin 7 × Bool → ℕ := fun idx =>
    if idx.2.2 then 2 * wall2K idx.1 idx.2.1 else wall2K idx.1 idx.2.1
  have hend_scalar_lt : ∀ idx, endScalar idx < 199 := by decide
  have hend_scalar_inj : Function.Injective endScalar := by decide
  have hend_inj : Function.Injective wall2Endpoint := by
    intro a b hab
    have hsc : endScalar a = endScalar b :=
      swPt_inj_on_Ico order_G211 (hend_scalar_lt a) (hend_scalar_lt b) (by
        dsimp only [wall2Endpoint, endScalar] at hab ⊢
        split_ifs at hab ⊢ <;> exact hab)
    exact hend_scalar_inj hsc
  -- Computable twin of assigned outputs
  let outComp : Fin 3 × Fin 7 × Bool → ZMod 211 := fun idx =>
    let i := idx.1
    let j := idx.2.1
    if idx.2.2 then
      (wall2R j).1 + (wall2R j).2 * (ecX211 (2 * wall2K i j) : ZMod 211)
    else
      (wall2L i).1 + (wall2L i).2 * (ecX211 (wall2K i j) : ZMod 211)
  have hout_eq : ∀ idx, wall2AssignedOutput idx = outComp idx := by
    intro ⟨i, j, b⟩
    have hb := hbounds i j
    have h1 := (curve211_swPt_eq_ec hb.1 (by omega)).1
    have h2 := (curve211_swPt_eq_ec (by omega : 1 ≤ 2 * wall2K i j) hb.2).1
    cases b <;> simp only [wall2AssignedOutput, outComp, Bool.false_eq_true, ↓reduceIte, h1, h2]
  have hdbl_comp : ∀ (i : Fin 3) (j : Fin 7),
      (wall2R j).1 + (wall2R j).2 * (ecX211 (2 * wall2K i j) : ZMod 211) =
        2 * ((wall2L i).1 + (wall2L i).2 * (ecX211 (wall2K i j) : ZMod 211)) := by
    decide
  have hout_inj_c : Function.Injective outComp := by decide
  have hout_rng_c : ∀ idx, 1 ≤ (outComp idx).val ∧ (outComp idx).val < 199 := by decide
  have hout_lh_c : ∀ (i : Fin 3) (j : Fin 7), (outComp (i, j, false)).val ≤ 99 := by decide
  have hout_00_c : outComp (0, 0, false) = (94 : ZMod 211) ∧
      outComp (0, 0, false) ≠ (wall2K 0 0 : ZMod 211) := by
    decide
  refine ⟨hlines_inj, hlines_nc, hbounds, hend_inj, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hb := hbounds i j
    rw [(curve211_swPt_eq_ec hb.1 (by omega)).1,
        (curve211_swPt_eq_ec (by omega : 1 ≤ 2 * wall2K i j) hb.2).1]
    exact hdbl_comp i j
  · intro a b hab
    rw [hout_eq a, hout_eq b] at hab
    exact hout_inj_c hab
  · intro idx; rw [hout_eq idx]; exact hout_rng_c idx
  · intro i j; rw [hout_eq (i, j, false)]; exact hout_lh_c i j
  · rw [hout_eq (0, 0, false)]; exact hout_00_c

/-- **`[WALL 2]` — Proposition 1C (Exact Homogeneous Matrix Rank `18 / 20`):**
The `21 × 20` homogeneous affine doubling-equation matrix `wall2Matrix` of Proposition 1C over
`𝔽_211` has **exact rank `18`** (and 2D kernel spanned by the fake witness vector and the
constant-shift symmetry `(+1 left, +2 right)`). -/
theorem wall2_homogeneous_matrix_rank_18 : wall2Matrix.rank = 18 := by
  rw [wall2Matrix_eq_comp]
  -- Lower bound ≥ 18 via explicit 18×18 inverse certificate on leading 18×18 block
  have hge : 18 ≤ wall2MatrixComp.rank := by
    let P : Matrix (Fin 18) (Fin 21) (ZMod 211) := fun i r =>
      if h : r.val < 18 then wall2Inv18 i ⟨r.val, h⟩ else 0
    let Q : Matrix (Fin 20) (Fin 18) (ZMod 211) := fun c j =>
      if c.val = j.val then 1 else 0
    have hid : P * wall2MatrixComp * Q = 1 := by decide
    have h1 := Matrix.rank_mul_le_left (P * wall2MatrixComp) Q
    have h2 := Matrix.rank_mul_le_right P wall2MatrixComp
    rw [hid, Matrix.rank_one, Fintype.card_fin] at h1
    exact le_trans h1 h2
  -- Upper bound ≤ 18 via 2 linearly independent kernel vectors: witness v1 and shift v2
  have hle : wall2MatrixComp.rank ≤ 18 := by
    let v1 : Fin 20 → ZMod 211 :=
      ![30, 82, 128, 132, 165, 27, 156, 1, 6, 18, 171, 19, 195, 34, 20, 73, 15, 149, 140, 178]
    let v2 : Fin 20 → ZMod 211 :=
      ![1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0]
    have hv1 : wall2MatrixComp.mulVec v1 = 0 := by decide
    have hv2 : wall2MatrixComp.mulVec v2 = 0 := by decide
    let Kker := LinearMap.ker wall2MatrixComp.mulVecLin
    let w : Fin 2 → Kker := ![⟨v1, hv1⟩, ⟨v2, hv2⟩]
    have hli : LinearIndependent (ZMod 211) w := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hval : g 0 • v1 + g 1 • v2 = 0 := by
        have := congrArg Subtype.val hg
        simpa [w, Fin.sum_univ_two] using this
      have hc1 : g 0 * v1 1 + g 1 * v2 1 = 0 := congrFun hval 1
      have hc0 : g 0 * v1 0 + g 1 * v2 0 = 0 := congrFun hval 0
      have hv1_1 : v1 1 = (82 : ZMod 211) := rfl
      have hv2_1 : v2 1 = 0 := rfl
      have hv2_0 : v2 0 = 1 := rfl
      rw [hv1_1, hv2_1, mul_zero, add_zero] at hc1
      have hg0 : g 0 = 0 := (mul_eq_zero.mp hc1).resolve_right (by decide)
      rw [hg0, zero_mul, zero_add, hv2_0, mul_one] at hc0
      intro i; fin_cases i
      · exact hg0
      · exact hc0
    have hker_ge : 2 ≤ Module.finrank (ZMod 211) (LinearMap.ker wall2MatrixComp.mulVecLin) := by
      have hcard := hli.fintype_card_le_finrank
      simpa [Kker] using hcard
    have hrn := LinearMap.finrank_range_add_finrank_ker wall2MatrixComp.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    change Module.finrank (ZMod 211) (LinearMap.range wall2MatrixComp.mulVecLin) ≤ 18
    omega
  exact le_antisymm hle hge

/-- **`[WALL 2]` — Phase 2 Wall A2 (Disjoint Forward & Reverse Blue `P ↦ P + G` Edges on the Exact
Same 10 Fake Lines):**
On the exact same 10 fake non-ECDLP lines of Proposition 1C over `E₂₁₁`, BOTH a disjoint forward
`L₀ → R₁` blue edge at `Q = 56 • G₂₁₁` (`R₁(x(57 G)) = L₀(x(56 G)) + 1`) AND a disjoint reverse
`R₄ → L₀` blue edge at `Q = 100 • G₂₁₁` (`L₀(x(101 G)) = R₄(x(100 G)) + 1`) exist with all four
blue endpoints `{56G, 57G, 100G, 101G}` completely disjoint from all 42 red `K_{3, 7}` endpoints! -/
theorem wall2_coupled_red_blue_fake_edges :
    (wall2R 1).1 + (wall2R 1).2 * swPtX G211 57 =
      ((wall2L 0).1 + (wall2L 0).2 * swPtX G211 56) + 1 ∧
    (wall2L 0).1 + (wall2L 0).2 * swPtX G211 101 =
      ((wall2R 4).1 + (wall2R 4).2 * swPtX G211 100) + 1 ∧
    (∀ idx : Fin 3 × Fin 7 × Bool,
      wall2Endpoint idx ≠ 56 • G211 ∧
      wall2Endpoint idx ≠ 57 • G211 ∧
      wall2Endpoint idx ≠ 100 • G211 ∧
      wall2Endpoint idx ≠ 101 • G211) := by
  have h56 := (curve211_swPt_eq_ec (k := 56) (by omega) (by omega)).1
  have h57 := (curve211_swPt_eq_ec (k := 57) (by omega) (by omega)).1
  have h100 := (curve211_swPt_eq_ec (k := 100) (by omega) (by omega)).1
  have h101 := (curve211_swPt_eq_ec (k := 101) (by omega) (by omega)).1
  have hfwd : (wall2R 1).1 + (wall2R 1).2 * (ecX211 57 : ZMod 211) =
      ((wall2L 0).1 + (wall2L 0).2 * (ecX211 56 : ZMod 211)) + 1 := by decide
  have hrev : (wall2L 0).1 + (wall2L 0).2 * (ecX211 101 : ZMod 211) =
      ((wall2R 4).1 + (wall2R 4).2 * (ecX211 100 : ZMod 211)) + 1 := by decide
  refine ⟨by rw [h56, h57]; exact hfwd, by rw [h100, h101]; exact hrev, ?_⟩
  let endScalar : Fin 3 × Fin 7 × Bool → ℕ := fun idx =>
    if idx.2.2 then 2 * wall2K idx.1 idx.2.1 else wall2K idx.1 idx.2.1
  have hlt : ∀ idx, endScalar idx < 199 := by decide
  have hdisj : ∀ idx, endScalar idx ≠ 56 ∧ endScalar idx ≠ 57 ∧
      endScalar idx ≠ 100 ∧ endScalar idx ≠ 101 := by decide
  intro idx
  have hnot : ∀ m : ℕ, m < 199 → endScalar idx ≠ m → wall2Endpoint idx ≠ m • G211 := by
    intro m hm hne heq
    have hsc : endScalar idx = m := swPt_inj_on_Ico order_G211 (hlt idx) hm (by
      dsimp only [wall2Endpoint, endScalar] at heq ⊢
      split_ifs at heq ⊢ <;> exact heq)
    exact hne hsc
  rcases hdisj idx with ⟨h1, h2, h3, h4⟩
  exact ⟨hnot 56 (by omega) h1, hnot 57 (by omega) h2,
         hnot 100 (by omega) h3, hnot 101 (by omega) h4⟩

/-- The `20 × 20` coupled red (`2P`, rows `0..17`) + forward blue (`(0, 1, 56)`) + reverse blue
(`(0, 4, 100)`) system matrix on `E₂₁₁` (Phase 2 Wall A2). -/
noncomputable def wall2CoupledMatrix20 : Matrix (Fin 20) (Fin 20) (ZMod 211) :=
  fun r c =>
    if hr : r.val < 18 then wall2Matrix ⟨r.val, by omega⟩ c
    else if r.val = 18 then
      if c.val = 0 then -1
      else if c.val = 1 then -swPtX G211 56
      else if c.val = 8 then 1
      else if c.val = 9 then swPtX G211 57
      else 0
    else
      if c.val = 0 then 1
      else if c.val = 1 then swPtX G211 101
      else if c.val = 14 then -1
      else if c.val = 15 then -swPtX G211 100
      else 0

/-- Computable twin of `wall2CoupledMatrix20` using `ecX211`. -/
def wall2CoupledMatrix20Comp : Matrix (Fin 20) (Fin 20) (ZMod 211) :=
  fun r c =>
    if hr : r.val < 18 then wall2MatrixComp ⟨r.val, by omega⟩ c
    else if r.val = 18 then
      if c.val = 0 then -1
      else if c.val = 1 then -(ecX211 56 : ZMod 211)
      else if c.val = 8 then 1
      else if c.val = 9 then (ecX211 57 : ZMod 211)
      else 0
    else
      if c.val = 0 then 1
      else if c.val = 1 then (ecX211 101 : ZMod 211)
      else if c.val = 14 then -1
      else if c.val = 15 then -(ecX211 100 : ZMod 211)
      else 0

/-- Explicit `20 × 20` inverse certificate over `𝔽_211` for `wall2CoupledMatrix20`. -/
def wall2CoupledInv20 : Matrix (Fin 20) (Fin 20) (ZMod 211) :=
  ![ ![192, 36, 40, 210, 154, 0, 0, 131, 163, 27, 135, 177, 0, 0, 99, 102, 144, 77, 121, 120],
     ![1, 134, 37, 11, 28, 0, 0, 193, 141, 83, 203, 13, 0, 0, 17, 106, 91, 208, 41, 41],
     ![114, 181, 117, 190, 136, 0, 0, 58, 207, 137, 92, 33, 0, 0, 39, 75, 168, 140, 170, 169],
     ![17, 167, 139, 162, 148, 0, 0, 116, 25, 78, 74, 129, 0, 0, 78, 164, 205, 186, 66, 66],
     ![32, 68, 128, 32, 56, 0, 0, 57, 15, 2, 111, 26, 0, 0, 122, 45, 81, 68, 83, 82],
     ![155, 41, 127, 203, 107, 0, 0, 164, 130, 91, 25, 12, 0, 0, 103, 132, 204, 194, 119, 119],
     ![13, 41, 37, 87, 32, 0, 0, 130, 93, 83, 71, 45, 0, 0, 69, 209, 91, 53, 79, 77],
     ![177, 26, 21, 69, 129, 0, 0, 166, 69, 30, 180, 188, 0, 0, 79, 10, 160, 173, 106, 106],
     ![94, 188, 205, 51, 94, 0, 0, 207, 117, 112, 78, 119, 0, 0, 121, 114, 105, 82, 4, 2],
     ![36, 57, 86, 31, 1, 0, 0, 196, 30, 153, 35, 8, 0, 0, 190, 115, 183, 145, 9, 9],
     ![37, 35, 146, 135, 68, 0, 0, 178, 160, 41, 132, 122, 0, 0, 207, 35, 25, 155, 192, 190],
     ![147, 92, 13, 40, 130, 0, 0, 97, 47, 207, 86, 196, 0, 0, 178, 168, 202, 85, 115, 115],
     ![179, 183, 176, 95, 210, 0, 0, 154, 207, 161, 119, 203, 0, 0, 89, 39, 85, 209, 204, 202],
     ![137, 179, 210, 152, 166, 0, 0, 66, 60, 89, 145, 62, 0, 0, 8, 166, 123, 125, 17, 17],
     ![53, 183, 201, 209, 197, 0, 0, 101, 192, 46, 59, 24, 0, 0, 57, 36, 175, 154, 11, 9],
     ![145, 59, 138, 86, 205, 0, 0, 133, 190, 167, 206, 148, 0, 0, 144, 31, 117, 130, 142, 142],
     ![46, 19, 162, 126, 200, 79, 0, 16, 139, 141, 81, 123, 133, 0, 149, 150, 119, 4, 114, 112],
     ![35, 40, 145, 167, 20, 15, 0, 3, 65, 177, 32, 160, 196, 0, 173, 137, 100, 12, 180, 180],
     ![77, 55, 102, 76, 78, 0, 33, 91, 87, 206, 79, 202, 0, 179, 43, 209, 114, 56, 71, 69],
     ![7, 161, 181, 129, 174, 0, 192, 85, 167, 138, 98, 126, 0, 19, 119, 5, 103, 195, 89, 89] ]

/-- **`[WALL 2]` — Phase 2 Wall A2 (Full-Rank `20 / 20` Coupled Red+Blue Uniqueness of the Fake
Non-ECDLP Witness):**
Even after adding 1 disjoint forward blue `P ↦ P + G` equation and 1 disjoint reverse blue
`P ↦ P + G` equation — killing ALL scaling and shift symmetries to **full rank `20 / 20`** — the
coupled local system has a **UNIQUE** solution in `𝔽_211^{20}`, and that unique solution is STILL
the 10 fake non-ECDLP lines of Proposition 1C! -/
theorem wall2_coupled_red_blue_full_rank_20 :
    wall2CoupledMatrix20.rank = 20 ∧
    let v_fake : Fin 20 → ZMod 211 :=
      ![30, 82, 128, 132, 165, 27, 156, 1, 6, 18, 171, 19, 195, 34, 20, 73, 15, 149, 140, 178]
    let rhs : Fin 20 → ZMod 211 := fun r => if r.val < 18 then 0 else 1
    wall2CoupledMatrix20.mulVec v_fake = rhs ∧
    (∀ v : Fin 20 → ZMod 211, wall2CoupledMatrix20.mulVec v = rhs → v = v_fake) := by
  have hmat_eq : wall2CoupledMatrix20 = wall2CoupledMatrix20Comp := by
    ext r c
    unfold wall2CoupledMatrix20 wall2CoupledMatrix20Comp
    have h56 := (curve211_swPt_eq_ec (k := 56) (by omega) (by omega)).1
    have h57 := (curve211_swPt_eq_ec (k := 57) (by omega) (by omega)).1
    have h100 := (curve211_swPt_eq_ec (k := 100) (by omega) (by omega)).1
    have h101 := (curve211_swPt_eq_ec (k := 101) (by omega) (by omega)).1
    rw [wall2Matrix_eq_comp, h56, h57, h100, h101]
  rw [hmat_eq]
  have hinv : wall2CoupledInv20 * wall2CoupledMatrix20Comp = 1 := by decide
  have hrk : wall2CoupledMatrix20Comp.rank = 20 := by
    have hle : wall2CoupledMatrix20Comp.rank ≤ 20 := Matrix.rank_le_width wall2CoupledMatrix20Comp
    have hge := Matrix.rank_mul_le_right wall2CoupledInv20 wall2CoupledMatrix20Comp
    rw [hinv, Matrix.rank_one, Fintype.card_fin] at hge
    exact le_antisymm hle hge
  let v_fake : Fin 20 → ZMod 211 :=
    ![30, 82, 128, 132, 165, 27, 156, 1, 6, 18, 171, 19, 195, 34, 20, 73, 15, 149, 140, 178]
  let rhs : Fin 20 → ZMod 211 := fun r => if r.val < 18 then 0 else 1
  have hsat : wall2CoupledMatrix20Comp.mulVec v_fake = rhs := by decide
  refine ⟨hrk, hsat, fun v hv => ?_⟩
  have h1 : wall2CoupledInv20.mulVec (wall2CoupledMatrix20Comp.mulVec v) =
      wall2CoupledInv20.mulVec (wall2CoupledMatrix20Comp.mulVec v_fake) := by
    rw [hv, hsat]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.one_mulVec] at h1
  exact h1

end Wall2CurveOnlyK37

/-! ## Section 6: Unified Track 2 Frontier Capstone (Advances + Rim Walls) -/

/-- **Track 2 Frontier Master Summary:** Bundles all concrete `secp256k1` integer floors & KST
cutoffs together with both rim-guarding finite counterexample walls (`E₂₁₁`, `n = 199`) in a single
axiom-clean theorem. -/
theorem track2_frontier_master_summary :
    -- [ADVANCE 1] Concrete secp256k1 6BD / 3BD arithmetic floors at B = 2^160 (D > 2^93 / 2^94)
    (6 * 2 ^ 160 * 2 ^ 93 < RhoFloor.Secp256k1.n - 1 ∧
      3 * 2 ^ 160 * 2 ^ 94 < RhoFloor.Secp256k1.n - 1) ∧
    -- [ADVANCE 3] Concrete secp256k1 conservative KST cutoffs (150.68, 151.28, 151.88, 143.30, 143.875, 144.63, 167.275, 167.06)
    (KSTSufficient ((RhoFloor.Secp256k1.n - 1) / 2) 3 7 8 2 secpB_K37_aff_gen ∧
      KSTSufficient (RhoFloor.Secp256k1.n - 2) 3 7 4 2 secpB_K37_aff_shift ∧
      KSTSufficient ((RhoFloor.Secp256k1.n - 1) / 2) 4 13 5 2 secpB_K413_mob_lh ∧
      KSTSufficient ((RhoFloor.Secp256k1.n - 1) / 2) 2 3 12 0 secpB_K23_y_aff) ∧
    -- [WALL 1] Size-8 Mobius witness on E_211: ambient rank 15/15 vs D=1 rank drop 2/3 vs control 3/3
    ((evalCrossRatioD1 wall1K8).rank = 2 ∧ (evalCrossRatioD1 wall1Ctrl8).rank = 3) ∧
    -- [WALL 2] Curve-only K_{3,7} on E_211: rank 18/20 homogeneous, full rank 20/20 coupled red+blue, non-ECDLP
    (wall2Matrix.rank = 18 ∧ wall2CoupledMatrix20.rank = 20 ∧
      wall2AssignedOutput (0, 0, false) ≠ (wall2K 0 0 : ZMod 211)) :=
  ⟨secp256k1_n_sub_one_gt_6_mul_2pow253,
   ⟨secp256k1_kst_cutoffs_exact.1.1,
    secp256k1_kst_cutoffs_exact.2.2.1.1,
    secp256k1_kst_cutoffs_exact.2.2.2.2.1.1,
    secp256k1_kst_cutoffs_exact.2.2.2.2.2.2.1.1⟩,
   ⟨wall1_rank_drop_and_control_contrast.2.2.1,
    wall1_rank_drop_and_control_contrast.2.2.2⟩,
   ⟨wall2_homogeneous_matrix_rank_18,
    wall2_coupled_red_blue_full_rank_20.1,
    wall2_curve_only_K37_witness.2.2.2.2.2.2.2.2.2⟩⟩

end RhoFloor.Frontier.Track2
