module

public import RhoFloor.AlgebraicBooleanBridgeFloor
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Structured Silicon Scissor Cuts: Smashing the `k = 125` Wall with Real Algebraic & Geometric Cuts

In Wave 19, `RhoFloor.AlgebraicBooleanBridgeFloor` established the first unconditional
"Rubber Sheet + `k` Scissor Cuts" suspension bridge (`2^(252 - 2k) < D` through `k ≤ 125` on
Bitcoin's `secp256k1` and `2^(380 - 2k) < D` through `k ≤ 189` across all five 384-bit
`secp384k1` candidates). That bridge stopped at `k = 125` solely because every cut was an
**omnipotent Boolean genie** allowed to shatter the curve into `2^k` arbitrary pieces.

Real silicon branch primitives — algebraic equality/zero-tests (`P(x, y) = 0`), 1D integer
threshold/range comparisons (`val(x) < c` or `val(y) < c`), 2D/`d`-D linear-threshold / hyperplane
cuts (`a x + b y < c`), and degree-`δ` polynomial-threshold cuts — do **not** shatter the curve
into `2^k` arbitrary shards. This module formalizes all four structured cut families, smashes the
`k = 125` wall by more than `10^{34}×` (`k = 2^{120}` zero-tests, `k = 2^{124}` 1D thresholds,
`k = 2^{61}` 2D LTFs on `secp256k1`; `k = 2^{180}`, `2^{188}`, `2^{93}` across all five
`secp384k1` curves), pinpoints the exact `MSB` vs. `LSB` geometric knife-edge, and passes Paul's
anomalous `n = p` and smooth `#E = 6` loophole tests.

## Architecture

0. **Section 0 — Generalized `R`-Region Piecewise Rational Engine:**
   * `exists_large_region_piece` (exact pigeonhole over any finite realized-region image of size `≤ R`)
     and `j0_region_bound_sharp` (wiring any `R`-region partition with `E` peeled points directly
     into `AlgebraicBooleanBridgeFloor.j0_lange_winterhof_rat_bound_sharp`).

1. **Section 1 (Pillar 1) — Curve Bézout Root Counting & Adaptive Algebraic Zero-Test Trees / DAGs:**
   * Proves the exact cubic-curve Bézout theorem `j0_poly_zeros_card_le`: every bivariate polynomial
     `P ∈ 𝔽_p[X, Y]` not identically vanishing on `y² = x³ + b` has at most **`3 * P.totalDegree`**
     zeros on `⟨G⟩ \ {0}` (using multiplicity-2 norm counting `N = A² - (X³ + b) B²`).
   * Formalizes polymorphic adaptive zero-test trees `AlgZeroTestNode p α` (instantiated to rational
     leaves `AlgZeroTestTree p`, depth-tracked `AlgZeroTestExprTree p`, and sequential fan-out
     `AlgZeroTestDAG p w k`) and proves generic-path survival (`n - 1 ≤ |S| + 6 * d_test * k` for
     rational tests, `3 * d_test * k` for polynomial tests — ZERO `2^k` blowup!).
   * On **`secp256k1`**: even **`k = 2^{120}`** adaptive zero-tests of degree `d_test ≤ 2^{120}`
     force **`2^{252} < D`** (hence `> 2^{250}`) and depth **`≥ 253`** (hence `≥ 251`).
   * Across **all five `secp384k1` candidates**: even **`k = 2^{180}`** adaptive zero-tests of
     degree `d_test ≤ 2^{180}` force **`2^{380} < D`** (hence `> 2^{378}`) and depth **`≥ 381`**
     (hence `≥ 379`).

2. **Section 2 (Pillar 2) — 1D Interval / Threshold Comparison Scissors (`k = 2^{124}` / `2^{188}`):**
   * Proves the exact 1D interval arrangement bound `card_image_threshold_le`: any `k` threshold
     comparisons `x < c_1, ..., x < c_k` realize at most **`k + 1`** distinct Boolean signatures
     (proved via Hamming-weight injectivity on monotone threshold sets).
   * Formalizes `Threshold1DCircuit p k` and sequential/adaptive `Threshold1DDAG p w k`.
   * Proves general `secp256k1` floor **`2^{252} < (k + 1)^2 * D`** for every `k + 1 ≤ 2^{125}`,
     with concrete milestones at `k = 1,000,000` (`D > 2^{212}`, `depth ≥ 213`), `k = 2^{60}`
     (`D > 2^{132} > 2^{131}`, `depth ≥ 133 ≥ 132`), `k = 2^{124}` (`21 ≤ D`, `5 ≤ depth`), and
     `k = 2^{125}` (`5 ≤ D`, `3 ≤ depth`), plus `k ≤ 2^{188}` (`21 ≤ D`) / `2^{189}` (`5 ≤ D`)
     across all five `secp384k1` candidates.

3. **Section 3 (Pillar 3) — Buck (1943) / Zaslavsky Hyperplane Arrangement Bound, 2D LTFs & Veronese
   Polynomial-Threshold Scissors:**
   * Proves the genuine general-dimension hyperplane arrangement bound
     `hyperplane_arrangement_sign_patterns_le` over `ℝ` (with zero general-position assumptions!):
     any `k` affine hyperplanes in `ℝ^d` realize at most **`∑ j ∈ range (d + 1), C(k, j)`**
     Boolean sign vectors (by induction on `(k, d)` via convex interpolation onto `ker L_{k+1}`
     and Pascal's identity).
   * Specializes to 2D linear-threshold cuts `a_i · val(x) + b_i · val(y) < c_i` (`R ≤ k(k+1)/2 + 1`):
     on `secp256k1`, `k = 2^{30}` forces `D > 2^{134} > 2^{132}` (`depth ≥ 135 ≥ 133`), `k = 2^{61}`
     forces `1365 ≤ D` (`depth ≥ 11`), and `k = 2^{63}` still forces `5 ≤ D`; on all five
     `secp384k1` candidates, `k = 2^{93}` forces `1365 ≤ D` (`depth ≥ 11`) and `k = 2^{95}` forces
     `5 ≤ D`.
   * Lifts via the Veronese map into `d = C(δ + 2, 2) - 1` dimensions for degree-`δ`
     polynomial-threshold cuts (`k ≤ 2^{124 / d}` on `secp256k1`, `k ≤ 2^{188 / d}` on `secp384k1`).

4. **Section 4 (Pillar 4A) — Unified Mixed Structured + Genie Master Bridge:**
   * Unifies `k_eq` algebraic zero-tests + `k_1d` 1D thresholds + `k_2d` 2D LTFs + `k_genie`
     omnipotent genie cuts (`R_total = (k_1d + 1) * (k_2d * (k_2d + 1) / 2 + 1) * 2 ^ k_genie`,
     after peeling `≤ 6 * d_test * k_eq` points), with a showcase simultaneous milestone.

5. **Section 5 (Pillar 4B & 4C) — Exact `MSB` vs. `LSB` Geometric Knife-Edge & Paul's Loophole Test:**
   * Proves top-`b`-bit `MSB` prefix checks (`val(x) / 2^{256 - b} = r` or `< r`) realize at most
     `k + 1` (and `≤ 2^b`) regions, surviving through `k = 2^{124}` on `secp256k1`, whereas `k`
     `LSB` / bit-extraction cuts (`val(x).testBit j`) explicitly shatter all **`2^k`** patterns on
     `0 .. 2^k - 1` (and on `ZMod Secp256k1.p` for every `k ≤ 255`).
   * Passes Paul's Loophole Test on both anomalous `n = p` (`k = 0`, degree `1`, via
     `anomalous_zero_cut_degree_one_collapse`, transparently noting the post-isomorphism coordinate)
     and smooth `#E = 6` (`WeakCurveEdge.smoothCurve5`, both `k_genie = 3` CRT and pure-structured
     zero-genie `k_1d = 4` on raw affine `(x, y)`).
-/

@[expose] public section

set_option exponentiation.threshold 1024

namespace RhoFloor.StructuredScissorBridgeFloor

open scoped Polynomial
open RhoFloor.AlgebraicBooleanBridgeFloor

/-! ## Section 0: Generalized `R`-Region Piecewise Rational Engine -/

/-- **Generalized Pigeonhole Surviving-Region Lemma (`exists_large_region_piece`):**
For any finite domain `Ω : Finset α`, any region classifier `sig : α → ι` into a type with
decidable equality, and any upper bound `R : ℕ` on the number of realized regions
`(Ω.image sig).card ≤ R`, if `Ω` is nonempty then some realized region `r ∈ Ω.image sig` captures
a piece `S := Ω.filter (fun a => sig a = r)` with **`Ω.card ≤ R * S.card`**. -/
theorem exists_large_region_piece {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (Ω : Finset α) (sig : α → ι) (R : ℕ) (hR : (Ω.image sig).card ≤ R) (hΩ : Ω.Nonempty) :
    ∃ r ∈ Ω.image sig, Ω.card ≤ R * (Ω.filter fun a => sig a = r).card := by
  have himg_ne : (Ω.image sig).Nonempty := hΩ.image sig
  obtain ⟨r, hr_mem, hr_max⟩ := Finset.exists_max_image (Ω.image sig)
    (fun c => (Ω.filter fun a => sig a = c).card) himg_ne
  refine ⟨r, hr_mem, ?_⟩
  have hpart : Ω = (Ω.image sig).biUnion (fun c => Ω.filter fun a => sig a = c) := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro ha
      exact ⟨sig a, ⟨a, ha, rfl⟩, ha, rfl⟩
    · rintro ⟨_, _, ha, _⟩
      exact ha
  have hcard_eq : Ω.card = ∑ c ∈ Ω.image sig, (Ω.filter fun a => sig a = c).card := by
    conv_lhs => rw [hpart]
    rw [Finset.card_biUnion]
    intro c₁ _ c₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  calc Ω.card
      = ∑ c ∈ Ω.image sig, (Ω.filter fun a => sig a = c).card := hcard_eq
    _ ≤ ∑ _c ∈ Ω.image sig, (Ω.filter fun a => sig a = r).card :=
        Finset.sum_le_sum fun c hc => hr_max c hc
    _ = (Ω.image sig).card * (Ω.filter fun a => sig a = r).card := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ R * (Ω.filter fun a => sig a = r).card := Nat.mul_le_mul_right _ hR

/-- **Master `R`-Region Sharp Riemann–Roch Bound on Any Prime-Order `j = 0` Curve:**
Given any subset `Ω ⊆ {1, ..., n - 1}` covered by at most `R` realized regions, where each region
uses a single rational function `(num r, den r)` of total degree `≤ D` matching discrete log on
`y² = x³ + b`:
1. Always (`n < 2 * p`): **`Ω.card * (Ω.card - 3 * R) ≤ 2 * R ^ 2 * (n - 1) * (6 * D + 2)`**.
2. When `n < p`: **`Ω.card * (Ω.card - R) ≤ 2 * R ^ 2 * (n - 1) * (6 * D + 2)`**. -/
theorem j0_region_bound_sharp {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    {ι : Type*} [DecidableEq ι]
    (Ω : Finset ℕ) (hΩ_sub : Ω ⊆ Finset.Icc 1 (n - 1))
    (sig : ℕ → ι) (R D : ℕ) (hR : (Ω.image sig).card ≤ R)
    (num den : ι → MvPolynomial (Fin 2) (ZMod p))
    (hdeg : ∀ r ∈ Ω.image sig, max (num r).totalDegree (den r).totalDegree ≤ D)
    (hmatch : ∀ m ∈ Ω, J0RatMatchesAt G (num (sig m)) (den (sig m)) m) :
    Ω.card * (Ω.card - 3 * R) ≤ 2 * R ^ 2 * (n - 1) * (6 * D + 2) ∧
    (n < p → Ω.card * (Ω.card - R) ≤ 2 * R ^ 2 * (n - 1) * (6 * D + 2)) := by
  by_cases hΩ : Ω.Nonempty
  · obtain ⟨r, hr_mem, hr_card⟩ := exists_large_region_piece Ω sig R hR hΩ
    set S : Finset ℕ := Ω.filter fun m => sig m = r
    have hS_sub : S ⊆ Finset.Icc 1 (n - 1) :=
      Finset.Subset.trans (Finset.filter_subset _ _) hΩ_sub
    have hS_match : ∀ m ∈ S, J0RatMatchesAt G (num r) (den r) m := by
      intro m hm
      simp only [S, Finset.mem_filter] at hm
      have h := hmatch m hm.1
      rwa [hm.2] at h
    have hlw := j0_lange_winterhof_rat_bound_sharp hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p
      (num r) (den r) S hS_sub hS_match
    have hdeg_r := hdeg r hr_mem
    constructor
    · have hlw1 : S.card * (S.card - 3) ≤ 2 * (n - 1) * (6 * D + 2) :=
        le_trans hlw.1 (Nat.mul_le_mul_left _ (by omega))
      have hsub : Ω.card - 3 * R ≤ R * (S.card - 3) := by
        rw [Nat.mul_sub_left_distrib, mul_comm R 3]; omega
      calc Ω.card * (Ω.card - 3 * R)
          ≤ (R * S.card) * (R * (S.card - 3)) := Nat.mul_le_mul hr_card hsub
        _ = R ^ 2 * (S.card * (S.card - 3)) := by ring
        _ ≤ R ^ 2 * (2 * (n - 1) * (6 * D + 2)) := Nat.mul_le_mul_left _ hlw1
        _ = 2 * R ^ 2 * (n - 1) * (6 * D + 2) := by ring
    · intro hn_lt_p
      have hlw2 : S.card * (S.card - 1) ≤ 2 * (n - 1) * (6 * D + 2) :=
        le_trans (hlw.2 hn_lt_p) (Nat.mul_le_mul_left _ (by omega))
      have hsub : Ω.card - R ≤ R * (S.card - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]; omega
      calc Ω.card * (Ω.card - R)
          ≤ (R * S.card) * (R * (S.card - 1)) := Nat.mul_le_mul hr_card hsub
        _ = R ^ 2 * (S.card * (S.card - 1)) := by ring
        _ ≤ R ^ 2 * (2 * (n - 1) * (6 * D + 2)) := Nat.mul_le_mul_left _ hlw2
        _ = 2 * R ^ 2 * (n - 1) * (6 * D + 2) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hΩ
    subst hΩ
    simp

/-- Full-domain (`Ω = {1, ..., n - 1}`) specialization of `j0_region_bound_sharp`. -/
theorem j0_full_region_bound_sharp {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    {ι : Type*} [DecidableEq ι]
    (sig : ℕ → ι) (R D : ℕ) (hR : ((Finset.Icc 1 (n - 1)).image sig).card ≤ R)
    (num den : ι → MvPolynomial (Fin 2) (ZMod p))
    (hdeg : ∀ r ∈ (Finset.Icc 1 (n - 1)).image sig,
      max (num r).totalDegree (den r).totalDegree ≤ D)
    (hmatch : ∀ m : ℕ, 1 ≤ m → m < n → J0RatMatchesAt G (num (sig m)) (den (sig m)) m) :
    n - 1 ≤ 2 * R ^ 2 * (6 * D + 2) + 3 * R ∧
    (n < p → n - 1 ≤ 2 * R ^ 2 * (6 * D + 2) + R) := by
  have hsub := j0_region_bound_sharp hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p
    (Finset.Icc 1 (n - 1)) (Finset.Subset.refl _) sig R D hR num den hdeg
    (fun m hm => by rw [Finset.mem_Icc] at hm; exact hmatch m hm.1 (by omega))
  have hcard : (Finset.Icc 1 (n - 1)).card = n - 1 := by rw [Nat.card_Icc]; simp
  rw [hcard] at hsub
  have hpos : 0 < n - 1 := by omega
  constructor
  · have h1 : (n - 1) * ((n - 1) - 3 * R) ≤ (n - 1) * (2 * R ^ 2 * (6 * D + 2)) := by
      calc (n - 1) * ((n - 1) - 3 * R)
          ≤ 2 * R ^ 2 * (n - 1) * (6 * D + 2) := hsub.1
        _ = (n - 1) * (2 * R ^ 2 * (6 * D + 2)) := by ring
    have h2 := Nat.le_of_mul_le_mul_left h1 hpos
    omega
  · intro hn_lt_p
    have h1 : (n - 1) * ((n - 1) - R) ≤ (n - 1) * (2 * R ^ 2 * (6 * D + 2)) := by
      calc (n - 1) * ((n - 1) - R)
          ≤ 2 * R ^ 2 * (n - 1) * (6 * D + 2) := hsub.2 hn_lt_p
        _ = (n - 1) * (2 * R ^ 2 * (6 * D + 2)) := by ring
    have h2 := Nat.le_of_mul_le_mul_left h1 hpos
    omega

/-- Exact order of Bitcoin's `secp256k1` base point `G` on `j0AffCurve Secp256k1.p 7`. -/
theorem secp256k1_addOrderOf_G :
    addOrderOf (Secp256k1.G : (j0AffCurve Secp256k1.p 7).Point) = Secp256k1.n := by
  have hdvd : addOrderOf Secp256k1.G ∣ Secp256k1.n :=
    addOrderOf_dvd_of_nsmul_eq_zero Secp256k1.n_nsmul_G
  rcases Secp256k1.n_prime.eq_one_or_self_of_dvd _ hdvd with h1 | heq
  · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) Secp256k1.G_ne_zero
  · exact heq

/-- Nonzero curve constant `7 ≠ 0` in `ZMod Secp256k1.p`. -/
theorem secp256k1_b7_ne_zero : (7 : ZMod Secp256k1.p) ≠ 0 := by
  intro h0
  have hdvd : Secp256k1.p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 Secp256k1.p).mp h0
  have hle : Secp256k1.p ≤ 7 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 7 < Secp256k1.p := by decide
  omega

/-- Uniform `secp256k1` numeric extractor: whenever `E ≤ 2 ^ 250` points are peeled and at most
`R ≤ 2 ^ 125` regions remain, `((n - 1) - E) * ((n - 1) - E - R) ≤ 2 * R ^ 2 * (n - 1) * (6 * D + 2)`
forces **`2 ^ 252 < R ^ 2 * D`**! -/
theorem secp256k1_deg_floor_of_peeled_region_bound {E R D : ℕ}
    (hE : E ≤ 2 ^ 250) (hR : R ≤ 2 ^ 125)
    (hb : (Secp256k1.n - 1 - E) * (Secp256k1.n - 1 - E - R) ≤
      2 * R ^ 2 * (Secp256k1.n - 1) * (6 * D + 2)) :
    2 ^ 252 < R ^ 2 * D := by
  by_contra hle
  push Not at hle
  have hlhs : (Secp256k1.n - 1 - 2 ^ 250) * (Secp256k1.n - 1 - 2 ^ 250 - 2 ^ 125) ≤
      (Secp256k1.n - 1 - E) * (Secp256k1.n - 1 - E - R) := by
    apply Nat.mul_le_mul <;> omega
  have hR2 : R ^ 2 ≤ 2 ^ 250 := by
    calc R ^ 2 ≤ (2 ^ 125) ^ 2 := Nat.pow_le_pow_left hR 2
      _ = 2 ^ 250 := by norm_num
  have hrhs : 2 * R ^ 2 * (Secp256k1.n - 1) * (6 * D + 2) ≤
      (Secp256k1.n - 1) * (12 * 2 ^ 252 + 4 * 2 ^ 250) := by
    calc 2 * R ^ 2 * (Secp256k1.n - 1) * (6 * D + 2)
        = (Secp256k1.n - 1) * (12 * (R ^ 2 * D) + 4 * R ^ 2) := by ring
      _ ≤ (Secp256k1.n - 1) * (12 * 2 ^ 252 + 4 * 2 ^ 250) := by gcongr
  have hcontra : (Secp256k1.n - 1) * (12 * 2 ^ 252 + 4 * 2 ^ 250) <
      (Secp256k1.n - 1 - 2 ^ 250) * (Secp256k1.n - 1 - 2 ^ 250 - 2 ^ 125) := by decide
  omega

/-- Uniform `secp256k1` numeric extractor when `E = 0` (`n - 1 ≤ 2 * R ^ 2 * (6 * D + 2) + R`):
for every `R ≤ 2 ^ 125`, **`2 ^ 252 < R ^ 2 * D`**! -/
theorem secp256k1_deg_floor_of_full_region_bound {R D : ℕ} (hR : R ≤ 2 ^ 125)
    (hb : Secp256k1.n - 1 ≤ 2 * R ^ 2 * (6 * D + 2) + R) :
    2 ^ 252 < R ^ 2 * D := by
  by_contra hle
  push Not at hle
  have hR2 : R ^ 2 ≤ 2 ^ 250 := by
    calc R ^ 2 ≤ (2 ^ 125) ^ 2 := Nat.pow_le_pow_left hR 2
      _ = 2 ^ 250 := by norm_num
  have h1 : 2 * R ^ 2 * (6 * D + 2) + R ≤ 12 * 2 ^ 252 + 4 * 2 ^ 250 + 2 ^ 125 := by
    calc 2 * R ^ 2 * (6 * D + 2) + R
        = 12 * (R ^ 2 * D) + 4 * R ^ 2 + R := by ring
      _ ≤ 12 * 2 ^ 252 + 4 * 2 ^ 250 + 2 ^ 125 := by gcongr
  have hcontra : 12 * 2 ^ 252 + 4 * 2 ^ 250 + 2 ^ 125 < Secp256k1.n - 1 := by decide
  omega

/-- Uniform `secp384k1` numeric extractor across ALL FIVE 384-bit candidates:
whenever `E ≤ 2 ^ 378` and `R ≤ 2 ^ 189`,
`((c.n - 1) - E) * ((c.n - 1) - E - 3 * R) ≤ 2 * R ^ 2 * (c.n - 1) * (6 * D + 2)`
forces **`2 ^ 380 < R ^ 2 * D`**! -/
theorem secp384k1_deg_floor_of_peeled_region_bound
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    {E R D : ℕ} (hE : E ≤ 2 ^ 378) (hR : R ≤ 2 ^ 189)
    (hb : (c.n - 1 - E) * (c.n - 1 - E - 3 * R) ≤ 2 * R ^ 2 * (c.n - 1) * (6 * D + 2)) :
    2 ^ 380 < R ^ 2 * D := by
  by_contra hle
  push Not at hle
  have hlhs : (c.n - 1 - 2 ^ 378) * (c.n - 1 - 2 ^ 378 - 3 * 2 ^ 189) ≤
      (c.n - 1 - E) * (c.n - 1 - E - 3 * R) := by
    apply Nat.mul_le_mul <;> omega
  have hR2 : R ^ 2 ≤ 2 ^ 378 := by
    calc R ^ 2 ≤ (2 ^ 189) ^ 2 := Nat.pow_le_pow_left hR 2
      _ = 2 ^ 378 := by norm_num
  have hrhs : 2 * R ^ 2 * (c.n - 1) * (6 * D + 2) ≤
      (c.n - 1) * (12 * 2 ^ 380 + 4 * 2 ^ 378) := by
    calc 2 * R ^ 2 * (c.n - 1) * (6 * D + 2)
        = (c.n - 1) * (12 * (R ^ 2 * D) + 4 * R ^ 2) := by ring
      _ ≤ (c.n - 1) * (12 * 2 ^ 380 + 4 * 2 ^ 378) := by gcongr
  have hcontra : (c.n - 1) * (12 * 2 ^ 380 + 4 * 2 ^ 378) <
      (c.n - 1 - 2 ^ 378) * (c.n - 1 - 2 ^ 378 - 3 * 2 ^ 189) := by
    simp only [Secp384k1CurveFloor.allSecp384k1Candidates, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  omega

/-- Uniform `secp384k1` numeric extractor when `E = 0`: for every `R ≤ 2 ^ 189`,
`c.n - 1 ≤ 2 * R ^ 2 * (6 * D + 2) + 3 * R` forces **`2 ^ 380 < R ^ 2 * D`**! -/
theorem secp384k1_deg_floor_of_full_region_bound
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    {R D : ℕ} (hR : R ≤ 2 ^ 189)
    (hb : c.n - 1 ≤ 2 * R ^ 2 * (6 * D + 2) + 3 * R) :
    2 ^ 380 < R ^ 2 * D := by
  by_contra hle
  push Not at hle
  have hR2 : R ^ 2 ≤ 2 ^ 378 := by
    calc R ^ 2 ≤ (2 ^ 189) ^ 2 := Nat.pow_le_pow_left hR 2
      _ = 2 ^ 378 := by norm_num
  have h1 : 2 * R ^ 2 * (6 * D + 2) + 3 * R ≤ 12 * 2 ^ 380 + 4 * 2 ^ 378 + 3 * 2 ^ 189 := by
    calc 2 * R ^ 2 * (6 * D + 2) + 3 * R
        = 12 * (R ^ 2 * D) + 4 * R ^ 2 + 3 * R := by ring
      _ ≤ 12 * 2 ^ 380 + 4 * 2 ^ 378 + 3 * 2 ^ 189 := by gcongr
  have hcontra : 12 * 2 ^ 380 + 4 * 2 ^ 378 + 3 * 2 ^ 189 < c.n - 1 := by
    simp only [Secp384k1CurveFloor.allSecp384k1Candidates, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  omega

/-- Parameter validity bundle for all five 384-bit `secp384k1` candidates. -/
theorem secp384k1_candidate_core_params
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates) :
    5 ≤ c.p ∧ c.b % c.p ≠ 0 ∧ 3 < c.n ∧ c.n ≠ c.p ∧ c.n < 2 * c.p := by
  simp only [Secp384k1CurveFloor.allSecp384k1Candidates, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ## Section 1 (Pillar 1): Curve Bézout Root Counting & Adaptive Algebraic Zero-Test Computation Trees -/

section Pillar1AlgZeroTest

/-! ### 1A. Curve-Ring Reduction (`Y² = X³ + b`) & Exact Cubic-Curve Bézout Theorem (`≤ 3 * deg P`) -/

/-- Even-`Y`-power reduction `A(X)` of `P(X, Y)` modulo `Y² = X³ + b`. -/
noncomputable def curveReduceA {p : ℕ} (b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    (ZMod p)[X] :=
  ∑ m ∈ P.support,
    if m 1 % 2 = 0 then
      Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * (Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)
    else 0

/-- Odd-`Y`-power reduction `B(X)` of `P(X, Y)` modulo `Y² = X³ + b`. -/
noncomputable def curveReduceB {p : ℕ} (b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    (ZMod p)[X] :=
  ∑ m ∈ P.support,
    if m 1 % 2 = 1 then
      Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * (Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)
    else 0

/-- Norm polynomial `N(X) = A(X)² - (X³ + b) · B(X)² ∈ 𝔽_p[X]` associated to `P(X, Y)` on
`y² = x³ + b`. -/
noncomputable def curveNorm {p : ℕ} (b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    (ZMod p)[X] :=
  curveReduceA b P ^ 2 - (Polynomial.X ^ 3 + Polynomial.C b) * curveReduceB b P ^ 2

/-- `P(X, Y)` vanishes identically in the curve coordinate ring `𝔽_p[X, Y] / (Y² - X³ - b)`. -/
def IsZeroOnCurve {p : ℕ} (b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) : Prop :=
  curveReduceA b P = 0 ∧ curveReduceB b P = 0

/-- Pointwise agreement of `P(x, y)` with `A(x) + y · B(x)` on every affine point of `y² = x³ + b`. -/
theorem eval_curveReduce_eq {p : ℕ} (b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p))
    {x y : ZMod p} (hcurve : y ^ 2 = x ^ 3 + b) :
    MvPolynomial.eval ![x, y] P =
      (curveReduceA b P).eval x + y * (curveReduceB b P).eval x := by
  rw [MvPolynomial.eval_eq', curveReduceA, curveReduceB, Polynomial.eval_finsetSum,
    Polynomial.eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hprod : (∏ i : Fin 2, ![x, y] i ^ m i) = x ^ (m 0) * y ^ (m 1) := by
    rw [Fin.prod_univ_two]; rfl
  rw [hprod]
  have hdiv : m 1 = 2 * (m 1 / 2) + m 1 % 2 := (Nat.div_add_mod (m 1) 2).symm
  have hypow : y ^ (m 1) = (x ^ 3 + b) ^ (m 1 / 2) * y ^ (m 1 % 2) := by
    conv_lhs => rw [hdiv, pow_add, pow_mul, hcurve]
  rw [hypow]
  rcases Nat.mod_two_eq_zero_or_one (m 1) with h0 | h1
  · simp [h0, mul_assoc]
  · simp [h1]; ring

theorem eval_eq_zero_of_isZeroOnCurve {p : ℕ} {b : ZMod p} {P : MvPolynomial (Fin 2) (ZMod p)}
    (h0 : IsZeroOnCurve b P) {x y : ZMod p} (hcurve : y ^ 2 = x ^ 3 + b) :
    MvPolynomial.eval ![x, y] P = 0 := by
  rw [eval_curveReduce_eq b P hcurve, h0.1, h0.2]
  simp

private theorem natDegree_sum_le_of_le {p : ℕ} {α : Type*} (s : Finset α)
    (f : α → (ZMod p)[X]) (B : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ B) :
    (∑ i ∈ s, f i).natDegree ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem two_mul_natDegree_curveReduceA_le {p : ℕ} (b : ZMod p)
    (P : MvPolynomial (Fin 2) (ZMod p)) :
    2 * (curveReduceA b P).natDegree ≤ 3 * P.totalDegree := by
  have hdeg : (curveReduceA b P).natDegree ≤ 3 * P.totalDegree / 2 := by
    apply natDegree_sum_le_of_le
    intro m hm
    split_ifs
    · have hsum : m 0 + m 1 ≤ P.totalDegree := by
        have h := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
      have h3 : (Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]).natDegree ≤ 3 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (Polynomial.natDegree_X_pow_le 3) (by simp))
      have hqpow : ((Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]) ^ (m 1 / 2)).natDegree ≤
          (m 1 / 2) * (Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]).natDegree :=
        Polynomial.natDegree_pow_le
      have hterm : (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
          (Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)).natDegree ≤ m 0 + 3 * (m 1 / 2) := by
        calc (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
                (Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)).natDegree
            ≤ (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0)).natDegree +
                ((Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ ((Polynomial.C (P.coeff m)).natDegree +
                (Polynomial.X ^ (m 0) : (ZMod p)[X]).natDegree) +
                (m 1 / 2) * (Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]).natDegree :=
              Nat.add_le_add Polynomial.natDegree_mul_le hqpow
          _ ≤ (0 + m 0) + (m 1 / 2) * 3 := by
              rw [Polynomial.natDegree_C]
              exact Nat.add_le_add (Nat.add_le_add_left (Polynomial.natDegree_X_pow_le _) 0)
                (Nat.mul_le_mul_left _ h3)
          _ = m 0 + 3 * (m 1 / 2) := by ring
      omega
    · simp
  omega

theorem two_mul_natDegree_curveReduceB_add_three_le {p : ℕ} (b : ZMod p)
    (P : MvPolynomial (Fin 2) (ZMod p)) (hB : curveReduceB b P ≠ 0) :
    2 * (curveReduceB b P).natDegree + 3 ≤ 3 * P.totalDegree := by
  have hP_pos : 1 ≤ P.totalDegree := by
    by_contra h0
    have htd0 : P.totalDegree = 0 := by omega
    apply hB
    unfold curveReduceB
    refine Finset.sum_eq_zero fun m hm => ?_
    have hsum : m 0 + m 1 ≤ P.totalDegree := by
      have h := MvPolynomial.le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
    have hm1 : m 1 = 0 := by omega
    simp [hm1]
  have hdeg : (curveReduceB b P).natDegree ≤ (3 * P.totalDegree - 3) / 2 := by
    apply natDegree_sum_le_of_le
    intro m hm
    split_ifs with hodd
    · have hsum : m 0 + m 1 ≤ P.totalDegree := by
        have h := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
      have h3 : (Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]).natDegree ≤ 3 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (Polynomial.natDegree_X_pow_le 3) (by simp))
      have hqpow : ((Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]) ^ (m 1 / 2)).natDegree ≤
          (m 1 / 2) * (Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]).natDegree :=
        Polynomial.natDegree_pow_le
      have hterm : (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
          (Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)).natDegree ≤ m 0 + 3 * (m 1 / 2) := by
        calc (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
                (Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)).natDegree
            ≤ (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0)).natDegree +
                ((Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ ((Polynomial.C (P.coeff m)).natDegree +
                (Polynomial.X ^ (m 0) : (ZMod p)[X]).natDegree) +
                (m 1 / 2) * (Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]).natDegree :=
              Nat.add_le_add Polynomial.natDegree_mul_le hqpow
          _ ≤ (0 + m 0) + (m 1 / 2) * 3 := by
              rw [Polynomial.natDegree_C]
              exact Nat.add_le_add (Nat.add_le_add_left (Polynomial.natDegree_X_pow_le _) 0)
                (Nat.mul_le_mul_left _ h3)
          _ = m 0 + 3 * (m 1 / 2) := by ring
      omega
    · simp
  omega

theorem curveNorm_ne_zero {p : ℕ} [Fact p.Prime] (b : ZMod p)
    {P : MvPolynomial (Fin 2) (ZMod p)} (h : ¬ IsZeroOnCurve b P) :
    curveNorm b P ≠ 0 := by
  have hcubic_deg : (Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]).natDegree = 3 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hcubic_ne : (Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]) ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [hcubic_deg, Polynomial.natDegree_zero] at this
    omega
  unfold curveNorm
  by_cases hB : curveReduceB b P = 0
  · have hA : curveReduceA b P ≠ 0 := fun hA0 => h ⟨hA0, hB⟩
    simpa [hB] using pow_ne_zero 2 hA
  · intro h0
    have hEq : curveReduceA b P ^ 2 =
        (Polynomial.X ^ 3 + Polynomial.C b) * curveReduceB b P ^ 2 := sub_eq_zero.mp h0
    have hRHS_ne : (Polynomial.X ^ 3 + Polynomial.C b) * curveReduceB b P ^ 2 ≠ 0 :=
      mul_ne_zero hcubic_ne (pow_ne_zero 2 hB)
    have hA : curveReduceA b P ≠ 0 := by
      intro hA0
      rw [hA0, zero_pow (by decide)] at hEq
      exact hRHS_ne hEq.symm
    have hdeg := congrArg Polynomial.natDegree hEq
    rw [Polynomial.natDegree_mul hcubic_ne (pow_ne_zero 2 hB),
      hcubic_deg, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hdeg
    omega

theorem curveNorm_natDegree_le {p : ℕ} [Fact p.Prime] (b : ZMod p)
    (P : MvPolynomial (Fin 2) (ZMod p)) :
    (curveNorm b P).natDegree ≤ 3 * P.totalDegree := by
  have hcubic_deg : (Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]).natDegree = 3 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  unfold curveNorm
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · have h1 := Polynomial.natDegree_pow_le (p := curveReduceA b P) (n := 2)
    have h2 := two_mul_natDegree_curveReduceA_le b P
    omega
  · by_cases hB : curveReduceB b P = 0
    · simp [hB]
    · have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X ^ 3 + Polynomial.C b)
        (q := curveReduceB b P ^ 2)
      have h2 := Polynomial.natDegree_pow_le (p := curveReduceB b P) (n := 2)
      have h3 := two_mul_natDegree_curveReduceB_add_three_le b P hB
      rw [hcubic_deg] at h1
      omega

private theorem j0_negY_local {p : ℕ} {b : ZMod p} (x y : ZMod p) :
    (j0AffCurve p b).negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY]
  change -y - 0 * x - 0 = -y
  ring

private theorem j0_eq_iff_local {p : ℕ} {b : ZMod p} (x y : ZMod p) :
    (j0AffCurve p b).Equation x y ↔ y ^ 2 = x ^ 3 + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + 0 * x + b ↔ y ^ 2 = x ^ 3 + b
  simp only [zero_mul, add_zero]

private theorem j0Pt_spec_local {p n : ℕ} [Fact p.Prime] {b : ZMod p}
    {G : (j0AffCurve p b).Point} (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    ∃ hns : (j0AffCurve p b).Nonsingular (j0PtX G m) (j0PtY G m),
      m • G = WeierstrassCurve.Affine.Point.some (j0PtX G m) (j0PtY G m) hns ∧
      j0PtY G m ≠ 0 ∧ j0PtY G m ^ 2 = j0PtX G m ^ 3 + b := by
  have hne : m • G ≠ 0 := by
    intro h0
    have hdvd : n ∣ m := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    have hle : n ≤ m := Nat.le_of_dvd (by omega) hdvd
    omega
  cases hP : m • G with
  | zero => exact absurd hP hne
  | some x y hns =>
    have hx : j0PtX G m = x := by simp [j0PtX, hP]
    have hy : j0PtY G m = y := by simp [j0PtY, hP]
    subst hx; subst hy
    have hy0 : j0PtY G m ≠ 0 := by
      intro h0
      have h2G : (2 : ℕ) • (m • G) = 0 := by
        rw [hP, two_nsmul]
        apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
        rw [j0_negY_local, h0, neg_zero]
      rw [← mul_nsmul'] at h2G
      have hdvd : n ∣ 2 * m := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h2G
      rcases hn_prime.dvd_mul.mp hdvd with h2 | hm
      · have := Nat.le_of_dvd (by decide) h2; omega
      · have := Nat.le_of_dvd (by omega) hm; omega
    exact ⟨hns, rfl, hy0, (j0_eq_iff_local _ _).mp hns.1⟩

/-- Exact coordinate agreement between `j0PtX/Y` on `Secp256k1.G` and `AlgebraicFloor.ptX/Y`. -/
theorem secp256k1_j0Pt_eq_pt {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < Secp256k1.n) :
    j0PtX (b := (7 : ZMod Secp256k1.p)) Secp256k1.G m = AlgebraicFloor.ptX m ∧
    j0PtY (b := (7 : ZMod Secp256k1.p)) Secp256k1.G m = AlgebraicFloor.ptY m := by
  obtain ⟨hns1, hP1, _, _⟩ := j0Pt_spec_local (b := 7) (G := Secp256k1.G)
    Secp256k1.n_prime (by decide) secp256k1_addOrderOf_G hm1 hmn
  obtain ⟨hns2, hP2, _, _⟩ := AlgebraicFloor.pt_spec hm1 hmn
  have hEq : WeierstrassCurve.Affine.Point.some (j0PtX (b := 7) Secp256k1.G m)
      (j0PtY (b := 7) Secp256k1.G m) hns1 =
      WeierstrassCurve.Affine.Point.some (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) hns2 :=
    hP1.symm.trans hP2
  exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hEq

private theorem j0Pt_neg_local {p n : ℕ} [Fact p.Prime] {b : ZMod p}
    {G : (j0AffCurve p b).Point} (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    j0PtX G (n - m) = j0PtX G m ∧ j0PtY G (n - m) = -j0PtY G m := by
  obtain ⟨_, hP, _, _⟩ := j0Pt_spec_local hn_prime hn3 hord hm1 hmn
  obtain ⟨_, hP', _, _⟩ := j0Pt_spec_local hn_prime hn3 hord (m := n - m) (by omega) (by omega)
  have hsum : (n - m) • G + m • G = 0 := by
    rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hmn), ← hord, addOrderOf_nsmul_eq_zero]
  have hneg : (n - m) • G = -(m • G) := eq_neg_of_add_eq_zero_left hsum
  rw [hP', hP, WeierstrassCurve.Affine.Point.neg_some] at hneg
  have hinj := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hneg
  rwa [j0_negY_local] at hinj

private theorem j0_eq_or_sub_of_ptX_eq {p n : ℕ} [Fact p.Prime] {b : ZMod p}
    {G : (j0AffCurve p b).Point} (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {k k₀ : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hk₀1 : 1 ≤ k₀) (hk₀n : k₀ < n)
    (hX : j0PtX G k = j0PtX G k₀) :
    k = k₀ ∨ k = n - k₀ := by
  obtain ⟨hns_k, hPk, _, _⟩ := j0Pt_spec_local hn_prime hn3 hord hk1 hkn
  obtain ⟨hns_0, hP0, _, _⟩ := j0Pt_spec_local hn_prime hn3 hord hk₀1 hk₀n
  have hiff := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hns_k) (h₂ := hns_0)).mp hX
  rw [← hPk, ← hP0] at hiff
  rcases hiff with heq | hneg
  · left
    rcases le_total k k₀ with hle | hle
    · have hsub : (k₀ - k) • G = 0 := by
        have hadd : (k₀ - k) • G + k • G = k₀ • G := by
          rw [← add_nsmul, Nat.sub_add_cancel hle]
        rw [heq] at hadd
        exact add_right_cancel (hadd.trans (zero_add _).symm)
      have hdvd : n ∣ k₀ - k := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hsub
      rcases Nat.eq_zero_or_pos (k₀ - k) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd; omega
    · have hsub : (k - k₀) • G = 0 := by
        have hadd : (k - k₀) • G + k₀ • G = k • G := by
          rw [← add_nsmul, Nat.sub_add_cancel hle]
        rw [← heq] at hadd
        exact add_right_cancel (hadd.trans (zero_add _).symm)
      have hdvd : n ∣ k - k₀ := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hsub
      rcases Nat.eq_zero_or_pos (k - k₀) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd; omega
  · right
    have hsum : (k + k₀) • G = 0 := by rw [add_nsmul, hneg, neg_add_cancel]
    have hdvd : n ∣ k + k₀ := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hsum
    rcases hdvd with ⟨q, hq⟩
    have hq1 : q = 1 := by
      by_cases hq0 : q = 0
      · subst hq0; omega
      · by_cases hq2 : 2 ≤ q
        · have := Nat.mul_le_mul_left n hq2; omega
        · omega
    subst hq1; omega

private theorem sum_multiset_count_le_card {α : Type*} [DecidableEq α]
    (Z : Finset α) (m : Multiset α) :
    ∑ z ∈ Z, m.count z ≤ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons]
    have hstep : ∑ z ∈ Z, (a ::ₘ s).count z =
        (∑ z ∈ Z, s.count z) + (if a ∈ Z then 1 else 0) := by
      have hterm : ∀ z ∈ Z, (a ::ₘ s).count z = s.count z + (if z = a then 1 else 0) :=
        fun z _ => by rw [Multiset.count_cons]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [hstep]
    split_ifs <;> omega

/-- **Exact Cubic-Curve Bézout Theorem (`j0_poly_zeros_card_le`):**
On ANY prime-order `j = 0` elliptic curve `y² = x³ + b` over `𝔽_p` (`p ≥ 5`, `n` prime `> 3`,
`addOrderOf G = n`), ANY bivariate test polynomial `P ∈ 𝔽_p[X, Y]` that does NOT vanish
identically on the curve (`¬ IsZeroOnCurve b P`) vanishes on **at most `3 * P.totalDegree`**
affine points of `⟨G⟩ \ {0}`! -/
theorem j0_poly_zeros_card_le {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (P : MvPolynomial (Fin 2) (ZMod p)) (hP : ¬ IsZeroOnCurve b P) :
    ((Finset.Icc 1 (n - 1)).filter fun m => MvPolynomial.eval ![j0PtX G m, j0PtY G m] P = 0).card ≤
      3 * P.totalDegree := by
  classical
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  set A := (Finset.Icc 1 (n - 1)).filter fun m => MvPolynomial.eval ![j0PtX G m, j0PtY G m] P = 0
  set N := curveNorm b P
  have hN_ne : N ≠ 0 := curveNorm_ne_zero b hP
  let Z : Finset (ZMod p) := A.image (j0PtX G)
  have hpart : A.card = ∑ z ∈ Z, (A.filter fun k => j0PtX G k = z).card := by
    have hbi : A = Z.biUnion fun z => A.filter fun k => j0PtX G k = z := by
      ext k
      simp only [Z, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hk => ⟨j0PtX G k, ⟨k, hk, rfl⟩, hk, rfl⟩, fun ⟨_, _, hk, _⟩ => hk⟩
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    intro z₁ _ z₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hfib_le : ∀ z ∈ Z, (A.filter fun k => j0PtX G k = z).card ≤ N.roots.count z := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨k₀, hk₀A, rfl⟩
    have hk₀_mem := Finset.mem_filter.mp hk₀A
    have hk₀_i := Finset.mem_Icc.mp hk₀_mem.1
    have hk₀n : k₀ < n := by omega
    obtain ⟨_, _, hy₀, hck₀⟩ := j0Pt_spec_local hn_prime hn3 hord hk₀_i.1 hk₀n
    have hP0_k₀ : (curveReduceA b P).eval (j0PtX G k₀) +
        j0PtY G k₀ * (curveReduceB b P).eval (j0PtX G k₀) = 0 := by
      rw [← eval_curveReduce_eq b P hck₀]
      exact hk₀_mem.2
    have hsub : (A.filter fun k => j0PtX G k = j0PtX G k₀) ⊆ {k₀, n - k₀} := by
      intro k hk
      simp only [Finset.mem_filter] at hk
      have hk_i := Finset.mem_Icc.mp (Finset.mem_filter.mp hk.1).1
      have hor := j0_eq_or_sub_of_ptX_eq hn_prime hn3 hord hk_i.1 (by omega) hk₀_i.1 hk₀n hk.2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hor
    have hcard_le2 : (A.filter fun k => j0PtX G k = j0PtX G k₀).card ≤ 2 :=
      le_trans (Finset.card_le_card hsub) (by
        calc ({k₀, n - k₀} : Finset ℕ).card ≤ ({n - k₀} : Finset ℕ).card + 1 :=
              Finset.card_insert_le _ _
          _ = 2 := by simp)
    have hN0 : N.eval (j0PtX G k₀) = 0 := by
      simp only [N, curveNorm, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      linear_combination
        ((curveReduceA b P).eval (j0PtX G k₀) - j0PtY G k₀ * (curveReduceB b P).eval (j0PtX G k₀)) *
          hP0_k₀ + (curveReduceB b P).eval (j0PtX G k₀) ^ 2 * hck₀
    by_cases h1 : (A.filter fun k => j0PtX G k = j0PtX G k₀).card ≤ 1
    · have hmem : j0PtX G k₀ ∈ N.roots := (Polynomial.mem_roots hN_ne).mpr hN0
      have hpos : 0 < N.roots.count (j0PtX G k₀) := Multiset.count_pos.mpr hmem
      omega
    · have hcard2 : (A.filter fun k => j0PtX G k = j0PtX G k₀).card = 2 := by omega
      have hneg_mem : n - k₀ ∈ A := by
        by_contra hnot
        have hsub1 : (A.filter fun k => j0PtX G k = j0PtX G k₀) ⊆ {k₀} := by
          intro k hk
          have hmem2 := hsub hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2 ⊢
          rcases hmem2 with rfl | rfl
          · rfl
          · exact absurd (Finset.mem_filter.mp hk).1 hnot
        have hle1 : (A.filter fun k => j0PtX G k = j0PtX G k₀).card ≤ 1 := by
          simpa using Finset.card_le_card hsub1
        omega
      have hP0_neg : (curveReduceA b P).eval (j0PtX G k₀) -
          j0PtY G k₀ * (curveReduceB b P).eval (j0PtX G k₀) = 0 := by
        have h := (Finset.mem_filter.mp hneg_mem).2
        obtain ⟨_, _, _, hck_neg⟩ :=
          j0Pt_spec_local hn_prime hn3 hord (m := n - k₀) (by omega) (by omega)
        rw [eval_curveReduce_eq b P hck_neg] at h
        have hpt := j0Pt_neg_local hn_prime hn3 hord hk₀_i.1 hk₀n
        rw [hpt.1, hpt.2] at h
        linear_combination h
      have hA_zero : (curveReduceA b P).eval (j0PtX G k₀) = 0 := by
        have h2a : (2 : ZMod p) * (curveReduceA b P).eval (j0PtX G k₀) = 0 := by
          linear_combination hP0_k₀ + hP0_neg
        exact (mul_eq_zero.mp h2a).resolve_left h2_ne
      have hB_zero : (curveReduceB b P).eval (j0PtX G k₀) = 0 := by
        have h2yb : (2 : ZMod p) * j0PtY G k₀ * (curveReduceB b P).eval (j0PtX G k₀) = 0 := by
          linear_combination hP0_k₀ - hP0_neg
        exact (mul_eq_zero.mp h2yb).resolve_left (mul_ne_zero h2_ne hy₀)
      have hdvdA : Polynomial.X - Polynomial.C (j0PtX G k₀) ∣ curveReduceA b P :=
        Polynomial.dvd_iff_isRoot.mpr hA_zero
      have hdvdB : Polynomial.X - Polynomial.C (j0PtX G k₀) ∣ curveReduceB b P :=
        Polynomial.dvd_iff_isRoot.mpr hB_zero
      have hdvdN : (Polynomial.X - Polynomial.C (j0PtX G k₀)) ^ 2 ∣ N := by
        rcases hdvdA with ⟨q₁, hq₁⟩
        rcases hdvdB with ⟨q₂, hq₂⟩
        refine ⟨q₁ ^ 2 - (Polynomial.X ^ 3 + Polynomial.C b) * q₂ ^ 2, ?_⟩
        dsimp only [N, curveNorm]; rw [hq₁, hq₂]; ring
      have hmult : 2 ≤ N.rootMultiplicity (j0PtX G k₀) :=
        (Polynomial.le_rootMultiplicity_iff hN_ne).mpr hdvdN
      rw [Polynomial.count_roots]
      omega
  calc A.card
      = ∑ z ∈ Z, (A.filter fun k => j0PtX G k = z).card := hpart
    _ ≤ ∑ z ∈ Z, N.roots.count z := Finset.sum_le_sum hfib_le
    _ ≤ N.roots.card := sum_multiset_count_le_card Z N.roots
    _ ≤ N.natDegree := Polynomial.card_roots' N
    _ ≤ 3 * P.totalDegree := curveNorm_natDegree_le b P

/-! ### 1B. Polymorphic Adaptive Algebraic Zero-Test Trees (`AlgZeroTestNode`, `AlgZeroTestTree`, `AlgZeroTestExprTree`) -/

/-- Polymorphic adaptive algebraic equality / zero-test computation tree over `𝔽_p`, supporting
both polynomial zero-tests `P(x, y) = 0` and rational zero-tests `P(x, y) / Q(x, y) = 0`, with
arbitrary leaf type `α` (instantiated to rational functions, `RatExpr`, or structured geometric
leaves in Section 4!). -/
inductive AlgZeroTestNode (p : ℕ) (α : Type*) : Type _ where
  | leaf (val : α) : AlgZeroTestNode p α
  | polyTest (test : MvPolynomial (Fin 2) (ZMod p))
      (eqZero neZero : AlgZeroTestNode p α) : AlgZeroTestNode p α
  | ratTest (testNum testDen : MvPolynomial (Fin 2) (ZMod p))
      (eqZero neZero : AlgZeroTestNode p α) : AlgZeroTestNode p α

namespace AlgZeroTestNode

/-- Maximum number of adaptive equality/zero tests along any root-to-leaf path. -/
def testDepth {p : ℕ} {α : Type*} : AlgZeroTestNode p α → ℕ
  | .leaf _ => 0
  | .polyTest _ eqZ neZ => max eqZ.testDepth neZ.testDepth + 1
  | .ratTest _ _ eqZ neZ => max eqZ.testDepth neZ.testDepth + 1

/-- Maximum total degree of any polynomial/rational test in the tree. -/
noncomputable def maxTestDeg {p : ℕ} {α : Type*} : AlgZeroTestNode p α → ℕ
  | .leaf _ => 0
  | .polyTest P eqZ neZ => max P.totalDegree (max eqZ.maxTestDeg neZ.maxTestDeg)
  | .ratTest P Q eqZ neZ =>
      max (max P.totalDegree Q.totalDegree) (max eqZ.maxTestDeg neZ.maxTestDeg)

/-- Exact evaluation of an `AlgZeroTestNode p α` on `(x, y)`, returning `none` if a rational
zero-test encounters `testDen(x, y) = 0`, or `some leaf` otherwise. -/
noncomputable def route {p : ℕ} {α : Type*} (x y : ZMod p) : AlgZeroTestNode p α → Option α
  | .leaf v => some v
  | .polyTest P eqZ neZ =>
      if MvPolynomial.eval ![x, y] P = 0 then eqZ.route x y else neZ.route x y
  | .ratTest P Q eqZ neZ =>
      if MvPolynomial.eval ![x, y] Q = 0 then none
      else if MvPolynomial.eval ![x, y] P = 0 then eqZ.route x y else neZ.route x y

/-- The unique generic path through an adaptive algebraic zero-test tree on `y² = x³ + b`:
takes `eqZero` ONLY if the test polynomial vanishes identically on `y² = x³ + b`, and takes
`neZero` otherwise (or `none` if a rational test's denominator vanishes identically on the curve). -/
noncomputable def genericLeaf {p : ℕ} {α : Type*} (b : ZMod p) :
    AlgZeroTestNode p α → Option α
  | .leaf v => some v
  | .polyTest P eqZ neZ =>
      open Classical in
      if IsZeroOnCurve b P then eqZ.genericLeaf b else neZ.genericLeaf b
  | .ratTest P Q eqZ neZ =>
      open Classical in
      if IsZeroOnCurve b Q then none
      else if IsZeroOnCurve b P then eqZ.genericLeaf b else neZ.genericLeaf b

/-- Whether a leaf value `v` appears syntactically in the tree. -/
def MemLeaf {p : ℕ} {α : Type*} (v : α) : AlgZeroTestNode p α → Prop
  | .leaf w => v = w
  | .polyTest _ eqZ neZ => eqZ.MemLeaf v ∨ neZ.MemLeaf v
  | .ratTest _ _ eqZ neZ => eqZ.MemLeaf v ∨ neZ.MemLeaf v

theorem genericLeaf_memLeaf {p : ℕ} {α : Type*} (b : ZMod p) (T : AlgZeroTestNode p α) (v : α)
    (h : T.genericLeaf b = some v) : T.MemLeaf v := by
  induction T with
  | leaf w =>
    simp only [genericLeaf, Option.some.injEq] at h
    exact h.symm
  | polyTest P eqZ neZ iheq ihne =>
    classical
    simp only [genericLeaf] at h
    split_ifs at h
    · exact Or.inl (iheq h)
    · exact Or.inr (ihne h)
  | ratTest P Q eqZ neZ iheq ihne =>
    classical
    simp only [genericLeaf] at h
    split_ifs at h
    · exact Or.inl (iheq h)
    · exact Or.inr (ihne h)

/-- **Generic-Branch Survival Theorem for Adaptive Algebraic Zero-Test Trees
(`generic_branch_survival`):**
For ANY prime-order `j = 0` curve `y² = x³ + b` (`p ≥ 5`, `n` prime `> 3`, `addOrderOf G = n`)
and ANY adaptive algebraic zero-test tree `T : AlgZeroTestNode p α` (even with `2^{testDepth}`
leaves!), there exists a surviving set `S ⊆ {1, ..., n - 1}` such that:
1. **`n - 1 ≤ S.card + 6 * T.maxTestDeg * T.testDepth`** (ZERO `2^k` blowup!!), AND
2. For EVERY `m ∈ S`, **`T.route (j0PtX G m) (j0PtY G m) = T.genericLeaf b`**! -/
theorem generic_branch_survival {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {α : Type*} (T : AlgZeroTestNode p α) :
    ∃ S : Finset ℕ,
      S ⊆ Finset.Icc 1 (n - 1) ∧
      n - 1 ≤ S.card + 6 * T.maxTestDeg * T.testDepth ∧
      ∀ m ∈ S, T.route (j0PtX G m) (j0PtY G m) = T.genericLeaf b := by
  classical
  induction T with
  | leaf v =>
    refine ⟨Finset.Icc 1 (n - 1), Finset.Subset.refl _, ?_, fun m _ => rfl⟩
    rw [Nat.card_Icc]; simp [testDepth]
  | polyTest P eqZ neZ iheq ihne =>
    by_cases hP0 : IsZeroOnCurve b P
    · obtain ⟨S, hS_sub, hS_card, hS_eq⟩ := iheq
      refine ⟨S, hS_sub, ?_, fun m hm => ?_⟩
      · have htd : eqZ.testDepth ≤ max eqZ.testDepth neZ.testDepth + 1 := by omega
        have hmd : eqZ.maxTestDeg ≤ max P.totalDegree (max eqZ.maxTestDeg neZ.maxTestDeg) :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        dsimp only [testDepth, maxTestDeg]
        have hmul : 6 * eqZ.maxTestDeg * eqZ.testDepth ≤
            6 * max P.totalDegree (max eqZ.maxTestDeg neZ.maxTestDeg) *
              (max eqZ.testDepth neZ.testDepth + 1) := by gcongr
        omega
      · have hm_i := Finset.mem_Icc.mp (hS_sub hm)
        obtain ⟨_, _, _, hc⟩ := j0Pt_spec_local hn_prime hn3 hord hm_i.1 (by omega)
        have hev : MvPolynomial.eval ![j0PtX G m, j0PtY G m] P = 0 :=
          eval_eq_zero_of_isZeroOnCurve hP0 hc
        simp only [route, genericLeaf, hev, ↓reduceIte, hP0]
        exact hS_eq m hm
    · obtain ⟨S, hS_sub, hS_card, hS_ne⟩ := ihne
      set Z : Finset ℕ :=
        (Finset.Icc 1 (n - 1)).filter fun m => MvPolynomial.eval ![j0PtX G m, j0PtY G m] P = 0
      have hZ_le : Z.card ≤ 3 * P.totalDegree :=
        j0_poly_zeros_card_le hp5 hn_prime hn3 hord P hP0
      refine ⟨S \ Z, Finset.Subset.trans Finset.sdiff_subset hS_sub, ?_, fun m hm => ?_⟩
      · have hsdiff : S.card ≤ (S \ Z).card + Z.card := by
          have := Finset.card_sdiff_add_card_inter S Z
          have hinter : (S ∩ Z).card ≤ Z.card := Finset.card_le_card Finset.inter_subset_right
          omega
        dsimp only [testDepth, maxTestDeg]
        set D := max P.totalDegree (max eqZ.maxTestDeg neZ.maxTestDeg)
        have hP_le : P.totalDegree ≤ D := le_max_left _ _
        have hne_deg : neZ.maxTestDeg ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
        have hne_td : neZ.testDepth ≤ max eqZ.testDepth neZ.testDepth := le_max_right _ _
        have hmul : 6 * neZ.maxTestDeg * neZ.testDepth ≤
            6 * D * max eqZ.testDepth neZ.testDepth := by gcongr
        have hstep : 6 * D * max eqZ.testDepth neZ.testDepth + 6 * D =
            6 * D * (max eqZ.testDepth neZ.testDepth + 1) := by ring
        omega
      · rw [Finset.mem_sdiff] at hm
        have hev : MvPolynomial.eval ![j0PtX G m, j0PtY G m] P ≠ 0 := by
          intro h0
          exact hm.2 (Finset.mem_filter.mpr ⟨hS_sub hm.1, h0⟩)
        simp only [route, genericLeaf, hev, ↓reduceIte, hP0]
        exact hS_ne m hm.1
  | ratTest P Q eqZ neZ iheq ihne =>
    by_cases hQ0 : IsZeroOnCurve b Q
    · refine ⟨Finset.Icc 1 (n - 1), Finset.Subset.refl _, ?_, fun m hm => ?_⟩
      · rw [Nat.card_Icc]; simp
      · have hm_i := Finset.mem_Icc.mp hm
        obtain ⟨_, _, _, hc⟩ := j0Pt_spec_local hn_prime hn3 hord hm_i.1 (by omega)
        have hevQ : MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q = 0 :=
          eval_eq_zero_of_isZeroOnCurve hQ0 hc
        simp only [route, genericLeaf, hevQ, ↓reduceIte, hQ0]
    · set ZQ : Finset ℕ :=
        (Finset.Icc 1 (n - 1)).filter fun m => MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q = 0
      have hZQ_le : ZQ.card ≤ 3 * Q.totalDegree :=
        j0_poly_zeros_card_le hp5 hn_prime hn3 hord Q hQ0
      by_cases hP0 : IsZeroOnCurve b P
      · obtain ⟨S, hS_sub, hS_card, hS_eq⟩ := iheq
        refine ⟨S \ ZQ, Finset.Subset.trans Finset.sdiff_subset hS_sub, ?_, fun m hm => ?_⟩
        · have hsdiff : S.card ≤ (S \ ZQ).card + ZQ.card := by
            have := Finset.card_sdiff_add_card_inter S ZQ
            have hinter : (S ∩ ZQ).card ≤ ZQ.card := Finset.card_le_card Finset.inter_subset_right
            omega
          dsimp only [testDepth, maxTestDeg]
          set D := max (max P.totalDegree Q.totalDegree) (max eqZ.maxTestDeg neZ.maxTestDeg)
          have hQ_le : Q.totalDegree ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
          have heq_deg : eqZ.maxTestDeg ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
          have heq_td : eqZ.testDepth ≤ max eqZ.testDepth neZ.testDepth := le_max_left _ _
          have hmul : 6 * eqZ.maxTestDeg * eqZ.testDepth ≤
              6 * D * max eqZ.testDepth neZ.testDepth := by gcongr
          have hstep : 6 * D * max eqZ.testDepth neZ.testDepth + 6 * D =
              6 * D * (max eqZ.testDepth neZ.testDepth + 1) := by ring
          omega
        · rw [Finset.mem_sdiff] at hm
          have hm_i := Finset.mem_Icc.mp (hS_sub hm.1)
          obtain ⟨_, _, _, hc⟩ := j0Pt_spec_local hn_prime hn3 hord hm_i.1 (by omega)
          have hevQ : MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q ≠ 0 := by
            intro h0; exact hm.2 (Finset.mem_filter.mpr ⟨hS_sub hm.1, h0⟩)
          have hevP : MvPolynomial.eval ![j0PtX G m, j0PtY G m] P = 0 :=
            eval_eq_zero_of_isZeroOnCurve hP0 hc
          simp only [route, genericLeaf, hevQ, hevP, ↓reduceIte, hQ0, hP0]
          exact hS_eq m hm.1
      · obtain ⟨S, hS_sub, hS_card, hS_ne⟩ := ihne
        set ZP : Finset ℕ :=
          (Finset.Icc 1 (n - 1)).filter fun m => MvPolynomial.eval ![j0PtX G m, j0PtY G m] P = 0
        have hZP_le : ZP.card ≤ 3 * P.totalDegree :=
          j0_poly_zeros_card_le hp5 hn_prime hn3 hord P hP0
        set Z := ZQ ∪ ZP
        have hZ_le : Z.card ≤ 3 * Q.totalDegree + 3 * P.totalDegree :=
          le_trans (Finset.card_union_le ZQ ZP) (Nat.add_le_add hZQ_le hZP_le)
        refine ⟨S \ Z, Finset.Subset.trans Finset.sdiff_subset hS_sub, ?_, fun m hm => ?_⟩
        · have hsdiff : S.card ≤ (S \ Z).card + Z.card := by
            have := Finset.card_sdiff_add_card_inter S Z
            have hinter : (S ∩ Z).card ≤ Z.card := Finset.card_le_card Finset.inter_subset_right
            omega
          dsimp only [testDepth, maxTestDeg]
          set D := max (max P.totalDegree Q.totalDegree) (max eqZ.maxTestDeg neZ.maxTestDeg)
          have hP_le : P.totalDegree ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
          have hQ_le : Q.totalDegree ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
          have hne_deg : neZ.maxTestDeg ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
          have hne_td : neZ.testDepth ≤ max eqZ.testDepth neZ.testDepth := le_max_right _ _
          have hmul : 6 * neZ.maxTestDeg * neZ.testDepth ≤
              6 * D * max eqZ.testDepth neZ.testDepth := by gcongr
          have hstep : 6 * D * max eqZ.testDepth neZ.testDepth + 6 * D =
              6 * D * (max eqZ.testDepth neZ.testDepth + 1) := by ring
          omega
        · rw [Finset.mem_sdiff] at hm
          have hnotQ : m ∉ ZQ := fun h => hm.2 (Finset.mem_union_left ZP h)
          have hnotP : m ∉ ZP := fun h => hm.2 (Finset.mem_union_right ZQ h)
          have hevQ : MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q ≠ 0 := fun h0 =>
            hnotQ (Finset.mem_filter.mpr ⟨hS_sub hm.1, h0⟩)
          have hevP : MvPolynomial.eval ![j0PtX G m, j0PtY G m] P ≠ 0 := fun h0 =>
            hnotP (Finset.mem_filter.mpr ⟨hS_sub hm.1, h0⟩)
          simp only [route, genericLeaf, hevQ, hevP, ↓reduceIte, hQ0, hP0]
          exact hS_ne m hm.1

end AlgZeroTestNode

/-- **Adaptive Algebraic Zero-Test Computation Tree (`AlgZeroTestTree p`):**
Combines adaptive polynomial/rational zero-tests (`P(x, y) = 0` or `P(x, y) / Q(x, y) = 0`)
with pure bivariate rational functions `(num, den)` at every leaf. -/
abbrev AlgZeroTestTree (p : ℕ) :=
  AlgZeroTestNode p (MvPolynomial (Fin 2) (ZMod p) × MvPolynomial (Fin 2) (ZMod p))

namespace AlgZeroTestTree

/-- Maximum bivariate total degree across all rational leaves `(num, den)`. -/
noncomputable def maxLeafDeg {p : ℕ} : AlgZeroTestTree p → ℕ
  | .leaf pq => max pq.1.totalDegree pq.2.totalDegree
  | .polyTest _ eqZ neZ => max (maxLeafDeg eqZ) (maxLeafDeg neZ)
  | .ratTest _ _ eqZ neZ => max (maxLeafDeg eqZ) (maxLeafDeg neZ)

theorem leaf_deg_le_of_mem {p : ℕ} (T : AlgZeroTestTree p)
    (pq : MvPolynomial (Fin 2) (ZMod p) × MvPolynomial (Fin 2) (ZMod p))
    (h : T.MemLeaf pq) :
    max pq.1.totalDegree pq.2.totalDegree ≤ T.maxLeafDeg := by
  induction T with
  | leaf pq' =>
    dsimp only [AlgZeroTestNode.MemLeaf] at h
    subst h; exact le_refl _
  | polyTest _ eqZ neZ iheq ihne =>
    rcases h with h | h
    · exact le_trans (iheq h) (le_max_left _ _)
    · exact le_trans (ihne h) (le_max_right _ _)
  | ratTest _ _ eqZ neZ iheq ihne =>
    rcases h with h | h
    · exact le_trans (iheq h) (le_max_left _ _)
    · exact le_trans (ihne h) (le_max_right _ _)

/-- Exact evaluation of an `AlgZeroTestTree p` on `(x, y) ∈ 𝔽_p × 𝔽_p`. -/
noncomputable def evalOpt {p : ℕ} [Fact p.Prime] (T : AlgZeroTestTree p) (x y : ZMod p) :
    Option (ZMod p) :=
  match T.route x y with
  | none => none
  | some (num, den) =>
      let q := MvPolynomial.eval ![x, y] den
      if q = 0 then none else some (MvPolynomial.eval ![x, y] num / q)

end AlgZeroTestTree

/-- **Depth-Tracked Adaptive Algebraic Zero-Test Tree (`AlgZeroTestExprTree p`):**
Same adaptive zero-test branching, with `RatExpr p` arithmetic expressions at every leaf. -/
abbrev AlgZeroTestExprTree (p : ℕ) := AlgZeroTestNode p (RatExpr p)

namespace AlgZeroTestExprTree

def maxLeafDepth {p : ℕ} : AlgZeroTestExprTree p → ℕ
  | .leaf e => e.depth
  | .polyTest _ eqZ neZ => max (maxLeafDepth eqZ) (maxLeafDepth neZ)
  | .ratTest _ _ eqZ neZ => max (maxLeafDepth eqZ) (maxLeafDepth neZ)

noncomputable def evalOpt {p : ℕ} [Fact p.Prime] (T : AlgZeroTestExprTree p) (x y : ZMod p) :
    Option (ZMod p) :=
  match T.route x y with
  | none => none
  | some e => e.evalOpt x y

noncomputable def toRatTree {p : ℕ} : AlgZeroTestExprTree p → AlgZeroTestTree p
  | .leaf e => .leaf e.toRat
  | .polyTest P eqZ neZ => .polyTest P (toRatTree eqZ) (toRatTree neZ)
  | .ratTest P Q eqZ neZ => .ratTest P Q (toRatTree eqZ) (toRatTree neZ)

theorem toRatTree_testDepth {p : ℕ} (T : AlgZeroTestExprTree p) :
    T.toRatTree.testDepth = T.testDepth := by
  induction T with
  | leaf _ => rfl
  | polyTest _ _ _ iheq ihne => simp [toRatTree, AlgZeroTestNode.testDepth, iheq, ihne]
  | ratTest _ _ _ _ iheq ihne => simp [toRatTree, AlgZeroTestNode.testDepth, iheq, ihne]

theorem toRatTree_maxTestDeg {p : ℕ} (T : AlgZeroTestExprTree p) :
    T.toRatTree.maxTestDeg = T.maxTestDeg := by
  induction T with
  | leaf _ => rfl
  | polyTest _ _ _ iheq ihne => simp [toRatTree, AlgZeroTestNode.maxTestDeg, iheq, ihne]
  | ratTest _ _ _ _ iheq ihne => simp [toRatTree, AlgZeroTestNode.maxTestDeg, iheq, ihne]

theorem toRatTree_maxLeafDeg_le {p : ℕ} (T : AlgZeroTestExprTree p) :
    T.toRatTree.maxLeafDeg ≤ 2 ^ T.maxLeafDepth := by
  induction T with
  | leaf e =>
    exact e.maxDegree_le_two_pow_depth
  | polyTest _ eqZ neZ iheq ihne =>
    dsimp only [toRatTree, AlgZeroTestTree.maxLeafDeg, maxLeafDepth]
    exact max_le
      (le_trans iheq (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      (le_trans ihne (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
  | ratTest _ _ eqZ neZ iheq ihne =>
    dsimp only [toRatTree, AlgZeroTestTree.maxLeafDeg, maxLeafDepth]
    exact max_le
      (le_trans iheq (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      (le_trans ihne (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

theorem toRatTree_route {p : ℕ} (T : AlgZeroTestExprTree p) (x y : ZMod p) :
    T.toRatTree.route x y = (T.route x y).map RatExpr.toRat := by
  induction T with
  | leaf e => rfl
  | polyTest P eqZ neZ iheq ihne =>
    dsimp only [toRatTree, AlgZeroTestNode.route]
    split_ifs <;> assumption
  | ratTest P Q eqZ neZ iheq ihne =>
    dsimp only [toRatTree, AlgZeroTestNode.route]
    split_ifs <;> first | rfl | assumption

theorem toRatTree_evalOpt {p : ℕ} [Fact p.Prime] (T : AlgZeroTestExprTree p) (x y val : ZMod p)
    (h : T.evalOpt x y = some val) :
    T.toRatTree.evalOpt x y = some val := by
  unfold evalOpt at h
  unfold AlgZeroTestTree.evalOpt
  rw [toRatTree_route]
  cases hr : T.route x y with
  | none => simp [hr] at h
  | some e =>
    rw [hr] at h
    have hdiv := e.evalOpt_eq_div x y val h
    simp [hdiv.1, hdiv.2]

end AlgZeroTestExprTree

/-! ### 1C. Sequential Fan-Out Adaptive Zero-Test DAG (`AlgZeroTestDAG p w k`) -/

/-- Sequential/adaptive mixed arithmetic DAG where every cut gate is a polynomial zero-test MUX
(`if P(x, y) = 0 then wire_a else wire_b`). -/
inductive AlgZeroTestDAG (p : ℕ) : (w : ℕ) → (k : ℕ) → Type where
  | inputs : AlgZeroTestDAG p 2 0
  | arith {w k : ℕ} (prev : AlgZeroTestDAG p w k) (g : MixedGate p w false) :
      AlgZeroTestDAG p (w + 1) k
  | zeroCut {w k : ℕ} (prev : AlgZeroTestDAG p w k)
      (test : MvPolynomial (Fin 2) (ZMod p)) (thenW elseW : Fin w) :
      AlgZeroTestDAG p (w + 1) (k + 1)

namespace AlgZeroTestDAG

/-- Every `AlgZeroTestDAG` has at least `2` input wires. -/
theorem two_le_w {p : ℕ} : ∀ {w k : ℕ}, AlgZeroTestDAG p w k → 2 ≤ w
  | _, _, .inputs => le_refl 2
  | _, _, .arith prev _ => Nat.le_succ_of_le prev.two_le_w
  | _, _, .zeroCut prev _ _ _ => Nat.le_succ_of_le prev.two_le_w

/-- Embed any `AlgZeroTestDAG` directly into `MixedArithBoolDAG` with zero overhead! -/
noncomputable def toMixedDAG {p : ℕ} :
    ∀ {w k : ℕ}, AlgZeroTestDAG p w k → MixedArithBoolDAG p w k
  | _, _, .inputs => .inputs
  | _, _, .arith prev g => .arith prev.toMixedDAG g
  | _, _, .zeroCut prev P thenW elseW =>
      .cut prev.toMixedDAG
        (.mux (fun env =>
          match env ⟨0, by have := prev.two_le_w; omega⟩,
                env ⟨1, by have := prev.two_le_w; omega⟩ with
          | some x, some y => open Classical in decide (MvPolynomial.eval ![x, y] P = 0)
          | _, _ => false) thenW elseW)

/-- Maximum test polynomial degree across all `k` zero-test gates in an `AlgZeroTestDAG`. -/
noncomputable def maxTestDeg {p : ℕ} : ∀ {w k : ℕ}, AlgZeroTestDAG p w k → ℕ
  | _, _, .inputs => 0
  | _, _, .arith prev _ => prev.maxTestDeg
  | _, _, .zeroCut prev P _ _ => max prev.maxTestDeg P.totalDegree

/-- Arithmetic depth of every wire (identical to `toMixedDAG.wireDepth`). -/
def wireDepth {p : ℕ} : ∀ {w k : ℕ}, AlgZeroTestDAG p w k → (Fin w → ℕ)
  | _, _, .inputs => ![0, 0]
  | _, _, .arith prev g => Fin.lastCases (g.depth prev.wireDepth) prev.wireDepth
  | _, _, .zeroCut prev _ thenW elseW =>
      Fin.lastCases (max (prev.wireDepth thenW) (prev.wireDepth elseW)) prev.wireDepth

/-- Direct evaluation of all `w` wires of an `AlgZeroTestDAG`. -/
noncomputable def evalWires {p : ℕ} [Fact p.Prime] :
    ∀ {w k : ℕ}, AlgZeroTestDAG p w k → ZMod p → ZMod p → (Fin w → Option (ZMod p))
  | _, _, .inputs, x, y => ![some x, some y]
  | _, _, .arith prev g, x, y =>
      let env := prev.evalWires x y
      Fin.lastCases (g.eval env) env
  | _, _, .zeroCut prev P thenW elseW, x, y =>
      let env := prev.evalWires x y
      open Classical in
      Fin.lastCases (if MvPolynomial.eval ![x, y] P = 0 then env thenW else env elseW) env

/-- Actual Boolean zero-test signature taken on `(x, y)`. -/
noncomputable def actualSig {p : ℕ} :
    ∀ {w k : ℕ}, AlgZeroTestDAG p w k → ZMod p → ZMod p → (Fin k → Bool)
  | _, _, .inputs, _, _ => Fin.elim0
  | _, _, .arith prev _, x, y => prev.actualSig x y
  | _, _, .zeroCut prev P _ _, x, y =>
      open Classical in
      Fin.lastCases (decide (MvPolynomial.eval ![x, y] P = 0)) (prev.actualSig x y)

/-- Compile every wire of an `AlgZeroTestDAG` for a fixed cut vector `b : Fin k → Bool` into a
pure `RatExpr p`. -/
def compileWires {p : ℕ} :
    ∀ {w k : ℕ}, AlgZeroTestDAG p w k → (Fin k → Bool) → (Fin w → RatExpr p)
  | _, _, .inputs, _ => ![.varX, .varY]
  | _, _, .arith prev g, b =>
      let ws := prev.compileWires b
      Fin.lastCases (g.compileArith ws) ws
  | _, _, .zeroCut prev _ thenW elseW, b =>
      let ws := prev.compileWires (fun i => b i.castSucc)
      Fin.lastCases (if b (Fin.last _) then ws thenW else ws elseW) ws

theorem evalWires_eq_compileWires {p : ℕ} [Fact p.Prime] :
    ∀ {w k : ℕ} (D : AlgZeroTestDAG p w k) (x y : ZMod p) (i : Fin w),
      (D.compileWires (D.actualSig x y) i).evalOpt x y = D.evalWires x y i
  | _, _, .inputs, x, y, i => by fin_cases i <;> rfl
  | _, _, .arith prev g, x, y, i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, actualSig, evalWires, Fin.lastCases_last]
      cases g with
      | const c => rfl
      | add a b =>
        simp [MixedGate.compileArith, RatExpr.evalOpt, MixedGate.eval,
          evalWires_eq_compileWires prev x y a, evalWires_eq_compileWires prev x y b]
      | sub a b =>
        simp [MixedGate.compileArith, RatExpr.evalOpt, MixedGate.eval,
          evalWires_eq_compileWires prev x y a, evalWires_eq_compileWires prev x y b]
      | mul a b =>
        simp [MixedGate.compileArith, RatExpr.evalOpt, MixedGate.eval,
          evalWires_eq_compileWires prev x y a, evalWires_eq_compileWires prev x y b]
      | div a b =>
        simp [MixedGate.compileArith, RatExpr.evalOpt, MixedGate.eval,
          evalWires_eq_compileWires prev x y a, evalWires_eq_compileWires prev x y b]
    · intro j
      simp only [compileWires, actualSig, evalWires, Fin.lastCases_castSucc]
      exact evalWires_eq_compileWires prev x y j
  | _, _, .zeroCut prev P thenW elseW, x, y, i => by
    classical
    have hpre : (fun j => (prev.zeroCut P thenW elseW).actualSig x y j.castSucc) =
        prev.actualSig x y := by
      funext j; simp [actualSig]
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, evalWires, Fin.lastCases_last, hpre]
      have hlast : (prev.zeroCut P thenW elseW).actualSig x y (Fin.last _) =
          decide (MvPolynomial.eval ![x, y] P = 0) := by simp [actualSig]
      rw [hlast]
      by_cases hP : MvPolynomial.eval ![x, y] P = 0
      · simp only [hP, decide_true, ↓reduceIte]
        exact evalWires_eq_compileWires prev x y thenW
      · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact evalWires_eq_compileWires prev x y elseW
    · intro j
      simp only [compileWires, evalWires, Fin.lastCases_castSucc, hpre]
      exact evalWires_eq_compileWires prev x y j

theorem compileWires_depth_le {p : ℕ} :
    ∀ {w k : ℕ} (D : AlgZeroTestDAG p w k) (b : Fin k → Bool) (i : Fin w),
      (D.compileWires b i).depth ≤ D.wireDepth i
  | _, _, .inputs, _, i => by fin_cases i <;> simp [compileWires, wireDepth, RatExpr.depth]
  | _, _, .arith prev g, b, i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, wireDepth, Fin.lastCases_last]
      cases g with
      | const c => simp [MixedGate.compileArith, RatExpr.depth, MixedGate.depth]
      | add l r | sub l r | mul l r | div l r =>
        dsimp only [MixedGate.compileArith, RatExpr.depth, MixedGate.depth]
        have hl := compileWires_depth_le prev b l
        have hr := compileWires_depth_le prev b r
        omega
    · intro j
      simp only [compileWires, wireDepth, Fin.lastCases_castSucc]
      exact compileWires_depth_le prev b j
  | _, _, .zeroCut prev _ thenW elseW, b, i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, wireDepth, Fin.lastCases_last]
      split_ifs
      · exact le_trans (compileWires_depth_le prev _ thenW) (le_max_left _ _)
      · exact le_trans (compileWires_depth_le prev _ elseW) (le_max_right _ _)
    · intro j
      simp only [compileWires, wireDepth, Fin.lastCases_castSucc]
      exact compileWires_depth_le prev _ j

/-- Generic signature of an `AlgZeroTestDAG` on `y² = x³ + b`. -/
noncomputable def genericSig {p : ℕ} (b : ZMod p) :
    ∀ {w k : ℕ}, AlgZeroTestDAG p w k → (Fin k → Bool)
  | _, _, .inputs => Fin.elim0
  | _, _, .arith prev _ => prev.genericSig b
  | _, _, .zeroCut prev P _ _ =>
      Fin.lastCases (@decide (IsZeroOnCurve b P) (Classical.propDecidable _)) (prev.genericSig b)

/-- **Generic-Branch Survival for Sequential/Adaptive `AlgZeroTestDAG` (`generic_sig_survival`):**
Along `D.genericSig b`, at least **`(n - 1) - 3 * D.maxTestDeg * k`** nonzero curve points follow
the EXACT same signature (hence compute the single pure rational expression
`D.compileWires (D.genericSig b) out`!) — ZERO `2^k` blowup! -/
theorem generic_sig_survival {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n) :
    ∀ {w k : ℕ} (D : AlgZeroTestDAG p w k),
      ∃ S : Finset ℕ,
        S ⊆ Finset.Icc 1 (n - 1) ∧
        n - 1 ≤ S.card + 3 * D.maxTestDeg * k ∧
        ∀ m ∈ S, D.actualSig (j0PtX G m) (j0PtY G m) = D.genericSig b
  | _, _, .inputs =>
    ⟨Finset.Icc 1 (n - 1), Finset.Subset.refl _, by rw [Nat.card_Icc]; simp,
      fun _ _ => by funext i; exact Fin.elim0 i⟩
  | _, _, .arith prev _ => generic_sig_survival hp5 hn_prime hn3 hord prev
  | _, k + 1, .zeroCut prev P thenW elseW => by
    classical
    obtain ⟨S, hS_sub, hS_card, hS_sig⟩ := generic_sig_survival hp5 hn_prime hn3 hord prev
    by_cases hP0 : IsZeroOnCurve b P
    · refine ⟨S, hS_sub, ?_, fun m hm => ?_⟩
      · dsimp only [maxTestDeg]
        have h1 : 3 * prev.maxTestDeg * k ≤ 3 * max prev.maxTestDeg P.totalDegree * (k + 1) := by
          have : prev.maxTestDeg ≤ max prev.maxTestDeg P.totalDegree := le_max_left _ _
          have : k ≤ k + 1 := Nat.le_succ k
          gcongr
        omega
      · funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have hm_i := Finset.mem_Icc.mp (hS_sub hm)
          obtain ⟨_, _, _, hc⟩ := j0Pt_spec_local hn_prime hn3 hord hm_i.1 (by omega)
          have hev := eval_eq_zero_of_isZeroOnCurve hP0 hc
          simp [actualSig, genericSig, hP0, hev]
        · simp only [actualSig, genericSig, Fin.lastCases_castSucc]
          exact congrFun (hS_sig m hm) j
    · set Z : Finset ℕ :=
        (Finset.Icc 1 (n - 1)).filter fun m => MvPolynomial.eval ![j0PtX G m, j0PtY G m] P = 0
      have hZ_le : Z.card ≤ 3 * P.totalDegree :=
        j0_poly_zeros_card_le hp5 hn_prime hn3 hord P hP0
      refine ⟨S \ Z, Finset.Subset.trans Finset.sdiff_subset hS_sub, ?_, fun m hm => ?_⟩
      · have hsdiff : S.card ≤ (S \ Z).card + Z.card := by
          have := Finset.card_sdiff_add_card_inter S Z
          have hinter : (S ∩ Z).card ≤ Z.card := Finset.card_le_card Finset.inter_subset_right
          omega
        dsimp only [maxTestDeg]
        set D := max prev.maxTestDeg P.totalDegree
        have h1 : prev.maxTestDeg ≤ D := le_max_left _ _
        have h2 : P.totalDegree ≤ D := le_max_right _ _
        have hmul : 3 * prev.maxTestDeg * k ≤ 3 * D * k := by gcongr
        have hstep : 3 * D * k + 3 * D = 3 * D * (k + 1) := by ring
        omega
      · rw [Finset.mem_sdiff] at hm
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have hev : MvPolynomial.eval ![j0PtX G m, j0PtY G m] P ≠ 0 := fun h0 =>
            hm.2 (Finset.mem_filter.mpr ⟨hS_sub hm.1, h0⟩)
          simp [actualSig, genericSig, hP0, hev]
        · simp only [actualSig, genericSig, Fin.lastCases_castSucc]
          exact congrFun (hS_sig m hm.1) j

end AlgZeroTestDAG

/-! ### 1D. Pillar 1 Master Lower Bounds on `j = 0`, `secp256k1` (`k = 2^{120}`), and `secp384k1` (`k = 2^{180}`) -/

/-- **General `j = 0` Adaptive Algebraic Zero-Test Tree Lower Bound:**
For ANY prime-order `j = 0` curve (`n ≠ p`, `n < 2 * p`) and ANY `T : AlgZeroTestTree p`
computing exact ECDLP on `⟨G⟩`, with `E := 6 * T.maxTestDeg * T.testDepth`:
1. Always: **`((n - 1) - E) * ((n - 1) - E - 3) ≤ 2 * (n - 1) * (6 * T.maxLeafDeg + 2)`**.
2. When `n < p`: **`((n - 1) - E) * ((n - 1) - E - 1) ≤ 2 * (n - 1) * (6 * T.maxLeafDeg + 2)`**. -/
theorem j0_algZeroTest_tree_bound {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    (T : AlgZeroTestTree p)
    (hT : ∀ m : ℕ, 1 ≤ m → m < n → T.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod p)) :
    let E := 6 * T.maxTestDeg * T.testDepth
    (n - 1 - E) * (n - 1 - E - 3) ≤ 2 * (n - 1) * (6 * T.maxLeafDeg + 2) ∧
    (n < p → (n - 1 - E) * (n - 1 - E - 1) ≤ 2 * (n - 1) * (6 * T.maxLeafDeg + 2)) := by
  dsimp only
  set E := 6 * T.maxTestDeg * T.testDepth
  obtain ⟨S, hS_sub, hS_card, hS_route⟩ :=
    AlgZeroTestNode.generic_branch_survival hp5 hn_prime hn3 hord T
  by_cases hS_empty : S = ∅
  · subst hS_empty
    have hle : n - 1 ≤ E := by simpa using hS_card
    have hsub0 : n - 1 - E = 0 := Nat.sub_eq_zero_of_le hle
    simp [hsub0]
  · obtain ⟨m₀, hm₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
    cases hgl : T.genericLeaf b with
    | none =>
      exfalso
      have hm₀_i := Finset.mem_Icc.mp (hS_sub hm₀)
      have hev := hT m₀ hm₀_i.1 (by omega)
      unfold AlgZeroTestTree.evalOpt at hev
      rw [hS_route m₀ hm₀, hgl] at hev
      simp at hev
    | some pq =>
      have hdeg : max pq.1.totalDegree pq.2.totalDegree ≤ T.maxLeafDeg :=
        T.leaf_deg_le_of_mem pq (T.genericLeaf_memLeaf b pq hgl)
      have hS_match : ∀ m ∈ S, J0RatMatchesAt G pq.1 pq.2 m := by
        intro m hm
        have hm_i := Finset.mem_Icc.mp (hS_sub hm)
        have hev := hT m hm_i.1 (by omega)
        unfold AlgZeroTestTree.evalOpt at hev
        rw [hS_route m hm, hgl] at hev
        dsimp only at hev
        split_ifs at hev with hq
        exact ⟨hq, Option.some.inj hev⟩
      have hlw := j0_lange_winterhof_rat_bound_sharp hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p
        pq.1 pq.2 S hS_sub hS_match
      have hsub_le : n - 1 - E ≤ S.card := by omega
      constructor
      · calc (n - 1 - E) * (n - 1 - E - 3)
            ≤ S.card * (S.card - 3) := Nat.mul_le_mul hsub_le (by omega)
          _ ≤ 2 * (n - 1) * (6 * max pq.1.totalDegree pq.2.totalDegree + 2) := hlw.1
          _ ≤ 2 * (n - 1) * (6 * T.maxLeafDeg + 2) := Nat.mul_le_mul_left _ (by omega)
      · intro hn_lt_p
        calc (n - 1 - E) * (n - 1 - E - 1)
            ≤ S.card * (S.card - 1) := Nat.mul_le_mul hsub_le (by omega)
          _ ≤ 2 * (n - 1) * (6 * max pq.1.totalDegree pq.2.totalDegree + 2) := hlw.2 hn_lt_p
          _ ≤ 2 * (n - 1) * (6 * T.maxLeafDeg + 2) := Nat.mul_le_mul_left _ (by omega)

/-- **Pillar 1 Headline — Bitcoin `secp256k1` Survives `k = 2^{120}` (`> 10^{36}`) Adaptive
Algebraic Zero-Test Cuts (Degree `d_test ≤ 2^{120}`):**
Even with `k ≤ 2^{120}` adaptive polynomial/rational equality tests of degree `d_test ≤ 2^{120}`
(in fact ANY `T` with `6 * T.maxTestDeg * T.testDepth ≤ 2^{250}`!):
1. Every `AlgZeroTestTree Secp256k1.p` computing exact `secp256k1` ECDLP MUST have
   **`2 ^ 252 < T.maxLeafDeg`** (hence **`2 ^ 250 < T.maxLeafDeg`**)!
2. Every `AlgZeroTestExprTree Secp256k1.p` MUST have **`253 ≤ T.maxLeafDepth`** (hence
   **`251 ≤ T.maxLeafDepth`**)!
3. Every sequential/adaptive `AlgZeroTestDAG Secp256k1.p w k` with `k ≤ 2 ^ 120` and
   `D.maxTestDeg ≤ 2 ^ 120` MUST have **`253 ≤ D.wireDepth out`** (hence **`251 ≤ D.wireDepth out`**)! -/
theorem secp256k1_algZeroTest_floor :
    (∀ T : AlgZeroTestTree Secp256k1.p,
      T.testDepth ≤ 2 ^ 120 → T.maxTestDeg ≤ 2 ^ 120 →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        T.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 252 < T.maxLeafDeg ∧ 2 ^ 250 < T.maxLeafDeg) ∧
    (∀ T : AlgZeroTestExprTree Secp256k1.p,
      T.testDepth ≤ 2 ^ 120 → T.maxTestDeg ≤ 2 ^ 120 →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        T.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      253 ≤ T.maxLeafDepth ∧ 251 ≤ T.maxLeafDepth) ∧
    (∀ {w k : ℕ} (D : AlgZeroTestDAG Secp256k1.p w k) (out : Fin w),
      k ≤ 2 ^ 120 → D.maxTestDeg ≤ 2 ^ 120 →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        D.evalWires (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) out =
          some (m : ZMod Secp256k1.p)) →
      253 ≤ D.wireDepth out ∧ 251 ≤ D.wireDepth out) := by
  have hTree : ∀ T : AlgZeroTestTree Secp256k1.p,
      T.testDepth ≤ 2 ^ 120 → T.maxTestDeg ≤ 2 ^ 120 →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        T.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 252 < T.maxLeafDeg := by
    intro T htd hmd hT
    have hT' : ∀ m, 1 ≤ m → m < Secp256k1.n →
        T.evalOpt (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m) =
          some (m : ZMod Secp256k1.p) := fun m hm1 hmn => by
      rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
      rw [hx, hy]; exact hT m hm1 hmn
    have hb := (j0_algZeroTest_tree_bound (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
      (G := Secp256k1.G) (by decide) secp256k1_b7_ne_zero Secp256k1.n_prime (by decide)
      secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide) T hT').2 (by decide)
    have hE : 6 * T.maxTestDeg * T.testDepth ≤ 2 ^ 250 := by
      calc 6 * T.maxTestDeg * T.testDepth
          ≤ 6 * 2 ^ 120 * 2 ^ 120 := by gcongr
        _ ≤ 2 ^ 250 := by decide
    have hdeg := secp256k1_deg_floor_of_peeled_region_bound (E := 6 * T.maxTestDeg * T.testDepth)
      (R := 1) (D := T.maxLeafDeg) hE (by decide) (by simpa using hb)
    simpa using hdeg
  refine ⟨fun T htd hmd hT =>
      let h252 := hTree T htd hmd hT
      ⟨h252, lt_trans (by decide : 2 ^ 250 < 2 ^ 252) h252⟩,
    fun T htd hmd hT => ?_, fun {w k} D out hk hmd hD => ?_⟩
  · have h252 : 2 ^ 252 < T.toRatTree.maxLeafDeg :=
      hTree T.toRatTree (by rwa [T.toRatTree_testDepth]) (by rwa [T.toRatTree_maxTestDeg])
        (fun m hm1 hmn => T.toRatTree_evalOpt _ _ _ (hT m hm1 hmn))
    have hle := T.toRatTree_maxLeafDeg_le
    have hd : 253 ≤ T.maxLeafDepth := by
      by_contra hlt; push Not at hlt
      have hpow : 2 ^ T.maxLeafDepth ≤ 2 ^ 252 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact ⟨hd, by omega⟩
  · obtain ⟨S, hS_sub, hS_card, hS_sig⟩ :=
      AlgZeroTestDAG.generic_sig_survival (p := Secp256k1.p) (n := Secp256k1.n)
        (b := 7) (G := Secp256k1.G) (by decide) Secp256k1.n_prime (by decide)
        secp256k1_addOrderOf_G D
    set E_expr := D.compileWires (D.genericSig 7) out
    have hS_match : ∀ m ∈ S, J0RatMatchesAt (b := 7) Secp256k1.G E_expr.toRat.1 E_expr.toRat.2 m := by
      intro m hm
      have hm_i := Finset.mem_Icc.mp (hS_sub hm)
      rcases secp256k1_j0Pt_eq_pt hm_i.1 (by omega) with ⟨hx, hy⟩
      have heval : E_expr.evalOpt (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m) =
          some (m : ZMod Secp256k1.p) := by
        dsimp only [E_expr]
        rw [← hS_sig m hm, D.evalWires_eq_compileWires, hx, hy]
        exact hD m hm_i.1 (by omega)
      exact E_expr.evalOpt_eq_div _ _ _ heval
    have hlw := (j0_lange_winterhof_rat_bound_sharp (p := Secp256k1.p) (n := Secp256k1.n)
      (b := 7) (G := Secp256k1.G) (by decide) secp256k1_b7_ne_zero Secp256k1.n_prime (by decide)
      secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide) E_expr.toRat.1 E_expr.toRat.2 S
      hS_sub hS_match).2 (by decide)
    have hE : 3 * D.maxTestDeg * k ≤ 2 ^ 250 := by
      calc 3 * D.maxTestDeg * k ≤ 3 * 2 ^ 120 * 2 ^ 120 := by gcongr
        _ ≤ 2 ^ 250 := by decide
    have hsub_le : Secp256k1.n - 1 - 3 * D.maxTestDeg * k ≤ S.card := by omega
    have hb : (Secp256k1.n - 1 - 3 * D.maxTestDeg * k) *
        (Secp256k1.n - 1 - 3 * D.maxTestDeg * k - 1) ≤
        2 * 1 ^ 2 * (Secp256k1.n - 1) * (6 * (2 ^ D.wireDepth out) + 2) := by
      have hdeg_le : max E_expr.toRat.1.totalDegree E_expr.toRat.2.totalDegree ≤
          2 ^ D.wireDepth out :=
        le_trans E_expr.maxDegree_le_two_pow_depth
          (Nat.pow_le_pow_right (by decide) (D.compileWires_depth_le _ out))
      calc (Secp256k1.n - 1 - 3 * D.maxTestDeg * k) *
              (Secp256k1.n - 1 - 3 * D.maxTestDeg * k - 1)
          ≤ S.card * (S.card - 1) := Nat.mul_le_mul hsub_le (by omega)
        _ ≤ 2 * (Secp256k1.n - 1) *
              (6 * max E_expr.toRat.1.totalDegree E_expr.toRat.2.totalDegree + 2) := hlw
        _ ≤ 2 * 1 ^ 2 * (Secp256k1.n - 1) * (6 * (2 ^ D.wireDepth out) + 2) := by
              simp only [one_pow, mul_one]; gcongr
    have hpow_gt := secp256k1_deg_floor_of_peeled_region_bound hE (by decide : 1 ≤ 2 ^ 125) hb
    simp only [one_pow, one_mul] at hpow_gt
    have hd : 253 ≤ D.wireDepth out := by
      by_contra hlt; push Not at hlt
      have hpow : 2 ^ D.wireDepth out ≤ 2 ^ 252 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact ⟨hd, by omega⟩

/-- **Pillar 1 Headline — All Five `secp384k1` Candidates Survive `k = 2^{180}` Adaptive
Algebraic Zero-Test Cuts (Degree `d_test ≤ 2^{180}`):**
Across EVERY `c ∈ allSecp384k1Candidates`, even `k ≤ 2^{180}` adaptive equality tests of degree
`d_test ≤ 2^{180}` STILL force **`2 ^ 380 < T.maxLeafDeg`** (hence `> 2 ^ 378`) and depth
**`381 ≤ depth`** (hence `≥ 379`) across trees, expression trees, and fan-out DAGs! -/
theorem secp384k1_algZeroTest_floor
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0) :
    (∀ T : AlgZeroTestTree c.p,
      T.testDepth ≤ 2 ^ 180 → T.maxTestDeg ≤ 2 ^ 180 →
      (∀ m, 1 ≤ m → m < c.n →
        T.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
          some (m : ZMod c.p)) →
      2 ^ 380 < T.maxLeafDeg ∧ 2 ^ 378 < T.maxLeafDeg) ∧
    (∀ T : AlgZeroTestExprTree c.p,
      T.testDepth ≤ 2 ^ 180 → T.maxTestDeg ≤ 2 ^ 180 →
      (∀ m, 1 ≤ m → m < c.n →
        T.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
          some (m : ZMod c.p)) →
      381 ≤ T.maxLeafDepth ∧ 379 ≤ T.maxLeafDepth) ∧
    (∀ {w k : ℕ} (D : AlgZeroTestDAG c.p w k) (out : Fin w),
      k ≤ 2 ^ 180 → D.maxTestDeg ≤ 2 ^ 180 →
      (∀ m, 1 ≤ m → m < c.n →
        D.evalWires (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) out =
          some (m : ZMod c.p)) →
      381 ≤ D.wireDepth out ∧ 379 ≤ D.wireDepth out) := by
  have hord : addOrderOf G = c.n := by
    have hdvd : addOrderOf G ∣ c.n := addOrderOf_dvd_of_nsmul_eq_zero hG_ord
    rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG_ne
    · exact heq
  have hparams := secp384k1_candidate_core_params c hc
  have hb_ne : (c.b : ZMod c.p) ≠ 0 := by
    intro h0
    exact hparams.2.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c.b c.p).mp h0))
  have hTree : ∀ T : AlgZeroTestTree c.p,
      T.testDepth ≤ 2 ^ 180 → T.maxTestDeg ≤ 2 ^ 180 →
      (∀ m, 1 ≤ m → m < c.n →
        T.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
          some (m : ZMod c.p)) →
      2 ^ 380 < T.maxLeafDeg := by
    intro T htd hmd hT
    have hb := (j0_algZeroTest_tree_bound (p := c.p) (n := c.n) (b := (c.b : ZMod c.p))
      (G := G) hparams.1 hb_ne hn hparams.2.2.1 hord hparams.2.2.2.1 hparams.2.2.2.2 T hT).1
    have hE : 6 * T.maxTestDeg * T.testDepth ≤ 2 ^ 378 := by
      calc 6 * T.maxTestDeg * T.testDepth
          ≤ 6 * 2 ^ 180 * 2 ^ 180 := by gcongr
        _ ≤ 2 ^ 378 := by decide
    have hdeg := secp384k1_deg_floor_of_peeled_region_bound c hc
      (E := 6 * T.maxTestDeg * T.testDepth) (R := 1) (D := T.maxLeafDeg)
      hE (by decide) (by simpa using hb)
    simpa using hdeg
  refine ⟨fun T htd hmd hT =>
      let h380 := hTree T htd hmd hT
      ⟨h380, lt_trans (by decide : 2 ^ 378 < 2 ^ 380) h380⟩,
    fun T htd hmd hT => ?_, fun {w k} D out hk hmd hD => ?_⟩
  · have h380 : 2 ^ 380 < T.toRatTree.maxLeafDeg :=
      hTree T.toRatTree (by rwa [T.toRatTree_testDepth]) (by rwa [T.toRatTree_maxTestDeg])
        (fun m hm1 hmn => T.toRatTree_evalOpt _ _ _ (hT m hm1 hmn))
    have hle := T.toRatTree_maxLeafDeg_le
    have hd : 381 ≤ T.maxLeafDepth := by
      by_contra hlt; push Not at hlt
      have hpow : 2 ^ T.maxLeafDepth ≤ 2 ^ 380 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact ⟨hd, by omega⟩
  · obtain ⟨S, hS_sub, hS_card, hS_sig⟩ :=
      AlgZeroTestDAG.generic_sig_survival (p := c.p) (n := c.n) (b := (c.b : ZMod c.p)) (G := G)
        hparams.1 hn hparams.2.2.1 hord D
    set E_expr := D.compileWires (D.genericSig (c.b : ZMod c.p)) out
    have hS_match : ∀ m ∈ S,
        J0RatMatchesAt (b := (c.b : ZMod c.p)) G E_expr.toRat.1 E_expr.toRat.2 m := by
      intro m hm
      have hm_i := Finset.mem_Icc.mp (hS_sub hm)
      have heval : E_expr.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m)
          (j0PtY (b := (c.b : ZMod c.p)) G m) = some (m : ZMod c.p) := by
        dsimp only [E_expr]
        rw [← hS_sig m hm, D.evalWires_eq_compileWires]
        exact hD m hm_i.1 (by omega)
      exact E_expr.evalOpt_eq_div _ _ _ heval
    have hlw := (j0_lange_winterhof_rat_bound_sharp (p := c.p) (n := c.n) (b := (c.b : ZMod c.p))
      (G := G) hparams.1 hb_ne hn hparams.2.2.1 hord hparams.2.2.2.1 hparams.2.2.2.2
      E_expr.toRat.1 E_expr.toRat.2 S hS_sub hS_match).1
    have hE : 3 * D.maxTestDeg * k ≤ 2 ^ 378 := by
      calc 3 * D.maxTestDeg * k ≤ 3 * 2 ^ 180 * 2 ^ 180 := by gcongr
        _ ≤ 2 ^ 378 := by decide
    have hsub_le : c.n - 1 - 3 * D.maxTestDeg * k ≤ S.card := by omega
    have hb : (c.n - 1 - 3 * D.maxTestDeg * k) * (c.n - 1 - 3 * D.maxTestDeg * k - 3 * 1) ≤
        2 * 1 ^ 2 * (c.n - 1) * (6 * (2 ^ D.wireDepth out) + 2) := by
      have hdeg_le : max E_expr.toRat.1.totalDegree E_expr.toRat.2.totalDegree ≤
          2 ^ D.wireDepth out :=
        le_trans E_expr.maxDegree_le_two_pow_depth
          (Nat.pow_le_pow_right (by decide) (D.compileWires_depth_le _ out))
      calc (c.n - 1 - 3 * D.maxTestDeg * k) * (c.n - 1 - 3 * D.maxTestDeg * k - 3 * 1)
          ≤ S.card * (S.card - 3) := Nat.mul_le_mul hsub_le (by omega)
        _ ≤ 2 * (c.n - 1) * (6 * max E_expr.toRat.1.totalDegree E_expr.toRat.2.totalDegree + 2) := hlw
        _ ≤ 2 * 1 ^ 2 * (c.n - 1) * (6 * (2 ^ D.wireDepth out) + 2) := by
              simp only [one_pow, mul_one]; gcongr
    have hpow_gt := secp384k1_deg_floor_of_peeled_region_bound c hc hE (by decide : 1 ≤ 2 ^ 189) hb
    simp only [one_pow, one_mul] at hpow_gt
    have hd : 381 ≤ D.wireDepth out := by
      by_contra hlt; push Not at hlt
      have hpow : 2 ^ D.wireDepth out ≤ 2 ^ 380 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact ⟨hd, by omega⟩

end Pillar1AlgZeroTest

/-! ## Section 2 (Pillar 2): 1D Interval / Threshold Comparison Scissors (`k = 2^{124}` / `2^{188}`) -/

section Pillar2Threshold1D

/-- The `k`-bit 1D threshold comparison signature `fun i => decide (x < c i)`. -/
def thresholdSig {α : Type*} [LinearOrder α] {k : ℕ} (c : Fin k → α) (x : α) : Fin k → Bool :=
  fun i => decide (x < c i)

/-- **Exact 1D Interval Arrangement Theorem (`card_image_threshold_le`):**
For ANY linearly ordered type `α` (in particular `ℕ` or `ℝ`), ANY finite set `Ω : Finset α`,
and ANY `k` arbitrary threshold cuts `c_1, ..., c_k : α`, the number of distinct Boolean
comparison vectors `(decide (x < c_i))_{i : Fin k}` realized over `x ∈ Ω` is **at most `k + 1`**
(linear, NOT `2^k`!!).

Proof via Hamming-weight injectivity: for any `x ≤ y`, `{i | y < c i} ⊆ {i | x < c i}`, so equal
Hamming weights force identical threshold signatures! -/
theorem card_image_threshold_le {α : Type*} [LinearOrder α] {k : ℕ}
    (c : Fin k → α) (Ω : Finset α) :
    (Ω.image (thresholdSig c)).card ≤ k + 1 := by
  let wt : (Fin k → Bool) → ℕ := fun b => (Finset.univ.filter fun i : Fin k => b i = true).card
  have hinj : Set.InjOn wt (Ω.image (thresholdSig c) : Set (Fin k → Bool)) := by
    intro b₁ hb₁ b₂ hb₂ hwt
    rw [Finset.mem_coe, Finset.mem_image] at hb₁ hb₂
    rcases hb₁ with ⟨x, _, rfl⟩
    rcases hb₂ with ⟨y, _, rfl⟩
    have hsub_of_le : ∀ {u v : α}, u ≤ v →
        (Finset.univ.filter fun i : Fin k => thresholdSig c v i = true) ⊆
        (Finset.univ.filter fun i : Fin k => thresholdSig c u i = true) := by
      intro u v huv i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, thresholdSig, decide_eq_true_eq]
        at hi ⊢
      exact lt_of_le_of_lt huv hi
    have hset_eq : (Finset.univ.filter fun i : Fin k => thresholdSig c x i = true) =
        (Finset.univ.filter fun i : Fin k => thresholdSig c y i = true) := by
      rcases le_total x y with hxy | hyx
      · exact (Finset.eq_of_subset_of_card_le (hsub_of_le hxy) (le_of_eq hwt)).symm
      · exact Finset.eq_of_subset_of_card_le (hsub_of_le hyx) (le_of_eq hwt.symm)
    funext i
    have hiff : thresholdSig c x i = true ↔ thresholdSig c y i = true := by
      have hm := congrArg (fun S => i ∈ S) hset_eq
      simpa using hm
    cases hx : thresholdSig c x i <;> cases hy : thresholdSig c y i <;> simp_all
  have hmaps : ∀ b ∈ Ω.image (thresholdSig c), wt b ∈ Finset.range (k + 1) := by
    intro b _
    rw [Finset.mem_range]
    have hle : wt b ≤ (Finset.univ : Finset (Fin k)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  calc (Ω.image (thresholdSig c)).card
      ≤ (Finset.range (k + 1)).card := Finset.card_le_card_of_injOn wt hmaps hinj
    _ = k + 1 := Finset.card_range (k + 1)

/-- Lifting `card_image_threshold_le` along any coordinate extraction `coord : β → α`
(e.g., `m ↦ (j0PtX G m).val` or `m ↦ (j0PtY G m).val`). -/
theorem card_image_threshold_comp_le {α β : Type*} [LinearOrder α] [DecidableEq β] {k : ℕ}
    (c : Fin k → α) (coord : β → α) (Ω : Finset β) :
    (Ω.image fun x => thresholdSig c (coord x)).card ≤ k + 1 := by
  have hcomp : (Ω.image fun x => thresholdSig c (coord x)) =
      (Ω.image coord).image (thresholdSig c) := by
    ext b; simp
  rw [hcomp]
  exact card_image_threshold_le c (Ω.image coord)

/-- **1D Interval / Threshold Comparison Hybrid Circuit (`Threshold1DCircuit p k`):**
Combines `k` 1D integer threshold comparisons `val(x) < c_i` (when `useY = false`) or
`val(y) < c_i` (when `useY = true`) with bivariate rational functions `(num b, den b)` per region. -/
structure Threshold1DCircuit (p k : ℕ) where
  useY : Bool
  thresholds : Fin k → ℕ
  num : (Fin k → Bool) → MvPolynomial (Fin 2) (ZMod p)
  den : (Fin k → Bool) → MvPolynomial (Fin 2) (ZMod p)

namespace Threshold1DCircuit

def axisVal {p k : ℕ} (H : Threshold1DCircuit p k) (x y : ZMod p) : ℕ :=
  if H.useY then y.val else x.val

def signature {p k : ℕ} (H : Threshold1DCircuit p k) (x y : ZMod p) : Fin k → Bool :=
  thresholdSig H.thresholds (H.axisVal x y)

noncomputable def maxDeg {p k : ℕ} (H : Threshold1DCircuit p k) : ℕ :=
  Finset.univ.sup fun b : Fin k → Bool => max (H.num b).totalDegree (H.den b).totalDegree

theorem branch_maxDeg_le {p k : ℕ} (H : Threshold1DCircuit p k) (b : Fin k → Bool) :
    max (H.num b).totalDegree (H.den b).totalDegree ≤ H.maxDeg :=
  Finset.le_sup (f := fun b : Fin k → Bool => max (H.num b).totalDegree (H.den b).totalDegree)
    (Finset.mem_univ b)

noncomputable def evalOpt {p k : ℕ} [Fact p.Prime]
    (H : Threshold1DCircuit p k) (x y : ZMod p) : Option (ZMod p) :=
  let b := H.signature x y
  let q := MvPolynomial.eval ![x, y] (H.den b)
  if q = 0 then none else some (MvPolynomial.eval ![x, y] (H.num b) / q)

theorem evalOpt_eq_some_iff {p k : ℕ} [Fact p.Prime]
    (H : Threshold1DCircuit p k) (x y val : ZMod p) :
    H.evalOpt x y = some val ↔
      MvPolynomial.eval ![x, y] (H.den (H.signature x y)) ≠ 0 ∧
      MvPolynomial.eval ![x, y] (H.num (H.signature x y)) /
        MvPolynomial.eval ![x, y] (H.den (H.signature x y)) = val := by
  unfold evalOpt; dsimp only; split_ifs with hq <;> simp [hq]

end Threshold1DCircuit

/-- **Sequential/Adaptive Mixed Arithmetic + 1D Threshold DAG (`Threshold1DDAG p w k`):**
A fan-out arithmetic DAG with `+`, `-`, `*`, `/` interleaved with `k` 1D threshold comparison
MUX gates on `val(x) < c` (when `useY = false`) or `val(y) < c` (when `useY = true`). -/
inductive Threshold1DDAG (p : ℕ) (useY : Bool) : (w : ℕ) → (k : ℕ) → Type where
  | inputs : Threshold1DDAG p useY 2 0
  | arith {w k : ℕ} (prev : Threshold1DDAG p useY w k) (g : MixedGate p w false) :
      Threshold1DDAG p useY (w + 1) k
  | threshCut {w k : ℕ} (prev : Threshold1DDAG p useY w k) (c : ℕ) (thenW elseW : Fin w) :
      Threshold1DDAG p useY (w + 1) (k + 1)

namespace Threshold1DDAG

def wireDepth {p : ℕ} {useY : Bool} : ∀ {w k : ℕ}, Threshold1DDAG p useY w k → (Fin w → ℕ)
  | _, _, .inputs => ![0, 0]
  | _, _, .arith prev g => Fin.lastCases (g.depth prev.wireDepth) prev.wireDepth
  | _, _, .threshCut prev _ thenW elseW =>
      Fin.lastCases (max (prev.wireDepth thenW) (prev.wireDepth elseW)) prev.wireDepth

def thresholds {p : ℕ} {useY : Bool} : ∀ {w k : ℕ}, Threshold1DDAG p useY w k → (Fin k → ℕ)
  | _, _, .inputs => Fin.elim0
  | _, _, .arith prev _ => prev.thresholds
  | _, _, .threshCut prev c _ _ => Fin.lastCases c prev.thresholds

def evalWires {p : ℕ} [Fact p.Prime] {useY : Bool} :
    ∀ {w k : ℕ}, Threshold1DDAG p useY w k → ZMod p → ZMod p → (Fin w → Option (ZMod p))
  | _, _, .inputs, x, y => ![some x, some y]
  | _, _, .arith prev g, x, y =>
      let env := prev.evalWires x y
      Fin.lastCases (g.eval env) env
  | _, _, .threshCut prev c thenW elseW, x, y =>
      let env := prev.evalWires x y
      let v := if useY then y.val else x.val
      Fin.lastCases (if v < c then env thenW else env elseW) env

def compileWires {p : ℕ} {useY : Bool} :
    ∀ {w k : ℕ}, Threshold1DDAG p useY w k → (Fin k → Bool) → (Fin w → RatExpr p)
  | _, _, .inputs, _ => ![.varX, .varY]
  | _, _, .arith prev g, b =>
      let ws := prev.compileWires b
      Fin.lastCases (g.compileArith ws) ws
  | _, _, .threshCut prev _ thenW elseW, b =>
      let ws := prev.compileWires (fun i => b i.castSucc)
      Fin.lastCases (if b (Fin.last _) then ws thenW else ws elseW) ws

theorem evalWires_eq_compileWires {p : ℕ} [Fact p.Prime] {useY : Bool} :
    ∀ {w k : ℕ} (D : Threshold1DDAG p useY w k) (x y : ZMod p) (i : Fin w),
      (D.compileWires (thresholdSig D.thresholds (if useY then y.val else x.val)) i).evalOpt x y =
        D.evalWires x y i
  | _, _, .inputs, x, y, i => by fin_cases i <;> rfl
  | _, _, .arith prev g, x, y, i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, thresholds, evalWires, Fin.lastCases_last]
      cases g with
      | const c => rfl
      | add a b | sub a b | mul a b | div a b =>
        simp [MixedGate.compileArith, RatExpr.evalOpt, MixedGate.eval,
          evalWires_eq_compileWires prev x y a, evalWires_eq_compileWires prev x y b]
    · intro j
      simp only [compileWires, thresholds, evalWires, Fin.lastCases_castSucc]
      exact evalWires_eq_compileWires prev x y j
  | _, _, .threshCut prev c thenW elseW, x, y, i => by
    have hpre : (fun j => thresholdSig (prev.threshCut c thenW elseW).thresholds
          (if useY then y.val else x.val) j.castSucc) =
        thresholdSig prev.thresholds (if useY then y.val else x.val) := by
      funext j; simp [thresholdSig, thresholds]
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, evalWires, Fin.lastCases_last, hpre]
      have hlast : thresholdSig (prev.threshCut c thenW elseW).thresholds
            (if useY then y.val else x.val) (Fin.last _) =
          decide ((if useY then y.val else x.val) < c) := by
        simp [thresholdSig, thresholds]
      rw [hlast]
      by_cases hlt : (if useY then y.val else x.val) < c
      · simp only [hlt, decide_true, ↓reduceIte]
        exact evalWires_eq_compileWires prev x y thenW
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact evalWires_eq_compileWires prev x y elseW
    · intro j
      simp only [compileWires, evalWires, Fin.lastCases_castSucc, hpre]
      exact evalWires_eq_compileWires prev x y j

theorem compileWires_depth_le {p : ℕ} {useY : Bool} :
    ∀ {w k : ℕ} (D : Threshold1DDAG p useY w k) (b : Fin k → Bool) (i : Fin w),
      (D.compileWires b i).depth ≤ D.wireDepth i
  | _, _, .inputs, _, i => by fin_cases i <;> simp [compileWires, wireDepth, RatExpr.depth]
  | _, _, .arith prev g, b, i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, wireDepth, Fin.lastCases_last]
      cases g with
      | const c => simp [MixedGate.compileArith, RatExpr.depth, MixedGate.depth]
      | add l r | sub l r | mul l r | div l r =>
        dsimp only [MixedGate.compileArith, RatExpr.depth, MixedGate.depth]
        have hl := compileWires_depth_le prev b l
        have hr := compileWires_depth_le prev b r
        omega
    · intro j
      simp only [compileWires, wireDepth, Fin.lastCases_castSucc]
      exact compileWires_depth_le prev b j
  | _, _, .threshCut prev _ thenW elseW, b, i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, wireDepth, Fin.lastCases_last]
      split_ifs
      · exact le_trans (compileWires_depth_le prev _ thenW) (le_max_left _ _)
      · exact le_trans (compileWires_depth_le prev _ elseW) (le_max_right _ _)
    · intro j
      simp only [compileWires, wireDepth, Fin.lastCases_castSucc]
      exact compileWires_depth_le prev _ j

noncomputable def toThreshold1DCircuit {p w k : ℕ} {useY : Bool}
    (D : Threshold1DDAG p useY w k) (out : Fin w) : Threshold1DCircuit p k where
  useY := useY
  thresholds := D.thresholds
  num := fun b => (D.compileWires b out).toRat.1
  den := fun b => (D.compileWires b out).toRat.2

theorem toThreshold1DCircuit_spec {p w k : ℕ} [Fact p.Prime] {useY : Bool}
    (D : Threshold1DDAG p useY w k) (out : Fin w) :
    (D.toThreshold1DCircuit out).maxDeg ≤ 2 ^ D.wireDepth out ∧
    ∀ x y val : ZMod p, D.evalWires x y out = some val →
      (D.toThreshold1DCircuit out).evalOpt x y = some val := by
  constructor
  · unfold Threshold1DCircuit.maxDeg toThreshold1DCircuit
    rw [Finset.sup_le_iff]
    intro b _
    exact le_trans (D.compileWires b out).maxDegree_le_two_pow_depth
      (Nat.pow_le_pow_right (by decide) (D.compileWires_depth_le b out))
  · intro x y val hval
    have hcomp : (D.compileWires (thresholdSig D.thresholds (if useY then y.val else x.val))
        out).evalOpt x y = some val :=
      (D.evalWires_eq_compileWires x y out).trans hval
    have hdiv := (D.compileWires _ out).evalOpt_eq_div x y val hcomp
    rw [Threshold1DCircuit.evalOpt_eq_some_iff]
    exact hdiv

end Threshold1DDAG

/-- **Master General `j = 0` 1D Threshold Comparison Bound:**
For ANY prime-order `j = 0` curve (`n ≠ p`, `n < 2 * p`) and ANY `k : ℕ`, EVERY `k`-cut
`Threshold1DCircuit p k` computing exact ECDLP on `⟨G⟩` satisfies:
1. Always: **`n - 1 ≤ 2 * (k + 1) ^ 2 * (6 * H.maxDeg + 2) + 3 * (k + 1)`**.
2. When `n < p`: **`n - 1 ≤ 2 * (k + 1) ^ 2 * (6 * H.maxDeg + 2) + (k + 1)`**. -/
theorem j0_threshold1D_bound {p n k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    (H : Threshold1DCircuit p k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod p)) :
    n - 1 ≤ 2 * (k + 1) ^ 2 * (6 * H.maxDeg + 2) + 3 * (k + 1) ∧
    (n < p → n - 1 ≤ 2 * (k + 1) ^ 2 * (6 * H.maxDeg + 2) + (k + 1)) := by
  let sig : ℕ → (Fin k → Bool) := fun m => H.signature (j0PtX G m) (j0PtY G m)
  have hR : ((Finset.Icc 1 (n - 1)).image sig).card ≤ k + 1 :=
    card_image_threshold_comp_le H.thresholds (fun m => H.axisVal (j0PtX G m) (j0PtY G m)) _
  exact j0_full_region_bound_sharp hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p
    sig (k + 1) H.maxDeg hR H.num H.den (fun r _ => H.branch_maxDeg_le r)
    (fun m hm1 hmn => (H.evalOpt_eq_some_iff _ _ _).mp (hH m hm1 hmn))

/-- **Pillar 2 General `secp256k1` 1D Threshold Floor (All `k + 1 ≤ 2^{125}`):**
1. Sharp `6D + 2` inequality for ALL `k : ℕ`:
   `Secp256k1.n - 1 ≤ 2 * (k + 1) ^ 2 * (6 * H.maxDeg + 2) + (k + 1)`.
2. Pure-`ℕ` multiplicative floor for EVERY `k` with `k + 1 ≤ 2 ^ 125`:
   **`2 ^ 252 < (k + 1) ^ 2 * H.maxDeg`**! -/
theorem secp256k1_threshold1D_bound {k : ℕ} (H : Threshold1DCircuit Secp256k1.p k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    Secp256k1.n - 1 ≤ 2 * (k + 1) ^ 2 * (6 * H.maxDeg + 2) + (k + 1) ∧
    (k + 1 ≤ 2 ^ 125 → 2 ^ 252 < (k + 1) ^ 2 * H.maxDeg) := by
  have hH' : ∀ m, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m) =
        some (m : ZMod Secp256k1.p) := fun m hm1 hmn => by
    rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
    rw [hx, hy]; exact hH m hm1 hmn
  have hb := (j0_threshold1D_bound (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
    (G := Secp256k1.G) (by decide) secp256k1_b7_ne_zero Secp256k1.n_prime (by decide)
    secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide) H hH').2 (by decide)
  exact ⟨hb, fun hk => secp256k1_deg_floor_of_full_region_bound hk hb⟩

/-- **Pillar 2 Concrete `secp256k1` Milestones Smashing `k = 125` by `> 10^{35}×`:**
* **`k = 1,000,000` (1 million 1D threshold cuts!)** → `2 ^ 212 < D` and `213 ≤ depth`!
* **`k = 2 ^ 60` (`> 10^{18}` 1D threshold cuts!)** → `2 ^ 132 < D` (`2 ^ 131 < D`) and `133 ≤ depth` (`132 ≤ depth`)!
* **`k = 2 ^ 124` (`~ 2.1 × 10^{37}` 1D threshold cuts!)** → `21 ≤ D` and `5 ≤ depth`!
* **`k = 2 ^ 125` (`~ 4.25 × 10^{37}` 1D threshold cuts!)** → `5 ≤ D` and `3 ≤ depth`! -/
theorem secp256k1_threshold1D_milestones :
    (∀ H : Threshold1DCircuit Secp256k1.p 1_000_000,
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 212 < H.maxDeg) ∧
    (∀ {w : ℕ} {useY : Bool} (D : Threshold1DDAG Secp256k1.p useY w 1_000_000) (out : Fin w),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        D.evalWires (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) out =
          some (m : ZMod Secp256k1.p)) →
      213 ≤ D.wireDepth out) ∧
    (∀ H : Threshold1DCircuit Secp256k1.p (2 ^ 60),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 132 < H.maxDeg ∧ 2 ^ 131 < H.maxDeg) ∧
    (∀ {w : ℕ} {useY : Bool} (D : Threshold1DDAG Secp256k1.p useY w (2 ^ 60)) (out : Fin w),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        D.evalWires (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) out =
          some (m : ZMod Secp256k1.p)) →
      133 ≤ D.wireDepth out ∧ 132 ≤ D.wireDepth out) ∧
    (∀ H : Threshold1DCircuit Secp256k1.p (2 ^ 124),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      21 ≤ H.maxDeg) ∧
    (∀ {w : ℕ} {useY : Bool} (D : Threshold1DDAG Secp256k1.p useY w (2 ^ 124)) (out : Fin w),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        D.evalWires (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) out =
          some (m : ZMod Secp256k1.p)) →
      5 ≤ D.wireDepth out) ∧
    (∀ H : Threshold1DCircuit Secp256k1.p (2 ^ 125),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      5 ≤ H.maxDeg) ∧
    (∀ {w : ℕ} {useY : Bool} (D : Threshold1DDAG Secp256k1.p useY w (2 ^ 125)) (out : Fin w),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        D.evalWires (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) out =
          some (m : ZMod Secp256k1.p)) →
      3 ≤ D.wireDepth out) := by
  have h1M : ∀ H : Threshold1DCircuit Secp256k1.p 1_000_000,
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 212 < H.maxDeg := by
    intro H hH
    have hb := (secp256k1_threshold1D_bound H hH).2 (by decide)
    by_contra hle; push Not at hle
    have hmul : (1_000_000 + 1) ^ 2 * H.maxDeg ≤ (1_000_000 + 1) ^ 2 * 2 ^ 212 := by gcongr
    have hc : (1_000_000 + 1) ^ 2 * 2 ^ 212 < 2 ^ 252 := by decide
    omega
  have h60 : ∀ H : Threshold1DCircuit Secp256k1.p (2 ^ 60),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 132 < H.maxDeg := by
    intro H hH
    have hb := (secp256k1_threshold1D_bound H hH).1
    by_contra hle; push Not at hle
    have hmul : 2 * (2 ^ 60 + 1) ^ 2 * (6 * H.maxDeg + 2) + (2 ^ 60 + 1) ≤
        2 * (2 ^ 60 + 1) ^ 2 * (6 * 2 ^ 132 + 2) + (2 ^ 60 + 1) := by gcongr
    have hc : 2 * (2 ^ 60 + 1) ^ 2 * (6 * 2 ^ 132 + 2) + (2 ^ 60 + 1) < Secp256k1.n - 1 := by
      decide
    omega
  have h124 : ∀ H : Threshold1DCircuit Secp256k1.p (2 ^ 124),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      21 ≤ H.maxDeg := by
    intro H hH
    have hb := (secp256k1_threshold1D_bound H hH).1
    by_contra hlt; push Not at hlt
    have hmul : 2 * (2 ^ 124 + 1) ^ 2 * (6 * H.maxDeg + 2) + (2 ^ 124 + 1) ≤
        2 * (2 ^ 124 + 1) ^ 2 * (6 * 20 + 2) + (2 ^ 124 + 1) := by gcongr; omega
    have hc : 2 * (2 ^ 124 + 1) ^ 2 * (6 * 20 + 2) + (2 ^ 124 + 1) < Secp256k1.n - 1 := by decide
    omega
  have h125 : ∀ H : Threshold1DCircuit Secp256k1.p (2 ^ 125),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      5 ≤ H.maxDeg := by
    intro H hH
    have hb := (secp256k1_threshold1D_bound H hH).1
    by_contra hlt; push Not at hlt
    have hmul : 2 * (2 ^ 125 + 1) ^ 2 * (6 * H.maxDeg + 2) + (2 ^ 125 + 1) ≤
        2 * (2 ^ 125 + 1) ^ 2 * (6 * 4 + 2) + (2 ^ 125 + 1) := by gcongr; omega
    have hc : 2 * (2 ^ 125 + 1) ^ 2 * (6 * 4 + 2) + (2 ^ 125 + 1) < Secp256k1.n - 1 := by decide
    omega
  refine ⟨h1M, ?_, fun H hH => ⟨h60 H hH, lt_trans (by decide : 2 ^ 131 < 2 ^ 132) (h60 H hH)⟩,
    ?_, h124, ?_, h125, ?_⟩
  · intro w useY D out hD
    have hsp := D.toThreshold1DCircuit_spec out
    have hdeg := h1M (D.toThreshold1DCircuit out) (fun m hm1 hmn => hsp.2 _ _ _ (hD m hm1 hmn))
    by_contra hlt; push Not at hlt
    have hpow : 2 ^ D.wireDepth out ≤ 2 ^ 212 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro w useY D out hD
    have hsp := D.toThreshold1DCircuit_spec out
    have hdeg := h60 (D.toThreshold1DCircuit out) (fun m hm1 hmn => hsp.2 _ _ _ (hD m hm1 hmn))
    have hd : 133 ≤ D.wireDepth out := by
      by_contra hlt; push Not at hlt
      have hpow : 2 ^ D.wireDepth out ≤ 2 ^ 132 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact ⟨hd, by omega⟩
  · intro w useY D out hD
    have hsp := D.toThreshold1DCircuit_spec out
    have hdeg := h124 (D.toThreshold1DCircuit out) (fun m hm1 hmn => hsp.2 _ _ _ (hD m hm1 hmn))
    by_contra hlt; push Not at hlt
    have hpow : 2 ^ D.wireDepth out ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro w useY D out hD
    have hsp := D.toThreshold1DCircuit_spec out
    have hdeg := h125 (D.toThreshold1DCircuit out) (fun m hm1 hmn => hsp.2 _ _ _ (hD m hm1 hmn))
    by_contra hlt; push Not at hlt
    have hpow : 2 ^ D.wireDepth out ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- **Pillar 2 `secp384k1` 1D Threshold Floor Across ALL FIVE 384-Bit Candidates (`k ≤ 2^{188}`, `2^{189}`):**
1. General: for EVERY `k` with `k + 1 ≤ 2 ^ 189`, **`2 ^ 380 < (k + 1) ^ 2 * H.maxDeg`**!
2. Concrete: **`k = 2 ^ 188`** forces **`21 ≤ H.maxDeg`** (`5 ≤ depth`), and **`k = 2 ^ 189`**
   forces **`5 ≤ H.maxDeg`** (`3 ≤ depth`) across all five candidates! -/
theorem secp384k1_threshold1D_floor
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0) :
    (∀ {k : ℕ} (H : Threshold1DCircuit c.p k), k + 1 ≤ 2 ^ 189 →
      (∀ m, 1 ≤ m → m < c.n →
        H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
          some (m : ZMod c.p)) →
      2 ^ 380 < (k + 1) ^ 2 * H.maxDeg) ∧
    (∀ H : Threshold1DCircuit c.p (2 ^ 188),
      (∀ m, 1 ≤ m → m < c.n →
        H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
          some (m : ZMod c.p)) →
      21 ≤ H.maxDeg) ∧
    (∀ H : Threshold1DCircuit c.p (2 ^ 189),
      (∀ m, 1 ≤ m → m < c.n →
        H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
          some (m : ZMod c.p)) →
      5 ≤ H.maxDeg) := by
  have hord : addOrderOf G = c.n := by
    have hdvd : addOrderOf G ∣ c.n := addOrderOf_dvd_of_nsmul_eq_zero hG_ord
    rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG_ne
    · exact heq
  have hparams := secp384k1_candidate_core_params c hc
  have hb_ne : (c.b : ZMod c.p) ≠ 0 := by
    intro h0
    exact hparams.2.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c.b c.p).mp h0))
  have h188_189 :
      2 * (2 ^ 188 + 1) ^ 2 * (6 * 20 + 2) + 3 * (2 ^ 188 + 1) < c.n - 1 ∧
      2 * (2 ^ 189 + 1) ^ 2 * (6 * 4 + 2) + 3 * (2 ^ 189 + 1) < c.n - 1 := by
    simp only [Secp384k1CurveFloor.allSecp384k1Candidates, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  refine ⟨fun {k} H hk hH => ?_, fun H hH => ?_, fun H hH => ?_⟩
  · have hb := (j0_threshold1D_bound (p := c.p) (n := c.n) (b := (c.b : ZMod c.p)) (G := G)
      hparams.1 hb_ne hn hparams.2.2.1 hord hparams.2.2.2.1 hparams.2.2.2.2 H hH).1
    exact secp384k1_deg_floor_of_full_region_bound c hc hk hb
  · have hb := (j0_threshold1D_bound (p := c.p) (n := c.n) (b := (c.b : ZMod c.p)) (G := G)
      hparams.1 hb_ne hn hparams.2.2.1 hord hparams.2.2.2.1 hparams.2.2.2.2 H hH).1
    by_contra hlt; push Not at hlt
    have hmul : 2 * (2 ^ 188 + 1) ^ 2 * (6 * H.maxDeg + 2) + 3 * (2 ^ 188 + 1) ≤
        2 * (2 ^ 188 + 1) ^ 2 * (6 * 20 + 2) + 3 * (2 ^ 188 + 1) := by gcongr; omega
    have := h188_189.1
    omega
  · have hb := (j0_threshold1D_bound (p := c.p) (n := c.n) (b := (c.b : ZMod c.p)) (G := G)
      hparams.1 hb_ne hn hparams.2.2.1 hord hparams.2.2.2.1 hparams.2.2.2.2 H hH).1
    by_contra hlt; push Not at hlt
    have hmul : 2 * (2 ^ 189 + 1) ^ 2 * (6 * H.maxDeg + 2) + 3 * (2 ^ 189 + 1) ≤
        2 * (2 ^ 189 + 1) ^ 2 * (6 * 4 + 2) + 3 * (2 ^ 189 + 1) := by gcongr; omega
    have := h188_189.2
    omega

end Pillar2Threshold1D

/-! ## Section 3 (Pillar 3): Buck (1943) / Zaslavsky Hyperplane Arrangement Bound, 2D LTFs & Veronese Cuts -/

section Pillar3HyperplaneArrangement

/-! ### 3A. Binomial Sum Identities & Buck (1943) / Zaslavsky General `d`-D Arrangement Theorem -/

/-- Exact Pascal recurrence for the Buck–Zaslavsky cell count `R(k, d) = ∑_{j=0}^d C(k, j)`. -/
theorem sum_choose_pascal (k d : ℕ) :
    (∑ j ∈ Finset.range (d + 2), Nat.choose k j) +
      (∑ j ∈ Finset.range (d + 1), Nat.choose k j) =
    ∑ j ∈ Finset.range (d + 2), Nat.choose (k + 1) j := by
  rw [Finset.sum_range_succ' (fun j => Nat.choose (k + 1) j) (d + 1),
      Finset.sum_range_succ' (fun j => Nat.choose k j) (d + 1)]
  simp only [Nat.choose_zero_right]
  have hsum : ∑ j ∈ Finset.range (d + 1), Nat.choose (k + 1) (j + 1) =
      (∑ j ∈ Finset.range (d + 1), Nat.choose k (j + 1)) +
      (∑ j ∈ Finset.range (d + 1), Nat.choose k j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ, add_comm]
  rw [hsum]
  ring

/-- Closed form at `d = 2`: `∑_{j=0}^2 C(k, j) = k * (k + 1) / 2 + 1`. -/
theorem sum_choose_range_three (k : ℕ) :
    ∑ j ∈ Finset.range 3, Nat.choose k j = k * (k + 1) / 2 + 1 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_two_right, zero_add]
  cases k with
  | zero => rfl
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h2 : (m + 1) * (m + 2) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [h2, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    omega

/-- Elementary polynomial upper bound on the Buck–Zaslavsky sum:
for every `k ≥ 1` and every `d : ℕ`, **`∑_{j=0}^d C(k, j) ≤ 2 * k ^ d`**! -/
theorem sum_choose_le_two_mul_pow :
    ∀ (k d : ℕ), 1 ≤ k → (∑ j ∈ Finset.range (d + 1), Nat.choose k j) ≤ 2 * k ^ d
  | 0, _, hk => by omega
  | 1, d, _ => by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ]
      cases d with
      | zero => simp
      | succ m =>
        rw [Nat.choose_eq_zero_of_lt (by omega), add_zero]
        simpa using ih
  | k + 2, 0, _ => by simp
  | k + 2, d + 1, _ => by
    rw [← sum_choose_pascal (k + 1) d]
    have ih1 := sum_choose_le_two_mul_pow (k + 1) (d + 1) (by omega)
    have ih2 := sum_choose_le_two_mul_pow (k + 1) d (by omega)
    have hpow : (k + 1) ^ d ≤ (k + 2) ^ d := Nat.pow_le_pow_left (Nat.le_succ _) d
    calc (∑ j ∈ Finset.range (d + 2), Nat.choose (k + 1) j) +
            (∑ j ∈ Finset.range (d + 1), Nat.choose (k + 1) j)
        ≤ 2 * (k + 1) ^ (d + 1) + 2 * (k + 1) ^ d := Nat.add_le_add ih1 ih2
      _ = 2 * ((k + 2) * (k + 1) ^ d) := by rw [pow_succ']; ring
      _ ≤ 2 * ((k + 2) * (k + 2) ^ d) := by gcongr
      _ = 2 * (k + 2) ^ (d + 1) := by rw [pow_succ']

/-- Helper: in a finite-dimensional `ℝ`-vector space of `finrank = 0`, every vector is `0`. -/
private theorem eq_zero_of_finrank_eq_zero {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (h0 : Module.finrank ℝ V = 0) (v : V) : v = 0 := by
  by_contra hv
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({v} : Set V)) = 1 :=
    finrank_span_singleton hv
  have hle : Module.finrank ℝ (Submodule.span ℝ ({v} : Set V)) ≤ Module.finrank ℝ V :=
    Submodule.finrank_le _
  omega

/-- Helper: a nonzero linear functional `L : V →ₗ[ℝ] ℝ` has kernel of dimension `finrank V - 1`. -/
private theorem finrank_ker_linearFunctional {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] ℝ) (hL : ∃ v : V, L v ≠ 0) :
    Module.finrank ℝ (LinearMap.ker L) + 1 = Module.finrank ℝ V := by
  obtain ⟨v₀, hv₀⟩ := hL
  have hrange : LinearMap.range L = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    exact ⟨(r / L v₀) • v₀, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ r hv₀]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, finrank_top, Module.finrank_self] at hrk
  omega

/-- The finite set of all Boolean sign vectors `(decide (0 ≤ f_i v))_{i : Fin k}` realized by
`k` real-valued functionals `f : Fin k → V → ℝ` over `v : V`. -/
noncomputable def realizedSignPatterns {k : ℕ} {V : Type} (f : Fin k → V → ℝ) :
    Finset (Fin k → Bool) :=
  open Classical in
  Finset.univ.filter fun s : Fin k → Bool => ∃ v : V, ∀ i : Fin k, decide (0 ≤ f i v) = s i

theorem mem_realizedSignPatterns {k : ℕ} {V : Type} (f : Fin k → V → ℝ) (s : Fin k → Bool) :
    s ∈ realizedSignPatterns f ↔ ∃ v : V, ∀ i : Fin k, decide (0 ≤ f i v) = s i := by
  classical
  simp [realizedSignPatterns]

/-- The finite set of all strict-inequality sign vectors `(decide (f_i v < 0))_{i : Fin k}`
realized over `v : V`. -/
noncomputable def realizedLtPatterns {k : ℕ} {V : Type} (f : Fin k → V → ℝ) :
    Finset (Fin k → Bool) :=
  open Classical in
  Finset.univ.filter fun s : Fin k → Bool => ∃ v : V, ∀ i : Fin k, decide (f i v < 0) = s i

theorem mem_realizedLtPatterns {k : ℕ} {V : Type} (f : Fin k → V → ℝ) (s : Fin k → Bool) :
    s ∈ realizedLtPatterns f ↔ ∃ v : V, ∀ i : Fin k, decide (f i v < 0) = s i := by
  classical
  simp [realizedLtPatterns]

/-- **Buck (1943) / Zaslavsky Hyperplane-Arrangement Sign-Pattern Bound on Any Finite-Dimensional
Real Vector Space (`hyperplane_arrangement_sign_patterns_le_space`):**
For ANY finite-dimensional `ℝ`-vector space `V` with `Module.finrank ℝ V ≤ d` and ANY `k` affine
hyperplanes `f_i(v) = L_i(v) - c_i` (with **NO general-position assumption whatsoever**!), the
number of distinct Boolean sign vectors `(decide (0 ≤ L_i v - c_i))_{i : Fin k}` realized over
`v : V` is at most **`∑ j ∈ Finset.range (d + 1), Nat.choose k j`**! -/
theorem hyperplane_arrangement_sign_patterns_le_space :
    ∀ (k d : ℕ) {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V ≤ d →
      ∀ (L : Fin k → (V →ₗ[ℝ] ℝ)) (c : Fin k → ℝ),
        (realizedSignPatterns (fun i v => L i v - c i)).card ≤
          ∑ j ∈ Finset.range (d + 1), Nat.choose k j
  | 0, d, V, _, _, _, _, L, c => by
    have hcard : (realizedSignPatterns (fun i v => L i v - c i)).card ≤ 1 := by
      calc (realizedSignPatterns (fun i v => L i v - c i)).card
          ≤ (Finset.univ : Finset (Fin 0 → Bool)).card :=
              Finset.card_le_card (Finset.subset_univ _)
        _ = 1 := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; rfl
    have hsum : 1 ≤ ∑ j ∈ Finset.range (d + 1), Nat.choose 0 j := by
      rw [Finset.sum_range_succ' (fun j => Nat.choose 0 j) d, Nat.choose_zero_right]
      omega
    exact le_trans hcard hsum
  | k + 1, 0, V, _, _, _, hdim, L, c => by
    have h0 : Module.finrank ℝ V = 0 := by omega
    let s₀ : Fin (k + 1) → Bool := fun i => decide (0 ≤ L i 0 - c i)
    have hsub : realizedSignPatterns (fun i v => L i v - c i) ⊆ {s₀} := by
      intro s hs
      rw [mem_realizedSignPatterns] at hs
      rcases hs with ⟨v, hv⟩
      have hv0 : v = 0 := eq_zero_of_finrank_eq_zero h0 v
      subst hv0
      rw [Finset.mem_singleton]
      funext i
      exact (hv i).symm
    calc _ ≤ ({s₀} : Finset (Fin (k + 1) → Bool)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton s₀
      _ = ∑ j ∈ Finset.range 1, Nat.choose (k + 1) j := by simp
  | k + 1, d + 1, V, _, _, _, hdim, L, c => by
    classical
    set S : Finset (Fin (k + 1) → Bool) := realizedSignPatterns (fun i v => L i v - c i)
    let π : (Fin (k + 1) → Bool) → (Fin k → Bool) := fun s i => s i.castSucc
    let extS : (Fin k → Bool) → Bool → (Fin (k + 1) → Bool) := fun t b => Fin.lastCases b t
    set S' : Finset (Fin k → Bool) := S.image π
    set B : Finset (Fin k → Bool) := S'.filter fun t => extS t false ∈ S ∧ extS t true ∈ S
    -- Step 1: Exact fiber count `S.card = S'.card + B.card`.
    have hcard_split : S.card = S'.card + B.card := by
      have hbi : S = S'.biUnion fun t => S.filter fun s => π s = t := by
        ext s
        simp only [S', Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun hs => ⟨π s, ⟨s, hs, rfl⟩, hs, rfl⟩, fun ⟨_, _, hs, _⟩ => hs⟩
      have hsum_fib : S.card = ∑ t ∈ S', (S.filter fun s => π s = t).card := by
        conv_lhs => rw [hbi]
        rw [Finset.card_biUnion]
        intro t₁ _ t₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro s h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
      have hfib_eq : ∀ t ∈ S', (S.filter fun s => π s = t).card =
          1 + if t ∈ B then 1 else 0 := by
        intro t ht
        have hne_ext : extS t false ≠ extS t true := by
          intro h
          have hlast := congrFun h (Fin.last k)
          simp [extS] at hlast
        have hsub2 : (S.filter fun s => π s = t) ⊆ {extS t false, extS t true} := by
          intro s hs
          simp only [Finset.mem_filter] at hs
          have hseq : s = extS t (s (Fin.last k)) := by
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [extS]
            · simp only [extS, Fin.lastCases_castSucc]
              exact congrFun hs.2 j
          rw [Finset.mem_insert, Finset.mem_singleton]
          cases hb : s (Fin.last k)
          · left; rw [hseq, hb]
          · right; rw [hseq, hb]
        by_cases htB : t ∈ B
        · have ht_both := (Finset.mem_filter.mp htB).2
          have heq2 : (S.filter fun s => π s = t) = {extS t false, extS t true} := by
            apply Finset.Subset.antisymm hsub2
            intro s hs
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨ht_both.1, by funext j; simp [π, extS]⟩
            · exact Finset.mem_filter.mpr ⟨ht_both.2, by funext j; simp [π, extS]⟩
          rw [heq2, Finset.card_pair hne_ext]
          simp [htB]
        · have hnotboth : ¬ (extS t false ∈ S ∧ extS t true ∈ S) := fun h =>
            htB (Finset.mem_filter.mpr ⟨ht, h⟩)
          have hpos : 0 < (S.filter fun s => π s = t).card := by
            obtain ⟨s₀, hs₀, hπ⟩ := Finset.mem_image.mp ht
            exact Finset.card_pos.mpr ⟨s₀, Finset.mem_filter.mpr ⟨hs₀, hπ⟩⟩
          have hle1 : (S.filter fun s => π s = t).card ≤ 1 := by
            by_contra hgt
            push Not at hgt
            have heq2 : (S.filter fun s => π s = t) = {extS t false, extS t true} :=
              Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hne_ext]; omega)
            have hf : extS t false ∈ S := by
              have : extS t false ∈ S.filter fun s => π s = t := by rw [heq2]; simp
              exact (Finset.mem_filter.mp this).1
            have htr : extS t true ∈ S := by
              have : extS t true ∈ S.filter fun s => π s = t := by rw [heq2]; simp
              exact (Finset.mem_filter.mp this).1
            exact hnotboth ⟨hf, htr⟩
          simp only [htB, ↓reduceIte, add_zero]
          omega
      rw [hsum_fib, Finset.sum_congr rfl hfib_eq, Finset.sum_add_distrib, Finset.sum_const,
        smul_eq_mul, mul_one]
      have hB_count : ∑ t ∈ S', (if t ∈ B then 1 else 0) = B.card := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
          Finset.sum_const, smul_eq_mul, mul_one]
      rw [hB_count]
    -- Step 2: Induction on `k` (same dimension `d + 1`) bounds `S'.card`.
    have hS'_le : S'.card ≤ ∑ j ∈ Finset.range (d + 2), Nat.choose k j := by
      have hsub : S' ⊆ realizedSignPatterns (fun i : Fin k => fun v : V => L i.castSucc v - c i.castSucc) := by
        intro t ht
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
        rw [mem_realizedSignPatterns] at hs ⊢
        obtain ⟨v, hv⟩ := hs
        exact ⟨v, fun i => hv i.castSucc⟩
      exact le_trans (Finset.card_le_card hsub)
        (hyperplane_arrangement_sign_patterns_le_space k (d + 1) hdim
          (fun i => L i.castSucc) (fun i => c i.castSucc))
    -- Step 3: Convex interpolation onto the hyperplane `H_{k+1} = z₀ + ker L_{k+1}` bounds `B.card`.
    have hB_le : B.card ≤ ∑ j ∈ Finset.range (d + 1), Nat.choose k j := by
      by_cases hBne : B.Nonempty
      · set L_last : V →ₗ[ℝ] ℝ := L (Fin.last k)
        set c_last : ℝ := c (Fin.last k)
        have hex_on_H : ∀ t ∈ B, ∃ z : V, L_last z = c_last ∧
            ∀ i : Fin k, decide (0 ≤ L i.castSucc z - c i.castSucc) = t i := by
          intro t ht
          have hboth := (Finset.mem_filter.mp ht).2
          obtain ⟨u, hu⟩ := (mem_realizedSignPatterns _ _).mp hboth.1
          obtain ⟨w, hw⟩ := (mem_realizedSignPatterns _ _).mp hboth.2
          have hu_last : L_last u - c_last < 0 := by
            have h := hu (Fin.last k)
            simp only [extS, Fin.lastCases_last, decide_eq_false_iff_not, not_le] at h
            exact h
          have hw_last : 0 ≤ L_last w - c_last := by
            have h := hw (Fin.last k)
            simp only [extS, Fin.lastCases_last, decide_eq_true_eq] at h
            exact h
          set denom : ℝ := (L_last w - c_last) - (L_last u - c_last)
          have hdenom_pos : 0 < denom := by linarith
          set lam : ℝ := -(L_last u - c_last) / denom
          have hlam_pos : 0 < lam := div_pos (by linarith) hdenom_pos
          have hlam_le1 : lam ≤ 1 := by
            rw [div_le_one hdenom_pos]; linarith
          have h1mlam_nonneg : 0 ≤ 1 - lam := by linarith
          refine ⟨(1 - lam) • u + lam • w, ?_, fun i => ?_⟩
          · have hlin : L_last ((1 - lam) • u + lam • w) - c_last =
                (1 - lam) * (L_last u - c_last) + lam * (L_last w - c_last) := by
              rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
            have hzero : (1 - lam) * (L_last u - c_last) + lam * (L_last w - c_last) = 0 := by
              dsimp only [lam, denom]
              have hd_ne : (L_last w - c_last) - (L_last u - c_last) ≠ 0 := ne_of_gt hdenom_pos
              field_simp [hd_ne]
              ring
            linarith
          · have hui := hu i.castSucc
            have hwi := hw i.castSucc
            simp only [extS, Fin.lastCases_castSucc] at hui hwi
            have hcomb : L i.castSucc ((1 - lam) • u + lam • w) - c i.castSucc =
                (1 - lam) * (L i.castSucc u - c i.castSucc) +
                lam * (L i.castSucc w - c i.castSucc) := by
              rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
            rw [hcomb]
            cases hti : t i
            · rw [hti, decide_eq_false_iff_not, not_le] at hui hwi
              rw [decide_eq_false_iff_not, not_le]
              have h1 : (1 - lam) * (L i.castSucc u - c i.castSucc) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos h1mlam_nonneg (le_of_lt hui)
              have h2 : lam * (L i.castSucc w - c i.castSucc) < 0 :=
                mul_neg_of_pos_of_neg hlam_pos hwi
              linarith
            · rw [hti, decide_eq_true_eq] at hui hwi
              rw [decide_eq_true_eq]
              have h1 : 0 ≤ (1 - lam) * (L i.castSucc u - c i.castSucc) :=
                mul_nonneg h1mlam_nonneg hui
              have h2 : 0 ≤ lam * (L i.castSucc w - c i.castSucc) :=
                mul_nonneg (le_of_lt hlam_pos) hwi
              linarith
        obtain ⟨t₀, ht₀⟩ := hBne
        obtain ⟨z₀, hz₀, _⟩ := hex_on_H t₀ ht₀
        have hL_ne : ∃ v : V, L_last v ≠ 0 := by
          have hboth := (Finset.mem_filter.mp ht₀).2
          obtain ⟨u, hu⟩ := (mem_realizedSignPatterns _ _).mp hboth.1
          obtain ⟨w, hw⟩ := (mem_realizedSignPatterns _ _).mp hboth.2
          have hu_last : L_last u - c_last < 0 := by
            have h := hu (Fin.last k)
            simp only [extS, Fin.lastCases_last, decide_eq_false_iff_not, not_le] at h
            exact h
          have hw_last : 0 ≤ L_last w - c_last := by
            have h := hw (Fin.last k)
            simp only [extS, Fin.lastCases_last, decide_eq_true_eq] at h
            exact h
          refine ⟨w - u, ?_⟩
          rw [map_sub]
          linarith
        have hdim_ker : Module.finrank ℝ (LinearMap.ker L_last) ≤ d := by
          have hrk := finrank_ker_linearFunctional L_last hL_ne
          omega
        set W := LinearMap.ker L_last
        let L' : Fin k → (W →ₗ[ℝ] ℝ) := fun i => (L i.castSucc).comp W.subtype
        let c' : Fin k → ℝ := fun i => c i.castSucc - L i.castSucc z₀
        have hB_sub : B ⊆ realizedSignPatterns (fun i w => L' i w - c' i) := by
          intro t ht
          obtain ⟨z, hz, htz⟩ := hex_on_H t ht
          have hmem : z - z₀ ∈ W := by
            rw [LinearMap.mem_ker, map_sub, hz, hz₀, sub_self]
          rw [mem_realizedSignPatterns]
          refine ⟨⟨z - z₀, hmem⟩, fun i => ?_⟩
          have heq : L' i ⟨z - z₀, hmem⟩ - c' i = L i.castSucc z - c i.castSucc := by
            dsimp only [L', c']
            rw [LinearMap.comp_apply, Submodule.subtype_apply, map_sub]
            ring
          rw [heq]
          exact htz i
        exact le_trans (Finset.card_le_card hB_sub)
          (hyperplane_arrangement_sign_patterns_le_space k d hdim_ker L' c')
      · rw [Finset.not_nonempty_iff_eq_empty.mp hBne, Finset.card_empty]
        exact Nat.zero_le _
    rw [hcard_split, ← sum_choose_pascal k d]
    exact Nat.add_le_add hS'_le hB_le

/-- **Buck (1943) / Zaslavsky General `d`-Dimensional Hyperplane-Arrangement Bound on `Fin d → ℝ`:**
For ANY `d, k : ℕ` and ANY `k` affine hyperplanes `f_i(v) = (∑ j : Fin d, a i j * v j) - c i` on
`Fin d → ℝ`, the number of realized Boolean sign vectors `(decide (0 ≤ f_i v))_{i : Fin k}` is at
most **`∑ j ∈ Finset.range (d + 1), Nat.choose k j`**! -/
theorem hyperplane_arrangement_sign_patterns_le (d k : ℕ)
    (a : Fin k → Fin d → ℝ) (c : Fin k → ℝ) :
    (realizedSignPatterns fun i (v : Fin d → ℝ) => (∑ j : Fin d, a i j * v j) - c i).card ≤
      ∑ j ∈ Finset.range (d + 1), Nat.choose k j := by
  let L : Fin k → ((Fin d → ℝ) →ₗ[ℝ] ℝ) := fun i =>
    { toFun := fun v => ∑ j : Fin d, a i j * v j
      map_add' := fun u v => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hdim : Module.finrank ℝ (Fin d → ℝ) ≤ d := by
    rw [Module.finrank_fin_fun ℝ]
  exact hyperplane_arrangement_sign_patterns_le_space k d hdim L c

/-- Strict-inequality (`< 0`) variant of Buck–Zaslavsky: `decide (∑ j, a i j * v j < c i)`
realizes the EXACT same number of sign patterns `≤ ∑ j ∈ Finset.range (d + 1), Nat.choose k j`! -/
theorem hyperplane_arrangement_lt_patterns_le (d k : ℕ)
    (a : Fin k → Fin d → ℝ) (c : Fin k → ℝ) :
    (realizedLtPatterns fun i (v : Fin d → ℝ) => (∑ j : Fin d, a i j * v j) - c i).card ≤
      ∑ j ∈ Finset.range (d + 1), Nat.choose k j := by
  let flip : (Fin k → Bool) → (Fin k → Bool) := fun s i => !(s i)
  have hbij : (realizedLtPatterns fun i (v : Fin d → ℝ) => (∑ j : Fin d, a i j * v j) - c i).card =
      (realizedSignPatterns fun i (v : Fin d → ℝ) => (∑ j : Fin d, a i j * v j) - c i).card := by
    refine Finset.card_bij (fun s _ => flip s) ?_ ?_ ?_
    · intro s hs
      rw [mem_realizedLtPatterns] at hs
      rw [mem_realizedSignPatterns]
      rcases hs with ⟨v, hv⟩
      refine ⟨v, fun i => ?_⟩
      dsimp only [flip]
      rw [← hv i]
      by_cases hlt : (∑ j : Fin d, a i j * v j) - c i < 0
      · have hnot : ¬ (0 ≤ (∑ j : Fin d, a i j * v j) - c i) := by linarith
        simp [hlt, hnot]
      · have hle : 0 ≤ (∑ j : Fin d, a i j * v j) - c i := by linarith
        simp [hlt, hle]
    · intro s₁ _ s₂ _ h
      funext i
      have hi := congrFun h i
      dsimp only [flip] at hi
      cases hs1 : s₁ i <;> cases hs2 : s₂ i <;> simp_all
    · intro s hs
      refine ⟨flip s, ?_, by funext i; simp [flip]⟩
      rw [mem_realizedSignPatterns] at hs
      rw [mem_realizedLtPatterns]
      rcases hs with ⟨v, hv⟩
      refine ⟨v, fun i => ?_⟩
      dsimp only [flip]
      rw [← hv i]
      by_cases hlt : (∑ j : Fin d, a i j * v j) - c i < 0
      · have hnot : ¬ (0 ≤ (∑ j : Fin d, a i j * v j) - c i) := by linarith
        simp [hlt, hnot]
      · have hle : 0 ≤ (∑ j : Fin d, a i j * v j) - c i := by linarith
        simp [hlt, hle]
  rw [hbij]
  exact hyperplane_arrangement_sign_patterns_le d k a c

/-! ### 3B. 2D Linear-Threshold Scissor Cuts (`a_i · val(x) + b_i · val(y) < c_i`) -/

/-- 2D linear-threshold signature on lifted integer coordinates `(x.val, y.val) ∈ ℝ²`. -/
noncomputable def ltf2DSig {p k : ℕ} (a b c : Fin k → ℝ) (x y : ZMod p) : Fin k → Bool :=
  fun i => decide (a i * (x.val : ℝ) + b i * (y.val : ℝ) < c i)

/-- **Exact 2D Linear-Threshold Arrangement Bound (`card_image_ltf2D_le`):**
ANY `k` 2D linear-threshold cuts `a_i · val(x) + b_i · val(y) < c_i` partition ANY finite set
`Ω` mapped into `𝔽_p × 𝔽_p` into **at most `k * (k + 1) / 2 + 1`** distinct regions! -/
theorem card_image_ltf2D_le {p k : ℕ} {α : Type*} [DecidableEq α]
    (a b c : Fin k → ℝ) (coord : α → ZMod p × ZMod p) (Ω : Finset α) :
    (Ω.image fun m => ltf2DSig a b c (coord m).1 (coord m).2).card ≤ k * (k + 1) / 2 + 1 := by
  classical
  let A : Fin k → Fin 2 → ℝ := fun i j => if j = 0 then a i else b i
  have hsub : (Ω.image fun m => ltf2DSig a b c (coord m).1 (coord m).2) ⊆
      realizedLtPatterns fun i (v : Fin 2 → ℝ) => (∑ j : Fin 2, A i j * v j) - c i := by
    intro s hs
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hs
    rw [mem_realizedLtPatterns]
    refine ⟨![((coord m).1.val : ℝ), ((coord m).2.val : ℝ)], fun i => ?_⟩
    rw [Fin.sum_univ_two]
    dsimp only [A, ltf2DSig]
    have hiff : (a i * ((coord m).1.val : ℝ) + b i * ((coord m).2.val : ℝ) - c i < 0) ↔
        (a i * ((coord m).1.val : ℝ) + b i * ((coord m).2.val : ℝ) < c i) := sub_lt_zero
    simp [hiff]
  calc (Ω.image fun m => ltf2DSig a b c (coord m).1 (coord m).2).card
      ≤ (realizedLtPatterns fun i (v : Fin 2 → ℝ) => (∑ j : Fin 2, A i j * v j) - c i).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range 3, Nat.choose k j := hyperplane_arrangement_lt_patterns_le 2 k A c
    _ = k * (k + 1) / 2 + 1 := sum_choose_range_three k

/-- **2D Linear-Threshold Hybrid Circuit (`LTF2DCircuit p k`):**
Combines `k` 2D linear-threshold cuts `a_i · val(x) + b_i · val(y) < c_i` on integer-lifted
coordinates with bivariate rational branches `(num b, den b)`. -/
structure LTF2DCircuit (p k : ℕ) where
  a : Fin k → ℝ
  b : Fin k → ℝ
  c : Fin k → ℝ
  num : (Fin k → Bool) → MvPolynomial (Fin 2) (ZMod p)
  den : (Fin k → Bool) → MvPolynomial (Fin 2) (ZMod p)

namespace LTF2DCircuit

noncomputable def signature {p k : ℕ} (H : LTF2DCircuit p k) (x y : ZMod p) : Fin k → Bool :=
  ltf2DSig H.a H.b H.c x y

noncomputable def maxDeg {p k : ℕ} (H : LTF2DCircuit p k) : ℕ :=
  Finset.univ.sup fun s : Fin k → Bool => max (H.num s).totalDegree (H.den s).totalDegree

theorem branch_maxDeg_le {p k : ℕ} (H : LTF2DCircuit p k) (s : Fin k → Bool) :
    max (H.num s).totalDegree (H.den s).totalDegree ≤ H.maxDeg :=
  Finset.le_sup (f := fun s : Fin k → Bool => max (H.num s).totalDegree (H.den s).totalDegree)
    (Finset.mem_univ s)

noncomputable def evalOpt {p k : ℕ} [Fact p.Prime]
    (H : LTF2DCircuit p k) (x y : ZMod p) : Option (ZMod p) :=
  let s := H.signature x y
  let q := MvPolynomial.eval ![x, y] (H.den s)
  if q = 0 then none else some (MvPolynomial.eval ![x, y] (H.num s) / q)

theorem evalOpt_eq_some_iff {p k : ℕ} [Fact p.Prime]
    (H : LTF2DCircuit p k) (x y val : ZMod p) :
    H.evalOpt x y = some val ↔
      MvPolynomial.eval ![x, y] (H.den (H.signature x y)) ≠ 0 ∧
      MvPolynomial.eval ![x, y] (H.num (H.signature x y)) /
        MvPolynomial.eval ![x, y] (H.den (H.signature x y)) = val := by
  unfold evalOpt; dsimp only; split_ifs with hq <;> simp [hq]

end LTF2DCircuit

/-- **Sequential/Adaptive Mixed Arithmetic + 2D Linear-Threshold DAG (`LTF2DDAG p w k`):**
Fan-out arithmetic DAG with `+`, `-`, `*`, `/` interleaved with `k` 2D linear-threshold MUX gates
testing `a · val(x) + b · val(y) < c`. -/
inductive LTF2DDAG (p : ℕ) : (w : ℕ) → (k : ℕ) → Type where
  | inputs : LTF2DDAG p 2 0
  | arith {w k : ℕ} (prev : LTF2DDAG p w k) (g : MixedGate p w false) :
      LTF2DDAG p (w + 1) k
  | ltfCut {w k : ℕ} (prev : LTF2DDAG p w k) (a b c : ℝ) (thenW elseW : Fin w) :
      LTF2DDAG p (w + 1) (k + 1)

namespace LTF2DDAG

def wireDepth {p : ℕ} : ∀ {w k : ℕ}, LTF2DDAG p w k → (Fin w → ℕ)
  | _, _, .inputs => ![0, 0]
  | _, _, .arith prev g => Fin.lastCases (g.depth prev.wireDepth) prev.wireDepth
  | _, _, .ltfCut prev _ _ _ thenW elseW =>
      Fin.lastCases (max (prev.wireDepth thenW) (prev.wireDepth elseW)) prev.wireDepth

def coefA {p : ℕ} : ∀ {w k : ℕ}, LTF2DDAG p w k → (Fin k → ℝ)
  | _, _, .inputs => Fin.elim0
  | _, _, .arith prev _ => prev.coefA
  | _, _, .ltfCut prev a _ _ _ _ => Fin.lastCases a prev.coefA

def coefB {p : ℕ} : ∀ {w k : ℕ}, LTF2DDAG p w k → (Fin k → ℝ)
  | _, _, .inputs => Fin.elim0
  | _, _, .arith prev _ => prev.coefB
  | _, _, .ltfCut prev _ b _ _ _ => Fin.lastCases b prev.coefB

def coefC {p : ℕ} : ∀ {w k : ℕ}, LTF2DDAG p w k → (Fin k → ℝ)
  | _, _, .inputs => Fin.elim0
  | _, _, .arith prev _ => prev.coefC
  | _, _, .ltfCut prev _ _ c _ _ => Fin.lastCases c prev.coefC

noncomputable def evalWires {p : ℕ} [Fact p.Prime] :
    ∀ {w k : ℕ}, LTF2DDAG p w k → ZMod p → ZMod p → (Fin w → Option (ZMod p))
  | _, _, .inputs, x, y => ![some x, some y]
  | _, _, .arith prev g, x, y =>
      let env := prev.evalWires x y
      Fin.lastCases (g.eval env) env
  | _, _, .ltfCut prev a b c thenW elseW, x, y =>
      let env := prev.evalWires x y
      Fin.lastCases (if a * (x.val : ℝ) + b * (y.val : ℝ) < c then env thenW else env elseW) env

def compileWires {p : ℕ} :
    ∀ {w k : ℕ}, LTF2DDAG p w k → (Fin k → Bool) → (Fin w → RatExpr p)
  | _, _, .inputs, _ => ![.varX, .varY]
  | _, _, .arith prev g, s =>
      let ws := prev.compileWires s
      Fin.lastCases (g.compileArith ws) ws
  | _, _, .ltfCut prev _ _ _ thenW elseW, s =>
      let ws := prev.compileWires (fun i => s i.castSucc)
      Fin.lastCases (if s (Fin.last _) then ws thenW else ws elseW) ws

theorem evalWires_eq_compileWires {p : ℕ} [Fact p.Prime] :
    ∀ {w k : ℕ} (D : LTF2DDAG p w k) (x y : ZMod p) (i : Fin w),
      (D.compileWires (ltf2DSig D.coefA D.coefB D.coefC x y) i).evalOpt x y =
        D.evalWires x y i
  | _, _, .inputs, x, y, i => by fin_cases i <;> rfl
  | _, _, .arith prev g, x, y, i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, coefA, coefB, coefC, evalWires, Fin.lastCases_last]
      cases g with
      | const c => rfl
      | add a b | sub a b | mul a b | div a b =>
        simp [MixedGate.compileArith, RatExpr.evalOpt, MixedGate.eval,
          evalWires_eq_compileWires prev x y a, evalWires_eq_compileWires prev x y b]
    · intro j
      simp only [compileWires, coefA, coefB, coefC, evalWires, Fin.lastCases_castSucc]
      exact evalWires_eq_compileWires prev x y j
  | _, _, .ltfCut prev a b c thenW elseW, x, y, i => by
    have hpre : (fun j => ltf2DSig (prev.ltfCut a b c thenW elseW).coefA
          (prev.ltfCut a b c thenW elseW).coefB (prev.ltfCut a b c thenW elseW).coefC
          x y j.castSucc) =
        ltf2DSig prev.coefA prev.coefB prev.coefC x y := by
      funext j; simp [ltf2DSig, coefA, coefB, coefC]
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, evalWires, Fin.lastCases_last, hpre]
      have hlast : ltf2DSig (prev.ltfCut a b c thenW elseW).coefA
            (prev.ltfCut a b c thenW elseW).coefB (prev.ltfCut a b c thenW elseW).coefC
            x y (Fin.last _) =
          decide (a * (x.val : ℝ) + b * (y.val : ℝ) < c) := by
        simp [ltf2DSig, coefA, coefB, coefC]
      rw [hlast]
      by_cases hlt : a * (x.val : ℝ) + b * (y.val : ℝ) < c
      · simp only [hlt, decide_true, ↓reduceIte]
        exact evalWires_eq_compileWires prev x y thenW
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact evalWires_eq_compileWires prev x y elseW
    · intro j
      simp only [compileWires, evalWires, Fin.lastCases_castSucc, hpre]
      exact evalWires_eq_compileWires prev x y j

theorem compileWires_depth_le {p : ℕ} :
    ∀ {w k : ℕ} (D : LTF2DDAG p w k) (s : Fin k → Bool) (i : Fin w),
      (D.compileWires s i).depth ≤ D.wireDepth i
  | _, _, .inputs, _, i => by fin_cases i <;> simp [compileWires, wireDepth, RatExpr.depth]
  | _, _, .arith prev g, s, i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, wireDepth, Fin.lastCases_last]
      cases g with
      | const c => simp [MixedGate.compileArith, RatExpr.depth, MixedGate.depth]
      | add l r | sub l r | mul l r | div l r =>
        dsimp only [MixedGate.compileArith, RatExpr.depth, MixedGate.depth]
        have hl := compileWires_depth_le prev s l
        have hr := compileWires_depth_le prev s r
        omega
    · intro j
      simp only [compileWires, wireDepth, Fin.lastCases_castSucc]
      exact compileWires_depth_le prev s j
  | _, _, .ltfCut prev _ _ _ thenW elseW, s, i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, wireDepth, Fin.lastCases_last]
      split_ifs
      · exact le_trans (compileWires_depth_le prev _ thenW) (le_max_left _ _)
      · exact le_trans (compileWires_depth_le prev _ elseW) (le_max_right _ _)
    · intro j
      simp only [compileWires, wireDepth, Fin.lastCases_castSucc]
      exact compileWires_depth_le prev _ j

noncomputable def toLTF2DCircuit {p w k : ℕ} (D : LTF2DDAG p w k) (out : Fin w) :
    LTF2DCircuit p k where
  a := D.coefA
  b := D.coefB
  c := D.coefC
  num := fun s => (D.compileWires s out).toRat.1
  den := fun s => (D.compileWires s out).toRat.2

theorem toLTF2DCircuit_spec {p w k : ℕ} [Fact p.Prime] (D : LTF2DDAG p w k) (out : Fin w) :
    (D.toLTF2DCircuit out).maxDeg ≤ 2 ^ D.wireDepth out ∧
    ∀ x y val : ZMod p, D.evalWires x y out = some val →
      (D.toLTF2DCircuit out).evalOpt x y = some val := by
  constructor
  · unfold LTF2DCircuit.maxDeg toLTF2DCircuit
    rw [Finset.sup_le_iff]
    intro s _
    exact le_trans (D.compileWires s out).maxDegree_le_two_pow_depth
      (Nat.pow_le_pow_right (by decide) (D.compileWires_depth_le s out))
  · intro x y val hval
    have hcomp : (D.compileWires (ltf2DSig D.coefA D.coefB D.coefC x y) out).evalOpt x y =
        some val := (D.evalWires_eq_compileWires x y out).trans hval
    have hdiv := (D.compileWires _ out).evalOpt_eq_div x y val hcomp
    rw [LTF2DCircuit.evalOpt_eq_some_iff]
    exact hdiv

end LTF2DDAG

/-- **Master General `j = 0` 2D Linear-Threshold Bound:**
With `R₂(k) := k * (k + 1) / 2 + 1`:
1. Always (`n < 2 * p`): `n - 1 ≤ 2 * R₂(k) ^ 2 * (6 * H.maxDeg + 2) + 3 * R₂(k)`.
2. When `n < p`: `n - 1 ≤ 2 * R₂(k) ^ 2 * (6 * H.maxDeg + 2) + R₂(k)`. -/
theorem j0_ltf2D_bound {p n k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    (H : LTF2DCircuit p k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod p)) :
    let R := k * (k + 1) / 2 + 1
    n - 1 ≤ 2 * R ^ 2 * (6 * H.maxDeg + 2) + 3 * R ∧
    (n < p → n - 1 ≤ 2 * R ^ 2 * (6 * H.maxDeg + 2) + R) := by
  dsimp only
  let sig : ℕ → (Fin k → Bool) := fun m => H.signature (j0PtX G m) (j0PtY G m)
  have hR : ((Finset.Icc 1 (n - 1)).image sig).card ≤ k * (k + 1) / 2 + 1 :=
    card_image_ltf2D_le H.a H.b H.c (fun m => (j0PtX G m, j0PtY G m)) _
  exact j0_full_region_bound_sharp hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p
    sig (k * (k + 1) / 2 + 1) H.maxDeg hR H.num H.den (fun r _ => H.branch_maxDeg_le r)
    (fun m hm1 hmn => (H.evalOpt_eq_some_iff _ _ _).mp (hH m hm1 hmn))

/-- **Pillar 3 General `secp256k1` 2D LTF Floor & Concrete Milestones (`k = 2^{30}, 2^{61}, 2^{63}`):**
* General: for all `k` with `k * (k + 1) / 2 + 1 ≤ 2 ^ 125`:
  **`2 ^ 252 < (k * (k + 1) / 2 + 1) ^ 2 * H.maxDeg`**!
* **`k = 2 ^ 30` (~1 billion 2D LTF cuts!)** → `2 ^ 134 < D` (`2 ^ 132 < D`) and `135 ≤ depth` (`133 ≤ depth`)!
* **`k = 2 ^ 61` (`> 2.3 × 10^{18}` 2D LTF cuts!)** → `1365 ≤ D` (`2 ^ 10 < D`) and `11 ≤ depth`!
* **`k = 2 ^ 63` (`> 9.2 × 10^{18}` 2D LTF cuts!)** → `5 ≤ D` and `3 ≤ depth`! -/
theorem secp256k1_ltf2D_milestones :
    (∀ {k : ℕ} (H : LTF2DCircuit Secp256k1.p k), k * (k + 1) / 2 + 1 ≤ 2 ^ 125 →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 252 < (k * (k + 1) / 2 + 1) ^ 2 * H.maxDeg) ∧
    (∀ H : LTF2DCircuit Secp256k1.p (2 ^ 30),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 134 < H.maxDeg ∧ 2 ^ 132 < H.maxDeg) ∧
    (∀ {w : ℕ} (D : LTF2DDAG Secp256k1.p w (2 ^ 30)) (out : Fin w),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        D.evalWires (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) out =
          some (m : ZMod Secp256k1.p)) →
      135 ≤ D.wireDepth out ∧ 133 ≤ D.wireDepth out) ∧
    (∀ H : LTF2DCircuit Secp256k1.p (2 ^ 61),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      1365 ≤ H.maxDeg) ∧
    (∀ {w : ℕ} (D : LTF2DDAG Secp256k1.p w (2 ^ 61)) (out : Fin w),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        D.evalWires (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) out =
          some (m : ZMod Secp256k1.p)) →
      11 ≤ D.wireDepth out) ∧
    (∀ H : LTF2DCircuit Secp256k1.p (2 ^ 63),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      5 ≤ H.maxDeg) := by
  have hgen : ∀ {k : ℕ} (H : LTF2DCircuit Secp256k1.p k),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      Secp256k1.n - 1 ≤
        2 * (k * (k + 1) / 2 + 1) ^ 2 * (6 * H.maxDeg + 2) + (k * (k + 1) / 2 + 1) := by
    intro k H hH
    have hH' : ∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m) =
          some (m : ZMod Secp256k1.p) := fun m hm1 hmn => by
      rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
      rw [hx, hy]; exact hH m hm1 hmn
    exact (j0_ltf2D_bound (p := Secp256k1.p) (n := Secp256k1.n) (b := 7) (G := Secp256k1.G)
      (by decide) secp256k1_b7_ne_zero Secp256k1.n_prime (by decide) secp256k1_addOrderOf_G
      Secp256k1.n_ne_p (by decide) H hH').2 (by decide)
  have h30 : ∀ H : LTF2DCircuit Secp256k1.p (2 ^ 30),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 134 < H.maxDeg := by
    intro H hH
    have hb := hgen H hH
    by_contra hle; push Not at hle
    set R := 2 ^ 30 * (2 ^ 30 + 1) / 2 + 1
    have hmul : 2 * R ^ 2 * (6 * H.maxDeg + 2) + R ≤ 2 * R ^ 2 * (6 * 2 ^ 134 + 2) + R := by gcongr
    have hc : 2 * R ^ 2 * (6 * 2 ^ 134 + 2) + R < Secp256k1.n - 1 := by decide
    omega
  have h61 : ∀ H : LTF2DCircuit Secp256k1.p (2 ^ 61),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      1365 ≤ H.maxDeg := by
    intro H hH
    have hb := hgen H hH
    by_contra hlt; push Not at hlt
    set R := 2 ^ 61 * (2 ^ 61 + 1) / 2 + 1
    have hmul : 2 * R ^ 2 * (6 * H.maxDeg + 2) + R ≤ 2 * R ^ 2 * (6 * 1364 + 2) + R := by
      gcongr; omega
    have hc : 2 * R ^ 2 * (6 * 1364 + 2) + R < Secp256k1.n - 1 := by decide
    omega
  refine ⟨fun {k} H hk hH => secp256k1_deg_floor_of_full_region_bound hk (hgen H hH),
    fun H hH => ⟨h30 H hH, lt_trans (by decide : 2 ^ 132 < 2 ^ 134) (h30 H hH)⟩,
    ?_, h61, ?_, ?_⟩
  · intro w D out hD
    have hsp := D.toLTF2DCircuit_spec out
    have hdeg := h30 (D.toLTF2DCircuit out) (fun m hm1 hmn => hsp.2 _ _ _ (hD m hm1 hmn))
    have hd : 135 ≤ D.wireDepth out := by
      by_contra hlt; push Not at hlt
      have hpow : 2 ^ D.wireDepth out ≤ 2 ^ 134 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact ⟨hd, by omega⟩
  · intro w D out hD
    have hsp := D.toLTF2DCircuit_spec out
    have hdeg := h61 (D.toLTF2DCircuit out) (fun m hm1 hmn => hsp.2 _ _ _ (hD m hm1 hmn))
    by_contra hlt; push Not at hlt
    have hpow : 2 ^ D.wireDepth out ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro H hH
    have hb := hgen H hH
    by_contra hlt; push Not at hlt
    set R := 2 ^ 63 * (2 ^ 63 + 1) / 2 + 1
    have hmul : 2 * R ^ 2 * (6 * H.maxDeg + 2) + R ≤ 2 * R ^ 2 * (6 * 4 + 2) + R := by
      gcongr; omega
    have hc : 2 * R ^ 2 * (6 * 4 + 2) + R < Secp256k1.n - 1 := by decide
    omega

/-- **Pillar 3 `secp384k1` 2D LTF Floor Across ALL FIVE 384-Bit Candidates (`k = 2^{93}`, `2^{95}`):**
Even `k = 2 ^ 93` arbitrary 2D linear-threshold cuts STILL force **`1365 ≤ H.maxDeg`**
(`11 ≤ depth`), and `k = 2 ^ 95` STILL forces **`5 ≤ H.maxDeg`** across ALL FIVE candidates! -/
theorem secp384k1_ltf2D_floor
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0) :
    (∀ {k : ℕ} (H : LTF2DCircuit c.p k), k * (k + 1) / 2 + 1 ≤ 2 ^ 189 →
      (∀ m, 1 ≤ m → m < c.n →
        H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
          some (m : ZMod c.p)) →
      2 ^ 380 < (k * (k + 1) / 2 + 1) ^ 2 * H.maxDeg) ∧
    (∀ H : LTF2DCircuit c.p (2 ^ 93),
      (∀ m, 1 ≤ m → m < c.n →
        H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
          some (m : ZMod c.p)) →
      1365 ≤ H.maxDeg) ∧
    (∀ H : LTF2DCircuit c.p (2 ^ 95),
      (∀ m, 1 ≤ m → m < c.n →
        H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
          some (m : ZMod c.p)) →
      5 ≤ H.maxDeg) := by
  have hord : addOrderOf G = c.n := by
    have hdvd : addOrderOf G ∣ c.n := addOrderOf_dvd_of_nsmul_eq_zero hG_ord
    rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG_ne
    · exact heq
  have hparams := secp384k1_candidate_core_params c hc
  have hb_ne : (c.b : ZMod c.p) ≠ 0 := by
    intro h0
    exact hparams.2.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c.b c.p).mp h0))
  set R93 := 2 ^ 93 * (2 ^ 93 + 1) / 2 + 1
  set R95 := 2 ^ 95 * (2 ^ 95 + 1) / 2 + 1
  have h93_95 :
      2 * R93 ^ 2 * (6 * 1364 + 2) + 3 * R93 < c.n - 1 ∧
      2 * R95 ^ 2 * (6 * 4 + 2) + 3 * R95 < c.n - 1 := by
    simp only [Secp384k1CurveFloor.allSecp384k1Candidates, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  refine ⟨fun {k} H hk hH => ?_, fun H hH => ?_, fun H hH => ?_⟩
  · have hb := (j0_ltf2D_bound (p := c.p) (n := c.n) (b := (c.b : ZMod c.p)) (G := G)
      hparams.1 hb_ne hn hparams.2.2.1 hord hparams.2.2.2.1 hparams.2.2.2.2 H hH).1
    exact secp384k1_deg_floor_of_full_region_bound c hc hk hb
  · have hb := (j0_ltf2D_bound (p := c.p) (n := c.n) (b := (c.b : ZMod c.p)) (G := G)
      hparams.1 hb_ne hn hparams.2.2.1 hord hparams.2.2.2.1 hparams.2.2.2.2 H hH).1
    change c.n - 1 ≤ 2 * R93 ^ 2 * (6 * H.maxDeg + 2) + 3 * R93 at hb
    by_contra hlt; push Not at hlt
    have hmul : 2 * R93 ^ 2 * (6 * H.maxDeg + 2) + 3 * R93 ≤
        2 * R93 ^ 2 * (6 * 1364 + 2) + 3 * R93 := by gcongr; omega
    have := h93_95.1
    omega
  · have hb := (j0_ltf2D_bound (p := c.p) (n := c.n) (b := (c.b : ZMod c.p)) (G := G)
      hparams.1 hb_ne hn hparams.2.2.1 hord hparams.2.2.2.1 hparams.2.2.2.2 H hH).1
    change c.n - 1 ≤ 2 * R95 ^ 2 * (6 * H.maxDeg + 2) + 3 * R95 at hb
    by_contra hlt; push Not at hlt
    have hmul : 2 * R95 ^ 2 * (6 * H.maxDeg + 2) + 3 * R95 ≤
        2 * R95 ^ 2 * (6 * 4 + 2) + 3 * R95 := by gcongr; omega
    have := h93_95.2
    omega

/-! ### 3C. Veronese Map & Degree-`δ` Polynomial-Threshold Cuts (`d = C(δ + 2, 2) - 1`, `k ≤ 2^{124 / d}`) -/

/-- All bivariate exponent pairs `(i, j)` with `i + j ≤ δ`. -/
def fullMonomSet (δ : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).filter fun ij => ij.1 + ij.2 ≤ δ

/-- All non-constant bivariate exponent pairs `(i, j)` with `1 ≤ i + j ≤ δ`. -/
def nonconstMonomSet (δ : ℕ) : Finset (ℕ × ℕ) :=
  (fullMonomSet δ).erase (0, 0)

/-- Ambient Veronese dimension for bivariate degree-`δ` polynomial-threshold cuts:
`veroneseDim δ = C(δ + 2, 2) - 1` (`2` for linear, `5` for conics, `9` for cubics). -/
def veroneseDim (δ : ℕ) : ℕ := Nat.choose (δ + 2) 2 - 1

theorem card_fullMonomSet (δ : ℕ) : (fullMonomSet δ).card = Nat.choose (δ + 2) 2 := by
  induction δ with
  | zero =>
    have h : fullMonomSet 0 = {(0, 0)} := by decide
    rw [h]; decide
  | succ δ ih =>
    let layer : Finset (ℕ × ℕ) := (Finset.range (δ + 2)).image fun i => (i, δ + 1 - i)
    have hunion : fullMonomSet (δ + 1) = fullMonomSet δ ∪ layer := by
      ext ⟨a, b⟩
      simp only [fullMonomSet, layer, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hle : a + b ≤ δ
        · left; exact ⟨⟨by omega, by omega⟩, hle⟩
        · right; exact ⟨a, by omega, Prod.ext rfl (by omega)⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨i, hi, heq⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint (fullMonomSet δ) layer := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [fullMonomSet, layer, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
        at h1 h2
      rcases h2 with ⟨i, hi, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      omega
    have hlayer_card : layer.card = δ + 2 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range (δ + 2)
      · intro i j h; exact (Prod.mk.inj h).1
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hlayer_card]
    have hpas : Nat.choose (δ + 3) 2 = Nat.choose (δ + 2) 1 + Nat.choose (δ + 2) 2 :=
      Nat.choose_succ_succ (δ + 2) 1
    rw [Nat.choose_one_right] at hpas
    rw [show δ + 1 + 2 = δ + 3 by omega]
    omega

theorem card_nonconstMonomSet (δ : ℕ) : (nonconstMonomSet δ).card = veroneseDim δ := by
  have hmem : (0, 0) ∈ fullMonomSet δ := by
    simp [fullMonomSet]
  rw [nonconstMonomSet, Finset.card_erase_of_mem hmem, card_fullMonomSet, veroneseDim]

/-- Veronese feature vector in `nonconstMonomSet δ → ℝ` sending `(x, y) ↦ (x^i y^j)_{1 ≤ i+j ≤ δ}`. -/
def veroneseMap (δ : ℕ) (x y : ℝ) : {ij : ℕ × ℕ // ij ∈ nonconstMonomSet δ} → ℝ :=
  fun ij => x ^ ij.1.1 * y ^ ij.1.2

/-- Degree-`δ` real polynomial-threshold signature on lifted integer coordinates `(x.val, y.val)`. -/
noncomputable def polyThresholdSig {p δ k : ℕ}
    (coef : Fin k → {ij : ℕ × ℕ // ij ∈ nonconstMonomSet δ} → ℝ)
    (bias : Fin k → ℝ) (x y : ZMod p) : Fin k → Bool :=
  fun t => decide (0 ≤ (∑ ij : {ij : ℕ × ℕ // ij ∈ nonconstMonomSet δ},
    coef t ij * veroneseMap δ (x.val : ℝ) (y.val : ℝ) ij) - bias t)

/-- **Veronese Polynomial-Threshold Arrangement Bound (`card_image_polyThreshold_le`):**
ANY `k` degree-`δ` bivariate polynomial-threshold cuts on integer-lifted `(x.val, y.val)` realize
at most **`∑ j ∈ Finset.range (veroneseDim δ + 1), Nat.choose k j`** distinct sign patterns! -/
theorem card_image_polyThreshold_le {p δ k : ℕ} {α : Type*} [DecidableEq α]
    (coef : Fin k → {ij : ℕ × ℕ // ij ∈ nonconstMonomSet δ} → ℝ)
    (bias : Fin k → ℝ) (coord : α → ZMod p × ZMod p) (Ω : Finset α) :
    (Ω.image fun m => polyThresholdSig coef bias (coord m).1 (coord m).2).card ≤
      ∑ j ∈ Finset.range (veroneseDim δ + 1), Nat.choose k j := by
  classical
  let L : Fin k → (({ij : ℕ × ℕ // ij ∈ nonconstMonomSet δ} → ℝ) →ₗ[ℝ] ℝ) := fun t =>
    { toFun := fun v => ∑ ij, coef t ij * v ij
      map_add' := fun u v => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ij _ => by ring }
  have hdim : Module.finrank ℝ ({ij : ℕ × ℕ // ij ∈ nonconstMonomSet δ} → ℝ) ≤ veroneseDim δ := by
    have hfr : Module.finrank ℝ ({ij : ℕ × ℕ // ij ∈ nonconstMonomSet δ} → ℝ) =
        Fintype.card {ij : ℕ × ℕ // ij ∈ nonconstMonomSet δ} :=
      Module.finrank_fintype_fun_eq_card ℝ
    rw [hfr, Fintype.card_coe, card_nonconstMonomSet]
  have hsub : (Ω.image fun m => polyThresholdSig coef bias (coord m).1 (coord m).2) ⊆
      realizedSignPatterns fun t v => L t v - bias t := by
    intro s hs
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hs
    rw [mem_realizedSignPatterns]
    exact ⟨veroneseMap δ ((coord m).1.val : ℝ) ((coord m).2.val : ℝ), fun t => rfl⟩
  exact le_trans (Finset.card_le_card hsub)
    (hyperplane_arrangement_sign_patterns_le_space k (veroneseDim δ) hdim L bias)

/-- **Degree-`δ` Polynomial-Threshold Hybrid Circuit (`PolyThresholdCircuit p δ k`):**
Combines `k` degree-`δ` bivariate polynomial-threshold cuts on integer-lifted `(x.val, y.val)`
with finite-field rational branches `(num s, den s)`. -/
structure PolyThresholdCircuit (p δ k : ℕ) where
  coef : Fin k → {ij : ℕ × ℕ // ij ∈ nonconstMonomSet δ} → ℝ
  bias : Fin k → ℝ
  num : (Fin k → Bool) → MvPolynomial (Fin 2) (ZMod p)
  den : (Fin k → Bool) → MvPolynomial (Fin 2) (ZMod p)

namespace PolyThresholdCircuit

noncomputable def signature {p δ k : ℕ} (H : PolyThresholdCircuit p δ k) (x y : ZMod p) :
    Fin k → Bool :=
  polyThresholdSig H.coef H.bias x y

noncomputable def maxDeg {p δ k : ℕ} (H : PolyThresholdCircuit p δ k) : ℕ :=
  Finset.univ.sup fun s : Fin k → Bool => max (H.num s).totalDegree (H.den s).totalDegree

theorem branch_maxDeg_le {p δ k : ℕ} (H : PolyThresholdCircuit p δ k) (s : Fin k → Bool) :
    max (H.num s).totalDegree (H.den s).totalDegree ≤ H.maxDeg :=
  Finset.le_sup (f := fun s : Fin k → Bool => max (H.num s).totalDegree (H.den s).totalDegree)
    (Finset.mem_univ s)

noncomputable def evalOpt {p δ k : ℕ} [Fact p.Prime]
    (H : PolyThresholdCircuit p δ k) (x y : ZMod p) : Option (ZMod p) :=
  let s := H.signature x y
  let q := MvPolynomial.eval ![x, y] (H.den s)
  if q = 0 then none else some (MvPolynomial.eval ![x, y] (H.num s) / q)

theorem evalOpt_eq_some_iff {p δ k : ℕ} [Fact p.Prime]
    (H : PolyThresholdCircuit p δ k) (x y val : ZMod p) :
    H.evalOpt x y = some val ↔
      MvPolynomial.eval ![x, y] (H.den (H.signature x y)) ≠ 0 ∧
      MvPolynomial.eval ![x, y] (H.num (H.signature x y)) /
        MvPolynomial.eval ![x, y] (H.den (H.signature x y)) = val := by
  unfold evalOpt; dsimp only; split_ifs with hq <;> simp [hq]

end PolyThresholdCircuit

/-- Helper: if `k ≤ 2 ^ (B / d)`, then `∑_{j=0}^d C(k, j) ≤ 2 ^ (B + 1)`. -/
theorem sum_choose_le_two_pow_of_div_bound {k d B : ℕ} (hk : k ≤ 2 ^ (B / d)) :
    (∑ j ∈ Finset.range (d + 1), Nat.choose k j) ≤ 2 ^ (B + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have h0 : ∑ j ∈ Finset.range (d + 1), Nat.choose 0 j = 1 := by
      rw [Finset.sum_range_succ' _ d, Nat.choose_zero_right]
      have hrest : ∑ j ∈ Finset.range d, Nat.choose 0 (j + 1) = 0 :=
        Finset.sum_eq_zero fun j _ => Nat.choose_eq_zero_of_lt (by omega)
      rw [hrest, zero_add]
    rw [h0]
    exact Nat.one_le_two_pow
  · calc (∑ j ∈ Finset.range (d + 1), Nat.choose k j)
        ≤ 2 * k ^ d := sum_choose_le_two_mul_pow k d hk_pos
      _ ≤ 2 * (2 ^ (B / d)) ^ d := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk d)
      _ = 2 * 2 ^ ((B / d) * d) := by rw [← pow_mul]
      _ ≤ 2 * 2 ^ B := Nat.mul_le_mul_left 2
            (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self B d))
      _ = 2 ^ (B + 1) := by rw [pow_succ']

/-- **Pillar 3 Veronese Polynomial-Threshold Floor on `secp256k1` (`k ≤ 2^{124 / d}`):**
For ANY polynomial threshold degree `δ ≥ 1` (with Veronese dimension `d := veroneseDim δ =
C(δ + 2, 2) - 1`) and ANY `k ≤ 2 ^ (124 / d)`, EVERY `PolyThresholdCircuit Secp256k1.p δ k`
computing exact `secp256k1` ECDLP MUST satisfy:
1. **`2 ^ 252 < (∑ j ∈ range (d + 1), C(k, j)) ^ 2 * H.maxDeg`**, AND
2. **`5 ≤ H.maxDeg`** (including concrete conic `δ = 2, d = 5, k = 2 ^ 24` and cubic
   `δ = 3, d = 9, k = 2 ^ 13` milestones)! -/
theorem secp256k1_polyThreshold_floor {δ k : ℕ} (hδ : 1 ≤ δ)
    (hk : k ≤ 2 ^ (124 / veroneseDim δ))
    (H : PolyThresholdCircuit Secp256k1.p δ k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    2 ≤ veroneseDim δ ∧
    2 ^ 252 < (∑ j ∈ Finset.range (veroneseDim δ + 1), Nat.choose k j) ^ 2 * H.maxDeg ∧
    5 ≤ H.maxDeg := by
  have hd_ge2 : 2 ≤ veroneseDim δ := by
    unfold veroneseDim
    have hle : Nat.choose 3 2 ≤ Nat.choose (δ + 2) 2 := Nat.choose_le_choose 2 (by omega)
    have h32 : Nat.choose 3 2 = 3 := by decide
    omega
  set R := ∑ j ∈ Finset.range (veroneseDim δ + 1), Nat.choose k j
  have hR_le : R ≤ 2 ^ 125 := sum_choose_le_two_pow_of_div_bound hk
  let sig : ℕ → (Fin k → Bool) := fun m =>
    H.signature (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m)
  have hR_img : ((Finset.Icc 1 (Secp256k1.n - 1)).image sig).card ≤ R :=
    card_image_polyThreshold_le H.coef H.bias
      (fun m => (j0PtX (b := 7) Secp256k1.G m, j0PtY (b := 7) Secp256k1.G m)) _
  have hb := (j0_full_region_bound_sharp (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
    (G := Secp256k1.G) (by decide) secp256k1_b7_ne_zero Secp256k1.n_prime (by decide)
    secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide)
    sig R H.maxDeg hR_img H.num H.den (fun r _ => H.branch_maxDeg_le r)
    (fun m hm1 hmn => by
      rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
      have hm := hH m hm1 hmn
      rw [← hx, ← hy] at hm
      exact (H.evalOpt_eq_some_iff _ _ _).mp hm)).2 (by decide)
  have h252 := secp256k1_deg_floor_of_full_region_bound hR_le hb
  refine ⟨hd_ge2, h252, ?_⟩
  by_contra hlt; push Not at hlt
  have hR2 : R ^ 2 ≤ 2 ^ 250 := by
    calc R ^ 2 ≤ (2 ^ 125) ^ 2 := Nat.pow_le_pow_left hR_le 2
      _ = 2 ^ 250 := by norm_num
  have hmul : R ^ 2 * H.maxDeg ≤ 2 ^ 250 * 4 := Nat.mul_le_mul hR2 (by omega)
  have h4 : 2 ^ 250 * 4 = 2 ^ 252 := by norm_num
  omega

/-- **Pillar 3 Veronese Polynomial-Threshold Floor on All Five `secp384k1` Candidates
(`k ≤ 2^{188 / d}`):**
For ANY `δ ≥ 1` (`d := veroneseDim δ`) and ANY `k ≤ 2 ^ (188 / d)`, EVERY
`PolyThresholdCircuit c.p δ k` forces **`2 ^ 380 < R ^ 2 * H.maxDeg`** and **`5 ≤ H.maxDeg`**! -/
theorem secp384k1_polyThreshold_floor
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0)
    {δ k : ℕ} (hδ : 1 ≤ δ) (hk : k ≤ 2 ^ (188 / veroneseDim δ))
    (H : PolyThresholdCircuit c.p δ k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < c.n →
      H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
        some (m : ZMod c.p)) :
    2 ≤ veroneseDim δ ∧
    2 ^ 380 < (∑ j ∈ Finset.range (veroneseDim δ + 1), Nat.choose k j) ^ 2 * H.maxDeg ∧
    5 ≤ H.maxDeg := by
  have hord : addOrderOf G = c.n := by
    have hdvd : addOrderOf G ∣ c.n := addOrderOf_dvd_of_nsmul_eq_zero hG_ord
    rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG_ne
    · exact heq
  have hparams := secp384k1_candidate_core_params c hc
  have hb_ne : (c.b : ZMod c.p) ≠ 0 := by
    intro h0
    exact hparams.2.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c.b c.p).mp h0))
  have hd_ge2 : 2 ≤ veroneseDim δ := by
    unfold veroneseDim
    have hle : Nat.choose 3 2 ≤ Nat.choose (δ + 2) 2 := Nat.choose_le_choose 2 (by omega)
    have h32 : Nat.choose 3 2 = 3 := by decide
    omega
  set R := ∑ j ∈ Finset.range (veroneseDim δ + 1), Nat.choose k j
  have hR_le : R ≤ 2 ^ 189 := sum_choose_le_two_pow_of_div_bound hk
  let sig : ℕ → (Fin k → Bool) := fun m =>
    H.signature (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m)
  have hR_img : ((Finset.Icc 1 (c.n - 1)).image sig).card ≤ R :=
    card_image_polyThreshold_le H.coef H.bias
      (fun m => (j0PtX (b := (c.b : ZMod c.p)) G m, j0PtY (b := (c.b : ZMod c.p)) G m)) _
  have hb := (j0_full_region_bound_sharp (p := c.p) (n := c.n) (b := (c.b : ZMod c.p)) (G := G)
    hparams.1 hb_ne hn hparams.2.2.1 hord hparams.2.2.2.1 hparams.2.2.2.2
    sig R H.maxDeg hR_img H.num H.den (fun r _ => H.branch_maxDeg_le r)
    (fun m hm1 hmn => (H.evalOpt_eq_some_iff _ _ _).mp (hH m hm1 hmn))).1
  have h380 := secp384k1_deg_floor_of_full_region_bound c hc hR_le hb
  refine ⟨hd_ge2, h380, ?_⟩
  by_contra hlt; push Not at hlt
  have hR2 : R ^ 2 ≤ 2 ^ 378 := by
    calc R ^ 2 ≤ (2 ^ 189) ^ 2 := Nat.pow_le_pow_left hR_le 2
      _ = 2 ^ 378 := by norm_num
  have hmul : R ^ 2 * H.maxDeg ≤ 2 ^ 378 * 4 := Nat.mul_le_mul hR2 (by omega)
  have h4 : 2 ^ 378 * 4 = 2 ^ 380 := by norm_num
  omega

/-- Concrete Veronese polynomial-threshold milestones on `secp256k1` and all five `secp384k1`
candidates:
* Conic (`δ = 2`, `veroneseDim 2 = 5`): `k = 2 ^ 24` (> 16M conic cuts) on `secp256k1` and
  `k = 2 ^ 37` (> 137B conic cuts) on `secp384k1` both force `5 ≤ H.maxDeg`.
* Cubic (`δ = 3`, `veroneseDim 3 = 9`): `k = 2 ^ 13` (8,192 cubic cuts) on `secp256k1` forces
  `5 ≤ H.maxDeg`. -/
theorem polyThreshold_concrete_milestones :
    (veroneseDim 1 = 2 ∧ veroneseDim 2 = 5 ∧ veroneseDim 3 = 9) ∧
    (∀ H : PolyThresholdCircuit Secp256k1.p 2 (2 ^ 24),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      5 ≤ H.maxDeg) ∧
    (∀ H : PolyThresholdCircuit Secp256k1.p 3 (2 ^ 13),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      5 ≤ H.maxDeg) ∧
    (∀ (c : Secp384k1CurveFloor.J0CurveParams)
        (_hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
        [Fact c.p.Prime] (_hn : Nat.Prime c.n)
        (G : c.curve.toAffine.Point) (_hG_ne : G ≠ 0) (_hG_ord : c.n • G = 0)
        (H : PolyThresholdCircuit c.p 2 (2 ^ 37)),
        (∀ m, 1 ≤ m → m < c.n →
          H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
            some (m : ZMod c.p)) →
        5 ≤ H.maxDeg) :=
  ⟨⟨by decide, by decide, by decide⟩,
   fun H hH => (secp256k1_polyThreshold_floor (δ := 2) (k := 2 ^ 24) (by decide) (by decide) H hH).2.2,
   fun H hH => (secp256k1_polyThreshold_floor (δ := 3) (k := 2 ^ 13) (by decide) (by decide) H hH).2.2,
   fun c hc _ hn G hG_ne hG_ord H hH =>
     (secp384k1_polyThreshold_floor c hc hn G hG_ne hG_ord (δ := 2) (k := 2 ^ 37)
       (by decide) (by decide) H hH).2.2⟩

end Pillar3HyperplaneArrangement

/-! ## Section 4 (Pillar 4A): Unified Mixed Structured + Genie Master Bridge -/

section Pillar4UnifiedBridge

/-- Combined geometric + omnipotent-genie leaf structure simultaneously holding:
* `k_1d` 1D threshold comparisons (`val(x) < thresh1D i` or `val(y) < thresh1D i`),
* `k_2d` 2D linear-threshold cuts (`a_i · val(x) + b_i · val(y) < c_i`),
* `k_genie` completely arbitrary omnipotent Boolean scissor-cut predicates,
selecting among pure bivariate rational functions `(num s, den s)`. -/
structure MixedGeomGenieLeaf (p k_1d k_2d k_genie : ℕ) where
  useY1D : Bool
  thresh1D : Fin k_1d → ℕ
  ltfA : Fin k_2d → ℝ
  ltfB : Fin k_2d → ℝ
  ltfC : Fin k_2d → ℝ
  genieCuts : Fin k_genie → (ZMod p × ZMod p → Bool)
  num : ((Fin k_1d → Bool) × (Fin k_2d → Bool) × (Fin k_genie → Bool)) →
    MvPolynomial (Fin 2) (ZMod p)
  den : ((Fin k_1d → Bool) × (Fin k_2d → Bool) × (Fin k_genie → Bool)) →
    MvPolynomial (Fin 2) (ZMod p)

namespace MixedGeomGenieLeaf

/-- Exact combined region-count bound: `(k_1d + 1) * (k_2d * (k_2d + 1) / 2 + 1) * 2 ^ k_genie`. -/
def regionBound (k_1d k_2d k_genie : ℕ) : ℕ :=
  (k_1d + 1) * (k_2d * (k_2d + 1) / 2 + 1) * 2 ^ k_genie

noncomputable def signature {p k_1d k_2d k_genie : ℕ}
    (L : MixedGeomGenieLeaf p k_1d k_2d k_genie) (x y : ZMod p) :
    (Fin k_1d → Bool) × (Fin k_2d → Bool) × (Fin k_genie → Bool) :=
  (thresholdSig L.thresh1D (if L.useY1D then y.val else x.val),
   ltf2DSig L.ltfA L.ltfB L.ltfC x y,
   fun i => L.genieCuts i (x, y))

noncomputable def maxDeg {p k_1d k_2d k_genie : ℕ}
    (L : MixedGeomGenieLeaf p k_1d k_2d k_genie) : ℕ :=
  Finset.univ.sup fun s => max (L.num s).totalDegree (L.den s).totalDegree

theorem branch_maxDeg_le {p k_1d k_2d k_genie : ℕ}
    (L : MixedGeomGenieLeaf p k_1d k_2d k_genie)
    (s : (Fin k_1d → Bool) × (Fin k_2d → Bool) × (Fin k_genie → Bool)) :
    max (L.num s).totalDegree (L.den s).totalDegree ≤ L.maxDeg :=
  Finset.le_sup (f := fun s => max (L.num s).totalDegree (L.den s).totalDegree) (Finset.mem_univ s)

noncomputable def evalOpt {p k_1d k_2d k_genie : ℕ} [Fact p.Prime]
    (L : MixedGeomGenieLeaf p k_1d k_2d k_genie) (x y : ZMod p) : Option (ZMod p) :=
  let s := L.signature x y
  let q := MvPolynomial.eval ![x, y] (L.den s)
  if q = 0 then none else some (MvPolynomial.eval ![x, y] (L.num s) / q)

theorem evalOpt_eq_some_iff {p k_1d k_2d k_genie : ℕ} [Fact p.Prime]
    (L : MixedGeomGenieLeaf p k_1d k_2d k_genie) (x y val : ZMod p) :
    L.evalOpt x y = some val ↔
      MvPolynomial.eval ![x, y] (L.den (L.signature x y)) ≠ 0 ∧
      MvPolynomial.eval ![x, y] (L.num (L.signature x y)) /
        MvPolynomial.eval ![x, y] (L.den (L.signature x y)) = val := by
  unfold evalOpt; dsimp only; split_ifs with hq <;> simp [hq]

/-- **Product Region-Count Bound (`card_image_signature_le`):**
Any `MixedGeomGenieLeaf p k_1d k_2d k_genie` partitions ANY finite set `Ω` into at most
**`(k_1d + 1) * (k_2d * (k_2d + 1) / 2 + 1) * 2 ^ k_genie`** distinct regions! -/
theorem card_image_signature_le {p k_1d k_2d k_genie : ℕ} {α : Type*} [DecidableEq α]
    (L : MixedGeomGenieLeaf p k_1d k_2d k_genie) (coord : α → ZMod p × ZMod p) (Ω : Finset α) :
    (Ω.image fun m => L.signature (coord m).1 (coord m).2).card ≤
      regionBound k_1d k_2d k_genie := by
  classical
  let s1 : α → (Fin k_1d → Bool) := fun m =>
    thresholdSig L.thresh1D (if L.useY1D then (coord m).2.val else (coord m).1.val)
  let s2 : α → (Fin k_2d → Bool) := fun m => ltf2DSig L.ltfA L.ltfB L.ltfC (coord m).1 (coord m).2
  let s3 : α → (Fin k_genie → Bool) := fun m i => L.genieCuts i (coord m)
  have hsub : (Ω.image fun m => L.signature (coord m).1 (coord m).2) ⊆
      (Ω.image s1) ×ˢ ((Ω.image s2) ×ˢ (Finset.univ : Finset (Fin k_genie → Bool))) := by
    intro sig hsig
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hsig
    refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨m, hm, rfl⟩,
      Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨m, hm, rfl⟩, Finset.mem_univ _⟩⟩
  have h1 : (Ω.image s1).card ≤ k_1d + 1 :=
    card_image_threshold_comp_le L.thresh1D
      (fun m => if L.useY1D then (coord m).2.val else (coord m).1.val) Ω
  have h2 : (Ω.image s2).card ≤ k_2d * (k_2d + 1) / 2 + 1 :=
    card_image_ltf2D_le L.ltfA L.ltfB L.ltfC coord Ω
  have h3 : (Finset.univ : Finset (Fin k_genie → Bool)).card = 2 ^ k_genie := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  calc (Ω.image fun m => L.signature (coord m).1 (coord m).2).card
      ≤ ((Ω.image s1) ×ˢ ((Ω.image s2) ×ˢ (Finset.univ : Finset (Fin k_genie → Bool)))).card :=
        Finset.card_le_card hsub
    _ = (Ω.image s1).card * ((Ω.image s2).card * 2 ^ k_genie) := by
        rw [Finset.card_product, Finset.card_product, h3]
    _ = (Ω.image s1).card * (Ω.image s2).card * 2 ^ k_genie := by ring
    _ ≤ (k_1d + 1) * (k_2d * (k_2d + 1) / 2 + 1) * 2 ^ k_genie := by gcongr

end MixedGeomGenieLeaf

/-- **Unified Mixed Structured + Genie Circuit (`UnifiedStructuredCircuit p k_1d k_2d k_genie`):**
Simultaneously combines ALL FOUR cut families:
1. `k_eq = C.testDepth` adaptive algebraic polynomial/rational zero-tests (`deg ≤ d_test`),
2. `k_1d` 1D interval / threshold comparisons (`val(x) < c` or `val(y) < c`),
3. `k_2d` 2D linear-threshold / hyperplane cuts (`a x + b y < c`),
4. `k_genie` completely unrestricted omnipotent Boolean genie cuts! -/
abbrev UnifiedStructuredCircuit (p k_1d k_2d k_genie : ℕ) :=
  AlgZeroTestNode p (MixedGeomGenieLeaf p k_1d k_2d k_genie)

namespace UnifiedStructuredCircuit

noncomputable def maxDeg {p k_1d k_2d k_genie : ℕ} :
    UnifiedStructuredCircuit p k_1d k_2d k_genie → ℕ
  | .leaf L => L.maxDeg
  | .polyTest _ eqZ neZ => max (maxDeg eqZ) (maxDeg neZ)
  | .ratTest _ _ eqZ neZ => max (maxDeg eqZ) (maxDeg neZ)

theorem leaf_maxDeg_le_of_mem {p k_1d k_2d k_genie : ℕ}
    (C : UnifiedStructuredCircuit p k_1d k_2d k_genie)
    (L : MixedGeomGenieLeaf p k_1d k_2d k_genie) (h : C.MemLeaf L) :
    L.maxDeg ≤ C.maxDeg := by
  induction C with
  | leaf L' =>
    dsimp only [AlgZeroTestNode.MemLeaf] at h; subst h; exact le_refl _
  | polyTest _ eqZ neZ iheq ihne =>
    rcases h with h | h
    · exact le_trans (iheq h) (le_max_left _ _)
    · exact le_trans (ihne h) (le_max_right _ _)
  | ratTest _ _ eqZ neZ iheq ihne =>
    rcases h with h | h
    · exact le_trans (iheq h) (le_max_left _ _)
    · exact le_trans (ihne h) (le_max_right _ _)

noncomputable def evalOpt {p k_1d k_2d k_genie : ℕ} [Fact p.Prime]
    (C : UnifiedStructuredCircuit p k_1d k_2d k_genie) (x y : ZMod p) : Option (ZMod p) :=
  match C.route x y with
  | none => none
  | some L => L.evalOpt x y

end UnifiedStructuredCircuit

/-- **Master Unified Mixed Structured + Genie Theorem on Any Prime-Order `j = 0` Curve:**
After peeling `E := 6 * C.maxTestDeg * C.testDepth` curve points along the unique generic zero-test
path, the surviving points split into at most
`R := (k_1d + 1) * (k_2d * (k_2d + 1) / 2 + 1) * 2 ^ k_genie` pure-rational regions:
1. Always (`n < 2 * p`):
   `((n - 1) - E) * ((n - 1) - E - 3 * R) ≤ 2 * R ^ 2 * (n - 1) * (6 * C.maxDeg + 2)`.
2. When `n < p`:
   `((n - 1) - E) * ((n - 1) - E - R) ≤ 2 * R ^ 2 * (n - 1) * (6 * C.maxDeg + 2)`. -/
theorem j0_unified_structured_bound {p n k_1d k_2d k_genie : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    (C : UnifiedStructuredCircuit p k_1d k_2d k_genie)
    (hC : ∀ m : ℕ, 1 ≤ m → m < n → C.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod p)) :
    let E := 6 * C.maxTestDeg * C.testDepth
    let R := MixedGeomGenieLeaf.regionBound k_1d k_2d k_genie
    (n - 1 - E) * (n - 1 - E - 3 * R) ≤ 2 * R ^ 2 * (n - 1) * (6 * C.maxDeg + 2) ∧
    (n < p → (n - 1 - E) * (n - 1 - E - R) ≤ 2 * R ^ 2 * (n - 1) * (6 * C.maxDeg + 2)) := by
  dsimp only
  set E := 6 * C.maxTestDeg * C.testDepth
  set R := MixedGeomGenieLeaf.regionBound k_1d k_2d k_genie
  obtain ⟨Ω, hΩ_sub, hΩ_card, hΩ_route⟩ :=
    AlgZeroTestNode.generic_branch_survival hp5 hn_prime hn3 hord C
  by_cases hΩ_empty : Ω = ∅
  · subst hΩ_empty
    have hle : n - 1 ≤ E := by simpa using hΩ_card
    have hsub0 : n - 1 - E = 0 := Nat.sub_eq_zero_of_le hle
    simp [hsub0]
  · obtain ⟨m₀, hm₀⟩ := Finset.nonempty_iff_ne_empty.mpr hΩ_empty
    cases hgl : C.genericLeaf b with
    | none =>
      exfalso
      have hm₀_i := Finset.mem_Icc.mp (hΩ_sub hm₀)
      have hev := hC m₀ hm₀_i.1 (by omega)
      unfold UnifiedStructuredCircuit.evalOpt at hev
      rw [hΩ_route m₀ hm₀, hgl] at hev
      simp at hev
    | some L =>
      have hL_deg : L.maxDeg ≤ C.maxDeg :=
        C.leaf_maxDeg_le_of_mem L (C.genericLeaf_memLeaf b L hgl)
      let sig := fun m => L.signature (j0PtX G m) (j0PtY G m)
      have hR_img : (Ω.image sig).card ≤ R :=
        L.card_image_signature_le (fun m => (j0PtX G m, j0PtY G m)) Ω
      have hΩ_match : ∀ m ∈ Ω, J0RatMatchesAt G (L.num (sig m)) (L.den (sig m)) m := by
        intro m hm
        have hm_i := Finset.mem_Icc.mp (hΩ_sub hm)
        have hev := hC m hm_i.1 (by omega)
        unfold UnifiedStructuredCircuit.evalOpt at hev
        rw [hΩ_route m hm, hgl] at hev
        exact (L.evalOpt_eq_some_iff _ _ _).mp hev
      have hreg := j0_region_bound_sharp hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p
        Ω hΩ_sub sig R C.maxDeg hR_img L.num L.den
        (fun r _ => le_trans (L.branch_maxDeg_le r) hL_deg) hΩ_match
      have hsub_le : n - 1 - E ≤ Ω.card := by omega
      constructor
      · exact le_trans (Nat.mul_le_mul hsub_le (by omega)) hreg.1
      · intro hn_lt_p
        exact le_trans (Nat.mul_le_mul hsub_le (by omega)) (hreg.2 hn_lt_p)

/-- **Pillar 4 Unified `secp256k1` Master Bridge (`E ≤ 2^{250}` and `R_total ≤ 2^{125}`):**
For ANY `UnifiedStructuredCircuit Secp256k1.p k_1d k_2d k_genie` with
`6 * C.maxTestDeg * C.testDepth ≤ 2 ^ 250` and
`R := (k_1d + 1) * (k_2d * (k_2d + 1) / 2 + 1) * 2 ^ k_genie ≤ 2 ^ 125`:
**`2 ^ 252 < R ^ 2 * C.maxDeg`**! -/
theorem secp256k1_unified_structured_floor {k_1d k_2d k_genie : ℕ}
    (C : UnifiedStructuredCircuit Secp256k1.p k_1d k_2d k_genie)
    (hE : 6 * C.maxTestDeg * C.testDepth ≤ 2 ^ 250)
    (hR : MixedGeomGenieLeaf.regionBound k_1d k_2d k_genie ≤ 2 ^ 125)
    (hC : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    2 ^ 252 < (MixedGeomGenieLeaf.regionBound k_1d k_2d k_genie) ^ 2 * C.maxDeg := by
  have hC' : ∀ m, 1 ≤ m → m < Secp256k1.n →
      C.evalOpt (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m) =
        some (m : ZMod Secp256k1.p) := fun m hm1 hmn => by
    rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
    rw [hx, hy]; exact hC m hm1 hmn
  have hb := (j0_unified_structured_bound (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
    (G := Secp256k1.G) (by decide) secp256k1_b7_ne_zero Secp256k1.n_prime (by decide)
    secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide) C hC').2 (by decide)
  exact secp256k1_deg_floor_of_peeled_region_bound hE hR hb

/-- **Pillar 4 Unified `secp384k1` Master Bridge Across ALL FIVE Candidates:**
Whenever `6 * C.maxTestDeg * C.testDepth ≤ 2 ^ 378` and `R_total ≤ 2 ^ 189`:
**`2 ^ 380 < R_total ^ 2 * C.maxDeg`**! -/
theorem secp384k1_unified_structured_floor
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0)
    {k_1d k_2d k_genie : ℕ}
    (C : UnifiedStructuredCircuit c.p k_1d k_2d k_genie)
    (hE : 6 * C.maxTestDeg * C.testDepth ≤ 2 ^ 378)
    (hR : MixedGeomGenieLeaf.regionBound k_1d k_2d k_genie ≤ 2 ^ 189)
    (hC : ∀ m : ℕ, 1 ≤ m → m < c.n →
      C.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
        some (m : ZMod c.p)) :
    2 ^ 380 < (MixedGeomGenieLeaf.regionBound k_1d k_2d k_genie) ^ 2 * C.maxDeg := by
  have hord : addOrderOf G = c.n := by
    have hdvd : addOrderOf G ∣ c.n := addOrderOf_dvd_of_nsmul_eq_zero hG_ord
    rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG_ne
    · exact heq
  have hparams := secp384k1_candidate_core_params c hc
  have hb_ne : (c.b : ZMod c.p) ≠ 0 := by
    intro h0
    exact hparams.2.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c.b c.p).mp h0))
  have hb := (j0_unified_structured_bound (p := c.p) (n := c.n) (b := (c.b : ZMod c.p)) (G := G)
    hparams.1 hb_ne hn hparams.2.2.1 hord hparams.2.2.2.1 hparams.2.2.2.2 C hC).1
  exact secp384k1_deg_floor_of_peeled_region_bound c hc hE hR hb

/-- **Concrete Simultaneous 4-Family Showcase Milestone on Bitcoin's `secp256k1`:**
Even combining ALL FOUR cut types simultaneously:
* `k_eq ≤ 2 ^ 100` adaptive algebraic zero-tests of degree `d_test ≤ 2 ^ 100`,
* `k_1d = 2 ^ 20` (> 1 million) 1D threshold comparisons,
* `k_2d = 2 ^ 15` (32,768) 2D linear-threshold cuts, AND
* `k_genie = 40` completely unrestricted omnipotent Boolean genie cuts,
exact `secp256k1` ECDLP STILL requires **`2 ^ 73 < C.maxDeg`**! -/
theorem secp256k1_unified_showcase_milestone
    (C : UnifiedStructuredCircuit Secp256k1.p (2 ^ 20) (2 ^ 15) 40)
    (htd : C.testDepth ≤ 2 ^ 100) (hmd : C.maxTestDeg ≤ 2 ^ 100)
    (hC : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    2 ^ 73 < C.maxDeg := by
  have hE : 6 * C.maxTestDeg * C.testDepth ≤ 2 ^ 250 := by
    calc 6 * C.maxTestDeg * C.testDepth ≤ 6 * 2 ^ 100 * 2 ^ 100 := by gcongr
      _ ≤ 2 ^ 250 := by decide
  have hR : MixedGeomGenieLeaf.regionBound (2 ^ 20) (2 ^ 15) 40 ≤ 2 ^ 125 := by
    unfold MixedGeomGenieLeaf.regionBound; decide
  have hfloor := secp256k1_unified_structured_floor C hE hR hC
  by_contra hle; push Not at hle
  set R := MixedGeomGenieLeaf.regionBound (2 ^ 20) (2 ^ 15) 40
  have hmul : R ^ 2 * C.maxDeg ≤ R ^ 2 * 2 ^ 73 := by gcongr
  have hcontra : R ^ 2 * 2 ^ 73 < 2 ^ 252 := by
    dsimp only [R, MixedGeomGenieLeaf.regionBound]; decide
  omega

end Pillar4UnifiedBridge

/-! ## Section 5 (Pillar 4B & 4C): `MSB` vs. `LSB` Geometric Knife-Edge & Paul's Loophole Test -/

section Pillar4KnifeEdgeAndLoophole

/-! ### 5A. Exact `MSB` Prefix Interval Collapse (`≤ k + 1` and `≤ 2^b`) vs. `LSB` `2^k` Shattering -/

/-- Every `MSB` prefix threshold comparison `x / 2^s < r` is identically a single 1D integer
threshold cut `x < r * 2^s`! -/
theorem msb_prefix_lt_eq_threshold (s r x : ℕ) :
    (x / 2 ^ s < r) ↔ x < r * 2 ^ s :=
  Nat.div_lt_iff_lt_mul (by positivity)

/-- `k` arbitrary `MSB` prefix threshold checks `x / 2^s < r_i` realize at most **`k + 1`**
distinct Boolean patterns (NOT `2^k`!). -/
theorem msb_prefix_lt_patterns_le {k : ℕ} (s : ℕ) (r : Fin k → ℕ) (Ω : Finset ℕ) :
    (Ω.image fun x => fun i : Fin k => decide (x / 2 ^ s < r i)).card ≤ k + 1 := by
  have heq : (fun x => fun i : Fin k => decide (x / 2 ^ s < r i)) =
      thresholdSig (fun i => r i * 2 ^ s) := by
    funext x i
    simp [thresholdSig, msb_prefix_lt_eq_threshold]
  rw [heq]
  exact card_image_threshold_le (fun i => r i * 2 ^ s) Ω

/-- **`MSB` Prefix Equality Check Theorem (`msb_prefix_eq_patterns_le`):**
For ANY shift `s` (e.g., `s = 256 - b` for top-`b`-bit prefixes) and ANY `k` prefix targets
`r : Fin k → ℕ`, the `k` equality checks `fun i => decide (x / 2^s = r i)` realize:
1. At most **`k + 1`** distinct Boolean patterns over ANY finite set `Ω : Finset ℕ`, AND
2. When every `x ∈ Ω` satisfies `x < 2 ^ (b + s)`, at most **`2 ^ b`** distinct patterns! -/
theorem msb_prefix_eq_patterns_le {k : ℕ} (s : ℕ) (r : Fin k → ℕ) (Ω : Finset ℕ) :
    (Ω.image fun x => fun i : Fin k => decide (x / 2 ^ s = r i)).card ≤ k + 1 ∧
    (∀ b : ℕ, (∀ x ∈ Ω, x < 2 ^ (b + s)) →
      (Ω.image fun x => fun i : Fin k => decide (x / 2 ^ s = r i)).card ≤ 2 ^ b) := by
  classical
  let f : ℕ → (Fin k → Bool) := fun x i => decide (x / 2 ^ s = r i)
  constructor
  · let g : Option (Fin k) → (Fin k → Bool)
      | none => fun _ => false
      | some j => fun i => decide (r j = r i)
    have hsub : Ω.image f ⊆ (Finset.univ : Finset (Option (Fin k))).image g := by
      intro sig hsig
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hsig
      by_cases hex : ∃ j : Fin k, x / 2 ^ s = r j
      · rcases hex with ⟨j, hj⟩
        refine Finset.mem_image.mpr ⟨some j, Finset.mem_univ _, ?_⟩
        funext i; simp [f, g, hj]
      · push Not at hex
        refine Finset.mem_image.mpr ⟨none, Finset.mem_univ _, ?_⟩
        funext i; simp [f, g, hex i]
    calc (Ω.image f).card
        ≤ ((Finset.univ : Finset (Option (Fin k))).image g).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Option (Fin k))).card := Finset.card_image_le
      _ = k + 1 := by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  · intro b hlt
    let h : ℕ → (Fin k → Bool) := fun q i => decide (q = r i)
    have hsub : Ω.image f ⊆ (Finset.range (2 ^ b)).image h := by
      intro sig hsig
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hsig
      refine Finset.mem_image.mpr ⟨x / 2 ^ s, ?_, rfl⟩
      rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact hlt x hx
    calc (Ω.image f).card
        ≤ ((Finset.range (2 ^ b)).image h).card := Finset.card_le_card hsub
      _ ≤ (Finset.range (2 ^ b)).card := Finset.card_image_le
      _ = 2 ^ b := Finset.card_range (2 ^ b)

/-- `k` arbitrary (even overlapping!) `MSB` interval/range checks
`lo_i ≤ x / 2^s ∧ x / 2^s < hi_i` factor through `2 * k` 1D threshold cuts, hence realize at most
**`2 * k + 1`** distinct Boolean patterns! -/
theorem msb_range_check_patterns_le {k : ℕ} (s : ℕ) (lo hi : Fin k → ℕ) (Ω : Finset ℕ) :
    (Ω.image fun x => fun i : Fin k => decide (lo i ≤ x / 2 ^ s ∧ x / 2 ^ s < hi i)).card ≤
      2 * k + 1 := by
  classical
  let c : Fin (2 * k) → ℕ := fun idx =>
    if h : idx.val < k then lo ⟨idx.val, h⟩ * 2 ^ s
    else hi ⟨idx.val - k, by omega⟩ * 2 ^ s
  let proj : (Fin (2 * k) → Bool) → (Fin k → Bool) := fun b i =>
    !(b ⟨i.val, by omega⟩) && b ⟨k + i.val, by omega⟩
  have hcomp : ∀ x : ℕ,
      (fun i : Fin k => decide (lo i ≤ x / 2 ^ s ∧ x / 2 ^ s < hi i)) =
      proj (thresholdSig c x) := by
    intro x
    funext i
    have hlo : thresholdSig c x ⟨i.val, by omega⟩ = decide (x / 2 ^ s < lo i) := by
      simp [thresholdSig, c, i.isLt, msb_prefix_lt_eq_threshold]
    have hhi : thresholdSig c x ⟨k + i.val, by omega⟩ = decide (x / 2 ^ s < hi i) := by
      have hnot : ¬ (k + i.val < k) := by omega
      have hsub : k + i.val - k = i.val := by omega
      simp [thresholdSig, c, hnot, hsub, msb_prefix_lt_eq_threshold]
    dsimp only [proj]
    rw [hlo, hhi]
    by_cases h1 : lo i ≤ x / 2 ^ s <;> by_cases h2 : x / 2 ^ s < hi i
    · have h1' : ¬ (x / 2 ^ s < lo i) := by omega
      simp [h1, h2, h1']
    · have h1' : ¬ (x / 2 ^ s < lo i) := by omega
      simp [h1, h2, h1']
    · have h1' : x / 2 ^ s < lo i := by omega
      simp [h1, h2, h1']
    · have h1' : x / 2 ^ s < lo i := by omega
      simp [h1, h2, h1']
  have hsub : (Ω.image fun x => fun i : Fin k => decide (lo i ≤ x / 2 ^ s ∧ x / 2 ^ s < hi i)) ⊆
      (Ω.image (thresholdSig c)).image proj := by
    intro sig hsig
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hsig
    exact Finset.mem_image.mpr ⟨thresholdSig c x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
      (hcomp x).symm⟩
  calc _ ≤ ((Ω.image (thresholdSig c)).image proj).card := Finset.card_le_card hsub
    _ ≤ (Ω.image (thresholdSig c)).card := Finset.card_image_le
    _ ≤ 2 * k + 1 := card_image_threshold_le c Ω

/-- Top-`b`-bit `MSB` prefix equality circuit (`x.val / 2^(256 - b) = r_i`) on `secp256k1`
survives up to **`k = 2 ^ 124`** prefix checks (`21 ≤ D`) and **`k = 2 ^ 60`** (`2 ^ 132 < D`)! -/
theorem secp256k1_msb_prefix_eq_floor {k : ℕ} (b : ℕ) (r : Fin k → ℕ)
    (num den : (Fin k → Bool) → MvPolynomial (Fin 2) (ZMod Secp256k1.p))
    (D : ℕ) (hdeg : ∀ sig : Fin k → Bool, max (num sig).totalDegree (den sig).totalDegree ≤ D)
    (hmatch : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      let sig := fun i : Fin k => decide ((AlgebraicFloor.ptX m).val / 2 ^ (256 - b) = r i)
      MvPolynomial.eval ![AlgebraicFloor.ptX m, AlgebraicFloor.ptY m] (den sig) ≠ 0 ∧
      MvPolynomial.eval ![AlgebraicFloor.ptX m, AlgebraicFloor.ptY m] (num sig) /
        MvPolynomial.eval ![AlgebraicFloor.ptX m, AlgebraicFloor.ptY m] (den sig) =
        (m : ZMod Secp256k1.p)) :
    Secp256k1.n - 1 ≤ 2 * (k + 1) ^ 2 * (6 * D + 2) + (k + 1) ∧
    (k + 1 ≤ 2 ^ 125 → 2 ^ 252 < (k + 1) ^ 2 * D) := by
  let sig : ℕ → (Fin k → Bool) := fun m i =>
    decide ((AlgebraicFloor.ptX m).val / 2 ^ (256 - b) = r i)
  have hR : ((Finset.Icc 1 (Secp256k1.n - 1)).image sig).card ≤ k + 1 := by
    have hcomp : (Finset.Icc 1 (Secp256k1.n - 1)).image sig =
        ((Finset.Icc 1 (Secp256k1.n - 1)).image fun m => (AlgebraicFloor.ptX m).val).image
          (fun x i => decide (x / 2 ^ (256 - b) = r i)) := by
      ext s; simp [sig]
    rw [hcomp]
    exact (msb_prefix_eq_patterns_le (256 - b) r _).1
  have hb := (j0_full_region_bound_sharp (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
    (G := Secp256k1.G) (by decide) secp256k1_b7_ne_zero Secp256k1.n_prime (by decide)
    secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide)
    sig (k + 1) D hR num den (fun s _ => hdeg s)
    (fun m hm1 hmn => by
      rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
      unfold J0RatMatchesAt
      rw [hx, hy]
      exact hmatch m hm1 hmn)).2 (by decide)
  exact ⟨hb, fun hk => secp256k1_deg_floor_of_full_region_bound hk hb⟩

/-- The `k`-bit `LSB` / bit-extraction signature `fun j : Fin k => x.testBit j.val`. -/
def lsbSig (k : ℕ) (x : ℕ) : Fin k → Bool :=
  fun j => x.testBit j.val

/-- Explicit inverse mapping any `k`-bit signature `b : Fin k → Bool` to its integer in
`{0, ..., 2^k - 1}`. -/
def lsbWitness (k : ℕ) (b : Fin k → Bool) : ℕ :=
  ∑ j : Fin k, if b j then 2 ^ j.val else 0

theorem lsbWitness_lt (k : ℕ) (b : Fin k → Bool) : lsbWitness k b < 2 ^ k := by
  induction k with
  | zero => simp [lsbWitness]
  | succ k ih =>
    unfold lsbWitness
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun j => b j.castSucc)
    dsimp only [lsbWitness] at hprev
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    cases hlast : b (Fin.last k)
    · simp only [Fin.val_castSucc, Bool.false_eq_true, ↓reduceIte, add_zero]
      omega
    · simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte]
      omega

theorem lsbWitness_testBit :
    ∀ (k : ℕ) (b : Fin k → Bool) (i : Fin k), (lsbWitness k b).testBit i.val = b i
  | 0, _, i => Fin.elim0 i
  | k + 1, b, i => by
    have hdecomp : lsbWitness (k + 1) b =
        lsbWitness k (fun j => b j.castSucc) + if b (Fin.last k) then 2 ^ k else 0 := by
      unfold lsbWitness
      rw [Fin.sum_univ_castSucc]
      simp
    have hprev_lt : lsbWitness k (fun j => b j.castSucc) < 2 ^ k := lsbWitness_lt k _
    rw [hdecomp]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last, Nat.testBit_eq_decide_div_mod_eq]
      cases hlast : b (Fin.last k)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [Nat.div_eq_of_lt hprev_lt]
        decide
      · simp only [↓reduceIte]
        have hdiv : (lsbWitness k (fun j => b j.castSucc) + 2 ^ k) / 2 ^ k = 1 := by
          rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hprev_lt]
        rw [hdiv]
        decide
    · rw [Fin.val_castSucc]
      have hj : j.val < k := j.isLt
      have hpow_dvd : 2 ^ (j.val + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
      have hdiv_mod : (lsbWitness k (fun j => b j.castSucc) +
            if b (Fin.last k) then 2 ^ k else 0) / 2 ^ j.val % 2 =
          lsbWitness k (fun j => b j.castSucc) / 2 ^ j.val % 2 := by
        cases b (Fin.last k)
        · simp
        · simp only [↓reduceIte]
          have h2k : 2 ^ k = 2 ^ j.val * (2 * 2 ^ (k - j.val - 1)) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          rw [h2k, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_mod, ← Nat.testBit_eq_decide_div_mod_eq]
      exact lsbWitness_testBit k (fun j => b j.castSucc) j

/-- **Concrete `LSB` / Bit-Extraction Full `2^k` Shattering Theorem (`lsb_testBit_shatters_two_pow_k`):**
For EVERY `k : ℕ`, the `k` low-order bit-extraction cuts `(x.testBit 0, ..., x.testBit (k - 1))`
realize **ALL `2 ^ k`** distinct Boolean sign patterns on `Finset.range (2 ^ k) = {0, ..., 2^k - 1}`! -/
theorem lsb_testBit_shatters_two_pow_k (k : ℕ) :
    ((Finset.range (2 ^ k)).image (lsbSig k)).card = 2 ^ k := by
  have heq : (Finset.range (2 ^ k)).image (lsbSig k) = Finset.univ := by
    ext b
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
    refine ⟨lsbWitness k b, lsbWitness_lt k b, ?_⟩
    funext i
    exact lsbWitness_testBit k b i
  rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **`ZMod p` Field-Element `LSB` Shattering (`zmod_lsb_testBit_shatters_two_pow_k`):**
Whenever `2 ^ k ≤ p` (including EVERY `k ≤ 255` on Bitcoin's `Secp256k1.p`!), the `k` bit-extraction
cuts `fun j => x.val.testBit j.val` realize ALL **`2 ^ k`** distinct Boolean patterns on `ZMod p`! -/
theorem zmod_lsb_testBit_shatters_two_pow_k {p k : ℕ} [NeZero p] (hkp : 2 ^ k ≤ p) :
    ((Finset.univ : Finset (ZMod p)).image fun x => lsbSig k x.val).card = 2 ^ k := by
  have heq : ((Finset.univ : Finset (ZMod p)).image fun x => lsbSig k x.val) = Finset.univ := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    refine ⟨((lsbWitness k b : ℕ) : ZMod p), ?_⟩
    have hlt : lsbWitness k b < p := lt_of_lt_of_le (lsbWitness_lt k b) hkp
    rw [ZMod.val_natCast_of_lt hlt]
    funext i
    exact lsbWitness_testBit k b i
  rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Exact `MSB` vs. `LSB` Geometric Knife-Edge Dichotomy (`msb_vs_lsb_geometric_knife_edge`):**
Mathematically pinpoints WHY `bit_i(x)` hits Wave 19's `k = 125` wall while `MSB` prefix checks,
1D threshold cuts, 2D LTFs, and algebraic zero-tests blow straight past it:
1. **`MSB` / 1D Intervals:** ANY `k` `MSB` prefix checks (`x / 2^s < r_i` or `x / 2^s = r_i`)
   realize **at most `k + 1`** regions on ANY finite set `Ω : Finset ℕ`, so `secp256k1` survives
   all the way up to `k = 2 ^ 124` (`21 ≤ D`)!
2. **`LSB` / Bit-Extraction:** `k` `LSB` cuts (`x.testBit j`) realize **ALL `2 ^ k`** distinct
   sign patterns on `{0, ..., 2^k - 1}` AND on `ZMod Secp256k1.p` for every `k ≤ 255`!
3. **Concrete Separation at `k = 126`:** `126` `MSB` / threshold cuts create at most **`127`**
   regions (`secp256k1` still forces `D > 2^238`), whereas `126` `LSB` cuts shatter `ZMod p` into
   **`2 ^ 126`** patterns (`> 2 ^ 125`, immediately crossing Wave 19's `k = 125` pigeonhole wall)! -/
theorem msb_vs_lsb_geometric_knife_edge :
    (∀ (k s : ℕ) (r : Fin k → ℕ) (Ω : Finset ℕ),
      (Ω.image fun x => fun i : Fin k => decide (x / 2 ^ s < r i)).card ≤ k + 1 ∧
      (Ω.image fun x => fun i : Fin k => decide (x / 2 ^ s = r i)).card ≤ k + 1) ∧
    (∀ k : ℕ, ((Finset.range (2 ^ k)).image (lsbSig k)).card = 2 ^ k) ∧
    (∀ k : ℕ, k ≤ 255 →
      ((Finset.univ : Finset (ZMod Secp256k1.p)).image fun x => lsbSig k x.val).card = 2 ^ k) ∧
    (((Finset.univ : Finset (ZMod Secp256k1.p)).image fun x => lsbSig 126 x.val).card = 2 ^ 126 ∧
      126 + 1 < 2 ^ 126 ∧ 2 ^ 125 < 2 ^ 126) := by
  refine ⟨fun k s r Ω => ⟨msb_prefix_lt_patterns_le s r Ω, (msb_prefix_eq_patterns_le s r Ω).1⟩,
    lsb_testBit_shatters_two_pow_k,
    fun k hk => zmod_lsb_testBit_shatters_two_pow_k
      (le_trans (Nat.pow_le_pow_right (by decide) hk) (by decide : 2 ^ 255 ≤ Secp256k1.p)),
    ⟨zmod_lsb_testBit_shatters_two_pow_k (by decide : 2 ^ 126 ≤ Secp256k1.p),
      by decide, by decide⟩⟩

/-! ### 5B. Passing Paul's Loophole Test (Anomalous `n = p` & Smooth `#E = 6`) -/

/-- Embed any `HybridAlgBoolCircuit p k_genie` directly into `UnifiedStructuredCircuit p 0 0 k_genie`
(`k_eq = 0`, `k_1d = 0`, `k_2d = 0`, `k_genie` genie cuts, identical `maxDeg` and semantics). -/
noncomputable def unifiedOfHybrid {p k_genie : ℕ} (H : HybridAlgBoolCircuit p k_genie) :
    UnifiedStructuredCircuit p 0 0 k_genie :=
  .leaf {
    useY1D := false
    thresh1D := Fin.elim0
    ltfA := Fin.elim0
    ltfB := Fin.elim0
    ltfC := Fin.elim0
    genieCuts := H.cuts
    num := fun s => H.num s.2.2
    den := fun s => H.den s.2.2
  }

theorem unifiedOfHybrid_testDepth {p k_genie : ℕ} (H : HybridAlgBoolCircuit p k_genie) :
    (unifiedOfHybrid H).testDepth = 0 := rfl

theorem unifiedOfHybrid_maxDeg {p k_genie : ℕ} (H : HybridAlgBoolCircuit p k_genie) :
    (unifiedOfHybrid H).maxDeg = H.maxDeg := by
  unfold unifiedOfHybrid UnifiedStructuredCircuit.maxDeg MixedGeomGenieLeaf.maxDeg
    HybridAlgBoolCircuit.maxDeg
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro s _
    exact Finset.le_sup (f := fun b => max (H.num b).totalDegree (H.den b).totalDegree)
      (Finset.mem_univ s.2.2)
  · rw [Finset.sup_le_iff]
    intro b _
    exact Finset.le_sup (f := fun s : (Fin 0 → Bool) × (Fin 0 → Bool) × (Fin k_genie → Bool) =>
      max (H.num s.2.2).totalDegree (H.den s.2.2).totalDegree)
      (Finset.mem_univ (Fin.elim0, Fin.elim0, b))

theorem unifiedOfHybrid_evalOpt {p k_genie : ℕ} [Fact p.Prime] (H : HybridAlgBoolCircuit p k_genie)
    (x y : ZMod p) :
    (unifiedOfHybrid H).evalOpt x y = H.evalOpt x y := rfl

/-- Purely structured **zero-genie** (`k_genie = 0`) 1D threshold circuit solving smooth `#E = 6`
(`WeakCurveEdge.smoothCurve5`, `y² = x³ + 7` over `𝔽_5`) on raw affine `(x, y)` with `k_1d = 4`
threshold cuts on `y.val < 1, 2, 3, 4` and **`maxDeg = 0`**! -/
noncomputable def smoothCurve5Pure1DCircuit : Threshold1DCircuit 5 4 where
  useY := true
  thresholds := ![1, 2, 3, 4]
  num := fun b =>
    if b ⟨0, by decide⟩ then MvPolynomial.C (3 : ZMod 5)
    else if b ⟨1, by decide⟩ then MvPolynomial.C (1 : ZMod 5)
    else if b ⟨2, by decide⟩ then MvPolynomial.C (4 : ZMod 5)
    else if b ⟨3, by decide⟩ then MvPolynomial.C (2 : ZMod 5)
    else MvPolynomial.C (5 : ZMod 5)
  den := fun _ => 1

theorem smoothCurve5Pure1DCircuit_maxDeg : smoothCurve5Pure1DCircuit.maxDeg = 0 := by
  apply Nat.le_zero.mp
  unfold Threshold1DCircuit.maxDeg
  rw [Finset.sup_le_iff]
  intro b _
  dsimp only [smoothCurve5Pure1DCircuit]
  split_ifs <;> simp

private theorem smooth5_crt_eval_eq (x y : ZMod 5) (b0 b1 b2 : Bool)
    (h0 : smoothCurve5CRTCircuit.signature x y ⟨0, by decide⟩ = b0)
    (h1 : smoothCurve5CRTCircuit.signature x y ⟨1, by decide⟩ = b1)
    (h2 : smoothCurve5CRTCircuit.signature x y ⟨2, by decide⟩ = b2) :
    smoothCurve5CRTCircuit.evalOpt x y =
      some (((ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm
        (if b0 then (1 : ZMod 2) else 0,
         if b1 then (1 : ZMod 3) else if b2 then 2 else 0)).val : ZMod 5) := by
  rw [HybridAlgBoolCircuit.evalOpt_eq_some_iff]
  refine ⟨by simp [smoothCurve5CRTCircuit], ?_⟩
  change MvPolynomial.eval ![x, y]
      (MvPolynomial.C (((ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm
        (if smoothCurve5CRTCircuit.signature x y ⟨0, by decide⟩ then (1 : ZMod 2) else 0,
         if smoothCurve5CRTCircuit.signature x y ⟨1, by decide⟩ then (1 : ZMod 3)
         else if smoothCurve5CRTCircuit.signature x y ⟨2, by decide⟩ then 2 else 0)).val : ZMod 5)) /
      MvPolynomial.eval ![x, y] 1 = _
  rw [map_one, div_one, MvPolynomial.eval_C, h0, h1, h2]

private theorem smooth5_pure1d_eval_eq (x y : ZMod 5) (b0 b1 b2 b3 : Bool)
    (h0 : smoothCurve5Pure1DCircuit.signature x y ⟨0, by decide⟩ = b0)
    (h1 : smoothCurve5Pure1DCircuit.signature x y ⟨1, by decide⟩ = b1)
    (h2 : smoothCurve5Pure1DCircuit.signature x y ⟨2, by decide⟩ = b2)
    (h3 : smoothCurve5Pure1DCircuit.signature x y ⟨3, by decide⟩ = b3) :
    smoothCurve5Pure1DCircuit.evalOpt x y =
      some (if b0 then (3 : ZMod 5)
        else if b1 then 1
        else if b2 then 4
        else if b3 then 2
        else 5) := by
  rw [Threshold1DCircuit.evalOpt_eq_some_iff]
  refine ⟨by simp [smoothCurve5Pure1DCircuit], ?_⟩
  change MvPolynomial.eval ![x, y]
      (if smoothCurve5Pure1DCircuit.signature x y ⟨0, by decide⟩ then MvPolynomial.C (3 : ZMod 5)
        else if smoothCurve5Pure1DCircuit.signature x y ⟨1, by decide⟩ then MvPolynomial.C 1
        else if smoothCurve5Pure1DCircuit.signature x y ⟨2, by decide⟩ then MvPolynomial.C 4
        else if smoothCurve5Pure1DCircuit.signature x y ⟨3, by decide⟩ then MvPolynomial.C 2
        else MvPolynomial.C 5) / MvPolynomial.eval ![x, y] 1 = _
  rw [h0, h1, h2, h3]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp

/-- **Paul's Loophole Test for the Unified Structured-Cut Bridge (`structured_bridge_paul_loophole_test`):**
Verifies that our unified structured-cut model cleanly collapses whenever prime-order non-anomalousness
(`n ≠ p`, `Nat.Prime n`) is dropped:
1. **Anomalous `n = p` Collapse (`k_eq = k_1d = k_2d = k_genie = 0`, `maxDeg = 1`):**
   Via `AlgebraicBooleanBridgeFloor.anomalous_zero_cut_degree_one_collapse` (transparently acting
   on the post-isomorphism coordinate `φ(P)` / `smartExtract(P̃)`!), `unifiedOfHybrid` collapses
   with **ZERO cuts of any type** and **`maxDeg = 1`** on universal `(ZMod p, +)`, Smart's
   non-split `ℤ/p²ℤ` lift `oneClockNonSplitExt hp`, and concrete anomalous `WeakCurveEdge.anomCurve5`
   (`#E(𝔽_5) = 5 = p`)!
2. **Smooth-Order `#E = 6` Collapse (`WeakCurveEdge.smoothCurve5`, raw affine `(x, y)`):**
   * `unifiedOfHybrid smoothCurve5CRTCircuit : UnifiedStructuredCircuit 5 0 0 3` solves exact ECDLP
     on raw affine `(x, y)` with `k = 3` cuts and `maxDeg = 0`!
   * `smoothCurve5Pure1DCircuit : Threshold1DCircuit 5 4` solves exact ECDLP on raw affine `(x, y)`
     with **ZERO genie cuts**, only `4` pure 1D threshold cuts (`y.val < 1, 2, 3, 4`), and `maxDeg = 0`! -/
theorem structured_bridge_paul_loophole_test :
    -- (1) Anomalous n = p collapse: 0 cuts (eq=0, 1d=0, 2d=0, genie=0), maxDeg = 1 (post-iso coord)
    ((∀ {p : ℕ} [hp : Fact p.Prime],
        let C := unifiedOfHybrid (smartTwoInputDivCircuit p);
        let ext := PadicTwoClockFloor.oneClockNonSplitExt hp.out;
        ¬ ext.Splits ∧ C.testDepth = 0 ∧ C.maxDeg = 1 ∧
        ∀ (gLift : ZMod (p ^ 2)), ext.π gLift ≠ 0 →
          ∀ (k : ZMod p) (pLift : ZMod (p ^ 2)),
            ext.π pLift = k • ext.π gLift →
              C.evalOpt (PadicTwoClockFloor.smartExtract ext pLift)
                (PadicTwoClockFloor.smartExtract ext gLift) = some k) ∧
      (let C5 := unifiedOfHybrid
          (anomalousDivCircuit 5 (WeakCurveEdge.anomCurve5Iso WeakCurveEdge.anomG5));
        WeakCurveEdge.anomCurve5.Δ ≠ 0 ∧
        Fintype.card WeakCurveEdge.anomCurve5.toAffine.Point = 5 ∧
        C5.testDepth = 0 ∧ C5.maxDeg = 1 ∧
        ∀ (x : ℕ) (y : ZMod 5),
          C5.evalOpt (WeakCurveEdge.anomCurve5Iso (x • WeakCurveEdge.anomG5)) y =
            some (x : ZMod 5))) ∧
    -- (2) Smooth #E = 6 collapse on raw affine (x, y): k = 3 CRT cuts (deg 0) AND pure 1D (deg 0)
    ((let C6 := unifiedOfHybrid smoothCurve5CRTCircuit;
        Fintype.card WeakCurveEdge.smoothCurve5.toAffine.Point = 2 * 3 ∧
        C6.testDepth = 0 ∧ C6.maxDeg = 0 ∧
        ∀ m : ℕ, 1 ≤ m → m < 6 →
          ∃ (x y : ZMod 5) (hns : WeakCurveEdge.smoothCurve5.toAffine.Nonsingular x y),
            m • WeakCurveEdge.smoothG5 = .some x y hns ∧
            C6.evalOpt x y = some (m : ZMod 5)) ∧
      (smoothCurve5Pure1DCircuit.maxDeg = 0 ∧
        ∀ m : ℕ, 1 ≤ m → m < 6 →
          ∃ (x y : ZMod 5) (hns : WeakCurveEdge.smoothCurve5.toAffine.Nonsingular x y),
            m • WeakCurveEdge.smoothG5 = .some x y hns ∧
            smoothCurve5Pure1DCircuit.evalOpt x y = some (m : ZMod 5))) := by
  rcases anomalous_zero_cut_degree_one_collapse with
    ⟨_, _, hsmart, ⟨hΔ, hcard, _, hdeg5, _, heval5⟩⟩
  rcases smooth_order_few_cuts_contrast with ⟨_, hscard, _, _, hsdeg, hseval⟩
  refine ⟨⟨fun {p} hp => ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h3 := @hsmart p hp
    refine ⟨h3.1, unifiedOfHybrid_testDepth _, by rw [unifiedOfHybrid_maxDeg, h3.2.1], ?_⟩
    intro gLift hG k pLift hP
    rw [unifiedOfHybrid_evalOpt]
    exact (h3.2.2.2 gLift hG k pLift hP).1
  · refine ⟨hΔ, hcard, unifiedOfHybrid_testDepth _, by rw [unifiedOfHybrid_maxDeg, hdeg5], ?_⟩
    intro x y
    rw [unifiedOfHybrid_evalOpt]
    exact (heval5 x y).1
  · refine ⟨hscard, unifiedOfHybrid_testDepth _, by rw [unifiedOfHybrid_maxDeg, hsdeg], ?_⟩
    intro m hm1 hm6
    obtain ⟨x, y, hns, hpt, hev⟩ := hseval m hm1 hm6
    exact ⟨x, y, hns, hpt, by rw [unifiedOfHybrid_evalOpt]; exact hev⟩
  · refine ⟨smoothCurve5Pure1DCircuit_maxDeg, ?_⟩
    intro m hm1 hm6
    obtain ⟨x, y, hns, hpt, hev⟩ := hseval m hm1 hm6
    refine ⟨x, y, hns, hpt, ?_⟩
    have hcurve : y ^ 2 = x ^ 3 + 7 := (WeakCurveEdge.smoothCurve5_equation_iff x y).mp hns.1
    have hall : ∀ (x' y' : ZMod 5), y' ^ 2 = x' ^ 3 + 7 →
        (x' = 4 ∧ y' = 1) ∨ (x' = 3 ∧ y' = 3) ∨ (x' = 2 ∧ y' = 0) ∨
        (x' = 3 ∧ y' = 2) ∨ (x' = 4 ∧ y' = 4) := by decide
    have hxy := hall x y hcurve
    have hcheck : ∀ (x₀ y₀ : ZMod 5) (m₀ : ℕ),
        x = x₀ → y = y₀ → smoothCurve5CRTCircuit.evalOpt x₀ y₀ = some (m : ZMod 5) →
        smoothCurve5CRTCircuit.evalOpt x₀ y₀ = some (m₀ : ZMod 5) →
        smoothCurve5Pure1DCircuit.evalOpt x₀ y₀ = some (m₀ : ZMod 5) →
        smoothCurve5Pure1DCircuit.evalOpt x y = some (m : ZMod 5) := by
      intro x₀ y₀ m₀ hx hy hm_eq hm₀_eq hpure
      subst hx; subst hy
      have hcast : (m₀ : ZMod 5) = (m : ZMod 5) := Option.some.inj (hm₀_eq.symm.trans hm_eq)
      rwa [← hcast]
    have hcrt_symm : ∀ (a : ZMod 2) (b : ZMod 3) (k : ℕ),
        (k : ZMod 2) = a → (k : ZMod 3) = b →
        (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm (a, b) = (k : ZMod (2 * 3)) := by
      intro a b k ha hb
      rw [RingEquiv.symm_apply_eq, map_natCast]
      apply Prod.ext
      · simpa using ha.symm
      · simpa using hb.symm
    have hcrt_vals :
        smoothCurve5CRTCircuit.evalOpt 4 1 = some (1 : ZMod 5) ∧
        smoothCurve5CRTCircuit.evalOpt 3 3 = some (2 : ZMod 5) ∧
        smoothCurve5CRTCircuit.evalOpt 2 0 = some (3 : ZMod 5) ∧
        smoothCurve5CRTCircuit.evalOpt 3 2 = some (4 : ZMod 5) ∧
        smoothCurve5CRTCircuit.evalOpt 4 4 = some (5 : ZMod 5) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [smooth5_crt_eval_eq 4 1 true true false (by decide) (by decide) (by decide)]
        simp only [↓reduceIte]; rw [hcrt_symm 1 1 1 (by decide) (by decide)]; decide
      · rw [smooth5_crt_eval_eq 3 3 false false true (by decide) (by decide) (by decide)]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hcrt_symm 0 2 2 (by decide) (by decide)]; decide
      · rw [smooth5_crt_eval_eq 2 0 true false false (by decide) (by decide) (by decide)]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hcrt_symm 1 0 3 (by decide) (by decide)]; decide
      · rw [smooth5_crt_eval_eq 3 2 false true false (by decide) (by decide) (by decide)]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hcrt_symm 0 1 4 (by decide) (by decide)]; decide
      · rw [smooth5_crt_eval_eq 4 4 true false true (by decide) (by decide) (by decide)]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hcrt_symm 1 2 5 (by decide) (by decide)]; decide
    have hpure_vals :
        smoothCurve5Pure1DCircuit.evalOpt 4 1 = some (1 : ZMod 5) ∧
        smoothCurve5Pure1DCircuit.evalOpt 3 3 = some (2 : ZMod 5) ∧
        smoothCurve5Pure1DCircuit.evalOpt 2 0 = some (3 : ZMod 5) ∧
        smoothCurve5Pure1DCircuit.evalOpt 3 2 = some (4 : ZMod 5) ∧
        smoothCurve5Pure1DCircuit.evalOpt 4 4 = some (5 : ZMod 5) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [smooth5_pure1d_eval_eq 4 1 false true true true (by decide) (by decide) (by decide) (by decide)]; rfl
      · rw [smooth5_pure1d_eval_eq 3 3 false false false true (by decide) (by decide) (by decide) (by decide)]; rfl
      · rw [smooth5_pure1d_eval_eq 2 0 true true true true (by decide) (by decide) (by decide) (by decide)]; rfl
      · rw [smooth5_pure1d_eval_eq 3 2 false false true true (by decide) (by decide) (by decide) (by decide)]; rfl
      · rw [smooth5_pure1d_eval_eq 4 4 false false false false (by decide) (by decide) (by decide) (by decide)]; rfl
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcheck 4 1 1 rfl rfl hev hcrt_vals.1 hpure_vals.1
    · exact hcheck 3 3 2 rfl rfl hev hcrt_vals.2.1 hpure_vals.2.1
    · exact hcheck 2 0 3 rfl rfl hev hcrt_vals.2.2.1 hpure_vals.2.2.1
    · exact hcheck 3 2 4 rfl rfl hev hcrt_vals.2.2.2.1 hpure_vals.2.2.2.1
    · exact hcheck 4 4 5 rfl rfl hev hcrt_vals.2.2.2.2 hpure_vals.2.2.2.2

/-! ### 5C. Wave 20 Moonshot Lane 1B Capstone Master Theorem -/

/-- **Wave 20 Moonshot Lane 1B Master Theorem — Smashing the `k = 125` Wall with Structured Silicon
Scissor Cuts (`structured_scissor_bridge_master_theorem`):**
Unites all four mathematical pillars into a single kernel-verified capstone:
1. **Pillar 1 (Adaptive Algebraic Zero-Tests):**
   * `secp256k1` survives `k = 2^{120}` tests of degree `d_test ≤ 2^{120}` with `2^{252} < D`
     (`> 2^{250}`) and `253 ≤ depth` (`≥ 251`);
   * all five `secp384k1` candidates survive `k = 2^{180}` tests (`d_test ≤ 2^{180}`) with
     `2^{380} < D` (`> 2^{378}`) and `381 ≤ depth` (`≥ 379`).
2. **Pillar 2 (1D Interval / Threshold Scissors):**
   * `secp256k1` forces `2^{252} < (k + 1)^2 * D` for all `k + 1 ≤ 2^{125}`, with milestones at
     `k = 1,000,000` (`D > 2^{212}`, `depth ≥ 213`), `k = 2^{60}` (`D > 2^{132} > 2^{131}`,
     `depth ≥ 133 ≥ 132`), and `k = 2^{124}` (`21 ≤ D`, `5 ≤ depth`);
   * all five `secp384k1` candidates survive `k = 2^{188}` (`21 ≤ D`).
3. **Pillar 3 (Buck–Zaslavsky Hyperplane Arrangement, 2D LTFs & Veronese Polynomial Thresholds):**
   * General `d`-D hyperplane arrangement bound `R(k, d) ≤ ∑_{j=0}^d C(k, j)`;
   * `secp256k1` 2D LTFs survive `k = 2^{30}` (`D > 2^{134} > 2^{132}`, `depth ≥ 135 ≥ 133`) and
     `k = 2^{61}` (`1365 ≤ D`, `11 ≤ depth`), `secp384k1` survives `k = 2^{93}` (`1365 ≤ D`);
   * Veronese degree-`δ` polynomial-threshold cuts survive `k ≤ 2^{124 / d}` (`secp256k1`) and
     `k ≤ 2^{188 / d}` (`secp384k1`).
4. **Pillar 4 (Unified Mixed Bridge, `MSB` vs. `LSB` Knife-Edge & Paul's Loophole Test):**
   * Simultaneous 4-family showcase (`2^{100}` zero-tests + `2^{20}` 1D + `2^{15}` 2D + `40` genie
     cuts → `2^{73} < D`);
   * `MSB` prefix checks (`≤ k + 1`) vs. `LSB` `testBit` shattering (`= 2^k` on `0 .. 2^k - 1` and
     `ZMod Secp256k1.p` through `k = 255`);
   * Paul's Loophole Test passed on anomalous `n = p` (`k = 0`, `deg = 1`) and smooth `#E = 6`
     (`k = 3` CRT and pure-1D `k = 4`, `deg = 0`). -/
theorem structured_scissor_bridge_master_theorem :
    -- Pillar 1: k = 2^120 (secp256k1) & k = 2^180 (secp384k1) algebraic zero-test cuts
    ((∀ T : AlgZeroTestTree Secp256k1.p, T.testDepth ≤ 2 ^ 120 → T.maxTestDeg ≤ 2 ^ 120 →
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          T.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        2 ^ 252 < T.maxLeafDeg ∧ 2 ^ 250 < T.maxLeafDeg) ∧
      (∀ T : AlgZeroTestExprTree Secp256k1.p, T.testDepth ≤ 2 ^ 120 → T.maxTestDeg ≤ 2 ^ 120 →
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          T.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        253 ≤ T.maxLeafDepth ∧ 251 ≤ T.maxLeafDepth) ∧
      (∀ (c : Secp384k1CurveFloor.J0CurveParams)
          (_hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
          [Fact c.p.Prime] (_hn : Nat.Prime c.n)
          (G : c.curve.toAffine.Point) (_hG_ne : G ≠ 0) (_hG_ord : c.n • G = 0)
          (T : AlgZeroTestTree c.p), T.testDepth ≤ 2 ^ 180 → T.maxTestDeg ≤ 2 ^ 180 →
          (∀ m, 1 ≤ m → m < c.n →
            T.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
              some (m : ZMod c.p)) →
          2 ^ 380 < T.maxLeafDeg ∧ 2 ^ 378 < T.maxLeafDeg)) ∧
    -- Pillar 2: 1D threshold cuts (k = 10^6, 2^60, 2^124 on secp256k1; k = 2^188 on secp384k1)
    ((∀ H : Threshold1DCircuit Secp256k1.p 1_000_000,
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        2 ^ 212 < H.maxDeg) ∧
      (∀ H : Threshold1DCircuit Secp256k1.p (2 ^ 60),
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        2 ^ 132 < H.maxDeg ∧ 2 ^ 131 < H.maxDeg) ∧
      (∀ H : Threshold1DCircuit Secp256k1.p (2 ^ 124),
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        21 ≤ H.maxDeg) ∧
      (∀ (c : Secp384k1CurveFloor.J0CurveParams)
          (_hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
          [Fact c.p.Prime] (_hn : Nat.Prime c.n)
          (G : c.curve.toAffine.Point) (_hG_ne : G ≠ 0) (_hG_ord : c.n • G = 0)
          (H : Threshold1DCircuit c.p (2 ^ 188)),
          (∀ m, 1 ≤ m → m < c.n →
            H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
              some (m : ZMod c.p)) →
          21 ≤ H.maxDeg)) ∧
    -- Pillar 3: Buck-Zaslavsky d-D arrangement + 2D LTF (2^30, 2^61, 2^93) + Veronese degree-δ
    ((∀ (d k : ℕ) (a : Fin k → Fin d → ℝ) (c : Fin k → ℝ),
        (realizedSignPatterns fun i (v : Fin d → ℝ) =>
          (∑ j : Fin d, a i j * v j) - c i).card ≤
          ∑ j ∈ Finset.range (d + 1), Nat.choose k j) ∧
      (∀ H : LTF2DCircuit Secp256k1.p (2 ^ 30),
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        2 ^ 134 < H.maxDeg ∧ 2 ^ 132 < H.maxDeg) ∧
      (∀ H : LTF2DCircuit Secp256k1.p (2 ^ 61),
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        1365 ≤ H.maxDeg) ∧
      (∀ (c : Secp384k1CurveFloor.J0CurveParams)
          (_hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
          [Fact c.p.Prime] (_hn : Nat.Prime c.n)
          (G : c.curve.toAffine.Point) (_hG_ne : G ≠ 0) (_hG_ord : c.n • G = 0)
          (H : LTF2DCircuit c.p (2 ^ 93)),
          (∀ m, 1 ≤ m → m < c.n →
            H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
              some (m : ZMod c.p)) →
          1365 ≤ H.maxDeg) ∧
      (∀ {δ k : ℕ}, 1 ≤ δ → k ≤ 2 ^ (124 / veroneseDim δ) →
        ∀ H : PolyThresholdCircuit Secp256k1.p δ k,
          (∀ m, 1 ≤ m → m < Secp256k1.n →
            H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
          5 ≤ H.maxDeg)) ∧
    -- Pillar 4: Unified 4-family showcase + MSB vs LSB knife-edge + Paul's loophole test
    ((∀ C : UnifiedStructuredCircuit Secp256k1.p (2 ^ 20) (2 ^ 15) 40,
        C.testDepth ≤ 2 ^ 100 → C.maxTestDeg ≤ 2 ^ 100 →
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        2 ^ 73 < C.maxDeg) ∧
      (∀ (k s : ℕ) (r : Fin k → ℕ) (Ω : Finset ℕ),
        (Ω.image fun x => fun i : Fin k => decide (x / 2 ^ s = r i)).card ≤ k + 1) ∧
      (∀ k : ℕ, ((Finset.range (2 ^ k)).image (lsbSig k)).card = 2 ^ k) ∧
      (let C5 := unifiedOfHybrid
          (anomalousDivCircuit 5 (WeakCurveEdge.anomCurve5Iso WeakCurveEdge.anomG5));
        C5.testDepth = 0 ∧ C5.maxDeg = 1 ∧
        ∀ (x : ℕ) (y : ZMod 5),
          C5.evalOpt (WeakCurveEdge.anomCurve5Iso (x • WeakCurveEdge.anomG5)) y =
            some (x : ZMod 5)) ∧
      (let C6 := unifiedOfHybrid smoothCurve5CRTCircuit;
        C6.testDepth = 0 ∧ C6.maxDeg = 0 ∧
        ∀ m : ℕ, 1 ≤ m → m < 6 →
          ∃ (x y : ZMod 5) (hns : WeakCurveEdge.smoothCurve5.toAffine.Nonsingular x y),
            m • WeakCurveEdge.smoothG5 = .some x y hns ∧
            C6.evalOpt x y = some (m : ZMod 5))) := by
  rcases secp256k1_algZeroTest_floor with ⟨hp1t, hp1e, _⟩
  rcases secp256k1_threshold1D_milestones with ⟨hp2_1m, _, hp2_60, _, hp2_124, _, _, _⟩
  rcases secp256k1_ltf2D_milestones with ⟨_, hp3_30, _, hp3_61, _, _⟩
  rcases msb_vs_lsb_geometric_knife_edge with ⟨hmsb, hlsb, _, _⟩
  rcases structured_bridge_paul_loophole_test with ⟨⟨_, ⟨_, _, hc5td, hc5deg, hc5ev⟩⟩,
    ⟨⟨_, hc6td, hc6deg, hc6ev⟩, _⟩⟩
  exact ⟨⟨hp1t, hp1e, fun c hc _ hn G hG_ne hG_ord T htd hmd hT =>
      (secp384k1_algZeroTest_floor c hc hn G hG_ne hG_ord).1 T htd hmd hT⟩,
    ⟨hp2_1m, hp2_60, hp2_124, fun c hc _ hn G hG_ne hG_ord H hH =>
      (secp384k1_threshold1D_floor c hc hn G hG_ne hG_ord).2.1 H hH⟩,
    ⟨hyperplane_arrangement_sign_patterns_le, hp3_30, hp3_61,
      fun c hc _ hn G hG_ne hG_ord H hH =>
        (secp384k1_ltf2D_floor c hc hn G hG_ne hG_ord).2.1 H hH,
      fun hδ hk H hH => (secp256k1_polyThreshold_floor hδ hk H hH).2.2⟩,
    ⟨secp256k1_unified_showcase_milestone, fun k s r Ω => (hmsb k s r Ω).2, hlsb,
      ⟨hc5td, hc5deg, hc5ev⟩, ⟨hc6td, hc6deg, hc6ev⟩⟩⟩

end Pillar4KnifeEdgeAndLoophole

end RhoFloor.StructuredScissorBridgeFloor
