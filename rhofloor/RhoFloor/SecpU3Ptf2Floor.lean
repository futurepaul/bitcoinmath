module

public import Mathlib
public import RhoFloor.BezoutSchatten4LsbFloor
public import RhoFloor.TC0FunnelFloor

/-!
# Semaev–Bézout 8-Point `U³` Fibers, 3-Way Box Norm, Discrete Ramp Smoothing, and `MAJ ∘ PTF₂` / 3-Party NOF Floors (`secp256k1`, `secp384k1`, `P-521`, and Arbitrary-Real-Weight `MAJ ∘ RealPTF₂`)

This module formalizes and machine-verifies the Wave 32B `U³` / 3-party box-norm breakthrough
across general prime-order short Weierstrass curves `y² = x³ + a x + b` (unifying Bitcoin
`secp256k1`, all five 384-bit `secp384k1` candidates, NIST `P-521` with `a = -3`, and arbitrary
bit-length `N ≥ 768` curves):

1. **Section 1 — General Short Weierstrass Semaev–Bézout 8-Point Fiber (`C₈ = 32`, `C₈⁰ = 8`,
   Special `h₁ = ±h₂`: `24 / 8`):**
   Proves the universal 3-point Semaev summation identity `semaevS3 a b xA xB xQ = 0` on
   `y² = x³ + a x + b` (both chord and doubling cases, zero exceptions!), defines the cleared
   4-branch and 2-branch norm polynomials `tildePhi0`, `tildePhiQ`, `tildePhi0Eq`, `tildePhiQEq`,
   and proves their exact degrees (`8`, `32`, `8`, `24`) and leading coefficients
   (`-48 h₁² h₂² (h₁ - h₂)⁴ (h₁ + h₂)⁴`, `(h₁ - h₂)⁸ (h₁ + h₂)⁸`, `-48 h⁴`, `16 h⁴`) for ALL
   `a, b` and ALL primes `p ≥ 5` via a fast formal power-series 4-branch square-root factorization
   in `PowerSeries (ZMod p)`. Concludes the universal 8-point fiber cap `sw_eight_point_fiber_le_32`
   and `sw_eight_point_fiber_eq_le_24`.

2. **Section 2 — 3-Way Box Norm, Gowers–Cauchy–Schwarz, `‖T‖_{□³} ≤ ‖T‖_{L₄}`, Triangle Inequality,
   Discrete Ramp Convolution `w_L = a_L * b_L`, & Density-Sharpened Parseval Generator-Average:**
   Proves 3-way Gowers–Cauchy–Schwarz (both 3-cylinder and 8-function forms), the triangle
   inequality `box3Norm_add_le`, the tensor domination lemma `box3Norm_le_L4`, the exact discrete
   ramp convolution identity `w_L = a_L * b_L` with zero DC mode, `L₁(w_L) ≤ (2/π) log(n/L) + 2`,
   and `L₄⁴ < 2 L / (5 (n - 1))`, plus the density-sharpened 3-way Parseval generator-average
   theorems `sw_char3_box3_parseval_avg_le`, `sw_generator_avg_lsb_mean3_le`,
   `sw_generator_avg_lsb_box3_le`, and `sw_half_generators_box3_and_mean_le`.

3. **Section 3 — Method 2A (`PTF₂^W` Fourier Cylinder Expansion), Muroga `RealPTF₂`, Circuit &
   3-Party NOF Reductions, & Total-Extension Transfer:**
   Proves `stepL1 W ≤ (2/π) log(4 W + 1) + 3/2`, Method 2A `ptf2_weight_corr_le_logW_box3`, and
   universal total-extension transfer across 3-party deterministic NOF (`NOF3Protocol`), single
   `IntPTF2`, `MajOfIntPTF2`, `MajOfPoly2`, `SymOfAnd2`, and arbitrary-real-weight `MajOfRealPTF2`
   (wired directly into `MurogaThrThrFloor.realLTF_exists_intLTF_hadamard`).

4. **Section 4 — 4-Way Shifted Cubic Non-Squareness (`p ≥ 11`) & `j = 0` Validity-Indicator
   `‖χ_V‖_{□³}` Bounds:**
   Proves `shifted_four_cubic_prod_not_isSquare`, `j0_chiV_box3_le`, `secp256k1_chiV_box3_le`
   (`≤ 2^(-5)`), and `all_five_secp384k1_chiV_box3_le` (`≤ 2^(-8)`).

5. **Section 5 — Concrete `secp256k1`, All Five `secp384k1`, NIST `P-521`, `SW-768`/`SW-1024`,
   & Asymptotic `N ≥ 768` Exponential `MAJ ∘ RealPTF₂` Floors:**
   Proves `secp256k1_u3_ptf2_concrete_floors`, `all_five_secp384k1_u3_ptf2_concrete_floors`,
   `p521_u3_ptf2_concrete_floors`, `sw_realPTF2_concrete_768`, `sw_realPTF2_concrete_1024`, and
   `sw_realPTF2_exponential_asymptotic` (`s ≥ (1/64) · 2^(N/24) / (N³ log N)` for all `N ≥ 768`).

6. **Section 6 — Paul's `n = p` Quadratic Loophole Test (`smartQuadMix`):**
   Proves `smart_quadmix_eight_point_fiber_eq_p` (`= p`), `smart_quadmix_char_box3_eq_one` (`= 1`),
   and `smart_quadmix_in_maj_O_N2_ptf2` (`MAJ_{N(N+1)/2} ∘ PTF₂` polynomial upper bound).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 65536
set_option linter.concreteInstances false

namespace RhoFloor.SecpU3Ptf2Floor

open scoped BigOperators Polynomial
open Finset Polynomial
open RhoFloor.CircuitDefs
open RhoFloor.FormulaHittingFloor
open RhoFloor.GoldreichLevin
open RhoFloor.PTFFloor
open RhoFloor.KaneWilliamsTC0Floor
open RhoFloor.SingleKeyForsterTC0Floor
open RhoFloor.MurogaThrThrFloor
open RhoFloor.WeilCharSumEngine
open RhoFloor.Secp384k1CurveFloor
open RhoFloor.XOnlyAndLsbBridgeFloor
open RhoFloor.BezoutSchatten4LsbFloor
open RhoFloor.TC0FunnelFloor

/-! ## Section 1: General Short Weierstrass Semaev–Bézout 8-Point Fiber (`C₈ = 32`, `C₈⁰ = 8`) -/

section Section1SemaevBezout8Pt

/-- Universal 3-point Semaev summation polynomial on any short Weierstrass curve
`y² = x³ + a x + b`:
`S₃(a, b, xA, xB, xQ) = (xA*xB + xB*xQ + xQ*xA - a)² - 4*(xA*xB*xQ + b)*(xA + xB + xQ)`. -/
def semaevS3 {F : Type*} [CommRing F] (a b xA xB xQ : F) : F :=
  (xA * xB + xB * xQ + xQ * xA - a) ^ 2 - 4 * (xA * xB * xQ + b) * (xA + xB + xQ)

/-- **Universal Weierstrass Semaev Identity on `y² = x³ + a x + b` (Zero Exceptional Cases!):**
For ANY finite points `A = (xA, yA)`, `B = (xB, yB)`, `Q = (xQ, yQ)` on `swAffCurve p a b`
(`p ≥ 5` prime) satisfying `A - B = Q` (covering BOTH distinct `xA ≠ xB` chord addition AND
doubling `xA = xB, yA = -yB` where `2 A = Q`), `semaevS3 a b xA xB xQ = 0` identically! -/
theorem sw_sub_eq_implies_semaevS3_eq_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {A B Q : (swAffCurve p a b).Point}
    {xA yA xB yB xQ yQ : ZMod p} {hnsA hnsB hnsQ}
    (hA : A = .some xA yA hnsA) (hB : B = .some xB yB hnsB) (hQ : Q = .some xQ yQ hnsQ)
    (hrel : A - B = Q) :
    semaevS3 a b xA xB xQ = 0 := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have heqA : yA ^ 2 = xA ^ 3 + a * xA + b := by
    have h := hnsA.1
    rw [WeierstrassCurve.Affine.equation_iff] at h
    simp only [swAffCurve, swCurve, WeierstrassCurve.toAffine] at h
    linear_combination h
  have heqB : yB ^ 2 = xB ^ 3 + a * xB + b := by
    have h := hnsB.1
    rw [WeierstrassCurve.Affine.equation_iff] at h
    simp only [swAffCurve, swCurve, WeierstrassCurve.toAffine] at h
    linear_combination h
  have hnegY_eq : ∀ x y : ZMod p, (swAffCurve p a b).negY x y = -y := fun x y => by
    simp only [WeierstrassCurve.Affine.negY, swAffCurve, swCurve, WeierstrassCurve.toAffine]; ring
  have hnsB_neg : (swAffCurve p a b).Nonsingular xB (-yB) := by
    rw [← hnegY_eq xB yB]
    exact (WeierstrassCurve.Affine.nonsingular_neg (W' := swAffCurve p a b) xB yB).mpr hnsB
  have hnegB : -B = .some xB (-yB) hnsB_neg := by
    rw [hB, WeierstrassCurve.Affine.Point.neg_some]
    congr 1; exact hnegY_eq xB yB
  have hadd_pt : A + (-B) = Q := by rw [← sub_eq_add_neg]; exact hrel
  rw [hA, hnegB, hQ] at hadd_pt
  have hnot_opp : ¬ (xA = xB ∧ yA = (swAffCurve p a b).negY xB (-yB)) := by
    intro h
    have h0 := WeierstrassCurve.Affine.Point.add_of_Y_eq (W := swAffCurve p a b) h.1 h.2
      (h₁ := hnsA) (h₂ := hnsB_neg)
    rw [h0] at hadd_pt
    cases hadd_pt
  have hadd_f := (WeierstrassCurve.Affine.Point.add_some hnot_opp).symm.trans hadd_pt
  have hxQ_raw : (swAffCurve p a b).addX xA xB ((swAffCurve p a b).slope xA xB yA (-yB)) = xQ :=
    (WeierstrassCurve.Affine.Point.some.inj hadd_f).1
  have haddX_simp : ∀ m : ZMod p, (swAffCurve p a b).addX xA xB m = m ^ 2 - xA - xB := fun m => by
    rw [WeierstrassCurve.Affine.addX]
    simp only [swAffCurve, swCurve, WeierstrassCurve.toAffine, zero_mul, add_zero, sub_zero]
  have hxQ_eq : ((swAffCurve p a b).slope xA xB yA (-yB)) ^ 2 - xA - xB = xQ := by
    rwa [haddX_simp] at hxQ_raw
  by_cases hx_eq : xA = xB
  · -- Doubling case: `xA = xB` and `yA = -yB ≠ 0` (`A - B = 2 A = Q`).
    subst hx_eq
    have hy_eq : yA = -yB := by
      have hsq : yA ^ 2 = yB ^ 2 := by rw [heqA, heqB]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hneg
      · exfalso; apply hnot_opp; refine ⟨rfl, ?_⟩
        rw [hnegY_eq]; ring
      · exact hneg
    have hyA_ne : yA ≠ 0 := by
      intro h0
      apply hnot_opp
      refine ⟨rfl, ?_⟩
      rw [hnegY_eq]; linear_combination 2 * h0 - hy_eq
    have hslope : (swAffCurve p a b).slope xA xA yA (-yB) = (3 * xA ^ 2 + a) / (2 * yA) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by
        rw [hnegY_eq, ← hy_eq]; intro h; exact hyA_ne (by
          have : 2 * yA = 0 := by linear_combination h
          exact (mul_eq_zero.mp this).resolve_left h2_ne))]
      rw [hnegY_eq]
      simp only [swAffCurve, swCurve, WeierstrassCurve.toAffine, zero_mul, sub_zero]
      congr 1 <;> ring
    rw [hslope] at hxQ_eq
    have hden_ne : 2 * yA ≠ 0 := mul_ne_zero h2_ne hyA_ne
    have hclr : (3 * xA ^ 2 + a) ^ 2 = (2 * yA) ^ 2 * (xQ + 2 * xA) := by
      have h1 : ((3 * xA ^ 2 + a) / (2 * yA)) ^ 2 = xQ + 2 * xA := by linear_combination hxQ_eq
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hden_ne)] at h1
      linear_combination h1
    unfold semaevS3
    linear_combination hclr + 4 * (xQ + 2 * xA) * heqA
  · -- Chord case: `xA ≠ xB`.
    have hslope : (swAffCurve p a b).slope xA xB yA (-yB) = (yA + yB) / (xA - xB) := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx_eq]
      have hne : xA - xB ≠ 0 := sub_ne_zero.mpr hx_eq
      field_simp [hne]; ring
    rw [hslope] at hxQ_eq
    have hdx_ne : xA - xB ≠ 0 := sub_ne_zero.mpr hx_eq
    have hclr : (yA + yB) ^ 2 = (xQ + xA + xB) * (xA - xB) ^ 2 := by
      have h1 : ((yA + yB) / (xA - xB)) ^ 2 = xQ + xA + xB := by linear_combination hxQ_eq
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hdx_ne)] at h1
      exact h1
    have h2y : 2 * yA * yB = xQ * (xA - xB) ^ 2 - xA * xB * (xA + xB) - a * (xA + xB) - 2 * b := by
      linear_combination hclr - heqA - heqB
    have hsq : (xA - xB) ^ 2 * semaevS3 a b xA xB xQ = 0 := by
      unfold semaevS3
      have h4 : (2 * yA * yB) ^ 2 - 4 * (xA ^ 3 + a * xA + b) * (xB ^ 3 + a * xB + b) = 0 := by
        linear_combination 4 * yB ^ 2 * heqA + 4 * (xA ^ 3 + a * xA + b) * heqB
      linear_combination h4 - (2 * yA * yB + (xQ * (xA - xB) ^ 2 - xA * xB * (xA + xB) - a * (xA + xB) - 2 * b)) * h2y
    exact (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hdx_ne)

/-! ### 1A. Fast Formal Power-Series Square-Root & Reciprocal-Polynomial Degree Engine -/

/-- Recursive coefficient sequence of the formal square root `u(t) = 1 + c₁ t + c₂ t² + ...` of a
power series `f` with constant term `1` over `ZMod p` (`p ≥ 5`). -/
noncomputable def psSqrt1Coeff {p : ℕ} (f : PowerSeries (ZMod p)) : ℕ → ZMod p
  | 0 => 1
  | n + 1 =>
    (2 : ZMod p)⁻¹ *
      (PowerSeries.coeff (n + 1) f -
        ∑ i : Fin n, psSqrt1Coeff f (i.val + 1) * psSqrt1Coeff f (n - i.val))

/-- Formal power-series square root `u` with `u(0) = 1` and `u ^ 2 = f` whenever `coeff 0 f = 1`. -/
noncomputable def psSqrt1 {p : ℕ} (f : PowerSeries (ZMod p)) : PowerSeries (ZMod p) :=
  PowerSeries.mk (psSqrt1Coeff f)

theorem psSqrt1_coeff_zero {p : ℕ} (f : PowerSeries (ZMod p)) :
    PowerSeries.coeff 0 (psSqrt1 f) = 1 := by
  simp [psSqrt1, psSqrt1Coeff]

theorem psSqrt1_coeff_succ {p : ℕ} (f : PowerSeries (ZMod p)) (n : ℕ) :
    PowerSeries.coeff (n + 1) (psSqrt1 f) =
      (2 : ZMod p)⁻¹ *
        (PowerSeries.coeff (n + 1) f -
          ∑ i ∈ Finset.Ico 1 (n + 1),
            PowerSeries.coeff i (psSqrt1 f) * PowerSeries.coeff (n + 1 - i) (psSqrt1 f)) := by
  simp only [psSqrt1, PowerSeries.coeff_mk]
  rw [psSqrt1Coeff]
  congr 2
  rw [Fin.sum_univ_eq_sum_range (fun k => psSqrt1Coeff f (k + 1) * psSqrt1Coeff f (n - k)) n]
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro k₁ _ k₂ _ h; omega
  · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _; simp [Nat.add_sub_add_right]

theorem psSqrt1_sq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {f : PowerSeries (ZMod p)} (hf0 : PowerSeries.coeff 0 f = 1) :
    (psSqrt1 f) ^ 2 = f := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  rw [sq]
  ext k
  cases k with
  | zero =>
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      psSqrt1_coeff_zero, mul_one, hf0]
  | succ m =>
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (psSqrt1 f) * PowerSeries.coeff j (psSqrt1 f))]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid : (∑ i ∈ Finset.range m,
        PowerSeries.coeff (i + 1) (psSqrt1 f) * PowerSeries.coeff (m + 1 - (i + 1)) (psSqrt1 f)) =
        ∑ i ∈ Finset.Ico 1 (m + 1),
          PowerSeries.coeff i (psSqrt1 f) * PowerSeries.coeff (m + 1 - i) (psSqrt1 f) := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · intro i₁ _ i₂ _ h; omega
      · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _; rfl
    rw [hmid, Nat.sub_zero, Nat.sub_self, psSqrt1_coeff_zero, one_mul, mul_one,
      psSqrt1_coeff_succ]
    have hmul2 : (2 : ZMod p) * ((2 : ZMod p)⁻¹ *
        (PowerSeries.coeff (m + 1) f -
          ∑ i ∈ Finset.Ico 1 (m + 1),
            PowerSeries.coeff i (psSqrt1 f) * PowerSeries.coeff (m + 1 - i) (psSqrt1 f))) =
        PowerSeries.coeff (m + 1) f -
          ∑ i ∈ Finset.Ico 1 (m + 1),
            PowerSeries.coeff i (psSqrt1 f) * PowerSeries.coeff (m + 1 - i) (psSqrt1 f) := by
      rw [← mul_assoc, mul_inv_cancel₀ h2_ne, one_mul]
    linear_combination hmul2

/-- Exact valuation & leading coefficient of a product of power series! -/
theorem ps_mul_order_and_coeff {R : Type*} [CommRing R] {f g : PowerSeries R} {m n : ℕ}
    (hf : ∀ i < m, PowerSeries.coeff i f = 0)
    (hg : ∀ j < n, PowerSeries.coeff j g = 0) :
    (∀ k < m + n, PowerSeries.coeff k (f * g) = 0) ∧
    PowerSeries.coeff (m + n) (f * g) = PowerSeries.coeff m f * PowerSeries.coeff n g := by
  constructor
  · intro k hk
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases h1 : ab.1 < m
    · rw [hf ab.1 h1, zero_mul]
    · rw [hg ab.2 (by omega), mul_zero]
  · rw [PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (m, n)]
    · intro ab hab hne
      have hsum : ab.1 + ab.2 = m + n := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases h1 : ab.1 < m
      · rw [hf ab.1 h1, zero_mul]
      · have h2 : ab.2 < n := by
          rcases ab with ⟨a, b⟩; dsimp only at hsum h1 ⊢
          have : a ≠ m := fun h => hne (Prod.ext h (by omega))
          omega
        rw [hg ab.2 h2, mul_zero]
    · intro hnot
      have hm : (m, n) ∈ Finset.HasAntidiagonal.antidiagonal (m + n) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
      exact absurd hm hnot

/-- Degree-`N` reciprocal polynomial `t^N * P(1/t)` for a polynomial `P` with `∀ k > N, coeff k P = 0`. -/
noncomputable def recipPoly {R : Type*} [CommRing R] (N : ℕ) (P : R[X]) : R[X] :=
  ∑ i ∈ Finset.range (N + 1), C (P.coeff (N - i)) * X ^ i

theorem recipPoly_coeff {R : Type*} [CommRing R] (N : ℕ) (P : R[X]) (k : ℕ) :
    (recipPoly N P).coeff k = if k ≤ N then P.coeff (N - k) else 0 := by
  unfold recipPoly
  change (Polynomial.lcoeff R k) (∑ i ∈ Finset.range (N + 1), C (P.coeff (N - i)) * X ^ i) = _
  rw [map_sum]
  change (∑ i ∈ Finset.range (N + 1), (C (P.coeff (N - i)) * X ^ i).coeff k) = _
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ N
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro i _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt : i < N + 1 := Finset.mem_range.mp hi
    have hne : k ≠ i := by omega
    simp [hne]

theorem recipPoly_add {R : Type*} [CommRing R] (N : ℕ) (P Q : R[X]) :
    recipPoly N (P + Q) = recipPoly N P + recipPoly N Q := by
  ext k; simp only [Polynomial.coeff_add, recipPoly_coeff]; split_ifs <;> ring

theorem recipPoly_sub {R : Type*} [CommRing R] (N : ℕ) (P Q : R[X]) :
    recipPoly N (P - Q) = recipPoly N P - recipPoly N Q := by
  ext k; simp only [Polynomial.coeff_sub, recipPoly_coeff]; split_ifs <;> ring

theorem recipPoly_C_mul {R : Type*} [CommRing R] (N : ℕ) (c : R) (P : R[X]) :
    recipPoly N (C c * P) = C c * recipPoly N P := by
  ext k; simp only [Polynomial.coeff_C_mul, recipPoly_coeff]; split_ifs <;> ring

theorem recipPoly_C {R : Type*} [CommRing R] (N : ℕ) (c : R) :
    recipPoly N (C c) = C c * X ^ N := by
  ext k
  rw [recipPoly_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ N
  · rw [ite_eq_left hk, Polynomial.coeff_C]
    by_cases hkn : k = N
    · subst hkn; simp
    · have hne : N - k ≠ 0 := by omega
      simp [hne, hkn]
  · rw [ite_eq_right hk]
    have hne : k ≠ N := by omega
    simp [hne]

theorem recipPoly_C_mul_X_pow {R : Type*} [CommRing R] {N d : ℕ} (hd : d ≤ N) (c : R) :
    recipPoly N (C c * X ^ d) = C c * X ^ (N - d) := by
  ext k
  rw [recipPoly_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ N
  · rw [ite_eq_left hk]
    by_cases h : k = N - d
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  · rw [ite_eq_right hk, ite_eq_right (by omega)]

theorem recipPoly_mul {R : Type*} [CommRing R] {M N : ℕ} {P Q : R[X]}
    (hP : ∀ i > M, P.coeff i = 0) (hQ : ∀ j > N, Q.coeff j = 0) :
    recipPoly (M + N) (P * Q) = recipPoly M P * recipPoly N Q := by
  ext k
  rw [recipPoly_coeff, Polynomial.coeff_mul]
  by_cases hk : k ≤ M + N
  · rw [ite_eq_left hk, Polynomial.coeff_mul]
    have hL : (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (M + N - k), P.coeff ab.1 * Q.coeff ab.2) =
        ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal (M + N - k)).filter (fun ab => ab.1 ≤ M ∧ ab.2 ≤ N),
          P.coeff ab.1 * Q.coeff ab.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ab hab hnot => ?_
      rw [Finset.mem_filter] at hnot
      have : ¬ (ab.1 ≤ M ∧ ab.2 ≤ N) := fun h => hnot ⟨hab, h⟩
      by_cases h1 : ab.1 ≤ M
      · have h2 : N < ab.2 := by omega
        rw [hQ ab.2 h2, mul_zero]
      · have h1' : M < ab.1 := by omega
        rw [hP ab.1 h1', zero_mul]
    have hR : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
          (recipPoly M P).coeff ij.1 * (recipPoly N Q).coeff ij.2) =
        ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun ij => ij.1 ≤ M ∧ ij.2 ≤ N),
          P.coeff (M - ij.1) * Q.coeff (N - ij.2) := by
      calc _ = ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun ij => ij.1 ≤ M ∧ ij.2 ≤ N),
              (recipPoly M P).coeff ij.1 * (recipPoly N Q).coeff ij.2 := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun ij hij hnot => ?_
            rw [Finset.mem_filter] at hnot
            have : ¬ (ij.1 ≤ M ∧ ij.2 ≤ N) := fun h => hnot ⟨hij, h⟩
            by_cases h1 : ij.1 ≤ M
            · have h2 : ¬ ij.2 ≤ N := by omega
              rw [recipPoly_coeff N Q ij.2, ite_eq_right h2, mul_zero]
            · rw [recipPoly_coeff M P ij.1, ite_eq_right h1, zero_mul]
        _ = _ := Finset.sum_congr rfl fun ij hij => by
            have hf := (Finset.mem_filter.mp hij).2
            rw [recipPoly_coeff, recipPoly_coeff, ite_eq_left hf.1, ite_eq_left hf.2]
    rw [hL, hR]
    refine Finset.sum_bij (fun ab _ => (M - ab.1, N - ab.2)) ?_ ?_ ?_ ?_
    · intro ab hab
      rcases Finset.mem_filter.mp hab with ⟨had, h1, h2⟩
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp had
      exact Finset.mem_filter.mpr
        ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), Nat.sub_le _ _, Nat.sub_le _ _⟩
    · intro ab₁ h₁ ab₂ h₂ heq
      rcases Finset.mem_filter.mp h₁ with ⟨_, h1a, h1b⟩
      rcases Finset.mem_filter.mp h₂ with ⟨_, h2a, h2b⟩
      rcases Prod.mk.inj heq with ⟨e1, e2⟩
      exact Prod.ext (by omega) (by omega)
    · intro ij hij
      rcases Finset.mem_filter.mp hij with ⟨had, h1, h2⟩
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp had
      refine ⟨(M - ij.1, N - ij.2), Finset.mem_filter.mpr
        ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), Nat.sub_le _ _, Nat.sub_le _ _⟩,
        Prod.ext (by omega) (by omega)⟩
    · intro ab hab
      rcases Finset.mem_filter.mp hab with ⟨_, h1, h2⟩
      simp only [Nat.sub_sub_self h1, Nat.sub_sub_self h2]
  · rw [ite_eq_right hk, Polynomial.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases h1 : ij.1 ≤ M
    · have h2 : ¬ ij.2 ≤ N := by omega
      rw [recipPoly_coeff N Q ij.2, ite_eq_right h2, mul_zero]
    · rw [recipPoly_coeff M P ij.1, ite_eq_right h1, zero_mul]

private theorem recipPoly_mul_eq {R : Type*} [CommRing R] {M N K : ℕ} (hK : M + N = K)
    {P Q : R[X]} (hP : ∀ i > M, P.coeff i = 0) (hQ : ∀ j > N, Q.coeff j = 0) :
    recipPoly K (P * Q) = recipPoly M P * recipPoly N Q := by
  subst hK; exact recipPoly_mul hP hQ

private theorem recipPoly_sq_eq {R : Type*} [CommRing R] {M K : ℕ} (hK : M + M = K)
    {P : R[X]} (hP : ∀ i > M, P.coeff i = 0) :
    recipPoly K (P ^ 2) = recipPoly M P ^ 2 := by
  rw [sq, sq]; exact recipPoly_mul_eq hK hP hP

private theorem recipPoly_shift {R : Type*} [CommRing R] {m d K : ℕ} (hK : d + m = K)
    {P : R[X]} (hP : ∀ k > d, P.coeff k = 0) :
    recipPoly K P = X ^ m * recipPoly d P := by
  subst hK; ext k
  rw [recipPoly_coeff, Polynomial.coeff_X_pow_mul']
  by_cases hkm : m ≤ k
  · rw [ite_eq_left hkm, recipPoly_coeff]
    by_cases hkdm : k ≤ d + m
    · rw [ite_eq_left hkdm, ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right hkdm, ite_eq_right (by omega)]
  · rw [ite_eq_right hkm, ite_eq_left (by omega), hP (d + m - k) (by omega)]

/-- Recover exact `natDegree`, leading coefficient, and non-vanishing of `P` from the lowest
nonzero term of `recipPoly N P` (viewed in `PowerSeries R`)! -/
theorem poly_deg_and_lc_of_recipPS {R : Type*} [CommRing R] {P : R[X]} {N r : ℕ} {c : R}
    (hdeg : ∀ k > N, P.coeff k = 0) (hrN : r ≤ N) (hc : c ≠ 0)
    (hzero : ∀ k < r, PowerSeries.coeff k ((recipPoly N P : R[X]) : PowerSeries R) = 0)
    (hlead : PowerSeries.coeff r ((recipPoly N P : R[X]) : PowerSeries R) = c) :
    P.natDegree = N - r ∧ P.coeff (N - r) = c ∧ P ≠ 0 := by
  have hcr : P.coeff (N - r) = c := by
    rw [Polynomial.coeff_coe, recipPoly_coeff, ite_eq_left hrN] at hlead
    exact hlead
  have hne : P ≠ 0 := fun h0 => hc (by rw [← hcr, h0, Polynomial.coeff_zero])
  have hhi : ∀ j > N - r, P.coeff j = 0 := by
    intro j hj
    by_cases hjN : j ≤ N
    · have hk_lt : N - j < r := by omega
      have hz := hzero (N - j) hk_lt
      rw [Polynomial.coeff_coe, recipPoly_coeff, ite_eq_left (Nat.sub_le _ _),
        Nat.sub_sub_self hjN] at hz
      exact hz
    · exact hdeg j (by omega)
  have hnatdeg : P.natDegree = N - r := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hhi
    · exact Polynomial.le_natDegree_of_ne_zero (by rwa [hcr])
  exact ⟨hnatdeg, hcr, hne⟩

/-- Helper: shifted Weierstrass cubic polynomial `(X + s)³ + a (X + s) + b`. -/
noncomputable def swCubicPoly {R : Type*} [CommRing R] (a b s : R) : R[X] :=
  (X + C s) ^ 3 + C a * (X + C s) + C b

private theorem natDegree_X_add_C_le' {R : Type*} [CommRing R] (s : R) :
    (X + C s : R[X]).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))

theorem swCubicPoly_coeff_gt3 {R : Type*} [CommRing R] (a b s : R) {k : ℕ} (hk : 3 < k) :
    (swCubicPoly a b s).coeff k = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  unfold swCubicPoly
  have h1 : ((X + C s : R[X]) ^ 3).natDegree ≤ 3 :=
    (Polynomial.natDegree_pow_le).trans (by have := natDegree_X_add_C_le' s; omega)
  have h2 : (C a * (X + C s) : R[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le a _).trans (natDegree_X_add_C_le' s)
  have h3 : (C b : R[X]).natDegree ≤ 0 := by simp
  have h12 : ((X + C s) ^ 3 + C a * (X + C s) : R[X]).natDegree ≤ 3 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le h1 (by omega))
  have htot : ((X + C s) ^ 3 + C a * (X + C s) + C b : R[X]).natDegree ≤ 3 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le h12 (by omega))
  omega

theorem recipPoly_swCubicPoly {R : Type*} [CommRing R] (a b s : R) :
    recipPoly 3 (swCubicPoly a b s) =
      (1 + C s * X) ^ 3 + C a * X ^ 2 * (1 + C s * X) + C b * X ^ 3 := by
  have hexp : swCubicPoly a b s =
      C 1 * X ^ 3 + C (3 * s) * X ^ 2 + C (3 * s ^ 2 + a) * X ^ 1 + C (s ^ 3 + a * s + b) * X ^ 0 := by
    unfold swCubicPoly; simp only [map_add, map_mul, map_pow, map_ofNat, map_one, pow_zero, pow_one]; ring
  rw [hexp, recipPoly_add, recipPoly_add, recipPoly_add,
    recipPoly_C_mul_X_pow (by decide : 3 ≤ 3),
    recipPoly_C_mul_X_pow (by decide : 2 ≤ 3),
    recipPoly_C_mul_X_pow (by decide : 1 ≤ 3),
    recipPoly_C_mul_X_pow (by decide : 0 ≤ 3)]
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one]; ring

/-- Helper for bounding coefficients of sums/products. -/
private theorem coeff_add_eq_zero_of_gt {R : Type*} [CommRing R] {P Q : R[X]} {M : ℕ}
    (hP : ∀ k > M, P.coeff k = 0) (hQ : ∀ k > M, Q.coeff k = 0) :
    ∀ k > M, (P + Q).coeff k = 0 := fun k hk => by
  rw [Polynomial.coeff_add, hP k hk, hQ k hk, add_zero]

private theorem coeff_sub_eq_zero_of_gt {R : Type*} [CommRing R] {P Q : R[X]} {M : ℕ}
    (hP : ∀ k > M, P.coeff k = 0) (hQ : ∀ k > M, Q.coeff k = 0) :
    ∀ k > M, (P - Q).coeff k = 0 := fun k hk => by
  rw [Polynomial.coeff_sub, hP k hk, hQ k hk, sub_zero]

private theorem coeff_C_mul_eq_zero_of_gt {R : Type*} [CommRing R] {P : R[X]} {M : ℕ} (c : R)
    (hP : ∀ k > M, P.coeff k = 0) : ∀ k > M, (C c * P).coeff k = 0 := fun k hk => by
  rw [Polynomial.coeff_C_mul, hP k hk, mul_zero]

private theorem coeff_mul_eq_zero_of_gt {R : Type*} [CommRing R] {P Q : R[X]} {M N : ℕ}
    (hP : ∀ k > M, P.coeff k = 0) (hQ : ∀ k > N, Q.coeff k = 0) :
    ∀ k > M + N, (P * Q).coeff k = 0 := fun k hk => by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  by_cases h1 : M < ab.1
  · rw [hP ab.1 h1, zero_mul]
  · rw [hQ ab.2 (by omega), mul_zero]

private theorem coeff_sq_eq_zero_of_gt {R : Type*} [CommRing R] {P : R[X]} {M : ℕ}
    (hP : ∀ k > M, P.coeff k = 0) : ∀ k > M + M, (P ^ 2).coeff k = 0 := by
  rw [sq]; exact coeff_mul_eq_zero_of_gt hP hP

/-! ### 1B. Generic 4-Branch Norms `tildePhi0` (deg `8`) and `tildePhiQ` (deg `32`) -/

/-- Cleared 4-branch norm polynomial `tildePhi0 a b h1 h2 : (ZMod p)[X]` for `Δ = 0`,
`h1 ≠ ±h2`: vanishes whenever `x(P₀ + P₃) = x(P₁ + P₂)` on `y² = x³ + a x + b`. -/
noncomputable def tildePhi0 {R : Type*} [CommRing R] (a b h1 h2 : R) : R[X] :=
  let f0 := swCubicPoly a b 0
  let f1 := swCubicPoly a b h1
  let f2 := swCubicPoly a b h2
  let f3 := swCubicPoly a b (h1 + h2)
  let dA := h1 + h2
  let dB := h2 - h1
  let Rpoly := C (dB ^ 2) * (f0 + f3) - C (dA ^ 2) * (f1 + f2)
  let f03 := f0 * f3
  let f12 := f1 * f2
  let inn := Rpoly ^ 2 - C (4 * dB ^ 4) * f03 - C (4 * dA ^ 4) * f12
  inn ^ 2 - C (64 * dA ^ 4 * dB ^ 4) * (f03 * f12)

/-- 4-tuple multiplication in the biquadratic algebra `K[X][u, v] / (u² - f03, v² - f12)`. -/
noncomputable def biqMul {R : Type*} [CommRing R] (f03 f12 : R[X])
    (A B : R[X] × R[X] × R[X] × R[X]) : R[X] × R[X] × R[X] × R[X] :=
  let (a0, a1, a2, a3) := A
  let (b0, b1, b2, b3) := B
  ( a0 * b0 + a1 * b1 * f03 + a2 * b2 * f12 + a3 * b3 * f03 * f12,
    a0 * b1 + a1 * b0 + a2 * b3 * f12 + a3 * b2 * f12,
    a0 * b2 + a2 * b0 + a1 * b3 * f03 + a3 * b1 * f03,
    a0 * b3 + a3 * b0 + a1 * b2 + a2 * b1 )

/-- Evaluation of a biquadratic 4-tuple `A = (a0, a1, a2, a3)` at `(u, v)` in any ring `S` via a ring hom. -/
def biqEval {R S : Type*} [CommRing R] [CommRing S] (φ : R[X] →+* S) (u v : S)
    (A : R[X] × R[X] × R[X] × R[X]) : S :=
  φ A.1 + φ A.2.1 * u + φ A.2.2.1 * v + φ A.2.2.2 * u * v

theorem biqEval_mul {R S : Type*} [CommRing R] [CommRing S] (φ : R[X] →+* S)
    {f03 f12 : R[X]} {u v : S} (hu : u ^ 2 = φ f03) (hv : v ^ 2 = φ f12)
    (A B : R[X] × R[X] × R[X] × R[X]) :
    biqEval φ u v (biqMul f03 f12 A B) = biqEval φ u v A * biqEval φ u v B := by
  rcases A with ⟨a0, a1, a2, a3⟩; rcases B with ⟨b0, b1, b2, b3⟩
  simp only [biqMul, biqEval, map_add, map_mul]
  linear_combination
    -(φ a1 * φ b1 + φ a3 * φ b3 * φ f12) * hu
    - (φ a2 * φ b2 + φ a3 * φ b3 * u ^ 2) * hv
    - (φ a2 * φ b3 + φ a3 * φ b2) * u * hv
    - (φ a1 * φ b3 + φ a3 * φ b1) * v * hu

/-- 4-branch norm of a biquadratic element `A = (a0, a1, a2, a3)` in `R[X]`. -/
noncomputable def biqNorm4 {R : Type*} [CommRing R] (f03 f12 : R[X])
    (A : R[X] × R[X] × R[X] × R[X]) : R[X] :=
  let (a0, a1, a2, a3) := A
  let P := a0 ^ 2 + a1 ^ 2 * f03 - a2 ^ 2 * f12 - a3 ^ 2 * (f03 * f12)
  let Q := C 2 * (a0 * a1 - a2 * a3 * f12)
  P ^ 2 - Q ^ 2 * f03

theorem biqNorm4_eval {R S : Type*} [CommRing R] [CommRing S] (φ : R[X] →+* S)
    {f03 f12 : R[X]} {u v : S} (hu : u ^ 2 = φ f03) (hv : v ^ 2 = φ f12)
    (A : R[X] × R[X] × R[X] × R[X]) :
    φ (biqNorm4 f03 f12 A) =
      biqEval φ u v A * biqEval φ (-u) v A * biqEval φ u (-v) A * biqEval φ (-u) (-v) A := by
  rcases A with ⟨a0, a1, a2, a3⟩
  simp only [biqNorm4, biqEval, map_sub, map_add, map_mul, map_pow, map_ofNat]
  rw [← hu, ← hv]; ring

/-- Underlying biquadratic 4-tuple of `tildePhiQ` (kept factored so the kernel never expands
nested `biqMul` calls inside `biqNorm4`). -/
noncomputable def tildePhiQTuple {R : Type*} [CommRing R] (a b xQ h1 h2 : R) :
    R[X] × R[X] × R[X] × R[X] :=
  let f0 := swCubicPoly a b 0
  let f1 := swCubicPoly a b h1
  let f2 := swCubicPoly a b h2
  let f3 := swCubicPoly a b (h1 + h2)
  let dA := h1 + h2
  let dB := h2 - h1
  let dA2 := dA ^ 2
  let dB2 := dB ^ 2
  let s3 := h1 + h2
  let f03 := f0 * f3
  let f12 := f1 * f2
  let rA := f0 + f3 - C dA2 * (C 2 * X + C s3)
  let rB := f1 + f2 - C dB2 * (C 2 * X + C s3)
  let XA : R[X] × R[X] × R[X] × R[X] := (rA, C (-2), 0, 0)
  let XB : R[X] × R[X] × R[X] × R[X] := (rB, 0, C (-2), 0)
  let XAB := biqMul f03 f12 XA XB
  let Ssum : R[X] × R[X] × R[X] × R[X] :=
    (C dB2 * XA.1 + C dA2 * XB.1, C dB2 * XA.2.1 + C dA2 * XB.2.1,
     C dB2 * XA.2.2.1 + C dA2 * XB.2.2.1, C dB2 * XA.2.2.2 + C dA2 * XB.2.2.2)
  let term1 : R[X] × R[X] × R[X] × R[X] :=
    (XAB.1 + C xQ * Ssum.1 - C (a * dA2 * dB2),
     XAB.2.1 + C xQ * Ssum.2.1,
     XAB.2.2.1 + C xQ * Ssum.2.2.1,
     XAB.2.2.2 + C xQ * Ssum.2.2.2)
  let term2a : R[X] × R[X] × R[X] × R[X] :=
    (C xQ * XAB.1 + C (b * dA2 * dB2),
     C xQ * XAB.2.1, C xQ * XAB.2.2.1, C xQ * XAB.2.2.2)
  let term2b : R[X] × R[X] × R[X] × R[X] :=
    (Ssum.1 + C (dA2 * dB2 * xQ), Ssum.2.1, Ssum.2.2.1, Ssum.2.2.2)
  let sq1 := biqMul f03 f12 term1 term1
  let pr2 := biqMul f03 f12 term2a term2b
  (sq1.1 - C 4 * pr2.1, sq1.2.1 - C 4 * pr2.2.1,
   sq1.2.2.1 - C 4 * pr2.2.2.1, sq1.2.2.2 - C 4 * pr2.2.2.2)

/-- Cleared 4-branch Semaev norm polynomial `tildePhiQ a b xQ h1 h2 : R[X]` (generic `Δ ≠ 0`,
`h1 ≠ ±h2`): exact degree `32` and leading coefficient `(h1 - h2)⁸ (h1 + h2)⁸` for ALL `a, b`! -/
noncomputable def tildePhiQ {R : Type*} [CommRing R] (a b xQ h1 h2 : R) : R[X] :=
  biqNorm4 (swCubicPoly a b 0 * swCubicPoly a b (h1 + h2))
    (swCubicPoly a b h1 * swCubicPoly a b h2) (tildePhiQTuple a b xQ h1 h2)

/-- Core 5-coefficient expansion of `u = psSqrt1 (f0^* * f3^*)` and `v = psSqrt1 (f1^* * f2^*)`
for general short Weierstrass `y² = x³ + a x + b` (`p ≥ 5`). -/
private theorem ps_shifted_cubic_sqrt_branch {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (a b s₀ s₁ : ZMod p) :
    let cf : ZMod p → PowerSeries (ZMod p) := fun s =>
      (recipPoly 3 (swCubicPoly a b s) : PowerSeries (ZMod p))
    let f01 : PowerSeries (ZMod p) := cf s₀ * cf s₁
    let d : ZMod p := s₁ - s₀
    let u : PowerSeries (ZMod p) := psSqrt1 f01
    let rS : PowerSeries (ZMod p) :=
      cf s₀ + cf s₁ - PowerSeries.C (d ^ 2) * (PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C (s₀ + s₁) * PowerSeries.X ^ 3)
    PowerSeries.coeff 0 f01 = 1 ∧
    PowerSeries.coeff 0 (rS + PowerSeries.C 2 * u) = 4 ∧
    (∀ k < 2, PowerSeries.coeff k (rS - PowerSeries.C 2 * u) = 0) ∧
    PowerSeries.coeff 2 (rS - PowerSeries.C 2 * u) = d ^ 2 * (4 : ZMod p)⁻¹ ∧
    PowerSeries.coeff 3 (rS - PowerSeries.C 2 * u) = d ^ 2 * (s₀ + s₁) * (8 : ZMod p)⁻¹ ∧
    PowerSeries.coeff 4 (rS - PowerSeries.C 2 * u) =
      -3 * d ^ 2 * (d ^ 2 + 16 * a) * (64 : ZMod p)⁻¹ := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0; have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2_ne h2_ne
  have h8_ne : (8 : ZMod p) ≠ 0 := by
    have : (8 : ZMod p) = 2 * 4 := by ring
    rw [this]; exact mul_ne_zero h2_ne h4_ne
  have h16_ne : (16 : ZMod p) ≠ 0 := by
    have : (16 : ZMod p) = 4 * 4 := by ring
    rw [this]; exact mul_ne_zero h4_ne h4_ne
  have h64_ne : (64 : ZMod p) ≠ 0 := by
    have : (64 : ZMod p) = 4 * 16 := by ring
    rw [this]; exact mul_ne_zero h4_ne h16_ne
  have h128_ne : (128 : ZMod p) ≠ 0 := by
    have : (128 : ZMod p) = 2 * 64 := by ring
    rw [this]; exact mul_ne_zero h2_ne h64_ne
  dsimp only
  set cf : ZMod p → PowerSeries (ZMod p) := fun s =>
    (recipPoly 3 (swCubicPoly a b s) : PowerSeries (ZMod p))
  have hcf : ∀ s : ZMod p,
      PowerSeries.coeff 0 (cf s) = 1 ∧
      PowerSeries.coeff 1 (cf s) = 3 * s ∧
      PowerSeries.coeff 2 (cf s) = 3 * s ^ 2 + a ∧
      PowerSeries.coeff 3 (cf s) = s ^ 3 + a * s + b ∧
      PowerSeries.coeff 4 (cf s) = 0 := fun s => by
    have hpoly : recipPoly 3 (swCubicPoly a b s) =
        C 1 * X ^ 0 + C (3 * s) * X ^ 1 + C (3 * s ^ 2 + a) * X ^ 2 + C (s ^ 3 + a * s + b) * X ^ 3 := by
      rw [recipPoly_swCubicPoly]; simp only [map_add, map_mul, map_pow, map_ofNat, map_one, pow_zero, pow_one]; ring
    simp only [cf, Polynomial.coeff_coe, hpoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  set f01 : PowerSeries (ZMod p) := cf s₀ * cf s₁
  have hf0 : PowerSeries.coeff 0 f01 = 1 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, (hcf s₀).1, (hcf s₁).1, mul_one]
  have hf1 : PowerSeries.coeff 1 f01 = 3 * (s₀ + s₁) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (cf s₀) * PowerSeries.coeff j (cf s₁))]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      (hcf s₀).1, (hcf s₀).2.1, (hcf s₁).1, (hcf s₁).2.1]; ring
  have hf2 : PowerSeries.coeff 2 f01 = 3 * s₀ ^ 2 + 9 * s₀ * s₁ + 3 * s₁ ^ 2 + 2 * a := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (cf s₀) * PowerSeries.coeff j (cf s₁))]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      (hcf s₀).1, (hcf s₀).2.1, (hcf s₀).2.2.1, (hcf s₁).1, (hcf s₁).2.1, (hcf s₁).2.2.1]; ring
  have hf3 : PowerSeries.coeff 3 f01 =
      (s₀ + s₁) * (s₀ ^ 2 + 8 * s₀ * s₁ + s₁ ^ 2 + 4 * a) + 2 * b := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (cf s₀) * PowerSeries.coeff j (cf s₁))]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      (hcf s₀).1, (hcf s₀).2.1, (hcf s₀).2.2.1, (hcf s₀).2.2.2.1,
      (hcf s₁).1, (hcf s₁).2.1, (hcf s₁).2.2.1, (hcf s₁).2.2.2.1]; ring
  have hf4 : PowerSeries.coeff 4 f01 =
      3 * s₀ * s₁ * (s₀ ^ 2 + 3 * s₀ * s₁ + s₁ ^ 2) +
      a * (3 * s₀ ^ 2 + 6 * s₀ * s₁ + 3 * s₁ ^ 2) + a ^ 2 + 3 * b * (s₀ + s₁) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (cf s₀) * PowerSeries.coeff j (cf s₁))]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      (hcf s₀).1, (hcf s₀).2.1, (hcf s₀).2.2.1, (hcf s₀).2.2.2.1, (hcf s₀).2.2.2.2,
      (hcf s₁).1, (hcf s₁).2.1, (hcf s₁).2.2.1, (hcf s₁).2.2.2.1, (hcf s₁).2.2.2.2]; ring
  -- Compute `u_0, u_1, u_2, u_3, u_4` directly from `psSqrt1_coeff_succ`!
  set u := psSqrt1 f01
  have hu0 : PowerSeries.coeff 0 u = 1 := psSqrt1_coeff_zero f01
  have hu1 : PowerSeries.coeff 1 u = 3 * (s₀ + s₁) * (2 : ZMod p)⁻¹ := by
    rw [psSqrt1_coeff_succ f01 0, Finset.Ico_self, Finset.sum_empty, sub_zero, hf1]; ring
  have hu2 : PowerSeries.coeff 2 u =
      (3 * s₀ ^ 2 + 18 * s₀ * s₁ + 3 * s₁ ^ 2 + 8 * a) * (8 : ZMod p)⁻¹ := by
    rw [psSqrt1_coeff_succ f01 1]
    have hsum : (∑ i ∈ Finset.Ico 1 2, PowerSeries.coeff i u * PowerSeries.coeff (2 - i) u) =
        PowerSeries.coeff 1 u * PowerSeries.coeff 1 u := by
      rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
    rw [hsum, hf2, hu1]
    field_simp [h2_ne, h8_ne]; ring
  have hu3 : PowerSeries.coeff 3 u =
      ((s₀ + s₁) * (-s₀ ^ 2 + 10 * s₀ * s₁ - s₁ ^ 2 + 8 * a) + 16 * b) * (16 : ZMod p)⁻¹ := by
    rw [psSqrt1_coeff_succ f01 2]
    have hsum : (∑ i ∈ Finset.Ico 1 3, PowerSeries.coeff i u * PowerSeries.coeff (3 - i) u) =
        2 * (PowerSeries.coeff 1 u * PowerSeries.coeff 2 u) := by
      rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide)]; ring
    rw [hsum, hf3, hu1, hu2]
    field_simp [h2_ne, h8_ne, h16_ne]; ring
  have hu4 : PowerSeries.coeff 4 u =
      3 * (s₁ - s₀) ^ 2 * ((s₁ - s₀) ^ 2 + 16 * a) * (128 : ZMod p)⁻¹ := by
    rw [psSqrt1_coeff_succ f01 3]
    have hsum : (∑ i ∈ Finset.Ico 1 4, PowerSeries.coeff i u * PowerSeries.coeff (4 - i) u) =
        2 * (PowerSeries.coeff 1 u * PowerSeries.coeff 3 u) + PowerSeries.coeff 2 u * PowerSeries.coeff 2 u := by
      rw [show Finset.Ico 1 4 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
        Finset.sum_pair (by decide)]; ring
    rw [hsum, hf4, hu1, hu2, hu3]
    field_simp [h2_ne, h8_ne, h16_ne, h128_ne]; ring
  -- Now evaluate `rS ± 2 u` at degrees `0, 1, 2, 3, 4`!
  set d := s₁ - s₀
  set rS : PowerSeries (ZMod p) :=
    cf s₀ + cf s₁ - PowerSeries.C (d ^ 2) * (PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C (s₀ + s₁) * PowerSeries.X ^ 3)
  have hrS : PowerSeries.coeff 0 rS = 2 ∧
      PowerSeries.coeff 1 rS = 3 * (s₀ + s₁) ∧
      PowerSeries.coeff 2 rS = 3 * s₀ ^ 2 + 3 * s₁ ^ 2 + 2 * a - 2 * d ^ 2 ∧
      PowerSeries.coeff 3 rS = s₀ ^ 3 + s₁ ^ 3 + a * (s₀ + s₁) + 2 * b - d ^ 2 * (s₀ + s₁) ∧
      PowerSeries.coeff 4 rS = 0 := by
    have hsub : ∀ k : ℕ, PowerSeries.coeff k rS =
        PowerSeries.coeff k (cf s₀) + PowerSeries.coeff k (cf s₁) -
        d ^ 2 * (2 * (if k = 2 then 1 else 0) + (s₀ + s₁) * (if k = 3 then 1 else 0)) := fun k => by
      dsimp only [rS]
      rw [map_sub, map_add, PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hsub 0, (hcf s₀).1, (hcf s₁).1]; simp; ring
    · rw [hsub 1, (hcf s₀).2.1, (hcf s₁).2.1]; simp; ring
    · rw [hsub 2, (hcf s₀).2.2.1, (hcf s₁).2.2.1]; simp; ring
    · rw [hsub 3, (hcf s₀).2.2.2.1, (hcf s₁).2.2.2.1]; simp; ring
    · rw [hsub 4, (hcf s₀).2.2.2.2, (hcf s₁).2.2.2.2]; simp
  refine ⟨hf0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_add, PowerSeries.coeff_C_mul, hrS.1, hu0]; ring
  · intro k hk
    rcases k with _ | _ | k'
    · rw [map_sub, PowerSeries.coeff_C_mul, hrS.1, hu0]; ring
    · rw [map_sub, PowerSeries.coeff_C_mul, hrS.2.1, hu1]; field_simp [h2_ne]; ring
    · omega
  · rw [map_sub, PowerSeries.coeff_C_mul, hrS.2.2.1, hu2]
    dsimp only [d]; field_simp [h4_ne, h8_ne]; ring
  · rw [map_sub, PowerSeries.coeff_C_mul, hrS.2.2.2.1, hu3]
    dsimp only [d]; field_simp [h8_ne, h16_ne]; ring
  · rw [map_sub, PowerSeries.coeff_C_mul, hrS.2.2.2.2, hu4]
    dsimp only [d]; field_simp [h64_ne, h128_ne]; ring

/-- **Exact Degree (`8`) & Leading Coefficient (`-48 h₁² h₂² (h₁ - h₂)⁴ (h₁ + h₂)⁴`) of `tildePhi0`
for EVERY Short Weierstrass Curve `y² = x³ + a x + b` (`p ≥ 5` prime)!** -/
theorem tildePhi0_deg_and_lc {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (a b h1 h2 : ZMod p) (hh1 : h1 ≠ 0) (hh2 : h2 ≠ 0)
    (hne : h1 ≠ h2) (hsum : h1 + h2 ≠ 0) :
    (tildePhi0 a b h1 h2).natDegree = 8 ∧
    (tildePhi0 a b h1 h2).coeff 8 = -48 * h1 ^ 2 * h2 ^ 2 * (h1 - h2) ^ 4 * (h1 + h2) ^ 4 ∧
    tildePhi0 a b h1 h2 ≠ 0 := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0; have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0; have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero h2_ne h2_ne
  have h16_ne : (16 : ZMod p) ≠ 0 := by
    rw [show (16 : ZMod p) = 4 * 4 by ring]; exact mul_ne_zero h4_ne h4_ne
  have h64_ne : (64 : ZMod p) ≠ 0 := by
    rw [show (64 : ZMod p) = 4 * 16 by ring]; exact mul_ne_zero h4_ne h16_ne
  have h48_ne : (-48 : ZMod p) ≠ 0 := by
    rw [show (-48 : ZMod p) = -(16 * 3) by ring, neg_ne_zero]; exact mul_ne_zero h16_ne h3_ne
  have hlc_ne : -48 * h1 ^ 2 * h2 ^ 2 * (h1 - h2) ^ 4 * (h1 + h2) ^ 4 ≠ 0 := by
    have hdiff : h1 - h2 ≠ 0 := sub_ne_zero.mpr hne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h48_ne (pow_ne_zero 2 hh1))
      (pow_ne_zero 2 hh2)) (pow_ne_zero 4 hdiff)) (pow_ne_zero 4 hsum)
  set f0 := swCubicPoly a b (0 : ZMod p)
  set f1 := swCubicPoly a b h1
  set f2 := swCubicPoly a b h2
  set f3 := swCubicPoly a b (h1 + h2)
  set dA := h1 + h2
  set dB := h2 - h1
  set f03 := f0 * f3
  set f12 := f1 * f2
  set Rpoly := C (dB ^ 2) * (f0 + f3) - C (dA ^ 2) * (f1 + f2)
  set inn := Rpoly ^ 2 - C (4 * dB ^ 4) * f03 - C (4 * dA ^ 4) * f12
  have hf0d : ∀ k > 3, f0.coeff k = 0 := fun _ hk => swCubicPoly_coeff_gt3 a b 0 hk
  have hf1d : ∀ k > 3, f1.coeff k = 0 := fun _ hk => swCubicPoly_coeff_gt3 a b h1 hk
  have hf2d : ∀ k > 3, f2.coeff k = 0 := fun _ hk => swCubicPoly_coeff_gt3 a b h2 hk
  have hf3d : ∀ k > 3, f3.coeff k = 0 := fun _ hk => swCubicPoly_coeff_gt3 a b (h1 + h2) hk
  have hf03d : ∀ k > 6, f03.coeff k = 0 := coeff_mul_eq_zero_of_gt hf0d hf3d
  have hf12d : ∀ k > 6, f12.coeff k = 0 := coeff_mul_eq_zero_of_gt hf1d hf2d
  have hRd : ∀ k > 3, Rpoly.coeff k = 0 :=
    coeff_sub_eq_zero_of_gt (coeff_C_mul_eq_zero_of_gt _ (coeff_add_eq_zero_of_gt hf0d hf3d))
      (coeff_C_mul_eq_zero_of_gt _ (coeff_add_eq_zero_of_gt hf1d hf2d))
  have hinnd : ∀ k > 6, inn.coeff k = 0 :=
    coeff_sub_eq_zero_of_gt
      (coeff_sub_eq_zero_of_gt (coeff_sq_eq_zero_of_gt hRd) (coeff_C_mul_eq_zero_of_gt _ hf03d))
      (coeff_C_mul_eq_zero_of_gt _ hf12d)
  have hphid : ∀ k > 12, (tildePhi0 a b h1 h2).coeff k = 0 :=
    coeff_sub_eq_zero_of_gt (coeff_sq_eq_zero_of_gt hinnd)
      (coeff_C_mul_eq_zero_of_gt _ (coeff_mul_eq_zero_of_gt hf03d hf12d))
  -- Factor `recipPoly 12 (tildePhi0 a b h1 h2)` in `PowerSeries (ZMod p)` using `psSqrt1`!
  set cf : ZMod p → PowerSeries (ZMod p) := fun s =>
    (recipPoly 3 (swCubicPoly a b s) : PowerSeries (ZMod p))
  set u := psSqrt1 (cf 0 * cf (h1 + h2))
  set v := psSqrt1 (cf h1 * cf h2)
  have hA := ps_shifted_cubic_sqrt_branch hp5 a b 0 (h1 + h2)
  have hB := ps_shifted_cubic_sqrt_branch hp5 a b h1 h2
  have hu_sq : u ^ 2 = cf 0 * cf (h1 + h2) := psSqrt1_sq hp5 hA.1
  have hv_sq : v ^ 2 = cf h1 * cf h2 := psSqrt1_sq hp5 hB.1
  set rA : PowerSeries (ZMod p) :=
    cf 0 + cf (h1 + h2) - PowerSeries.C (dA ^ 2) *
      (PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C (0 + (h1 + h2)) * PowerSeries.X ^ 3)
  set rB : PowerSeries (ZMod p) :=
    cf h1 + cf h2 - PowerSeries.C (dB ^ 2) *
      (PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C (h1 + h2) * PowerSeries.X ^ 3)
  have hRps : ((recipPoly 3 Rpoly : (ZMod p)[X]) : PowerSeries (ZMod p)) =
      PowerSeries.C (dB ^ 2) * rA - PowerSeries.C (dA ^ 2) * rB := by
    have hR_rec : recipPoly 3 Rpoly = C (dB ^ 2) * (recipPoly 3 f0 + recipPoly 3 f3) -
        C (dA ^ 2) * (recipPoly 3 f1 + recipPoly 3 f2) := by
      simp only [Rpoly, recipPoly_sub, recipPoly_C_mul, recipPoly_add]
    rw [hR_rec]
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_C,
      rA, rB, cf, f0, f1, f2, f3]
    rw [show (0 : ZMod p) + (h1 + h2) = h1 + h2 from zero_add _]; ring
  have hf03_rec : recipPoly 6 f03 = recipPoly 3 f0 * recipPoly 3 f3 :=
    recipPoly_mul_eq (M := 3) (N := 3) rfl hf0d hf3d
  have hf12_rec : recipPoly 6 f12 = recipPoly 3 f1 * recipPoly 3 f2 :=
    recipPoly_mul_eq (M := 3) (N := 3) rfl hf1d hf2d
  have hinn_rec : recipPoly 6 inn =
      recipPoly 3 Rpoly ^ 2 - C (4 * dB ^ 4) * (recipPoly 3 f0 * recipPoly 3 f3) -
        C (4 * dA ^ 4) * (recipPoly 3 f1 * recipPoly 3 f2) := by
    change recipPoly 6 (Rpoly ^ 2 - C (4 * dB ^ 4) * f03 - C (4 * dA ^ 4) * f12) = _
    rw [recipPoly_sub, recipPoly_sub, recipPoly_sq_eq (M := 3) rfl hRd,
      recipPoly_C_mul, recipPoly_C_mul, hf03_rec, hf12_rec]
  have hphi_rec : recipPoly 12 (tildePhi0 a b h1 h2) =
      recipPoly 6 inn ^ 2 - C (64 * dA ^ 4 * dB ^ 4) * (recipPoly 6 f03 * recipPoly 6 f12) := by
    change recipPoly 12 (inn ^ 2 - C (64 * dA ^ 4 * dB ^ 4) * (f03 * f12)) = _
    rw [recipPoly_sub, recipPoly_sq_eq (M := 6) rfl hinnd, recipPoly_C_mul,
      recipPoly_mul_eq (M := 6) (N := 6) rfl hf03d hf12d]
  have hphi_fac : ((recipPoly 12 (tildePhi0 a b h1 h2) : (ZMod p)[X]) : PowerSeries (ZMod p)) =
      (PowerSeries.C (dB ^ 2) * (rA - PowerSeries.C 2 * u) - PowerSeries.C (dA ^ 2) * (rB - PowerSeries.C 2 * v)) *
      ((PowerSeries.C (dB ^ 2) * (rA + PowerSeries.C 2 * u) - PowerSeries.C (dA ^ 2) * (rB + PowerSeries.C 2 * v)) *
       ((PowerSeries.C (dB ^ 2) * (rA - PowerSeries.C 2 * u) - PowerSeries.C (dA ^ 2) * (rB + PowerSeries.C 2 * v)) *
        (PowerSeries.C (dB ^ 2) * (rA + PowerSeries.C 2 * u) - PowerSeries.C (dA ^ 2) * (rB - PowerSeries.C 2 * v)))) := by
    rw [hphi_rec, hinn_rec, hf03_rec, hf12_rec]
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, hRps]
    have hu2' : ((recipPoly 3 f0 : (ZMod p)[X]) : PowerSeries (ZMod p)) *
        ((recipPoly 3 f3 : (ZMod p)[X]) : PowerSeries (ZMod p)) = u ^ 2 := hu_sq.symm
    have hv2' : ((recipPoly 3 f1 : (ZMod p)[X]) : PowerSeries (ZMod p)) *
        ((recipPoly 3 f2 : (ZMod p)[X]) : PowerSeries (ZMod p)) = v ^ 2 := hv_sq.symm
    rw [hu2', hv2']
    simp only [map_mul, map_pow, map_ofNat]
    ring
  -- Compute the 4 branch orders (`4, 0, 0, 0`) and leading coefficients!
  set Hpp := PowerSeries.C (dB ^ 2) * (rA - PowerSeries.C 2 * u) - PowerSeries.C (dA ^ 2) * (rB - PowerSeries.C 2 * v)
  set Hmm := PowerSeries.C (dB ^ 2) * (rA + PowerSeries.C 2 * u) - PowerSeries.C (dA ^ 2) * (rB + PowerSeries.C 2 * v)
  set Hpm := PowerSeries.C (dB ^ 2) * (rA - PowerSeries.C 2 * u) - PowerSeries.C (dA ^ 2) * (rB + PowerSeries.C 2 * v)
  set Hmp := PowerSeries.C (dB ^ 2) * (rA + PowerSeries.C 2 * u) - PowerSeries.C (dA ^ 2) * (rB - PowerSeries.C 2 * v)
  have hHpp_zero : ∀ k < 4, PowerSeries.coeff k Hpp = 0 := by
    intro k hk
    dsimp only [Hpp]
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    rcases k with _ | _ | _ | _ | k'
    · have hA0 := hA.2.2.1 0 (by decide); have hB0 := hB.2.2.1 0 (by decide)
      dsimp only at hA0 hB0; rw [sub_zero] at hA0
      rw [hA0, hB0]; ring
    · have hA1 := hA.2.2.1 1 (by decide); have hB1 := hB.2.2.1 1 (by decide)
      dsimp only at hA1 hB1; rw [sub_zero] at hA1
      rw [hA1, hB1]; ring
    · have hA2 := hA.2.2.2.1; have hB2 := hB.2.2.2.1
      dsimp only at hA2 hB2; rw [sub_zero] at hA2
      rw [hA2, hB2]; dsimp only [dA, dB]; ring
    · have hA3 := hA.2.2.2.2.1; have hB3 := hB.2.2.2.2.1
      dsimp only at hA3 hB3; rw [sub_zero] at hA3
      change dB ^ 2 * PowerSeries.coeff 3 (rA - PowerSeries.C 2 * u) -
        dA ^ 2 * PowerSeries.coeff 3 (rB - PowerSeries.C 2 * v) = 0
      rw [hA3, hB3]; dsimp only [dA, dB]; ring
    · omega
  have hHpp4 : PowerSeries.coeff 4 Hpp = -3 * h1 * h2 * dA ^ 2 * dB ^ 2 * (16 : ZMod p)⁻¹ := by
    dsimp only [Hpp]
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    have hA4 := hA.2.2.2.2.2; have hB4 := hB.2.2.2.2.2
    dsimp only at hA4 hB4; rw [sub_zero] at hA4
    rw [hA4, hB4]; dsimp only [dA, dB]; field_simp [h16_ne, h64_ne]; ring
  have hHmm0 : PowerSeries.coeff 0 Hmm = 4 * (dB ^ 2 - dA ^ 2) := by
    dsimp only [Hmm]
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    have hA0 := hA.2.1; have hB0 := hB.2.1
    dsimp only at hA0 hB0; rw [sub_zero] at hA0
    rw [hA0, hB0]; ring
  have hHpm0 : PowerSeries.coeff 0 Hpm = -4 * dA ^ 2 := by
    dsimp only [Hpm]
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    have hA0 := hA.2.2.1 0 (by decide); have hB0 := hB.2.1
    dsimp only at hA0 hB0; rw [sub_zero] at hA0
    rw [hA0, hB0]; ring
  have hHmp0 : PowerSeries.coeff 0 Hmp = 4 * dB ^ 2 := by
    dsimp only [Hmp]
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    have hA0 := hA.2.1; have hB0 := hB.2.2.1 0 (by decide)
    dsimp only at hA0 hB0; rw [sub_zero] at hA0
    rw [hA0, hB0]; ring
  have hprod := ps_mul_order_and_coeff hHpp_zero (m := 4) (n := 0) (g := Hmm * (Hpm * Hmp))
    (fun _ hj => absurd hj (Nat.not_lt_zero _))
  refine poly_deg_and_lc_of_recipPS hphid (by decide : 4 ≤ 12) hlc_ne ?_ ?_
  · rw [hphi_fac]; exact hprod.1
  · rw [hphi_fac, show (4 : ℕ) = 4 + 0 from rfl, hprod.2,
      PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      hHpp4, hHmm0, hHpm0, hHmp0]
    dsimp only [dA, dB]; field_simp [h16_ne]; ring

/-- Abstract power-series branch of `recipPoly 12 G` in `tildePhiQ_deg_and_lc`. -/
private noncomputable def psSemaevBranch {R : Type*} [CommRing R] (a b xQ dA2 dB2 : R)
    (XAu XBv : PowerSeries R) : PowerSeries R :=
  let t : PowerSeries R := PowerSeries.X
  let S := PowerSeries.C dB2 * XAu + PowerSeries.C dA2 * XBv
  (XAu * XBv + PowerSeries.C xQ * t ^ 3 * S - PowerSeries.C (a * dA2 * dB2) * t ^ 6) ^ 2 -
  PowerSeries.C 4 * (PowerSeries.C xQ * (XAu * XBv) + PowerSeries.C (b * dA2 * dB2) * t ^ 6) *
    (S + PowerSeries.C (dA2 * dB2 * xQ) * t ^ 3) * t ^ 3

private theorem ps_coeff_mul_X_pow_zero {R : Type*} [CommRing R] (m : ℕ) (φ : PowerSeries R)
    {k : ℕ} (hk : k < m) : PowerSeries.coeff k (φ * PowerSeries.X ^ m) = 0 :=
  (ps_mul_order_and_coeff (f := φ) (g := PowerSeries.X ^ m) (m := 0) (n := m)
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun j hj => by rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)])).1 k (by omega)

private theorem ps_coeff_X_pow_mul_zero {R : Type*} [CommRing R] (m : ℕ) (φ : PowerSeries R)
    {k : ℕ} (hk : k < m) : PowerSeries.coeff k (PowerSeries.X ^ m * φ) = 0 := by
  rw [mul_comm]; exact ps_coeff_mul_X_pow_zero m φ hk

private theorem psSemaevBranch_ord8 {R : Type*} [CommRing R] (a b xQ dA2 dB2 cA cB : R)
    {XAu XBv : PowerSeries R}
    (hA0 : ∀ k < 2, PowerSeries.coeff k XAu = 0) (hA2 : PowerSeries.coeff 2 XAu = cA)
    (hB0 : ∀ k < 2, PowerSeries.coeff k XBv = 0) (hB2 : PowerSeries.coeff 2 XBv = cB) :
    (∀ k < 8, PowerSeries.coeff k (psSemaevBranch a b xQ dA2 dB2 XAu XBv) = 0) ∧
    PowerSeries.coeff 8 (psSemaevBranch a b xQ dA2 dB2 XAu XBv) = (cA * cB) ^ 2 := by
  unfold psSemaevBranch; dsimp only
  set S := PowerSeries.C dB2 * XAu + PowerSeries.C dA2 * XBv
  have hAB := ps_mul_order_and_coeff hA0 hB0
  have hS_ord : ∀ k < 2, PowerSeries.coeff k S = 0 := fun k hk => by
    dsimp only [S]
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hA0 k hk, hB0 k hk]; ring
  have ht3S : ∀ k < 5, PowerSeries.coeff k (PowerSeries.C xQ * PowerSeries.X ^ 3 * S) = 0 := fun k hk => by
    rw [mul_assoc, PowerSeries.coeff_C_mul]
    have h := (ps_mul_order_and_coeff (f := PowerSeries.X ^ 3) (g := S) (m := 3) (n := 2)
      (fun j hj => by rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)]) hS_ord).1 k hk
    rw [h, mul_zero]
  have hT1_ord : ∀ k < 4, PowerSeries.coeff k
      (XAu * XBv + PowerSeries.C xQ * PowerSeries.X ^ 3 * S - PowerSeries.C (a * dA2 * dB2) * PowerSeries.X ^ 6) = 0 := fun k hk => by
    rw [map_sub, map_add, hAB.1 k hk, ht3S k (by omega), ps_coeff_mul_X_pow_zero 6 _ (by omega)]; ring
  have hT1_4 : PowerSeries.coeff 4
      (XAu * XBv + PowerSeries.C xQ * PowerSeries.X ^ 3 * S - PowerSeries.C (a * dA2 * dB2) * PowerSeries.X ^ 6) = cA * cB := by
    rw [map_sub, map_add, show (4 : ℕ) = 2 + 2 by decide, hAB.2, hA2, hB2,
      ht3S 4 (by decide), ps_coeff_mul_X_pow_zero 6 _ (by decide)]; ring
  have hT1_sq := ps_mul_order_and_coeff hT1_ord hT1_ord
  rw [← sq] at hT1_sq
  have hT2_ord : ∀ k < 9, PowerSeries.coeff k
      (PowerSeries.C 4 * (PowerSeries.C xQ * (XAu * XBv) + PowerSeries.C (b * dA2 * dB2) * PowerSeries.X ^ 6) *
        (S + PowerSeries.C (dA2 * dB2 * xQ) * PowerSeries.X ^ 3) * PowerSeries.X ^ 3) = 0 := fun k hk => by
    have hfac1 : ∀ j < 4, PowerSeries.coeff j
        (PowerSeries.C xQ * (XAu * XBv) + PowerSeries.C (b * dA2 * dB2) * PowerSeries.X ^ 6) = 0 := fun j hj => by
      rw [map_add, PowerSeries.coeff_C_mul, hAB.1 j hj, mul_zero, ps_coeff_mul_X_pow_zero 6 _ (by omega), add_zero]
    have hfac2 : ∀ j < 2, PowerSeries.coeff j (S + PowerSeries.C (dA2 * dB2 * xQ) * PowerSeries.X ^ 3) = 0 := fun j hj => by
      rw [map_add, hS_ord j hj, ps_coeff_mul_X_pow_zero 3 _ (by omega), add_zero]
    have h12 := (ps_mul_order_and_coeff hfac1 hfac2).1
    have h123 := (ps_mul_order_and_coeff (g := PowerSeries.X ^ 3) (m := 6) (n := 3) h12
      (fun j hj => by rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)])).1 k hk
    have hrew : PowerSeries.C 4 * (PowerSeries.C xQ * (XAu * XBv) + PowerSeries.C (b * dA2 * dB2) * PowerSeries.X ^ 6) *
        (S + PowerSeries.C (dA2 * dB2 * xQ) * PowerSeries.X ^ 3) * PowerSeries.X ^ 3 =
        PowerSeries.C 4 * ((PowerSeries.C xQ * (XAu * XBv) + PowerSeries.C (b * dA2 * dB2) * PowerSeries.X ^ 6) *
          (S + PowerSeries.C (dA2 * dB2 * xQ) * PowerSeries.X ^ 3) * PowerSeries.X ^ 3) := by ring
    rw [hrew, PowerSeries.coeff_C_mul, h123, mul_zero]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [map_sub, hT1_sq.1 k hk, hT2_ord k (by omega), sub_zero]
  · rw [map_sub, show (8 : ℕ) = 4 + 4 by decide, hT1_sq.2, hT1_4, hT2_ord 8 (by decide), sub_zero, sq]

private theorem psSemaevBranch_ord4_L {R : Type*} [CommRing R] (a b xQ dA2 dB2 cA0 cB2 : R)
    {XAu XBv : PowerSeries R}
    (hA0 : PowerSeries.coeff 0 XAu = cA0)
    (hB0 : ∀ k < 2, PowerSeries.coeff k XBv = 0) (hB2 : PowerSeries.coeff 2 XBv = cB2) :
    (∀ k < 4, PowerSeries.coeff k (psSemaevBranch a b xQ dA2 dB2 XAu XBv) = 0) ∧
    PowerSeries.coeff 4 (psSemaevBranch a b xQ dA2 dB2 XAu XBv) = (cA0 * cB2) ^ 2 := by
  unfold psSemaevBranch; dsimp only
  set S := PowerSeries.C dB2 * XAu + PowerSeries.C dA2 * XBv
  have hAB := ps_mul_order_and_coeff (f := XAu) (g := XBv) (m := 0) (n := 2)
    (fun _ hi => absurd hi (Nat.not_lt_zero _)) hB0
  have hT1_ord : ∀ k < 2, PowerSeries.coeff k
      (XAu * XBv + PowerSeries.C xQ * PowerSeries.X ^ 3 * S - PowerSeries.C (a * dA2 * dB2) * PowerSeries.X ^ 6) = 0 := fun k hk => by
    rw [map_sub, map_add, hAB.1 k hk, mul_assoc, PowerSeries.coeff_C_mul, ps_coeff_X_pow_mul_zero 3 _ (by omega),
      mul_zero, ps_coeff_mul_X_pow_zero 6 _ (by omega)]; ring
  have hT1_2 : PowerSeries.coeff 2
      (XAu * XBv + PowerSeries.C xQ * PowerSeries.X ^ 3 * S - PowerSeries.C (a * dA2 * dB2) * PowerSeries.X ^ 6) = cA0 * cB2 := by
    rw [map_sub, map_add, show (2 : ℕ) = 0 + 2 by decide, hAB.2, hA0, hB2,
      mul_assoc, PowerSeries.coeff_C_mul, ps_coeff_X_pow_mul_zero 3 _ (by decide), mul_zero,
      ps_coeff_mul_X_pow_zero 6 _ (by decide)]; ring
  have hT1_sq := ps_mul_order_and_coeff hT1_ord hT1_ord
  rw [← sq] at hT1_sq
  have hT2_ord : ∀ k < 5, PowerSeries.coeff k
      (PowerSeries.C 4 * (PowerSeries.C xQ * (XAu * XBv) + PowerSeries.C (b * dA2 * dB2) * PowerSeries.X ^ 6) *
        (S + PowerSeries.C (dA2 * dB2 * xQ) * PowerSeries.X ^ 3) * PowerSeries.X ^ 3) = 0 := fun k hk => by
    have hfac1 : ∀ j < 2, PowerSeries.coeff j
        (PowerSeries.C xQ * (XAu * XBv) + PowerSeries.C (b * dA2 * dB2) * PowerSeries.X ^ 6) = 0 := fun j hj => by
      rw [map_add, PowerSeries.coeff_C_mul, hAB.1 j hj, mul_zero, ps_coeff_mul_X_pow_zero 6 _ (by omega), add_zero]
    have h1t := (ps_mul_order_and_coeff (g := PowerSeries.X ^ 3) (m := 2) (n := 3) hfac1
      (fun i hi => by rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)])).1
    have h12 := (ps_mul_order_and_coeff (g := S + PowerSeries.C (dA2 * dB2 * xQ) * PowerSeries.X ^ 3)
      (m := 5) (n := 0) h1t (fun _ hj => absurd hj (Nat.not_lt_zero _))).1 k hk
    have hrew : PowerSeries.C 4 * (PowerSeries.C xQ * (XAu * XBv) + PowerSeries.C (b * dA2 * dB2) * PowerSeries.X ^ 6) *
        (S + PowerSeries.C (dA2 * dB2 * xQ) * PowerSeries.X ^ 3) * PowerSeries.X ^ 3 =
        PowerSeries.C 4 * (((PowerSeries.C xQ * (XAu * XBv) + PowerSeries.C (b * dA2 * dB2) * PowerSeries.X ^ 6) * PowerSeries.X ^ 3) *
          (S + PowerSeries.C (dA2 * dB2 * xQ) * PowerSeries.X ^ 3)) := by ring
    rw [hrew, PowerSeries.coeff_C_mul, h12, mul_zero]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [map_sub, hT1_sq.1 k hk, hT2_ord k (by omega), sub_zero]
  · rw [map_sub, show (4 : ℕ) = 2 + 2 by decide, hT1_sq.2, hT1_2, hT2_ord 4 (by decide), sub_zero, sq]

private theorem psSemaevBranch_ord4_R {R : Type*} [CommRing R] (a b xQ dA2 dB2 cA2 cB0 : R)
    {XAu XBv : PowerSeries R}
    (hA0 : ∀ k < 2, PowerSeries.coeff k XAu = 0) (hA2 : PowerSeries.coeff 2 XAu = cA2)
    (hB0 : PowerSeries.coeff 0 XBv = cB0) :
    (∀ k < 4, PowerSeries.coeff k (psSemaevBranch a b xQ dA2 dB2 XAu XBv) = 0) ∧
    PowerSeries.coeff 4 (psSemaevBranch a b xQ dA2 dB2 XAu XBv) = (cA2 * cB0) ^ 2 := by
  have hsym : psSemaevBranch a b xQ dA2 dB2 XAu XBv = psSemaevBranch a b xQ dB2 dA2 XBv XAu := by
    unfold psSemaevBranch; dsimp only; simp only [map_mul]; ring
  rw [hsym, mul_comm cA2 cB0]
  exact psSemaevBranch_ord4_L a b xQ dB2 dA2 cB0 cA2 hB0 hA0 hA2

private theorem psSemaevBranch_ord0 {R : Type*} [CommRing R] (a b xQ dA2 dB2 cA0 cB0 : R)
    {XAu XBv : PowerSeries R}
    (hA0 : PowerSeries.coeff 0 XAu = cA0) (hB0 : PowerSeries.coeff 0 XBv = cB0) :
    PowerSeries.coeff 0 (psSemaevBranch a b xQ dA2 dB2 XAu XBv) = (cA0 * cB0) ^ 2 := by
  unfold psSemaevBranch; dsimp only
  rw [map_sub, ps_coeff_mul_X_pow_zero 3 _ (by decide), sub_zero, sq, PowerSeries.coeff_mul,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  have h0 : PowerSeries.coeff 0
      (XAu * XBv + PowerSeries.C xQ * PowerSeries.X ^ 3 * (PowerSeries.C dB2 * XAu + PowerSeries.C dA2 * XBv) -
        PowerSeries.C (a * dA2 * dB2) * PowerSeries.X ^ 6) = cA0 * cB0 := by
    rw [map_sub, map_add, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      hA0, hB0, mul_assoc, PowerSeries.coeff_C_mul, ps_coeff_X_pow_mul_zero 3 _ (by decide),
      ps_coeff_mul_X_pow_zero 6 _ (by decide)]; ring
  rw [h0]; ring

private noncomputable def recipBiqEvalB {R : Type*} [CommRing R]
    (m : ℕ) (u' v' : PowerSeries R) (A : R[X] × R[X] × R[X] × R[X]) : PowerSeries R :=
  ((recipPoly m A.1 : R[X]) : PowerSeries R) +
  ((recipPoly (m - 3) A.2.1 : R[X]) : PowerSeries R) * u' +
  ((recipPoly (m - 3) A.2.2.1 : R[X]) : PowerSeries R) * v' +
  ((recipPoly (m - 6) A.2.2.2 : R[X]) : PowerSeries R) * u' * v'

private theorem recipBiqEvalB_mul {R : Type*} [CommRing R]
    {f03 f12 : R[X]} (hf03d : ∀ k > 6, f03.coeff k = 0) (hf12d : ∀ k > 6, f12.coeff k = 0)
    {m n : ℕ} (hm : 6 ≤ m) (hn : 6 ≤ n) (u' v' : PowerSeries R)
    (hr03 : ((recipPoly 6 f03 : R[X]) : PowerSeries R) = u' ^ 2)
    (hr12 : ((recipPoly 6 f12 : R[X]) : PowerSeries R) = v' ^ 2)
    {A B : R[X] × R[X] × R[X] × R[X]}
    (ha0 : ∀ k > m, A.1.coeff k = 0) (ha1 : ∀ k > m - 3, A.2.1.coeff k = 0)
    (ha2 : ∀ k > m - 3, A.2.2.1.coeff k = 0) (ha3 : ∀ k > m - 6, A.2.2.2.coeff k = 0)
    (hb0 : ∀ k > n, B.1.coeff k = 0) (hb1 : ∀ k > n - 3, B.2.1.coeff k = 0)
    (hb2 : ∀ k > n - 3, B.2.2.1.coeff k = 0) (hb3 : ∀ k > n - 6, B.2.2.2.coeff k = 0) :
    recipBiqEvalB (m + n) u' v' (biqMul f03 f12 A B) =
      recipBiqEvalB m u' v' A * recipBiqEvalB n u' v' B := by
  rcases A with ⟨a0, a1, a2, a3⟩; rcases B with ⟨b0, b1, b2, b3⟩
  dsimp only [recipBiqEvalB, biqMul]
  simp only [recipPoly_add, Polynomial.coe_add]
  rw [recipPoly_mul_eq rfl ha0 hb0,
    recipPoly_mul_eq (M := (m - 3) + (n - 3)) (N := 6) (by omega) (coeff_mul_eq_zero_of_gt ha1 hb1) hf03d,
    recipPoly_mul_eq rfl ha1 hb1,
    recipPoly_mul_eq (M := (m - 3) + (n - 3)) (N := 6) (by omega) (coeff_mul_eq_zero_of_gt ha2 hb2) hf12d,
    recipPoly_mul_eq rfl ha2 hb2,
    recipPoly_mul_eq (M := (m - 6) + (n - 6) + 6) (N := 6) (by omega)
      (coeff_mul_eq_zero_of_gt (coeff_mul_eq_zero_of_gt ha3 hb3) hf03d) hf12d,
    recipPoly_mul_eq rfl (coeff_mul_eq_zero_of_gt ha3 hb3) hf03d,
    recipPoly_mul_eq rfl ha3 hb3,
    recipPoly_mul_eq (by omega : m + (n - 3) = m + n - 3) ha0 hb1,
    recipPoly_mul_eq (by omega : (m - 3) + n = m + n - 3) ha1 hb0,
    recipPoly_mul_eq (by omega : (m - 3) + (n - 6) + 6 = m + n - 3) (coeff_mul_eq_zero_of_gt ha2 hb3) hf12d,
    recipPoly_mul_eq rfl ha2 hb3,
    recipPoly_mul_eq (by omega : (m - 6) + (n - 3) + 6 = m + n - 3) (coeff_mul_eq_zero_of_gt ha3 hb2) hf12d,
    recipPoly_mul_eq rfl ha3 hb2,
    recipPoly_mul_eq (by omega : m + (n - 3) = m + n - 3) ha0 hb2,
    recipPoly_mul_eq (by omega : (m - 3) + n = m + n - 3) ha2 hb0,
    recipPoly_mul_eq (by omega : (m - 3) + (n - 6) + 6 = m + n - 3) (coeff_mul_eq_zero_of_gt ha1 hb3) hf03d,
    recipPoly_mul_eq rfl ha1 hb3,
    recipPoly_mul_eq (by omega : (m - 6) + (n - 3) + 6 = m + n - 3) (coeff_mul_eq_zero_of_gt ha3 hb1) hf03d,
    recipPoly_mul_eq rfl ha3 hb1,
    recipPoly_mul_eq (by omega : m + (n - 6) = m + n - 6) ha0 hb3,
    recipPoly_mul_eq (by omega : (m - 6) + n = m + n - 6) ha3 hb0,
    recipPoly_mul_eq (by omega : (m - 3) + (n - 3) = m + n - 6) ha1 hb2,
    recipPoly_mul_eq (by omega : (m - 3) + (n - 3) = m + n - 6) ha2 hb1]
  simp only [Polynomial.coe_mul, hr03, hr12]; ring

private theorem recipBiqNorm4_fac {R : Type*} [CommRing R]
    {f03 f12 : R[X]} (hf03d : ∀ k > 6, f03.coeff k = 0) (hf12d : ∀ k > 6, f12.coeff k = 0)
    (u v : PowerSeries R)
    (hr03 : ((recipPoly 6 f03 : R[X]) : PowerSeries R) = u ^ 2)
    (hr12 : ((recipPoly 6 f12 : R[X]) : PowerSeries R) = v ^ 2)
    {G : R[X] × R[X] × R[X] × R[X]}
    (hG0 : ∀ k > 12, G.1.coeff k = 0) (hG1 : ∀ k > 9, G.2.1.coeff k = 0)
    (hG2 : ∀ k > 9, G.2.2.1.coeff k = 0) (hG3 : ∀ k > 6, G.2.2.2.coeff k = 0) :
    ((recipPoly 48 (biqNorm4 f03 f12 G) : R[X]) : PowerSeries R) =
      recipBiqEvalB 12 u v G * (recipBiqEvalB 12 (-u) v G *
        (recipBiqEvalB 12 u (-v) G * recipBiqEvalB 12 (-u) (-v) G)) := by
  set P := G.1 ^ 2 + G.2.1 ^ 2 * f03 - G.2.2.1 ^ 2 * f12 - G.2.2.2 ^ 2 * (f03 * f12)
  set Q := C 2 * (G.1 * G.2.1 - G.2.2.1 * G.2.2.2 * f12)
  have hPd : ∀ k > 24, P.coeff k = 0 :=
    coeff_sub_eq_zero_of_gt
      (coeff_sub_eq_zero_of_gt
        (coeff_add_eq_zero_of_gt (coeff_sq_eq_zero_of_gt hG0)
          (coeff_mul_eq_zero_of_gt (coeff_sq_eq_zero_of_gt hG1) hf03d))
        (coeff_mul_eq_zero_of_gt (coeff_sq_eq_zero_of_gt hG2) hf12d))
      (coeff_mul_eq_zero_of_gt (coeff_sq_eq_zero_of_gt hG3) (coeff_mul_eq_zero_of_gt hf03d hf12d))
  have hQd : ∀ k > 21, Q.coeff k = 0 :=
    coeff_C_mul_eq_zero_of_gt _ (coeff_sub_eq_zero_of_gt
      (coeff_mul_eq_zero_of_gt hG0 hG1)
      (coeff_mul_eq_zero_of_gt (coeff_mul_eq_zero_of_gt hG2 hG3) hf12d))
  have hrec : recipPoly 48 (biqNorm4 f03 f12 G) =
      recipPoly 24 P ^ 2 - recipPoly 21 Q ^ 2 * recipPoly 6 f03 := by
    change recipPoly 48 (P ^ 2 - Q ^ 2 * f03) = _
    rw [recipPoly_sub, recipPoly_sq_eq (M := 24) rfl hPd,
      recipPoly_mul_eq (M := 42) (N := 6) rfl (coeff_sq_eq_zero_of_gt hQd) hf03d,
      recipPoly_sq_eq (M := 21) rfl hQd]
  have hrecP : recipPoly 24 P =
      recipPoly 12 G.1 ^ 2 + recipPoly 9 G.2.1 ^ 2 * recipPoly 6 f03 -
      recipPoly 9 G.2.2.1 ^ 2 * recipPoly 6 f12 -
      recipPoly 6 G.2.2.2 ^ 2 * (recipPoly 6 f03 * recipPoly 6 f12) := by
    dsimp only [P]
    rw [recipPoly_sub, recipPoly_sub, recipPoly_add,
      recipPoly_sq_eq (M := 12) rfl hG0,
      recipPoly_mul_eq (M := 18) (N := 6) rfl (coeff_sq_eq_zero_of_gt hG1) hf03d,
      recipPoly_sq_eq (M := 9) rfl hG1,
      recipPoly_mul_eq (M := 18) (N := 6) rfl (coeff_sq_eq_zero_of_gt hG2) hf12d,
      recipPoly_sq_eq (M := 9) rfl hG2,
      recipPoly_mul_eq (M := 12) (N := 12) rfl (coeff_sq_eq_zero_of_gt hG3) (coeff_mul_eq_zero_of_gt hf03d hf12d),
      recipPoly_sq_eq (M := 6) rfl hG3,
      recipPoly_mul_eq (M := 6) (N := 6) rfl hf03d hf12d]
  have hrecQ : recipPoly 21 Q =
      C 2 * (recipPoly 12 G.1 * recipPoly 9 G.2.1 -
        recipPoly 9 G.2.2.1 * recipPoly 6 G.2.2.2 * recipPoly 6 f12) := by
    dsimp only [Q]
    rw [recipPoly_C_mul, recipPoly_sub,
      recipPoly_mul_eq (M := 12) (N := 9) rfl hG0 hG1,
      recipPoly_mul_eq (M := 15) (N := 6) rfl (coeff_mul_eq_zero_of_gt hG2 hG3) hf12d,
      recipPoly_mul_eq (M := 9) (N := 6) rfl hG2 hG3]
  rw [hrec, hrecP, hrecQ]
  simp only [recipBiqEvalB, show (12 - 3 : ℕ) = 9 from rfl, show (12 - 6 : ℕ) = 6 from rfl,
    Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul,
    Polynomial.coe_pow, Polynomial.coe_C, hr03, hr12]
  simp only [map_ofNat]
  ring

/-- Weighted degree bounds and 4-branch power-series evaluation of `tildePhiQTuple`. -/
private theorem tildePhiQTuple_deg_and_branch {p : ℕ} [Fact p.Prime]
    (a b xQ h1 h2 : ZMod p) :
    let G := tildePhiQTuple a b xQ h1 h2
    let cf : ZMod p → PowerSeries (ZMod p) := fun s =>
      (recipPoly 3 (swCubicPoly a b s) : PowerSeries (ZMod p))
    let dA2 := (h1 + h2) ^ 2
    let dB2 := (h2 - h1) ^ 2
    let rAps : PowerSeries (ZMod p) :=
      cf 0 + cf (h1 + h2) - PowerSeries.C dA2 *
        (PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C (0 + (h1 + h2)) * PowerSeries.X ^ 3)
    let rBps : PowerSeries (ZMod p) :=
      cf h1 + cf h2 - PowerSeries.C dB2 *
        (PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C (h1 + h2) * PowerSeries.X ^ 3)
    ((∀ k > 12, G.1.coeff k = 0) ∧ (∀ k > 9, G.2.1.coeff k = 0) ∧
     (∀ k > 9, G.2.2.1.coeff k = 0) ∧ (∀ k > 6, G.2.2.2.coeff k = 0)) ∧
    (∀ (u' v' : PowerSeries (ZMod p)),
      u' ^ 2 = cf 0 * cf (h1 + h2) → v' ^ 2 = cf h1 * cf h2 →
      recipBiqEvalB 12 u' v' G =
        psSemaevBranch a b xQ dA2 dB2 (rAps - PowerSeries.C 2 * u') (rBps - PowerSeries.C 2 * v')) := by
  dsimp only
  set f0 := swCubicPoly a b (0 : ZMod p)
  set f1 := swCubicPoly a b h1
  set f2 := swCubicPoly a b h2
  set f3 := swCubicPoly a b (h1 + h2)
  set dA := h1 + h2
  set dB := h2 - h1
  set dA2 := dA ^ 2
  set dB2 := dB ^ 2
  set s3 := h1 + h2
  set f03 := f0 * f3
  set f12 := f1 * f2
  set rA := f0 + f3 - C dA2 * (C 2 * X + C s3)
  set rB := f1 + f2 - C dB2 * (C 2 * X + C s3)
  have hf0d : ∀ k > 3, f0.coeff k = 0 := fun _ hk => swCubicPoly_coeff_gt3 a b 0 hk
  have hf1d : ∀ k > 3, f1.coeff k = 0 := fun _ hk => swCubicPoly_coeff_gt3 a b h1 hk
  have hf2d : ∀ k > 3, f2.coeff k = 0 := fun _ hk => swCubicPoly_coeff_gt3 a b h2 hk
  have hf3d : ∀ k > 3, f3.coeff k = 0 := fun _ hk => swCubicPoly_coeff_gt3 a b (h1 + h2) hk
  have hf03d : ∀ k > 6, f03.coeff k = 0 := coeff_mul_eq_zero_of_gt hf0d hf3d
  have hf12d : ∀ k > 6, f12.coeff k = 0 := coeff_mul_eq_zero_of_gt hf1d hf2d
  have hlin_d : ∀ (c : ZMod p) k, k > 3 → (C c * (C 2 * X + C s3)).coeff k = 0 := fun c k hk => by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have h1 : (C 2 * X + C s3 : (ZMod p)[X]).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    exact lt_of_le_of_lt ((Polynomial.natDegree_C_mul_le _ _).trans h1) (by omega)
  have hrAd : ∀ k > 3, rA.coeff k = 0 :=
    coeff_sub_eq_zero_of_gt (coeff_add_eq_zero_of_gt hf0d hf3d) (hlin_d dA2)
  have hrBd : ∀ k > 3, rB.coeff k = 0 :=
    coeff_sub_eq_zero_of_gt (coeff_add_eq_zero_of_gt hf1d hf2d) (hlin_d dB2)
  have hC_d : ∀ (m : ℕ) (c : ZMod p) k, k > m → (C c : (ZMod p)[X]).coeff k = 0 := fun m c k hk => by
    rw [Polynomial.coeff_C, ite_eq_right (by omega)]
  have h0_d : ∀ (m : ℕ) k, k > m → (0 : (ZMod p)[X]).coeff k = 0 := fun _ k _ => Polynomial.coeff_zero k
  have hbiq_deg : ∀ {m n : ℕ} (hm : 6 ≤ m) (hn : 6 ≤ n) {A B : (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X]},
      (∀ k > m, A.1.coeff k = 0) → (∀ k > m - 3, A.2.1.coeff k = 0) →
      (∀ k > m - 3, A.2.2.1.coeff k = 0) → (∀ k > m - 6, A.2.2.2.coeff k = 0) →
      (∀ k > n, B.1.coeff k = 0) → (∀ k > n - 3, B.2.1.coeff k = 0) →
      (∀ k > n - 3, B.2.2.1.coeff k = 0) → (∀ k > n - 6, B.2.2.2.coeff k = 0) →
      (∀ k > m + n, (biqMul f03 f12 A B).1.coeff k = 0) ∧
      (∀ k > m + n - 3, (biqMul f03 f12 A B).2.1.coeff k = 0) ∧
      (∀ k > m + n - 3, (biqMul f03 f12 A B).2.2.1.coeff k = 0) ∧
      (∀ k > m + n - 6, (biqMul f03 f12 A B).2.2.2.coeff k = 0) := by
    intro m n hm hn ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
    dsimp only [biqMul]
    have hmul_le : ∀ {p1 p2 : (ZMod p)[X]} {d1 d2 d3 : ℕ},
        (∀ k > d1, p1.coeff k = 0) → (∀ k > d2, p2.coeff k = 0) → d1 + d2 ≤ d3 →
        ∀ k > d3, (p1 * p2).coeff k = 0 := fun h1 h2 hle k hk =>
      coeff_mul_eq_zero_of_gt h1 h2 k (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine coeff_add_eq_zero_of_gt (coeff_add_eq_zero_of_gt (coeff_add_eq_zero_of_gt
        (hmul_le ha0 hb0 le_rfl)
        (hmul_le (hmul_le ha1 hb1 le_rfl) hf03d (by omega)))
        (hmul_le (hmul_le ha2 hb2 le_rfl) hf12d (by omega)))
        (hmul_le (hmul_le (hmul_le ha3 hb3 le_rfl) hf03d le_rfl) hf12d (by omega))
    · refine coeff_add_eq_zero_of_gt (coeff_add_eq_zero_of_gt (coeff_add_eq_zero_of_gt
        (hmul_le ha0 hb1 (by omega)) (hmul_le ha1 hb0 (by omega)))
        (hmul_le (hmul_le ha2 hb3 le_rfl) hf12d (by omega)))
        (hmul_le (hmul_le ha3 hb2 le_rfl) hf12d (by omega))
    · refine coeff_add_eq_zero_of_gt (coeff_add_eq_zero_of_gt (coeff_add_eq_zero_of_gt
        (hmul_le ha0 hb2 (by omega)) (hmul_le ha2 hb0 (by omega)))
        (hmul_le (hmul_le ha1 hb3 le_rfl) hf03d (by omega)))
        (hmul_le (hmul_le ha3 hb1 le_rfl) hf03d (by omega))
    · refine coeff_add_eq_zero_of_gt (coeff_add_eq_zero_of_gt (coeff_add_eq_zero_of_gt
        (hmul_le ha0 hb3 (by omega)) (hmul_le ha3 hb0 (by omega)))
        (hmul_le ha1 hb2 (by omega)))
        (hmul_le ha2 hb1 (by omega))
  set XA : (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] := (rA, C (-2), 0, 0)
  set XB : (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] := (rB, 0, C (-2), 0)
  set XAB := biqMul f03 f12 XA XB
  have hXAB_d : (∀ k > 6, XAB.1.coeff k = 0) ∧ (∀ k > 3, XAB.2.1.coeff k = 0) ∧
      (∀ k > 3, XAB.2.2.1.coeff k = 0) ∧ (∀ k > 0, XAB.2.2.2.coeff k = 0) := by
    simp only [XAB, XA, XB, biqMul, zero_mul, mul_zero, add_zero, zero_add]
    refine ⟨coeff_mul_eq_zero_of_gt hrAd hrBd, coeff_mul_eq_zero_of_gt (hC_d 0 _) hrBd,
      coeff_mul_eq_zero_of_gt hrAd (hC_d 0 _), coeff_mul_eq_zero_of_gt (hC_d 0 _) (hC_d 0 _)⟩
  set Ssum : (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] :=
    (C dB2 * XA.1 + C dA2 * XB.1, C dB2 * XA.2.1 + C dA2 * XB.2.1,
     C dB2 * XA.2.2.1 + C dA2 * XB.2.2.1, C dB2 * XA.2.2.2 + C dA2 * XB.2.2.2)
  have hSsum_d : (∀ k > 6, Ssum.1.coeff k = 0) ∧ (∀ k > 3, Ssum.2.1.coeff k = 0) ∧
      (∀ k > 3, Ssum.2.2.1.coeff k = 0) ∧ (∀ k > 0, Ssum.2.2.2.coeff k = 0) := by
    refine ⟨coeff_add_eq_zero_of_gt (coeff_C_mul_eq_zero_of_gt _ fun k hk => hrAd k (by omega))
        (coeff_C_mul_eq_zero_of_gt _ fun k hk => hrBd k (by omega)),
      coeff_add_eq_zero_of_gt (coeff_C_mul_eq_zero_of_gt _ (hC_d 3 _)) (coeff_C_mul_eq_zero_of_gt _ (h0_d 3)),
      coeff_add_eq_zero_of_gt (coeff_C_mul_eq_zero_of_gt _ (h0_d 3)) (coeff_C_mul_eq_zero_of_gt _ (hC_d 3 _)),
      coeff_add_eq_zero_of_gt (coeff_C_mul_eq_zero_of_gt _ (h0_d 0)) (coeff_C_mul_eq_zero_of_gt _ (h0_d 0))⟩
  set term1 : (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] :=
    (XAB.1 + C xQ * Ssum.1 - C (a * dA2 * dB2), XAB.2.1 + C xQ * Ssum.2.1,
     XAB.2.2.1 + C xQ * Ssum.2.2.1, XAB.2.2.2 + C xQ * Ssum.2.2.2)
  set term2a : (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] :=
    (C xQ * XAB.1 + C (b * dA2 * dB2), C xQ * XAB.2.1, C xQ * XAB.2.2.1, C xQ * XAB.2.2.2)
  set term2b : (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] :=
    (Ssum.1 + C (dA2 * dB2 * xQ), Ssum.2.1, Ssum.2.2.1, Ssum.2.2.2)
  have ht1_d : (∀ k > 6, term1.1.coeff k = 0) ∧ (∀ k > 3, term1.2.1.coeff k = 0) ∧
      (∀ k > 3, term1.2.2.1.coeff k = 0) ∧ (∀ k > 0, term1.2.2.2.coeff k = 0) :=
    ⟨coeff_sub_eq_zero_of_gt (coeff_add_eq_zero_of_gt hXAB_d.1 (coeff_C_mul_eq_zero_of_gt _ hSsum_d.1)) (hC_d 6 _),
     coeff_add_eq_zero_of_gt hXAB_d.2.1 (coeff_C_mul_eq_zero_of_gt _ hSsum_d.2.1),
     coeff_add_eq_zero_of_gt hXAB_d.2.2.1 (coeff_C_mul_eq_zero_of_gt _ hSsum_d.2.2.1),
     coeff_add_eq_zero_of_gt hXAB_d.2.2.2 (coeff_C_mul_eq_zero_of_gt _ hSsum_d.2.2.2)⟩
  have ht2a_d : (∀ k > 6, term2a.1.coeff k = 0) ∧ (∀ k > 3, term2a.2.1.coeff k = 0) ∧
      (∀ k > 3, term2a.2.2.1.coeff k = 0) ∧ (∀ k > 0, term2a.2.2.2.coeff k = 0) :=
    ⟨coeff_add_eq_zero_of_gt (coeff_C_mul_eq_zero_of_gt _ hXAB_d.1) (hC_d 6 _),
     coeff_C_mul_eq_zero_of_gt _ hXAB_d.2.1,
     coeff_C_mul_eq_zero_of_gt _ hXAB_d.2.2.1,
     coeff_C_mul_eq_zero_of_gt _ hXAB_d.2.2.2⟩
  have ht2b_d : (∀ k > 6, term2b.1.coeff k = 0) ∧ (∀ k > 3, term2b.2.1.coeff k = 0) ∧
      (∀ k > 3, term2b.2.2.1.coeff k = 0) ∧ (∀ k > 0, term2b.2.2.2.coeff k = 0) :=
    ⟨coeff_add_eq_zero_of_gt hSsum_d.1 (hC_d 6 _), hSsum_d.2.1, hSsum_d.2.2.1, hSsum_d.2.2.2⟩
  have hsq1_d := hbiq_deg (m := 6) (n := 6) le_rfl le_rfl ht1_d.1 ht1_d.2.1 ht1_d.2.2.1 ht1_d.2.2.2
    ht1_d.1 ht1_d.2.1 ht1_d.2.2.1 ht1_d.2.2.2
  have hpr2_d := hbiq_deg (m := 6) (n := 6) le_rfl le_rfl ht2a_d.1 ht2a_d.2.1 ht2a_d.2.2.1 ht2a_d.2.2.2
    ht2b_d.1 ht2b_d.2.1 ht2b_d.2.2.1 ht2b_d.2.2.2
  set sq1 := biqMul f03 f12 term1 term1
  set pr2 := biqMul f03 f12 term2a term2b
  set G : (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] :=
    (sq1.1 - C 4 * pr2.1, sq1.2.1 - C 4 * pr2.2.1,
     sq1.2.2.1 - C 4 * pr2.2.2.1, sq1.2.2.2 - C 4 * pr2.2.2.2)
  have hG_eq : tildePhiQTuple a b xQ h1 h2 = G := rfl
  rw [hG_eq]
  have hGd : (∀ k > 12, G.1.coeff k = 0) ∧ (∀ k > 9, G.2.1.coeff k = 0) ∧
      (∀ k > 9, G.2.2.1.coeff k = 0) ∧ (∀ k > 6, G.2.2.2.coeff k = 0) :=
    ⟨coeff_sub_eq_zero_of_gt hsq1_d.1 (coeff_C_mul_eq_zero_of_gt _ hpr2_d.1),
     coeff_sub_eq_zero_of_gt hsq1_d.2.1 (coeff_C_mul_eq_zero_of_gt _ hpr2_d.2.1),
     coeff_sub_eq_zero_of_gt hsq1_d.2.2.1 (coeff_C_mul_eq_zero_of_gt _ hpr2_d.2.2.1),
     coeff_sub_eq_zero_of_gt hsq1_d.2.2.2 (coeff_C_mul_eq_zero_of_gt _ hpr2_d.2.2.2)⟩
  refine ⟨hGd, ?_⟩
  set cf : ZMod p → PowerSeries (ZMod p) := fun s =>
    (recipPoly 3 (swCubicPoly a b s) : PowerSeries (ZMod p))
  set rAps : PowerSeries (ZMod p) :=
    cf 0 + cf (h1 + h2) - PowerSeries.C dA2 *
      (PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C (0 + (h1 + h2)) * PowerSeries.X ^ 3)
  set rBps : PowerSeries (ZMod p) :=
    cf h1 + cf h2 - PowerSeries.C dB2 *
      (PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C (h1 + h2) * PowerSeries.X ^ 3)
  have hlin3 : ∀ (c : ZMod p), recipPoly 3 (C c * (C 2 * X + C s3)) =
      C c * (C 2 * X ^ 2 + C s3 * X ^ 3) := fun c => by
    rw [show C c * (C 2 * X + C s3) = C (c * 2) * X ^ 1 + C (c * s3) * X ^ 0 by
        simp only [map_mul, pow_one, pow_zero]; ring,
      recipPoly_add, recipPoly_C_mul_X_pow (by decide : 1 ≤ 3),
      recipPoly_C_mul_X_pow (by decide : 0 ≤ 3)]
    simp only [map_mul]; ring
  have hrA_rec : ((recipPoly 3 rA : (ZMod p)[X]) : PowerSeries (ZMod p)) = rAps := by
    have hr : recipPoly 3 rA = recipPoly 3 f0 + recipPoly 3 f3 - C dA2 * (C 2 * X ^ 2 + C s3 * X ^ 3) := by
      simp only [rA, recipPoly_sub, recipPoly_add, hlin3]
    rw [hr]
    simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_X, rAps, cf, f0, f3, s3, zero_add]
  have hrB_rec : ((recipPoly 3 rB : (ZMod p)[X]) : PowerSeries (ZMod p)) = rBps := by
    have hr : recipPoly 3 rB = recipPoly 3 f1 + recipPoly 3 f2 - C dB2 * (C 2 * X ^ 2 + C s3 * X ^ 3) := by
      simp only [rB, recipPoly_sub, recipPoly_add, hlin3]
    rw [hr]
    simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_X, rBps, cf, f1, f2, s3]
  have hf03_rec : recipPoly 6 f03 = recipPoly 3 f0 * recipPoly 3 f3 :=
    recipPoly_mul_eq (M := 3) (N := 3) rfl hf0d hf3d
  have hf12_rec : recipPoly 6 f12 = recipPoly 3 f1 * recipPoly 3 f2 :=
    recipPoly_mul_eq (M := 3) (N := 3) rfl hf1d hf2d
  let t := (PowerSeries.X : PowerSeries (ZMod p))
  let evalB := @recipBiqEvalB (ZMod p) _
  have hevalB_mul : ∀ {m n : ℕ} (hm : 6 ≤ m) (hn : 6 ≤ n) (u' v' : PowerSeries (ZMod p))
      (hu' : u' ^ 2 = cf 0 * cf (h1 + h2)) (hv' : v' ^ 2 = cf h1 * cf h2)
      {A B : (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X]},
      (∀ k > m, A.1.coeff k = 0) → (∀ k > m - 3, A.2.1.coeff k = 0) →
      (∀ k > m - 3, A.2.2.1.coeff k = 0) → (∀ k > m - 6, A.2.2.2.coeff k = 0) →
      (∀ k > n, B.1.coeff k = 0) → (∀ k > n - 3, B.2.1.coeff k = 0) →
      (∀ k > n - 3, B.2.2.1.coeff k = 0) → (∀ k > n - 6, B.2.2.2.coeff k = 0) →
      evalB (m + n) u' v' (biqMul f03 f12 A B) = evalB m u' v' A * evalB n u' v' B := by
    intro m n hm hn u' v' hu' hv' A B ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
    exact recipBiqEvalB_mul hf03d hf12d hm hn u' v'
      (by rw [hf03_rec, Polynomial.coe_mul, hu']) (by rw [hf12_rec, Polynomial.coe_mul, hv'])
      ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
  intro u' v' hu' hv'
  unfold psSemaevBranch; dsimp only
  have hGsub : evalB 12 u' v' G = evalB 12 u' v' sq1 - PowerSeries.C 4 * evalB 12 u' v' pr2 := by
    simp only [G, evalB, recipBiqEvalB, recipPoly_sub, recipPoly_C_mul, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_C]; ring
  rw [show recipBiqEvalB 12 u' v' G = evalB 12 u' v' G from rfl, hGsub,
    hevalB_mul le_rfl le_rfl u' v' hu' hv' ht1_d.1 ht1_d.2.1 ht1_d.2.2.1 ht1_d.2.2.2
      ht1_d.1 ht1_d.2.1 ht1_d.2.2.1 ht1_d.2.2.2,
    hevalB_mul le_rfl le_rfl u' v' hu' hv' ht2a_d.1 ht2a_d.2.1 ht2a_d.2.2.1 ht2a_d.2.2.2
      ht2b_d.1 ht2b_d.2.1 ht2b_d.2.2.1 ht2b_d.2.2.2]
  have hXAB_ev : evalB 6 u' v' XAB = (rAps - PowerSeries.C 2 * u') * (rBps - PowerSeries.C 2 * v') := by
    dsimp only [evalB, recipBiqEvalB, XAB, XA, XB, biqMul]
    simp only [zero_mul, mul_zero, add_zero, zero_add]
    change ((recipPoly 6 (rA * rB) : (ZMod p)[X]) : PowerSeries (ZMod p)) +
      ((recipPoly 3 (C (-2) * rB) : (ZMod p)[X]) : PowerSeries (ZMod p)) * u' +
      ((recipPoly 3 (rA * C (-2)) : (ZMod p)[X]) : PowerSeries (ZMod p)) * v' +
      ((recipPoly 0 (C (-2) * C (-2)) : (ZMod p)[X]) : PowerSeries (ZMod p)) * u' * v' = _
    have h04 : recipPoly 0 (C (-2 : ZMod p) * C (-2 : ZMod p)) = C (4 : ZMod p) := by
      rw [← map_mul, show (-2 : ZMod p) * (-2 : ZMod p) = 4 by ring, recipPoly_C, pow_zero, mul_one]
    rw [recipPoly_mul_eq (M := 3) (N := 3) rfl hrAd hrBd,
      recipPoly_C_mul 3 (-2) rB,
      show recipPoly 3 (rA * C (-2)) = C (-2) * recipPoly 3 rA by rw [mul_comm, recipPoly_C_mul],
      h04]
    simp only [Polynomial.coe_mul, Polynomial.coe_C, hrA_rec, hrB_rec]
    simp only [map_neg, map_ofNat]
    ring
  have hSsum_ev : evalB 6 u' v' Ssum =
      t ^ 3 * (PowerSeries.C dB2 * (rAps - PowerSeries.C 2 * u') +
               PowerSeries.C dA2 * (rBps - PowerSeries.C 2 * v')) := by
    dsimp only [evalB, recipBiqEvalB, Ssum, XA, XB]
    simp only [mul_zero, add_zero, zero_add]
    change ((recipPoly 6 (C dB2 * rA + C dA2 * rB) : (ZMod p)[X]) : PowerSeries (ZMod p)) +
      ((recipPoly 3 (C dB2 * C (-2)) : (ZMod p)[X]) : PowerSeries (ZMod p)) * u' +
      ((recipPoly 3 (C dA2 * C (-2)) : (ZMod p)[X]) : PowerSeries (ZMod p)) * v' +
      ((recipPoly 0 (0 : (ZMod p)[X]) : (ZMod p)[X]) : PowerSeries (ZMod p)) * u' * v' = _
    rw [recipPoly_add, recipPoly_C_mul, recipPoly_C_mul,
      recipPoly_shift (m := 3) (d := 3) rfl hrAd,
      recipPoly_shift (m := 3) (d := 3) rfl hrBd,
      recipPoly_C_mul, recipPoly_C, recipPoly_C_mul, recipPoly_C,
      show recipPoly 0 (0 : (ZMod p)[X]) = 0 by simp [recipPoly]]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_zero, hrA_rec, hrB_rec, zero_mul, add_zero]
    simp only [map_neg]
    dsimp only [t]; ring
  have ht1_ev : evalB 6 u' v' term1 =
      evalB 6 u' v' XAB + PowerSeries.C xQ * evalB 6 u' v' Ssum - PowerSeries.C (a * dA2 * dB2) * t ^ 6 := by
    have h1 : recipPoly 6 term1.1 = recipPoly 6 XAB.1 + C xQ * recipPoly 6 Ssum.1 - C (a * dA2 * dB2) * X ^ 6 := by
      change recipPoly 6 (XAB.1 + C xQ * Ssum.1 - C (a * dA2 * dB2)) = _
      rw [recipPoly_sub, recipPoly_add, recipPoly_C_mul, recipPoly_C]
    have h2 : recipPoly 3 term1.2.1 = recipPoly 3 XAB.2.1 + C xQ * recipPoly 3 Ssum.2.1 := by
      change recipPoly 3 (XAB.2.1 + C xQ * Ssum.2.1) = _; rw [recipPoly_add, recipPoly_C_mul]
    have h3 : recipPoly 3 term1.2.2.1 = recipPoly 3 XAB.2.2.1 + C xQ * recipPoly 3 Ssum.2.2.1 := by
      change recipPoly 3 (XAB.2.2.1 + C xQ * Ssum.2.2.1) = _; rw [recipPoly_add, recipPoly_C_mul]
    have h4 : recipPoly 0 term1.2.2.2 = recipPoly 0 XAB.2.2.2 + C xQ * recipPoly 0 Ssum.2.2.2 := by
      change recipPoly 0 (XAB.2.2.2 + C xQ * Ssum.2.2.2) = _; rw [recipPoly_add, recipPoly_C_mul]
    dsimp only [evalB, recipBiqEvalB]
    change ((recipPoly 6 term1.1 : (ZMod p)[X]) : PowerSeries (ZMod p)) +
      ((recipPoly 3 term1.2.1 : (ZMod p)[X]) : PowerSeries (ZMod p)) * u' +
      ((recipPoly 3 term1.2.2.1 : (ZMod p)[X]) : PowerSeries (ZMod p)) * v' +
      ((recipPoly 0 term1.2.2.2 : (ZMod p)[X]) : PowerSeries (ZMod p)) * u' * v' = _
    rw [h1, h2, h3, h4]
    simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_X]
    dsimp only [t]; ring
  have ht2a_ev : evalB 6 u' v' term2a =
      PowerSeries.C xQ * evalB 6 u' v' XAB + PowerSeries.C (b * dA2 * dB2) * t ^ 6 := by
    have h1 : recipPoly 6 term2a.1 = C xQ * recipPoly 6 XAB.1 + C (b * dA2 * dB2) * X ^ 6 := by
      change recipPoly 6 (C xQ * XAB.1 + C (b * dA2 * dB2)) = _
      rw [recipPoly_add, recipPoly_C_mul, recipPoly_C]
    have h2 : recipPoly 3 term2a.2.1 = C xQ * recipPoly 3 XAB.2.1 := recipPoly_C_mul 3 xQ XAB.2.1
    have h3 : recipPoly 3 term2a.2.2.1 = C xQ * recipPoly 3 XAB.2.2.1 := recipPoly_C_mul 3 xQ XAB.2.2.1
    have h4 : recipPoly 0 term2a.2.2.2 = C xQ * recipPoly 0 XAB.2.2.2 := recipPoly_C_mul 0 xQ XAB.2.2.2
    dsimp only [evalB, recipBiqEvalB]
    change ((recipPoly 6 term2a.1 : (ZMod p)[X]) : PowerSeries (ZMod p)) +
      ((recipPoly 3 term2a.2.1 : (ZMod p)[X]) : PowerSeries (ZMod p)) * u' +
      ((recipPoly 3 term2a.2.2.1 : (ZMod p)[X]) : PowerSeries (ZMod p)) * v' +
      ((recipPoly 0 term2a.2.2.2 : (ZMod p)[X]) : PowerSeries (ZMod p)) * u' * v' = _
    rw [h1, h2, h3, h4]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]
    dsimp only [t]; ring
  have ht2b_ev : evalB 6 u' v' term2b =
      evalB 6 u' v' Ssum + PowerSeries.C (dA2 * dB2 * xQ) * t ^ 6 := by
    have h1 : recipPoly 6 term2b.1 = recipPoly 6 Ssum.1 + C (dA2 * dB2 * xQ) * X ^ 6 := by
      change recipPoly 6 (Ssum.1 + C (dA2 * dB2 * xQ)) = _; rw [recipPoly_add, recipPoly_C]
    dsimp only [evalB, recipBiqEvalB]
    change ((recipPoly 6 term2b.1 : (ZMod p)[X]) : PowerSeries (ZMod p)) +
      ((recipPoly 3 Ssum.2.1 : (ZMod p)[X]) : PowerSeries (ZMod p)) * u' +
      ((recipPoly 3 Ssum.2.2.1 : (ZMod p)[X]) : PowerSeries (ZMod p)) * v' +
      ((recipPoly 0 Ssum.2.2.2 : (ZMod p)[X]) : PowerSeries (ZMod p)) * u' * v' = _
    rw [h1]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]
    dsimp only [t]; ring
  rw [ht1_ev, ht2a_ev, ht2b_ev, hXAB_ev, hSsum_ev]; ring

/-- **Exact Degree (`32`) & Leading Coefficient (`(h₁ - h₂)⁸ (h₁ + h₂)⁸`) of `tildePhiQ`
for EVERY Short Weierstrass Curve `y² = x³ + a x + b` (`p ≥ 5` prime)!** -/
theorem tildePhiQ_deg_and_lc {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (a b xQ h1 h2 : ZMod p) (hne : h1 ≠ h2) (hsum : h1 + h2 ≠ 0) :
    (tildePhiQ a b xQ h1 h2).natDegree = 32 ∧
    (tildePhiQ a b xQ h1 h2).coeff 32 = (h1 - h2) ^ 8 * (h1 + h2) ^ 8 ∧
    tildePhiQ a b xQ h1 h2 ≠ 0 := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0; have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero h2_ne h2_ne
  have hlc_ne : (h1 - h2) ^ 8 * (h1 + h2) ^ 8 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 8 (sub_ne_zero.mpr hne)) (pow_ne_zero 8 hsum)
  set G := tildePhiQTuple a b xQ h1 h2
  set f0 := swCubicPoly a b (0 : ZMod p)
  set f1 := swCubicPoly a b h1
  set f2 := swCubicPoly a b h2
  set f3 := swCubicPoly a b (h1 + h2)
  set f03 := f0 * f3
  set f12 := f1 * f2
  set dA2 := (h1 + h2) ^ 2
  set dB2 := (h2 - h1) ^ 2
  have hf0d : ∀ k > 3, f0.coeff k = 0 := fun _ hk => swCubicPoly_coeff_gt3 a b 0 hk
  have hf1d : ∀ k > 3, f1.coeff k = 0 := fun _ hk => swCubicPoly_coeff_gt3 a b h1 hk
  have hf2d : ∀ k > 3, f2.coeff k = 0 := fun _ hk => swCubicPoly_coeff_gt3 a b h2 hk
  have hf3d : ∀ k > 3, f3.coeff k = 0 := fun _ hk => swCubicPoly_coeff_gt3 a b (h1 + h2) hk
  have hf03d : ∀ k > 6, f03.coeff k = 0 := coeff_mul_eq_zero_of_gt hf0d hf3d
  have hf12d : ∀ k > 6, f12.coeff k = 0 := coeff_mul_eq_zero_of_gt hf1d hf2d
  obtain ⟨hGd, hbranch_eq⟩ := tildePhiQTuple_deg_and_branch a b xQ h1 h2
  have hphid : ∀ k > 48, (tildePhiQ a b xQ h1 h2).coeff k = 0 := by
    change ∀ k > 48, (biqNorm4 f03 f12 G).coeff k = 0
    unfold biqNorm4; dsimp only
    have hPd : ∀ k > 24, (G.1 ^ 2 + G.2.1 ^ 2 * f03 - G.2.2.1 ^ 2 * f12 - G.2.2.2 ^ 2 * (f03 * f12)).coeff k = 0 :=
      coeff_sub_eq_zero_of_gt
        (coeff_sub_eq_zero_of_gt
          (coeff_add_eq_zero_of_gt (coeff_sq_eq_zero_of_gt hGd.1)
            (coeff_mul_eq_zero_of_gt (coeff_sq_eq_zero_of_gt hGd.2.1) hf03d))
          (coeff_mul_eq_zero_of_gt (coeff_sq_eq_zero_of_gt hGd.2.2.1) hf12d))
        (coeff_mul_eq_zero_of_gt (coeff_sq_eq_zero_of_gt hGd.2.2.2) (coeff_mul_eq_zero_of_gt hf03d hf12d))
    have hQd : ∀ k > 21, (C 2 * (G.1 * G.2.1 - G.2.2.1 * G.2.2.2 * f12)).coeff k = 0 :=
      coeff_C_mul_eq_zero_of_gt _ (coeff_sub_eq_zero_of_gt
        (coeff_mul_eq_zero_of_gt hGd.1 hGd.2.1)
        (coeff_mul_eq_zero_of_gt (coeff_mul_eq_zero_of_gt hGd.2.2.1 hGd.2.2.2) hf12d))
    exact coeff_sub_eq_zero_of_gt (coeff_sq_eq_zero_of_gt hPd)
      (coeff_mul_eq_zero_of_gt (coeff_sq_eq_zero_of_gt hQd) hf03d)
  set cf : ZMod p → PowerSeries (ZMod p) := fun s =>
    (recipPoly 3 (swCubicPoly a b s) : PowerSeries (ZMod p))
  set u := psSqrt1 (cf 0 * cf (h1 + h2))
  set v := psSqrt1 (cf h1 * cf h2)
  have hA := ps_shifted_cubic_sqrt_branch hp5 a b 0 (h1 + h2)
  have hB := ps_shifted_cubic_sqrt_branch hp5 a b h1 h2
  have hu_sq : u ^ 2 = cf 0 * cf (h1 + h2) := psSqrt1_sq hp5 hA.1
  have hv_sq : v ^ 2 = cf h1 * cf h2 := psSqrt1_sq hp5 hB.1
  have hf03_rec : recipPoly 6 f03 = recipPoly 3 f0 * recipPoly 3 f3 :=
    recipPoly_mul_eq (M := 3) (N := 3) rfl hf0d hf3d
  have hf12_rec : recipPoly 6 f12 = recipPoly 3 f1 * recipPoly 3 f2 :=
    recipPoly_mul_eq (M := 3) (N := 3) rfl hf1d hf2d
  set rAps : PowerSeries (ZMod p) :=
    cf 0 + cf (h1 + h2) - PowerSeries.C dA2 *
      (PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C (0 + (h1 + h2)) * PowerSeries.X ^ 3)
  set rBps : PowerSeries (ZMod p) :=
    cf h1 + cf h2 - PowerSeries.C dB2 *
      (PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C (h1 + h2) * PowerSeries.X ^ 3)
  have hnorm_fac : ((recipPoly 48 (tildePhiQ a b xQ h1 h2) : (ZMod p)[X]) : PowerSeries (ZMod p)) =
      recipBiqEvalB 12 u v G * (recipBiqEvalB 12 (-u) v G *
        (recipBiqEvalB 12 u (-v) G * recipBiqEvalB 12 (-u) (-v) G)) :=
    recipBiqNorm4_fac hf03d hf12d u v
      (by rw [hf03_rec, Polynomial.coe_mul, hu_sq])
      (by rw [hf12_rec, Polynomial.coe_mul, hv_sq])
      hGd.1 hGd.2.1 hGd.2.2.1 hGd.2.2.2
  have hXAp : (∀ k < 2, PowerSeries.coeff k (rAps - PowerSeries.C 2 * u) = 0) ∧
      PowerSeries.coeff 2 (rAps - PowerSeries.C 2 * u) = dA2 * (4 : ZMod p)⁻¹ := by
    have h1 := hA.2.2.1; have h2 := hA.2.2.2.1
    dsimp only at h1 h2; rw [sub_zero] at h1 h2
    exact ⟨h1, h2⟩
  have hXBp : (∀ k < 2, PowerSeries.coeff k (rBps - PowerSeries.C 2 * v) = 0) ∧
      PowerSeries.coeff 2 (rBps - PowerSeries.C 2 * v) = dB2 * (4 : ZMod p)⁻¹ :=
    ⟨hB.2.2.1, hB.2.2.2.1⟩
  have hXAm0 : PowerSeries.coeff 0 (rAps - PowerSeries.C 2 * (-u)) = 4 := by
    have h1 := hA.2.1; dsimp only at h1; rw [sub_zero] at h1
    rwa [mul_neg, sub_neg_eq_add]
  have hXBm0 : PowerSeries.coeff 0 (rBps - PowerSeries.C 2 * (-v)) = 4 := by
    have h1 := hB.2.1; dsimp only at h1
    rwa [mul_neg, sub_neg_eq_add]
  have hBpp : (∀ k < 8, PowerSeries.coeff k (recipBiqEvalB 12 u v G) = 0) ∧
      PowerSeries.coeff 8 (recipBiqEvalB 12 u v G) = (dA2 * (4 : ZMod p)⁻¹ * (dB2 * (4 : ZMod p)⁻¹)) ^ 2 := by
    rw [hbranch_eq u v hu_sq hv_sq]
    exact psSemaevBranch_ord8 a b xQ dA2 dB2 _ _ hXAp.1 hXAp.2 hXBp.1 hXBp.2
  have hBmp : (∀ k < 4, PowerSeries.coeff k (recipBiqEvalB 12 (-u) v G) = 0) ∧
      PowerSeries.coeff 4 (recipBiqEvalB 12 (-u) v G) = dB2 ^ 2 := by
    rw [hbranch_eq (-u) v (by rw [neg_sq]; exact hu_sq) hv_sq]
    have h := psSemaevBranch_ord4_L a b xQ dA2 dB2 4 (dB2 * (4 : ZMod p)⁻¹) hXAm0 hXBp.1 hXBp.2
    refine ⟨h.1, h.2.trans (by field_simp [h4_ne])⟩
  have hBpm : (∀ k < 4, PowerSeries.coeff k (recipBiqEvalB 12 u (-v) G) = 0) ∧
      PowerSeries.coeff 4 (recipBiqEvalB 12 u (-v) G) = dA2 ^ 2 := by
    rw [hbranch_eq u (-v) hu_sq (by rw [neg_sq]; exact hv_sq)]
    have h := psSemaevBranch_ord4_R a b xQ dA2 dB2 (dA2 * (4 : ZMod p)⁻¹) 4 hXAp.1 hXAp.2 hXBm0
    refine ⟨h.1, h.2.trans (by field_simp [h4_ne])⟩
  have hBmm0 : PowerSeries.coeff 0 (recipBiqEvalB 12 (-u) (-v) G) = 256 := by
    rw [hbranch_eq (-u) (-v) (by rw [neg_sq]; exact hu_sq) (by rw [neg_sq]; exact hv_sq)]
    exact (psSemaevBranch_ord0 a b xQ dA2 dB2 4 4 hXAm0 hXBm0).trans (by ring)
  have h34 := ps_mul_order_and_coeff hBpm.1 (m := 4) (n := 0) (g := recipBiqEvalB 12 (-u) (-v) G)
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
  have h234 := ps_mul_order_and_coeff hBmp.1 h34.1
  have h1234 := ps_mul_order_and_coeff hBpp.1 h234.1
  refine poly_deg_and_lc_of_recipPS hphid (by decide : 16 ≤ 48) hlc_ne ?_ ?_
  · rw [hnorm_fac]; exact h1234.1
  · rw [hnorm_fac, show (16 : ℕ) = 8 + (4 + (4 + 0)) by decide, h1234.2, h234.2, h34.2,
      hBpp.2, hBmp.2, hBpm.2, hBmm0]
    dsimp only [dA2, dB2]
    field_simp [h4_ne]; ring

/-! ### 1C. Special Diagonals `h1 = h2 = h ≠ 0` (`tildePhi0Eq` deg `8`, `tildePhiQEq` deg `24`) -/

/-- Cleared 2-branch norm polynomial for `h1 = h2 = h ≠ 0`, `Δ = 0` (`deg = 8`, `LC = -48 h⁴`). -/
noncomputable def tildePhi0Eq {R : Type*} [CommRing R] (a b h : R) : R[X] :=
  let f0 := swCubicPoly a b 0
  let f1 := swCubicPoly a b h
  let f3 := swCubicPoly a b (2 * h)
  let rA := f0 + f3 - C (4 * h ^ 2) * (C 2 * X + C (2 * h))
  let N2 := (X + C h) ^ 4 - C (2 * a) * (X + C h) ^ 2 - C (8 * b) * (X + C h) + C (a ^ 2)
  let D2 := C 4 * f1
  let B0 := D2 * rA - C (4 * h ^ 2) * N2
  B0 ^ 2 - C 4 * D2 ^ 2 * (f0 * f3)

/-- Cleared 2-branch norm polynomial for `h1 = h2 = h ≠ 0`, `Δ ≠ 0` (`deg = 24`, `LC = 16 h⁴`). -/
noncomputable def tildePhiQEq {R : Type*} [CommRing R] (a b xQ h : R) : R[X] :=
  let f0 := swCubicPoly a b 0
  let f1 := swCubicPoly a b h
  let f3 := swCubicPoly a b (2 * h)
  let f03 := f0 * f3
  let rA := f0 + f3 - C (4 * h ^ 2) * (C 2 * X + C (2 * h))
  let N2 := (X + C h) ^ 4 - C (2 * a) * (X + C h) ^ 2 - C (8 * b) * (X + C h) + C (a ^ 2)
  let D2 := C 4 * f1
  let c4 := C (4 * h ^ 2)
  -- `XA = 4 h² xA = rA - 2 u`, `xB = N2 / D2`, cleared by `(4 h²)² * D2²`!
  -- `T1 = XA * N2 + xQ * (D2 * XA + 4 h² * N2) - a * 4 h² * D2`
  let XA0 := rA
  let XA1 := C (-2 : R)
  let T1_0 := XA0 * N2 + C xQ * (D2 * XA0 + c4 * N2) - C (4 * a * h ^ 2) * D2
  let T1_1 := XA1 * N2 + C xQ * (D2 * XA1)
  -- `T2a = xQ * XA * N2 + b * 4 h² * D2`, `T2b = D2 * XA + 4 h² * N2 + 4 h² * D2 * xQ`
  let T2a_0 := C xQ * (XA0 * N2) + C (4 * b * h ^ 2) * D2
  let T2a_1 := C xQ * (XA1 * N2)
  let T2b_0 := D2 * XA0 + c4 * N2 + C (4 * h ^ 2 * xQ) * D2
  let T2b_1 := D2 * XA1
  let B0 := (T1_0 ^ 2 + T1_1 ^ 2 * f03) - C 4 * (T2a_0 * T2b_0 + T2a_1 * T2b_1 * f03)
  let B1 := C 2 * T1_0 * T1_1 - C 4 * (T2a_0 * T2b_1 + T2a_1 * T2b_0)
  B0 ^ 2 - B1 ^ 2 * f03

theorem tildePhi0Eq_deg_and_lc {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (a b h : ZMod p) (hh : h ≠ 0) :
    (tildePhi0Eq a b h).natDegree = 8 ∧
    (tildePhi0Eq a b h).coeff 8 = -48 * h ^ 4 ∧
    tildePhi0Eq a b h ≠ 0 := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0; have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0; have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero h2_ne h2_ne
  have h16_ne : (16 : ZMod p) ≠ 0 := by
    rw [show (16 : ZMod p) = 4 * 4 by ring]; exact mul_ne_zero h4_ne h4_ne
  have hlc_ne : -48 * h ^ 4 ≠ 0 := by
    have h48 : (-48 : ZMod p) ≠ 0 := by
      rw [show (-48 : ZMod p) = -(16 * 3) by ring, neg_ne_zero]; exact mul_ne_zero h16_ne h3_ne
    exact mul_ne_zero h48 (pow_ne_zero 4 hh)
  set f0 := swCubicPoly a b (0 : ZMod p)
  set f1 := swCubicPoly a b h
  set f3 := swCubicPoly a b (2 * h)
  set rA := f0 + f3 - C (4 * h ^ 2) * (C 2 * X + C (2 * h))
  set N2 := (X + C h) ^ 4 - C (2 * a) * (X + C h) ^ 2 - C (8 * b) * (X + C h) + C (a ^ 2)
  set D2 := C 4 * f1
  set B0 := D2 * rA - C (4 * h ^ 2) * N2
  have hf0d : ∀ k > 3, f0.coeff k = 0 := fun _ hk => swCubicPoly_coeff_gt3 a b 0 hk
  have hf1d : ∀ k > 3, f1.coeff k = 0 := fun _ hk => swCubicPoly_coeff_gt3 a b h hk
  have hf3d : ∀ k > 3, f3.coeff k = 0 := fun _ hk => swCubicPoly_coeff_gt3 a b (2 * h) hk
  have hD2d : ∀ k > 3, D2.coeff k = 0 := coeff_C_mul_eq_zero_of_gt _ hf1d
  have hN2d : ∀ k > 4, N2.coeff k = 0 := fun k hk => by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hxh : (X + C h : (ZMod p)[X]).natDegree ≤ 1 := natDegree_X_add_C_le' h
    have hd4 : ((X + C h : (ZMod p)[X]) ^ 4).natDegree ≤ 4 := Polynomial.natDegree_pow_le.trans (by omega)
    have hd2 : (C (2 * a) * (X + C h) ^ 2 : (ZMod p)[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans (by omega))
    have hd1 : (C (8 * b) * (X + C h) : (ZMod p)[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans hxh
    have hd0 : (C (a ^ 2) : (ZMod p)[X]).natDegree ≤ 0 := by simp
    have htot : N2.natDegree ≤ 4 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_sub_le _ _).trans (max_le
          ((Polynomial.natDegree_sub_le _ _).trans (max_le hd4 (by omega))) (by omega))) (by omega))
    omega
  have hrAd : ∀ k > 3, rA.coeff k = 0 := by
    refine coeff_sub_eq_zero_of_gt (coeff_add_eq_zero_of_gt hf0d hf3d) fun k hk => ?_
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have h1 : (C 2 * X + C (2 * h) : (ZMod p)[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
        (by rw [Polynomial.natDegree_C]; omega))
    exact lt_of_le_of_lt ((Polynomial.natDegree_C_mul_le _ _).trans h1) (by omega)
  have hB0d : ∀ k > 6, B0.coeff k = 0 :=
    coeff_sub_eq_zero_of_gt (coeff_mul_eq_zero_of_gt hD2d hrAd)
      (coeff_C_mul_eq_zero_of_gt _ fun k hk => hN2d k (by omega))
  have hphid : ∀ k > 12, (tildePhi0Eq a b h).coeff k = 0 :=
    coeff_sub_eq_zero_of_gt (coeff_sq_eq_zero_of_gt hB0d)
      (coeff_mul_eq_zero_of_gt (coeff_C_mul_eq_zero_of_gt _ (coeff_sq_eq_zero_of_gt hD2d))
        (coeff_mul_eq_zero_of_gt hf0d hf3d))
  have h8_ne : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2 * 4 by ring]; exact mul_ne_zero h2_ne h4_ne
  have h64_ne : (64 : ZMod p) ≠ 0 := by
    rw [show (64 : ZMod p) = 4 * 16 by ring]; exact mul_ne_zero h4_ne h16_ne
  set cf : ZMod p → PowerSeries (ZMod p) := fun s =>
    (recipPoly 3 (swCubicPoly a b s) : PowerSeries (ZMod p))
  set u := psSqrt1 (cf 0 * cf (2 * h))
  have hA := ps_shifted_cubic_sqrt_branch hp5 a b 0 (2 * h)
  have hu_sq : u ^ 2 = cf 0 * cf (2 * h) := psSqrt1_sq hp5 hA.1
  set rAps : PowerSeries (ZMod p) :=
    cf 0 + cf (2 * h) - PowerSeries.C ((2 * h - 0) ^ 2) *
      (PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C (0 + 2 * h) * PowerSeries.X ^ 3)
  have hrA_rec : ((recipPoly 3 rA : (ZMod p)[X]) : PowerSeries (ZMod p)) = rAps := by
    have hlin : recipPoly 3 (C (4 * h ^ 2) * (C 2 * X + C (2 * h))) =
        C (4 * h ^ 2) * (C 2 * X ^ 2 + C (2 * h) * X ^ 3) := by
      rw [show C (4 * h ^ 2) * (C 2 * X + C (2 * h)) = C (8 * h ^ 2) * X ^ 1 + C (8 * h ^ 3) * X ^ 0 by
          simp only [map_mul, map_pow, map_ofNat, pow_one, pow_zero]; ring,
        recipPoly_add, recipPoly_C_mul_X_pow (by decide : 1 ≤ 3),
        recipPoly_C_mul_X_pow (by decide : 0 ≤ 3)]
      simp only [map_mul, map_pow, map_ofNat]; ring
    rw [show recipPoly 3 rA = recipPoly 3 f0 + recipPoly 3 f3 - C (4 * h ^ 2) * (C 2 * X ^ 2 + C (2 * h) * X ^ 3) by
      simp only [rA, recipPoly_sub, recipPoly_add, hlin]]
    simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_X, rAps, cf, f0, f3, sub_zero, zero_add]
    have h4h : (2 * h) ^ 2 = 4 * h ^ 2 := by ring
    rw [h4h]
  set tN2 : PowerSeries (ZMod p) :=
    PowerSeries.C 1 + PowerSeries.C (4 * h) * PowerSeries.X +
    PowerSeries.C (6 * h ^ 2 - 2 * a) * PowerSeries.X ^ 2 +
    PowerSeries.C (4 * h ^ 3 - 4 * a * h - 8 * b) * PowerSeries.X ^ 3 +
    PowerSeries.C (h ^ 4 - 2 * a * h ^ 2 - 8 * b * h + a ^ 2) * PowerSeries.X ^ 4
  have hN2_rec : ((recipPoly 6 N2 : (ZMod p)[X]) : PowerSeries (ZMod p)) = PowerSeries.X ^ 2 * tN2 := by
    have hN2_exp : N2 = C 1 * X ^ 4 + C (4 * h) * X ^ 3 + C (6 * h ^ 2 - 2 * a) * X ^ 2 +
        C (4 * h ^ 3 - 4 * a * h - 8 * b) * X ^ 1 + C (h ^ 4 - 2 * a * h ^ 2 - 8 * b * h + a ^ 2) * X ^ 0 := by
      dsimp only [N2]; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, pow_one, pow_zero]; ring
    rw [hN2_exp, recipPoly_add, recipPoly_add, recipPoly_add, recipPoly_add,
      recipPoly_C_mul_X_pow (by decide : 4 ≤ 6),
      recipPoly_C_mul_X_pow (by decide : 3 ≤ 6),
      recipPoly_C_mul_X_pow (by decide : 2 ≤ 6),
      recipPoly_C_mul_X_pow (by decide : 1 ≤ 6),
      recipPoly_C_mul_X_pow (by decide : 0 ≤ 6)]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, tN2]
    ring
  set tD2 := PowerSeries.C 4 * cf h
  have hD2_rec : ((recipPoly 3 D2 : (ZMod p)[X]) : PowerSeries (ZMod p)) = tD2 := by
    simp only [D2, recipPoly_C_mul, Polynomial.coe_mul, Polynomial.coe_C, tD2, cf, f1]
  set Hp := tD2 * (rAps - PowerSeries.C 2 * u) - PowerSeries.C (4 * h ^ 2) * (PowerSeries.X ^ 2 * tN2)
  set Hm := tD2 * (rAps + PowerSeries.C 2 * u) - PowerSeries.C (4 * h ^ 2) * (PowerSeries.X ^ 2 * tN2)
  have hfac : ((recipPoly 12 (tildePhi0Eq a b h) : (ZMod p)[X]) : PowerSeries (ZMod p)) = Hp * Hm := by
    have hB0_rec : recipPoly 6 B0 = recipPoly 3 D2 * recipPoly 3 rA - C (4 * h ^ 2) * recipPoly 6 N2 := by
      change recipPoly 6 (D2 * rA - C (4 * h ^ 2) * N2) = _
      rw [recipPoly_sub, recipPoly_mul_eq (M := 3) (N := 3) rfl hD2d hrAd, recipPoly_C_mul 6 (4 * h ^ 2) N2]
    have hrec : recipPoly 12 (tildePhi0Eq a b h) =
        recipPoly 6 B0 ^ 2 - C 4 * recipPoly 3 D2 ^ 2 * (recipPoly 3 f0 * recipPoly 3 f3) := by
      change recipPoly 12 (B0 ^ 2 - C 4 * D2 ^ 2 * (f0 * f3)) = _
      rw [recipPoly_sub, recipPoly_sq_eq (M := 6) rfl hB0d,
        recipPoly_mul_eq (M := 6) (N := 6) rfl
          (coeff_C_mul_eq_zero_of_gt _ (coeff_sq_eq_zero_of_gt hD2d)) (coeff_mul_eq_zero_of_gt hf0d hf3d),
        recipPoly_C_mul, recipPoly_sq_eq (M := 3) rfl hD2d, recipPoly_mul_eq (M := 3) (N := 3) rfl hf0d hf3d]
    rw [hrec, hB0_rec]
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C,
      hD2_rec, hrA_rec, hN2_rec]
    have hu2' : ((recipPoly 3 f0 : (ZMod p)[X]) : PowerSeries (ZMod p)) *
        ((recipPoly 3 f3 : (ZMod p)[X]) : PowerSeries (ZMod p)) = u ^ 2 := hu_sq.symm
    rw [hu2']; dsimp only [Hp, Hm]
    rw [show PowerSeries.C (4 : ZMod p) = PowerSeries.C 2 ^ 2 by rw [← map_pow]; norm_num]
    ring
  have hcfh : PowerSeries.coeff 0 (cf h) = 1 ∧ PowerSeries.coeff 1 (cf h) = 3 * h ∧
      PowerSeries.coeff 2 (cf h) = 3 * h ^ 2 + a := by
    have hpoly : recipPoly 3 (swCubicPoly a b h) =
        C 1 * X ^ 0 + C (3 * h) * X ^ 1 + C (3 * h ^ 2 + a) * X ^ 2 + C (h ^ 3 + a * h + b) * X ^ 3 := by
      rw [recipPoly_swCubicPoly]; simp only [map_add, map_mul, map_pow, map_ofNat, map_one, pow_zero, pow_one]; ring
    simp only [cf, Polynomial.coeff_coe, hpoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have htD2 : PowerSeries.coeff 0 tD2 = 4 ∧ PowerSeries.coeff 1 tD2 = 12 * h ∧
      PowerSeries.coeff 2 tD2 = 12 * h ^ 2 + 4 * a := by
    simp only [tD2, PowerSeries.coeff_C_mul, hcfh.1, hcfh.2.1, hcfh.2.2]; exact ⟨by ring, by ring, by ring⟩
  have hXAp0 : PowerSeries.coeff 0 (rAps - PowerSeries.C 2 * u) = 0 := hA.2.2.1 0 (by decide)
  have hXAp1 : PowerSeries.coeff 1 (rAps - PowerSeries.C 2 * u) = 0 := hA.2.2.1 1 (by decide)
  have hXAp2 : PowerSeries.coeff 2 (rAps - PowerSeries.C 2 * u) = h ^ 2 := by
    have h1 := hA.2.2.2.1; dsimp only at h1; rw [h1]; field_simp [h4_ne]; ring
  have hXAp3 : PowerSeries.coeff 3 (rAps - PowerSeries.C 2 * u) = h ^ 3 := by
    have h1 := hA.2.2.2.2.1; dsimp only at h1; rw [h1]; field_simp [h8_ne]; ring
  have hXAp4 : PowerSeries.coeff 4 (rAps - PowerSeries.C 2 * u) = -(3 * h ^ 4) * (4 : ZMod p)⁻¹ - 3 * a * h ^ 2 := by
    have h1 := hA.2.2.2.2.2; dsimp only at h1; rw [h1]; field_simp [h4_ne, h64_ne]; ring
  have htN2_c : PowerSeries.coeff 0 (PowerSeries.X ^ 2 * tN2) = 0 ∧
      PowerSeries.coeff 1 (PowerSeries.X ^ 2 * tN2) = 0 ∧
      PowerSeries.coeff 2 (PowerSeries.X ^ 2 * tN2) = 1 ∧
      PowerSeries.coeff 3 (PowerSeries.X ^ 2 * tN2) = 4 * h ∧
      PowerSeries.coeff 4 (PowerSeries.X ^ 2 * tN2) = 6 * h ^ 2 - 2 * a := by
    have ht : PowerSeries.X ^ 2 * tN2 =
        PowerSeries.C 1 * PowerSeries.X ^ 2 + PowerSeries.C (4 * h) * PowerSeries.X ^ 3 +
        PowerSeries.C (6 * h ^ 2 - 2 * a) * PowerSeries.X ^ 4 +
        PowerSeries.C (4 * h ^ 3 - 4 * a * h - 8 * b) * PowerSeries.X ^ 5 +
        PowerSeries.C (h ^ 4 - 2 * a * h ^ 2 - 8 * b * h + a ^ 2) * PowerSeries.X ^ 6 := by
      dsimp only [tN2]; ring
    have hadd : ∀ (k : ℕ) (A B : PowerSeries (ZMod p)),
        PowerSeries.coeff k (A + B) = PowerSeries.coeff k A + PowerSeries.coeff k B :=
      fun k A B => map_add (PowerSeries.coeff k) A B
    have hcfX : ∀ (k d : ℕ) (c : ZMod p),
        PowerSeries.coeff k (PowerSeries.C c * PowerSeries.X ^ d) = if k = d then c else 0 := fun k d c => by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; split_ifs <;> ring
    rw [ht]
    simp only [hadd, hcfX]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hHp_zero : ∀ k < 4, PowerSeries.coeff k Hp = 0 := by
    intro k hk
    dsimp only [Hp]
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
    rcases k with _ | _ | _ | _ | k'
    · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hXAp0, htN2_c.1]; ring
    · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i tD2 * PowerSeries.coeff j (rAps - PowerSeries.C 2 * u))]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hXAp0, hXAp1, htN2_c.2.1]; ring
    · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i tD2 * PowerSeries.coeff j (rAps - PowerSeries.C 2 * u))]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        htD2.1, hXAp0, hXAp1, hXAp2, htN2_c.2.2.1]; ring
    · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i tD2 * PowerSeries.coeff j (rAps - PowerSeries.C 2 * u))]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        htD2.1, htD2.2.1, hXAp0, hXAp1, hXAp2, hXAp3, htN2_c.2.2.2.1]; ring
    · omega
  have hHp4 : PowerSeries.coeff 4 Hp = -3 * h ^ 4 := by
    dsimp only [Hp]
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i tD2 * PowerSeries.coeff j (rAps - PowerSeries.C 2 * u))]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      htD2.1, htD2.2.1, htD2.2.2, hXAp0, hXAp1, hXAp2, hXAp3, hXAp4, htN2_c.2.2.2.2]
    field_simp [h4_ne]; ring
  have hHm0 : PowerSeries.coeff 0 Hm = 16 := by
    dsimp only [Hm]
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, htD2.1, hA.2.1, htN2_c.1]; ring
  have hprod := ps_mul_order_and_coeff hHp_zero (m := 4) (n := 0) (g := Hm)
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
  refine poly_deg_and_lc_of_recipPS hphid (by decide : 4 ≤ 12) hlc_ne ?_ ?_
  · rw [hfac]; exact hprod.1
  · rw [hfac, show (4 : ℕ) = 4 + 0 from rfl, hprod.2, hHp4, hHm0]; ring

theorem tildePhiQEq_deg_and_lc {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (a b xQ h : ZMod p) (hh : h ≠ 0) :
    (tildePhiQEq a b xQ h).natDegree = 24 ∧
    (tildePhiQEq a b xQ h).coeff 24 = 16 * h ^ 4 ∧
    tildePhiQEq a b xQ h ≠ 0 := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0; have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero h2_ne h2_ne
  have h16_ne : (16 : ZMod p) ≠ 0 := by
    rw [show (16 : ZMod p) = 4 * 4 by ring]; exact mul_ne_zero h4_ne h4_ne
  have hlc_ne : 16 * h ^ 4 ≠ 0 := mul_ne_zero h16_ne (pow_ne_zero 4 hh)
  set f0 := swCubicPoly a b (0 : ZMod p)
  set f1 := swCubicPoly a b h
  set f3 := swCubicPoly a b (2 * h)
  set f03 := f0 * f3
  set rA := f0 + f3 - C (4 * h ^ 2) * (C 2 * X + C (2 * h))
  set N2 := (X + C h) ^ 4 - C (2 * a) * (X + C h) ^ 2 - C (8 * b) * (X + C h) + C (a ^ 2)
  set D2 := C 4 * f1
  set c4 := C (4 * h ^ 2)
  set T1_0 := rA * N2 + C xQ * (D2 * rA + c4 * N2) - C (4 * a * h ^ 2) * D2
  set T1_1 := C (-2 : ZMod p) * N2 + C xQ * (D2 * C (-2 : ZMod p))
  set T2a_0 := C xQ * (rA * N2) + C (4 * b * h ^ 2) * D2
  set T2a_1 := C xQ * (C (-2 : ZMod p) * N2)
  set T2b_0 := D2 * rA + c4 * N2 + C (4 * h ^ 2 * xQ) * D2
  set T2b_1 := D2 * C (-2 : ZMod p)
  set B0 := (T1_0 ^ 2 + T1_1 ^ 2 * f03) - C 4 * (T2a_0 * T2b_0 + T2a_1 * T2b_1 * f03)
  set B1 := C 2 * T1_0 * T1_1 - C 4 * (T2a_0 * T2b_1 + T2a_1 * T2b_0)
  have hf0d : ∀ k > 3, f0.coeff k = 0 := fun _ hk => swCubicPoly_coeff_gt3 a b 0 hk
  have hf1d : ∀ k > 3, f1.coeff k = 0 := fun _ hk => swCubicPoly_coeff_gt3 a b h hk
  have hf3d : ∀ k > 3, f3.coeff k = 0 := fun _ hk => swCubicPoly_coeff_gt3 a b (2 * h) hk
  have hf03d : ∀ k > 6, f03.coeff k = 0 := coeff_mul_eq_zero_of_gt hf0d hf3d
  have hD2d : ∀ k > 3, D2.coeff k = 0 := coeff_C_mul_eq_zero_of_gt _ hf1d
  have hN2d : ∀ k > 4, N2.coeff k = 0 := fun k hk => by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hxh : (X + C h : (ZMod p)[X]).natDegree ≤ 1 := natDegree_X_add_C_le' h
    have hd4 : ((X + C h : (ZMod p)[X]) ^ 4).natDegree ≤ 4 := Polynomial.natDegree_pow_le.trans (by omega)
    have hd2 : (C (2 * a) * (X + C h) ^ 2 : (ZMod p)[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans (by omega))
    have hd1 : (C (8 * b) * (X + C h) : (ZMod p)[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans hxh
    have hd0 : (C (a ^ 2) : (ZMod p)[X]).natDegree ≤ 0 := by simp
    have htot : N2.natDegree ≤ 4 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_sub_le _ _).trans (max_le
          ((Polynomial.natDegree_sub_le _ _).trans (max_le hd4 (by omega))) (by omega))) (by omega))
    omega
  have hrAd : ∀ k > 3, rA.coeff k = 0 := by
    refine coeff_sub_eq_zero_of_gt (coeff_add_eq_zero_of_gt hf0d hf3d) fun k hk => ?_
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have h1 : (C 2 * X + C (2 * h) : (ZMod p)[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
        (by rw [Polynomial.natDegree_C]; omega))
    exact lt_of_le_of_lt ((Polynomial.natDegree_C_mul_le _ _).trans h1) (by omega)
  have hT1_0d : ∀ k > 7, T1_0.coeff k = 0 :=
    coeff_sub_eq_zero_of_gt
      (coeff_add_eq_zero_of_gt (coeff_mul_eq_zero_of_gt hrAd hN2d)
        (coeff_C_mul_eq_zero_of_gt _ (coeff_add_eq_zero_of_gt
          (fun k hk => coeff_mul_eq_zero_of_gt hD2d hrAd k (by omega))
          (coeff_C_mul_eq_zero_of_gt _ fun k hk => hN2d k (by omega)))))
      (coeff_C_mul_eq_zero_of_gt _ fun k hk => hD2d k (by omega))
  have hT1_1d : ∀ k > 4, T1_1.coeff k = 0 :=
    coeff_add_eq_zero_of_gt (coeff_C_mul_eq_zero_of_gt _ hN2d)
      (coeff_C_mul_eq_zero_of_gt _ (by rw [mul_comm]; exact coeff_C_mul_eq_zero_of_gt _ fun k hk => hD2d k (by omega)))
  have hT2a_0d : ∀ k > 7, T2a_0.coeff k = 0 :=
    coeff_add_eq_zero_of_gt (coeff_C_mul_eq_zero_of_gt _ (coeff_mul_eq_zero_of_gt hrAd hN2d))
      (coeff_C_mul_eq_zero_of_gt _ fun k hk => hD2d k (by omega))
  have hT2a_1d : ∀ k > 4, T2a_1.coeff k = 0 :=
    coeff_C_mul_eq_zero_of_gt _ (coeff_C_mul_eq_zero_of_gt _ hN2d)
  have hT2b_0d : ∀ k > 7, T2b_0.coeff k = 0 :=
    coeff_add_eq_zero_of_gt
      (coeff_add_eq_zero_of_gt (fun k hk => coeff_mul_eq_zero_of_gt hD2d hrAd k (by omega))
        (coeff_C_mul_eq_zero_of_gt _ fun k hk => hN2d k (by omega)))
      (coeff_C_mul_eq_zero_of_gt _ fun k hk => hD2d k (by omega))
  have hT2b_1d : ∀ k > 4, T2b_1.coeff k = 0 := by
    rw [show T2b_1 = C (-2 : ZMod p) * D2 by dsimp only [T2b_1]; ring]
    exact coeff_C_mul_eq_zero_of_gt _ fun k hk => hD2d k (by omega)
  have hB0d : ∀ k > 14, B0.coeff k = 0 :=
    coeff_sub_eq_zero_of_gt
      (coeff_add_eq_zero_of_gt (coeff_sq_eq_zero_of_gt hT1_0d)
        (coeff_mul_eq_zero_of_gt (coeff_sq_eq_zero_of_gt hT1_1d) hf03d))
      (coeff_C_mul_eq_zero_of_gt _ (coeff_add_eq_zero_of_gt (coeff_mul_eq_zero_of_gt hT2a_0d hT2b_0d)
        (coeff_mul_eq_zero_of_gt (coeff_mul_eq_zero_of_gt hT2a_1d hT2b_1d) hf03d)))
  have hB1d : ∀ k > 11, B1.coeff k = 0 :=
    coeff_sub_eq_zero_of_gt
      (coeff_mul_eq_zero_of_gt (coeff_C_mul_eq_zero_of_gt _ hT1_0d) hT1_1d)
      (coeff_C_mul_eq_zero_of_gt _ (coeff_add_eq_zero_of_gt (coeff_mul_eq_zero_of_gt hT2a_0d hT2b_1d)
        (coeff_mul_eq_zero_of_gt hT2a_1d hT2b_0d)))
  have hphid : ∀ k > 28, (tildePhiQEq a b xQ h).coeff k = 0 :=
    coeff_sub_eq_zero_of_gt (coeff_sq_eq_zero_of_gt hB0d)
      (coeff_mul_eq_zero_of_gt (coeff_sq_eq_zero_of_gt hB1d) hf03d)
  set cf : ZMod p → PowerSeries (ZMod p) := fun s =>
    (recipPoly 3 (swCubicPoly a b s) : PowerSeries (ZMod p))
  set u := psSqrt1 (cf 0 * cf (2 * h))
  have hA := ps_shifted_cubic_sqrt_branch hp5 a b 0 (2 * h)
  have hu_sq : u ^ 2 = cf 0 * cf (2 * h) := psSqrt1_sq hp5 hA.1
  set rAps : PowerSeries (ZMod p) :=
    cf 0 + cf (2 * h) - PowerSeries.C ((2 * h - 0) ^ 2) *
      (PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C (0 + 2 * h) * PowerSeries.X ^ 3)
  have hrA_rec : ((recipPoly 3 rA : (ZMod p)[X]) : PowerSeries (ZMod p)) = rAps := by
    have hlin : recipPoly 3 (C (4 * h ^ 2) * (C 2 * X + C (2 * h))) =
        C (4 * h ^ 2) * (C 2 * X ^ 2 + C (2 * h) * X ^ 3) := by
      rw [show C (4 * h ^ 2) * (C 2 * X + C (2 * h)) = C (8 * h ^ 2) * X ^ 1 + C (8 * h ^ 3) * X ^ 0 by
          simp only [map_mul, map_pow, map_ofNat, pow_one, pow_zero]; ring,
        recipPoly_add, recipPoly_C_mul_X_pow (by decide : 1 ≤ 3),
        recipPoly_C_mul_X_pow (by decide : 0 ≤ 3)]
      simp only [map_mul, map_pow, map_ofNat]; ring
    rw [show recipPoly 3 rA = recipPoly 3 f0 + recipPoly 3 f3 - C (4 * h ^ 2) * (C 2 * X ^ 2 + C (2 * h) * X ^ 3) by
      simp only [rA, recipPoly_sub, recipPoly_add, hlin]]
    simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_X, rAps, cf, f0, f3, sub_zero, zero_add]
    rw [show (2 * h) ^ 2 = 4 * h ^ 2 by ring]
  set tN2 : PowerSeries (ZMod p) :=
    ((recipPoly 4 N2 : (ZMod p)[X]) : PowerSeries (ZMod p))
  have htN2_0 : PowerSeries.coeff 0 tN2 = 1 := by
    have hN2_exp : N2 = C 1 * X ^ 4 + C (4 * h) * X ^ 3 + C (6 * h ^ 2 - 2 * a) * X ^ 2 +
        C (4 * h ^ 3 - 4 * a * h - 8 * b) * X ^ 1 + C (h ^ 4 - 2 * a * h ^ 2 - 8 * b * h + a ^ 2) * X ^ 0 := by
      dsimp only [N2]; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, pow_one, pow_zero]; ring
    simp only [tN2, Polynomial.coeff_coe, recipPoly_coeff, hN2_exp, Nat.zero_le, ↓reduceIte,
      Nat.sub_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    norm_num
  set tD2 := ((recipPoly 3 D2 : (ZMod p)[X]) : PowerSeries (ZMod p))
  let t := (PowerSeries.X : PowerSeries (ZMod p))
  have hf03_rec : recipPoly 6 f03 = recipPoly 3 f0 * recipPoly 3 f3 :=
    recipPoly_mul_eq (M := 3) (N := 3) rfl hf0d hf3d
  have hbr : ∀ (u' : PowerSeries (ZMod p)), u' ^ 2 = cf 0 * cf (2 * h) →
      let XAu := rAps - PowerSeries.C 2 * u'
      ((recipPoly 14 B0 : (ZMod p)[X]) : PowerSeries (ZMod p)) +
        ((recipPoly 11 B1 : (ZMod p)[X]) : PowerSeries (ZMod p)) * u' =
      (XAu * tN2 + PowerSeries.C xQ * t * (tD2 * XAu + PowerSeries.C (4 * h ^ 2) * t ^ 2 * tN2) -
        PowerSeries.C (4 * a * h ^ 2) * t ^ 4 * tD2) ^ 2 -
      PowerSeries.C 4 * (PowerSeries.C xQ * (XAu * tN2) + PowerSeries.C (4 * b * h ^ 2) * t ^ 4 * tD2) *
        (tD2 * XAu + PowerSeries.C (4 * h ^ 2) * t ^ 2 * tN2 + PowerSeries.C (4 * h ^ 2 * xQ) * t ^ 3 * tD2) * t := by
    intro u' hu'
    have hr03 : ((recipPoly 6 f03 : (ZMod p)[X]) : PowerSeries (ZMod p)) = u' ^ 2 := by
      rw [hf03_rec, Polynomial.coe_mul, hu']
    have hB0r : recipPoly 14 B0 =
        recipPoly 7 T1_0 ^ 2 + recipPoly 4 T1_1 ^ 2 * recipPoly 6 f03 -
        C 4 * (recipPoly 7 T2a_0 * recipPoly 7 T2b_0 + recipPoly 4 T2a_1 * recipPoly 4 T2b_1 * recipPoly 6 f03) := by
      dsimp only [B0]
      rw [recipPoly_sub, recipPoly_add, recipPoly_C_mul, recipPoly_add,
        recipPoly_sq_eq (M := 7) rfl hT1_0d,
        recipPoly_mul_eq (M := 8) (N := 6) rfl (coeff_sq_eq_zero_of_gt hT1_1d) hf03d,
        recipPoly_sq_eq (M := 4) rfl hT1_1d,
        recipPoly_mul_eq (M := 7) (N := 7) rfl hT2a_0d hT2b_0d,
        recipPoly_mul_eq (M := 8) (N := 6) rfl (coeff_mul_eq_zero_of_gt hT2a_1d hT2b_1d) hf03d,
        recipPoly_mul_eq (M := 4) (N := 4) rfl hT2a_1d hT2b_1d]
    have hB1r : recipPoly 11 B1 =
        C 2 * recipPoly 7 T1_0 * recipPoly 4 T1_1 -
        C 4 * (recipPoly 7 T2a_0 * recipPoly 4 T2b_1 + recipPoly 4 T2a_1 * recipPoly 7 T2b_0) := by
      dsimp only [B1]
      rw [recipPoly_sub, recipPoly_C_mul, recipPoly_add,
        recipPoly_mul_eq (M := 7) (N := 4) rfl (coeff_C_mul_eq_zero_of_gt _ hT1_0d) hT1_1d, recipPoly_C_mul,
        recipPoly_mul_eq (M := 7) (N := 4) rfl hT2a_0d hT2b_1d,
        recipPoly_mul_eq (M := 4) (N := 7) rfl hT2a_1d hT2b_0d]
    have hT10r : ((recipPoly 7 T1_0 : (ZMod p)[X]) : PowerSeries (ZMod p)) =
        rAps * tN2 + PowerSeries.C xQ * (t * (tD2 * rAps) + PowerSeries.C (4 * h ^ 2) * (t ^ 3 * tN2)) -
          PowerSeries.C (4 * a * h ^ 2) * (t ^ 4 * tD2) := by
      dsimp only [T1_0, c4]
      rw [recipPoly_sub, recipPoly_add, recipPoly_C_mul, recipPoly_add, recipPoly_C_mul, recipPoly_C_mul,
        recipPoly_mul_eq (M := 3) (N := 4) rfl hrAd hN2d,
        recipPoly_shift (m := 1) (d := 6) rfl (coeff_mul_eq_zero_of_gt hD2d hrAd),
        recipPoly_mul_eq (M := 3) (N := 3) rfl hD2d hrAd,
        recipPoly_shift (m := 3) (d := 4) rfl hN2d,
        recipPoly_shift (m := 4) (d := 3) rfl hD2d]
      simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_C, Polynomial.coe_X, hrA_rec, tN2, tD2, t]; ring
    have hT11r : ((recipPoly 4 T1_1 : (ZMod p)[X]) : PowerSeries (ZMod p)) =
        PowerSeries.C (-2) * tN2 + PowerSeries.C xQ * (t * (tD2 * PowerSeries.C (-2))) := by
      dsimp only [T1_1]
      rw [recipPoly_add, recipPoly_C_mul, recipPoly_C_mul,
        recipPoly_shift (m := 1) (d := 3) (P := D2 * C (-2 : ZMod p)) rfl
          (by rw [mul_comm]; exact coeff_C_mul_eq_zero_of_gt _ hD2d),
        show recipPoly 3 (D2 * C (-2 : ZMod p)) = recipPoly 3 D2 * C (-2 : ZMod p) by
          rw [mul_comm, recipPoly_C_mul, mul_comm]]
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X, tN2, tD2, t, pow_one]
    have hT2a0r : ((recipPoly 7 T2a_0 : (ZMod p)[X]) : PowerSeries (ZMod p)) =
        PowerSeries.C xQ * (rAps * tN2) + PowerSeries.C (4 * b * h ^ 2) * (t ^ 4 * tD2) := by
      dsimp only [T2a_0]
      rw [recipPoly_add, recipPoly_C_mul, recipPoly_C_mul,
        recipPoly_mul_eq (M := 3) (N := 4) rfl hrAd hN2d, recipPoly_shift (m := 4) (d := 3) rfl hD2d]
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C,
        Polynomial.coe_X, hrA_rec, tN2, tD2, t]
    have hT2a1r : ((recipPoly 4 T2a_1 : (ZMod p)[X]) : PowerSeries (ZMod p)) =
        PowerSeries.C xQ * (PowerSeries.C (-2) * tN2) := by
      dsimp only [T2a_1]; simp only [recipPoly_C_mul, Polynomial.coe_mul, Polynomial.coe_C, tN2]
    have hT2b0r : ((recipPoly 7 T2b_0 : (ZMod p)[X]) : PowerSeries (ZMod p)) =
        t * (tD2 * rAps) + PowerSeries.C (4 * h ^ 2) * (t ^ 3 * tN2) +
          PowerSeries.C (4 * h ^ 2 * xQ) * (t ^ 4 * tD2) := by
      dsimp only [T2b_0, c4]
      rw [recipPoly_add, recipPoly_add, recipPoly_C_mul, recipPoly_C_mul,
        recipPoly_shift (m := 1) (d := 6) rfl (coeff_mul_eq_zero_of_gt hD2d hrAd),
        recipPoly_mul_eq (M := 3) (N := 3) rfl hD2d hrAd,
        recipPoly_shift (m := 3) (d := 4) rfl hN2d,
        recipPoly_shift (m := 4) (d := 3) rfl hD2d]
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C,
        Polynomial.coe_X, hrA_rec, tN2, tD2, t, pow_one]
    have hT2b1r : ((recipPoly 4 T2b_1 : (ZMod p)[X]) : PowerSeries (ZMod p)) =
        t * (tD2 * PowerSeries.C (-2)) := by
      dsimp only [T2b_1]
      rw [recipPoly_shift (m := 1) (d := 3) (P := D2 * C (-2 : ZMod p)) rfl
          (by rw [mul_comm]; exact coeff_C_mul_eq_zero_of_gt _ hD2d),
        show recipPoly 3 (D2 * C (-2 : ZMod p)) = recipPoly 3 D2 * C (-2 : ZMod p) by
          rw [mul_comm, recipPoly_C_mul, mul_comm]]
      simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, tD2, t, pow_one]
    rw [hB0r, hB1r]
    simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, hr03, hT10r, hT11r, hT2a0r, hT2a1r, hT2b0r, hT2b1r]
    simp only [map_neg, map_mul, map_pow, map_ofNat]
    ring
  have hfac : ((recipPoly 28 (tildePhiQEq a b xQ h) : (ZMod p)[X]) : PowerSeries (ZMod p)) =
      (((recipPoly 14 B0 : (ZMod p)[X]) : PowerSeries (ZMod p)) +
        ((recipPoly 11 B1 : (ZMod p)[X]) : PowerSeries (ZMod p)) * u) *
      (((recipPoly 14 B0 : (ZMod p)[X]) : PowerSeries (ZMod p)) +
        ((recipPoly 11 B1 : (ZMod p)[X]) : PowerSeries (ZMod p)) * (-u)) := by
    have hrec : recipPoly 28 (tildePhiQEq a b xQ h) =
        recipPoly 14 B0 ^ 2 - recipPoly 11 B1 ^ 2 * recipPoly 6 f03 := by
      change recipPoly 28 (B0 ^ 2 - B1 ^ 2 * f03) = _
      rw [recipPoly_sub, recipPoly_sq_eq (M := 14) rfl hB0d,
        recipPoly_mul_eq (M := 22) (N := 6) rfl (coeff_sq_eq_zero_of_gt hB1d) hf03d,
        recipPoly_sq_eq (M := 11) rfl hB1d]
    have hr03 : ((recipPoly 6 f03 : (ZMod p)[X]) : PowerSeries (ZMod p)) = u ^ 2 := by
      rw [hf03_rec, Polynomial.coe_mul, hu_sq]
    rw [hrec]
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, hr03]; ring
  have ht_ord : ∀ (m : ℕ) (φ : PowerSeries (ZMod p)) (k : ℕ), k < m →
      PowerSeries.coeff k (φ * t ^ m) = 0 := fun m φ k hk =>
    (ps_mul_order_and_coeff (f := φ) (g := t ^ m) (m := 0) (n := m)
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (fun j hj => by rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)])).1 k (by omega)
  -- Branch `+u`: order `4`, coeff `4 = h ^ 4`!
  have hGp : (∀ k < 4, PowerSeries.coeff k
        (((recipPoly 14 B0 : (ZMod p)[X]) : PowerSeries (ZMod p)) +
          ((recipPoly 11 B1 : (ZMod p)[X]) : PowerSeries (ZMod p)) * u) = 0) ∧
      PowerSeries.coeff 4
        (((recipPoly 14 B0 : (ZMod p)[X]) : PowerSeries (ZMod p)) +
          ((recipPoly 11 B1 : (ZMod p)[X]) : PowerSeries (ZMod p)) * u) = h ^ 4 := by
    rw [hbr u hu_sq]
    set XAu := rAps - PowerSeries.C 2 * u
    have hXAu_ord : ∀ k < 2, PowerSeries.coeff k XAu = 0 := hA.2.2.1
    have hXAu_2 : PowerSeries.coeff 2 XAu = h ^ 2 := by
      have h1 := hA.2.2.2.1; dsimp only at h1; rw [h1]; field_simp [h4_ne]; ring
    have hXN := ps_mul_order_and_coeff hXAu_ord (m := 2) (n := 0) (g := tN2)
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
    have hS_ord : ∀ k < 2, PowerSeries.coeff k (tD2 * XAu + PowerSeries.C (4 * h ^ 2) * t ^ 2 * tN2) = 0 := fun k hk => by
      rw [map_add, (ps_mul_order_and_coeff (f := tD2) (g := XAu) (m := 0) (n := 2)
        (fun _ hi => absurd hi (Nat.not_lt_zero _)) hXAu_ord).1 k hk, zero_add]
      rw [show PowerSeries.C (4 * h ^ 2) * t ^ 2 * tN2 = (PowerSeries.C (4 * h ^ 2) * tN2) * t ^ 2 by ring]
      exact ht_ord 2 _ k hk
    have htS_ord : ∀ k < 3, PowerSeries.coeff k
        (PowerSeries.C xQ * t * (tD2 * XAu + PowerSeries.C (4 * h ^ 2) * t ^ 2 * tN2)) = 0 := fun k hk => by
      rw [mul_assoc, PowerSeries.coeff_C_mul]
      have h1 := (ps_mul_order_and_coeff (f := t) (g := tD2 * XAu + PowerSeries.C (4 * h ^ 2) * t ^ 2 * tN2)
        (m := 1) (n := 2) (fun j hj => by rw [Nat.lt_one_iff.mp hj, PowerSeries.coeff_X]; simp) hS_ord).1 k hk
      rw [h1, mul_zero]
    have hT1_ord : ∀ k < 2, PowerSeries.coeff k
        (XAu * tN2 + PowerSeries.C xQ * t * (tD2 * XAu + PowerSeries.C (4 * h ^ 2) * t ^ 2 * tN2) -
          PowerSeries.C (4 * a * h ^ 2) * t ^ 4 * tD2) = 0 := fun k hk => by
      rw [map_sub, map_add, hXN.1 k hk, htS_ord k (by omega)]
      rw [show PowerSeries.C (4 * a * h ^ 2) * t ^ 4 * tD2 = (PowerSeries.C (4 * a * h ^ 2) * tD2) * t ^ 4 by ring,
        ht_ord 4 _ k (by omega)]; ring
    have hT1_2 : PowerSeries.coeff 2
        (XAu * tN2 + PowerSeries.C xQ * t * (tD2 * XAu + PowerSeries.C (4 * h ^ 2) * t ^ 2 * tN2) -
          PowerSeries.C (4 * a * h ^ 2) * t ^ 4 * tD2) = h ^ 2 := by
      have hXN2 : PowerSeries.coeff 2 (XAu * tN2) = h ^ 2 := by
        have h1 := hXN.2; rw [add_zero] at h1; rw [h1, hXAu_2, htN2_0, mul_one]
      rw [map_sub, map_add, hXN2, htS_ord 2 (by decide)]
      rw [show PowerSeries.C (4 * a * h ^ 2) * t ^ 4 * tD2 = (PowerSeries.C (4 * a * h ^ 2) * tD2) * t ^ 4 by ring,
        ht_ord 4 _ 2 (by decide)]; ring
    have hT1_sq := ps_mul_order_and_coeff hT1_ord hT1_ord
    rw [← sq] at hT1_sq
    have hT2_ord : ∀ k < 5, PowerSeries.coeff k
        (PowerSeries.C 4 * (PowerSeries.C xQ * (XAu * tN2) + PowerSeries.C (4 * b * h ^ 2) * t ^ 4 * tD2) *
          (tD2 * XAu + PowerSeries.C (4 * h ^ 2) * t ^ 2 * tN2 + PowerSeries.C (4 * h ^ 2 * xQ) * t ^ 3 * tD2) * t) = 0 := fun k hk => by
      have hfa : ∀ j < 2, PowerSeries.coeff j
          (PowerSeries.C xQ * (XAu * tN2) + PowerSeries.C (4 * b * h ^ 2) * t ^ 4 * tD2) = 0 := fun j hj => by
        rw [map_add, PowerSeries.coeff_C_mul, hXN.1 j hj, mul_zero, zero_add]
        rw [show PowerSeries.C (4 * b * h ^ 2) * t ^ 4 * tD2 = (PowerSeries.C (4 * b * h ^ 2) * tD2) * t ^ 4 by ring]
        exact ht_ord 4 _ j (by omega)
      have hfb : ∀ j < 2, PowerSeries.coeff j
          (tD2 * XAu + PowerSeries.C (4 * h ^ 2) * t ^ 2 * tN2 + PowerSeries.C (4 * h ^ 2 * xQ) * t ^ 3 * tD2) = 0 := fun j hj => by
        rw [map_add, hS_ord j hj, zero_add]
        rw [show PowerSeries.C (4 * h ^ 2 * xQ) * t ^ 3 * tD2 = (PowerSeries.C (4 * h ^ 2 * xQ) * tD2) * t ^ 3 by ring]
        exact ht_ord 3 _ j (by omega)
      have h12 := (ps_mul_order_and_coeff hfa hfb).1
      have h123 := (ps_mul_order_and_coeff (m := 4) (n := 1) h12
        (fun j hj => by rw [Nat.lt_one_iff.mp hj, PowerSeries.coeff_X]; simp)).1 k hk
      rw [show PowerSeries.C 4 * (PowerSeries.C xQ * (XAu * tN2) + PowerSeries.C (4 * b * h ^ 2) * t ^ 4 * tD2) *
          (tD2 * XAu + PowerSeries.C (4 * h ^ 2) * t ^ 2 * tN2 + PowerSeries.C (4 * h ^ 2 * xQ) * t ^ 3 * tD2) * t =
          PowerSeries.C 4 * ((PowerSeries.C xQ * (XAu * tN2) + PowerSeries.C (4 * b * h ^ 2) * t ^ 4 * tD2) *
            (tD2 * XAu + PowerSeries.C (4 * h ^ 2) * t ^ 2 * tN2 + PowerSeries.C (4 * h ^ 2 * xQ) * t ^ 3 * tD2) * t) by ring]
      rw [PowerSeries.coeff_C_mul, h123, mul_zero]
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [map_sub, hT1_sq.1 k hk, hT2_ord k (by omega), sub_zero]
    · rw [map_sub, show (4 : ℕ) = 2 + 2 by decide, hT1_sq.2, hT1_2, hT2_ord 4 (by decide), sub_zero]; ring
  -- Branch `-u`: order `0`, coeff `0 = 16`!
  have hGm0 : PowerSeries.coeff 0
      (((recipPoly 14 B0 : (ZMod p)[X]) : PowerSeries (ZMod p)) +
        ((recipPoly 11 B1 : (ZMod p)[X]) : PowerSeries (ZMod p)) * (-u)) = 16 := by
    rw [hbr (-u) (by rw [neg_sq]; exact hu_sq)]
    rw [map_sub, show PowerSeries.C 4 * (PowerSeries.C xQ * ((rAps - PowerSeries.C 2 * -u) * tN2) +
          PowerSeries.C (4 * b * h ^ 2) * t ^ 4 * tD2) *
        (tD2 * (rAps - PowerSeries.C 2 * -u) + PowerSeries.C (4 * h ^ 2) * t ^ 2 * tN2 +
          PowerSeries.C (4 * h ^ 2 * xQ) * t ^ 3 * tD2) * t =
        (PowerSeries.C 4 * (PowerSeries.C xQ * ((rAps - PowerSeries.C 2 * -u) * tN2) +
          PowerSeries.C (4 * b * h ^ 2) * t ^ 4 * tD2) *
        (tD2 * (rAps - PowerSeries.C 2 * -u) + PowerSeries.C (4 * h ^ 2) * t ^ 2 * tN2 +
          PowerSeries.C (4 * h ^ 2 * xQ) * t ^ 3 * tD2)) * t ^ 1 by ring,
      ht_ord 1 _ 0 (by decide), sub_zero, sq, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
    have h0 : PowerSeries.coeff 0
        ((rAps - PowerSeries.C 2 * -u) * tN2 +
          PowerSeries.C xQ * t * (tD2 * (rAps - PowerSeries.C 2 * -u) + PowerSeries.C (4 * h ^ 2) * t ^ 2 * tN2) -
          PowerSeries.C (4 * a * h ^ 2) * t ^ 4 * tD2) = 4 := by
      rw [map_sub, map_add, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        show rAps - PowerSeries.C 2 * -u = rAps + PowerSeries.C 2 * u by ring, hA.2.1, htN2_0, mul_one]
      rw [show PowerSeries.C xQ * t * (tD2 * (rAps + PowerSeries.C 2 * u) + PowerSeries.C (4 * h ^ 2) * t ^ 2 * tN2) =
          (PowerSeries.C xQ * (tD2 * (rAps + PowerSeries.C 2 * u) + PowerSeries.C (4 * h ^ 2) * t ^ 2 * tN2)) * t ^ 1 by ring,
        ht_ord 1 _ 0 (by decide),
        show PowerSeries.C (4 * a * h ^ 2) * t ^ 4 * tD2 = (PowerSeries.C (4 * a * h ^ 2) * tD2) * t ^ 4 by ring,
        ht_ord 4 _ 0 (by decide)]; ring
    rw [h0]; ring
  have hprod := ps_mul_order_and_coeff hGp.1 (m := 4) (n := 0)
    (g := ((recipPoly 14 B0 : (ZMod p)[X]) : PowerSeries (ZMod p)) +
          ((recipPoly 11 B1 : (ZMod p)[X]) : PowerSeries (ZMod p)) * (-u))
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
  refine poly_deg_and_lc_of_recipPS hphid (by decide : 4 ≤ 28) hlc_ne ?_ ?_
  · rw [hfac]; exact hprod.1
  · rw [hfac, show (4 : ℕ) = 4 + 0 from rfl, hprod.2, hGp.2, hGm0]; ring

/-! ### 1D. Theorem 1 — Universal 8-Point Additive-Elliptic Fiber Bounds (`≤ 32` & `≤ 24`) -/

open Classical in
/-- Canonical even-`y` 8-point additive-elliptic fiber `N_{h1, h2}^{ev}(Δ)` on any prime-order
short Weierstrass curve `y² = x³ + a x + b`. -/
noncomputable def swEightPointEvenYFiber {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (h1 h2 : ZMod p) (Δ : ZMod n) : Finset (ZMod p) :=
  Finset.univ.filter fun x =>
    ∃ k0 ∈ Finset.Icc 1 (n - 1), ∃ k1 ∈ Finset.Icc 1 (n - 1),
    ∃ k2 ∈ Finset.Icc 1 (n - 1), ∃ k3 ∈ Finset.Icc 1 (n - 1),
      (swPtY G k0).val % 2 = 0 ∧ (swPtY G k1).val % 2 = 0 ∧
      (swPtY G k2).val % 2 = 0 ∧ (swPtY G k3).val % 2 = 0 ∧
      swPtX G k0 = x ∧ swPtX G k1 = x + h1 ∧
      swPtX G k2 = x + h2 ∧ swPtX G k3 = x + h1 + h2 ∧
      (k0 : ZMod n) - (k1 : ZMod n) - (k2 : ZMod n) + (k3 : ZMod n) = Δ

/-- Helper: chord formula `d² * x(P + Q) = f(xP) + f(xQ) - d² (xP + xQ) - 2 yP yQ` when `xQ - xP = d ≠ 0`. -/
private theorem sw_chord_x_cleared {p : ℕ} [Fact p.Prime] {a b xP yP xQ yQ : ZMod p}
    {hnsP : (swAffCurve p a b).Nonsingular xP yP}
    {hnsQ : (swAffCurve p a b).Nonsingular xQ yQ} (hx_ne : xP ≠ xQ) :
    let d := xQ - xP
    let A : (swAffCurve p a b).Point :=
      WeierstrassCurve.Affine.Point.some xP yP hnsP +
      WeierstrassCurve.Affine.Point.some xQ yQ hnsQ
    ∃ (xA yA : ZMod p) (hnsA : (swAffCurve p a b).Nonsingular xA yA),
      A = WeierstrassCurve.Affine.Point.some xA yA hnsA ∧
      d ^ 2 * xA = (xP ^ 3 + a * xP + b) + (xQ ^ 3 + a * xQ + b) - d ^ 2 * (xP + xQ) - 2 * yP * yQ := by
  have heqP : yP ^ 2 = xP ^ 3 + a * xP + b := by
    have h := hnsP.1; rw [WeierstrassCurve.Affine.equation_iff] at h
    simp only [swAffCurve, swCurve, WeierstrassCurve.toAffine] at h; linear_combination h
  have heqQ : yQ ^ 2 = xQ ^ 3 + a * xQ + b := by
    have h := hnsQ.1; rw [WeierstrassCurve.Affine.equation_iff] at h
    simp only [swAffCurve, swCurve, WeierstrassCurve.toAffine] at h; linear_combination h
  have hnot_opp : ¬ (xP = xQ ∧ yP = (swAffCurve p a b).negY xQ yQ) := fun h => hx_ne h.1
  have hadd := WeierstrassCurve.Affine.Point.add_some hnot_opp (h₁ := hnsP) (h₂ := hnsQ)
  refine ⟨_, _, _, hadd, ?_⟩
  rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
  simp only [swAffCurve, swCurve, WeierstrassCurve.toAffine, zero_mul, add_zero, sub_zero]
  have hd_ne : xQ - xP ≠ 0 := sub_ne_zero.mpr hx_ne.symm
  have h1 : (xQ - xP) ^ 2 * (((yP - yQ) / (xP - xQ)) ^ 2 - xP - xQ) =
      (yP - yQ) ^ 2 - (xQ - xP) ^ 2 * (xP + xQ) := by
    have hne' : xP - xQ ≠ 0 := sub_ne_zero.mpr hx_ne
    have : ((yP - yQ) / (xP - xQ)) ^ 2 = (yP - yQ) ^ 2 / (xQ - xP) ^ 2 := by
      rw [div_pow, show (xP - xQ) ^ 2 = (xQ - xP) ^ 2 by ring]
    rw [this]; field_simp [hd_ne]; ring
  rw [h1]
  linear_combination heqP + heqQ

/-- **Theorem 1 — Universal Short Weierstrass 8-Point Semaev–Bézout Fiber Bound (`≤ 32`, `≤ 8` at `Δ = 0`):**
For EVERY prime `p ≥ 5`, EVERY short Weierstrass curve `y² = x³ + a x + b` (including Bitcoin
`secp256k1`, all five `secp384k1` candidates, AND NIST `P-521` with `a = -3`!), EVERY prime-order
generator `G` (`addOrderOf G = n > 3` prime), EVERY `h1, h2 ≠ 0` with `h1 ≠ ±h2`, and EVERY `Δ : ZMod n`:
`(swEightPointEvenYFiber G h1 h2 Δ).card ≤ if Δ = 0 then 8 else 32`! -/
theorem sw_eight_point_fiber_le_32 {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    {h1 h2 : ZMod p} (hh1 : h1 ≠ 0) (hh2 : h2 ≠ 0) (hne : h1 ≠ h2) (hsum : h1 + h2 ≠ 0)
    (Δ : ZMod n) :
    (swEightPointEvenYFiber (n := n) G h1 h2 Δ).card ≤ if Δ = 0 then 8 else 32 := by
  classical
  have hn_prime : Nat.Prime n := Fact.out
  have hdA_ne : h1 + h2 ≠ 0 := hsum
  have hdB_ne : h2 - h1 ≠ 0 := sub_ne_zero.mpr hne.symm
  -- Helper: show `((k0 + k3) • G) - ((k1 + k2) • G) = Δ.val • G` from `(k0 : ZMod n) - k1 - k2 + k3 = Δ`.
  have hpt_rel : ∀ (k0 k1 k2 k3 : ℕ),
      ((k0 : ZMod n) - (k1 : ZMod n) - (k2 : ZMod n) + (k3 : ZMod n) = Δ) →
      (k0 • G + k3 • G) - (k1 • G + k2 • G) = Δ.val • G := by
    intro k0 k1 k2 k3 hrel
    have hz : ((k0 + k3 : ℕ) : ZMod n) = ((k1 + k2 + Δ.val : ℕ) : ZMod n) := by
      push_cast; rw [ZMod.natCast_zmod_val]; linear_combination hrel
    have hdvd : (n : ℤ) ∣ ((k0 + k3 : ℕ) : ℤ) - ((k1 + k2 + Δ.val : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp (by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; exact sub_eq_zero.mpr hz)
    have hsmul : (k0 + k3) • G = (k1 + k2 + Δ.val) • G := by
      have h1 : (((k0 + k3 : ℕ) : ℤ) - ((k1 + k2 + Δ.val : ℕ) : ℤ)) • G = 0 := by
        rcases hdvd with ⟨q, hq⟩
        rw [hq, mul_zsmul, zsmul_comm, natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero, zsmul_zero]
      rw [sub_zsmul, natCast_zsmul, natCast_zsmul] at h1
      exact sub_eq_zero.mp h1
    rw [← add_nsmul, hsmul, add_nsmul, add_nsmul]; abel
  by_cases hΔ : Δ = 0
  · -- Case `Δ = 0`: every `x ∈ fiber` is a root of `tildePhi0 a b h1 h2` (`deg = 8`)!
    rw [ite_eq_left hΔ]
    obtain ⟨hdeg0, _, hne0⟩ := tildePhi0_deg_and_lc hp5 a b h1 h2 hh1 hh2 hne hsum
    have hsub : swEightPointEvenYFiber (n := n) G h1 h2 Δ ⊆ (tildePhi0 a b h1 h2).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0]
      simp only [swEightPointEvenYFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨k0, hk0, k1, hk1, k2, hk2, k3, hk3, _, _, _, _, hx0, hx1, hx2, hx3, hrel⟩
      have hk0i := Finset.mem_Icc.mp hk0; have hk1i := Finset.mem_Icc.mp hk1
      have hk2i := Finset.mem_Icc.mp hk2; have hk3i := Finset.mem_Icc.mp hk3
      obtain ⟨hns0, hP0, heq0, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk0i.1 (by omega)
      obtain ⟨hns1, hP1, heq1, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk1i.1 (by omega)
      obtain ⟨hns2, hP2, heq2, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk2i.1 (by omega)
      obtain ⟨hns3, hP3, heq3, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk3i.1 (by omega)
      have hx03_ne : swPtX G k0 ≠ swPtX G k3 := by rw [hx0, hx3]; intro h; exact hdA_ne (by linear_combination -h)
      have hx12_ne : swPtX G k1 ≠ swPtX G k2 := by rw [hx1, hx2]; intro h; exact hdB_ne (by linear_combination -h)
      obtain ⟨xA, yA, hnsA, hA_eq, hxA_clr⟩ := sw_chord_x_cleared (hnsP := hns0) (hnsQ := hns3) hx03_ne
      obtain ⟨xB, yB, hnsB, hB_eq, hxB_clr⟩ := sw_chord_x_cleared (hnsP := hns1) (hnsQ := hns2) hx12_ne
      have hAB_eq : k0 • G + k3 • G = k1 • G + k2 • G := by
        have h := hpt_rel k0 k1 k2 k3 hrel
        rw [hΔ, ZMod.val_zero, zero_nsmul, sub_eq_zero] at h; exact h
      rw [hP0, hP3, hP1, hP2, hA_eq, hB_eq] at hAB_eq
      have hxAB : xA = xB := (WeierstrassCurve.Affine.Point.some.inj hAB_eq).1
      rw [hx0, hx3] at hxA_clr; rw [hx0] at heq0; rw [hx3] at heq3
      rw [hx1, hx2] at hxB_clr; rw [hx1] at heq1; rw [hx2] at heq2
      set u := swPtY G k0 * swPtY G k3
      set v := swPtY G k1 * swPtY G k2
      have hu2 : u ^ 2 = (swCubicPoly a b 0).eval x * (swCubicPoly a b (h1 + h2)).eval x := by
        simp only [u, swCubicPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, add_zero]
        rw [mul_pow, heq0, heq3]; ring
      have hv2 : v ^ 2 = (swCubicPoly a b h1).eval x * (swCubicPoly a b h2).eval x := by
        simp only [v, swCubicPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]
        rw [mul_pow, heq1, heq2]
      have hdiff0 : ((h2 - h1) ^ 2 * ((swCubicPoly a b 0).eval x + (swCubicPoly a b (h1 + h2)).eval x) -
          (h1 + h2) ^ 2 * ((swCubicPoly a b h1).eval x + (swCubicPoly a b h2).eval x)) -
          2 * (h2 - h1) ^ 2 * u + 2 * (h1 + h2) ^ 2 * v = 0 := by
        simp only [swCubicPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, add_zero]
        have hxA' : (h1 + h2) ^ 2 * xA = (x ^ 3 + a * x + b) + ((x + h1 + h2) ^ 3 + a * (x + h1 + h2) + b) -
            (h1 + h2) ^ 2 * (2 * x + h1 + h2) - 2 * u := by
          dsimp only [u]; linear_combination hxA_clr
        have hxB' : (h2 - h1) ^ 2 * xB = ((x + h1) ^ 3 + a * (x + h1) + b) + ((x + h2) ^ 3 + a * (x + h2) + b) -
            (h2 - h1) ^ 2 * (2 * x + h1 + h2) - 2 * v := by
          dsimp only [v]; linear_combination hxB_clr
        rw [hxAB] at hxA'
        linear_combination -(h2 - h1) ^ 2 * hxA' + (h1 + h2) ^ 2 * hxB'
      -- Now `tildePhi0.eval x` is the 4-branch norm of `R - 2 dB² u + 2 dA² v`, hence `= 0`!
      set Rval := (h2 - h1) ^ 2 * ((swCubicPoly a b 0).eval x + (swCubicPoly a b (h1 + h2)).eval x) -
          (h1 + h2) ^ 2 * ((swCubicPoly a b h1).eval x + (swCubicPoly a b h2).eval x)
      have hnorm : (tildePhi0 a b h1 h2).eval x =
          (Rval - 2 * (h2 - h1) ^ 2 * u + 2 * (h1 + h2) ^ 2 * v) *
          (Rval + 2 * (h2 - h1) ^ 2 * u + 2 * (h1 + h2) ^ 2 * v) *
          (Rval - 2 * (h2 - h1) ^ 2 * u - 2 * (h1 + h2) ^ 2 * v) *
          (Rval + 2 * (h2 - h1) ^ 2 * u - 2 * (h1 + h2) ^ 2 * v) := by
        simp only [tildePhi0, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Rval]
        rw [← hu2, ← hv2]; ring
      rw [Polynomial.IsRoot.def, hnorm, hdiff0, zero_mul, zero_mul, zero_mul]
    calc (swEightPointEvenYFiber (n := n) G h1 h2 Δ).card
        ≤ (tildePhi0 a b h1 h2).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (tildePhi0 a b h1 h2).roots.card := Multiset.toFinset_card_le _
      _ ≤ (tildePhi0 a b h1 h2).natDegree := Polynomial.card_roots' _
      _ = 8 := hdeg0
  · -- Case `Δ ≠ 0`: every `x ∈ fiber` is a root of `tildePhiQ a b xQ h1 h2` (`deg = 32`)!
    rw [ite_eq_right hΔ]
    have hΔ1 : 1 ≤ Δ.val := Nat.pos_of_ne_zero fun h0 =>
      hΔ (by rw [← ZMod.natCast_zmod_val Δ, h0]; simp)
    have hΔn : Δ.val < n := ZMod.val_lt Δ
    obtain ⟨hnsQ, hQ_eq, _, _⟩ := swPt_spec hp5 hn_prime hn3 hord hΔ1 hΔn
    set xQ := swPtX G Δ.val
    obtain ⟨hdegQ, _, hneQ⟩ := tildePhiQ_deg_and_lc hp5 a b xQ h1 h2 hne hsum
    have hsub : swEightPointEvenYFiber (n := n) G h1 h2 Δ ⊆ (tildePhiQ a b xQ h1 h2).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hneQ]
      simp only [swEightPointEvenYFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨k0, hk0, k1, hk1, k2, hk2, k3, hk3, _, _, _, _, hx0, hx1, hx2, hx3, hrel⟩
      have hk0i := Finset.mem_Icc.mp hk0; have hk1i := Finset.mem_Icc.mp hk1
      have hk2i := Finset.mem_Icc.mp hk2; have hk3i := Finset.mem_Icc.mp hk3
      obtain ⟨hns0, hP0, heq0, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk0i.1 (by omega)
      obtain ⟨hns1, hP1, heq1, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk1i.1 (by omega)
      obtain ⟨hns2, hP2, heq2, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk2i.1 (by omega)
      obtain ⟨hns3, hP3, heq3, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk3i.1 (by omega)
      have hx03_ne : swPtX G k0 ≠ swPtX G k3 := by rw [hx0, hx3]; intro h; exact hdA_ne (by linear_combination -h)
      have hx12_ne : swPtX G k1 ≠ swPtX G k2 := by rw [hx1, hx2]; intro h; exact hdB_ne (by linear_combination -h)
      obtain ⟨xA, yA, hnsA, hA_eq, hxA_clr⟩ := sw_chord_x_cleared (hnsP := hns0) (hnsQ := hns3) hx03_ne
      obtain ⟨xB, yB, hnsB, hB_eq, hxB_clr⟩ := sw_chord_x_cleared (hnsP := hns1) (hnsQ := hns2) hx12_ne
      have hABQ : (k0 • G + k3 • G) - (k1 • G + k2 • G) = Δ.val • G := hpt_rel k0 k1 k2 k3 hrel
      have hS3_zero : semaevS3 a b xA xB xQ = 0 :=
        sw_sub_eq_implies_semaevS3_eq_zero hp5 (by rw [hP0, hP3]; exact hA_eq)
          (by rw [hP1, hP2]; exact hB_eq) hQ_eq hABQ
      rw [hx0, hx3] at hxA_clr; rw [hx0] at heq0; rw [hx3] at heq3
      rw [hx1, hx2] at hxB_clr; rw [hx1] at heq1; rw [hx2] at heq2
      set u := swPtY G k0 * swPtY G k3
      set v := swPtY G k1 * swPtY G k2
      have hu2 : u ^ 2 = ((swCubicPoly a b 0 * swCubicPoly a b (h1 + h2)).eval x) := by
        simp only [u, swCubicPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, add_zero]
        rw [mul_pow, heq0, heq3]; ring
      have hv2 : v ^ 2 = ((swCubicPoly a b h1 * swCubicPoly a b h2).eval x) := by
        simp only [v, swCubicPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]
        rw [mul_pow, heq1, heq2]
      -- Evaluate `tildePhiQ.eval x` via `biqNorm4_eval` at `φ = Polynomial.evalRingHom x` and `(u, v)`!
      let φ := Polynomial.evalRingHom x
      have hφ_ev : ∀ P : (ZMod p)[X], φ P = P.eval x := fun _ => rfl
      have hφ_C : ∀ c : ZMod p, φ (C c) = c := fun c => Polynomial.eval_C
      set XA : (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] :=
        (swCubicPoly a b 0 + swCubicPoly a b (h1 + h2) -
          C ((h1 + h2) ^ 2) * (C 2 * X + C (h1 + h2)), C (-2), 0, 0)
      set XB : (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] :=
        (swCubicPoly a b h1 + swCubicPoly a b h2 -
          C ((h2 - h1) ^ 2) * (C 2 * X + C (h1 + h2)), 0, C (-2), 0)
      have hXA_val : biqEval φ u v XA = (h1 + h2) ^ 2 * xA := by
        simp only [XA, biqEval, hφ_ev, swCubicPoly, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_zero, zero_mul, add_zero]
        dsimp only [u]; linear_combination -hxA_clr
      have hXB_val : biqEval φ u v XB = (h2 - h1) ^ 2 * xB := by
        simp only [XB, biqEval, hφ_ev, swCubicPoly, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_zero, zero_mul, add_zero]
        dsimp only [v]; linear_combination -hxB_clr
      set XAB := biqMul (swCubicPoly a b 0 * swCubicPoly a b (h1 + h2))
          (swCubicPoly a b h1 * swCubicPoly a b h2) XA XB
      have hXAB_val : biqEval φ u v XAB = (h1 + h2) ^ 2 * (h2 - h1) ^ 2 * (xA * xB) := by
        dsimp only [XAB]
        rw [biqEval_mul φ hu2 hv2, hXA_val, hXB_val]; ring
      set Ssum : (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] :=
        (C ((h2 - h1) ^ 2) * XA.1 + C ((h1 + h2) ^ 2) * XB.1,
         C ((h2 - h1) ^ 2) * XA.2.1 + C ((h1 + h2) ^ 2) * XB.2.1,
         C ((h2 - h1) ^ 2) * XA.2.2.1 + C ((h1 + h2) ^ 2) * XB.2.2.1,
         C ((h2 - h1) ^ 2) * XA.2.2.2 + C ((h1 + h2) ^ 2) * XB.2.2.2)
      have hSsum_val : biqEval φ u v Ssum = (h1 + h2) ^ 2 * (h2 - h1) ^ 2 * (xA + xB) := by
        have hlin : biqEval φ u v Ssum = (h2 - h1) ^ 2 * biqEval φ u v XA + (h1 + h2) ^ 2 * biqEval φ u v XB := by
          simp only [Ssum, biqEval, map_add, map_mul, hφ_C]; ring
        rw [hlin, hXA_val, hXB_val]; ring
      -- Unfold `tildePhiQ` and apply `biqNorm4_eval` + `biqEval_mul`!
      change φ (tildePhiQ a b xQ h1 h2) = 0
      unfold tildePhiQ
      rw [biqNorm4_eval φ hu2 hv2]
      suffices hfirst : biqEval φ u v (tildePhiQTuple a b xQ h1 h2) = 0 by
        rw [hfirst, zero_mul, zero_mul, zero_mul]
      unfold tildePhiQTuple; dsimp only
      have hlin_sub : ∀ (A B : (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X]) (c : ZMod p),
          biqEval φ u v (A.1 - C c * B.1, A.2.1 - C c * B.2.1, A.2.2.1 - C c * B.2.2.1, A.2.2.2 - C c * B.2.2.2) =
          biqEval φ u v A - c * biqEval φ u v B := fun A B c => by
        simp only [biqEval, map_sub, map_mul, hφ_C]; ring
      rw [hlin_sub, biqEval_mul φ hu2 hv2, biqEval_mul φ hu2 hv2]
      set dA2 := (h1 + h2) ^ 2
      set dB2 := (h2 - h1) ^ 2
      have hterm1 : biqEval φ u v
          (XAB.1 + C xQ * Ssum.1 - C (a * dA2 * dB2), XAB.2.1 + C xQ * Ssum.2.1,
           XAB.2.2.1 + C xQ * Ssum.2.2.1, XAB.2.2.2 + C xQ * Ssum.2.2.2) =
          dA2 * dB2 * (xA * xB + xB * xQ + xQ * xA - a) := by
        have hlin : biqEval φ u v
            (XAB.1 + C xQ * Ssum.1 - C (a * dA2 * dB2), XAB.2.1 + C xQ * Ssum.2.1,
             XAB.2.2.1 + C xQ * Ssum.2.2.1, XAB.2.2.2 + C xQ * Ssum.2.2.2) =
            biqEval φ u v XAB + xQ * biqEval φ u v Ssum - a * dA2 * dB2 := by
          simp only [biqEval, map_sub, map_add, map_mul, hφ_C]; ring
        rw [hlin, hXAB_val, hSsum_val]; dsimp only [dA2, dB2]; ring
      have hterm2a : biqEval φ u v
          (C xQ * XAB.1 + C (b * dA2 * dB2), C xQ * XAB.2.1, C xQ * XAB.2.2.1, C xQ * XAB.2.2.2) =
          dA2 * dB2 * (xA * xB * xQ + b) := by
        have hlin : biqEval φ u v
            (C xQ * XAB.1 + C (b * dA2 * dB2), C xQ * XAB.2.1, C xQ * XAB.2.2.1, C xQ * XAB.2.2.2) =
            xQ * biqEval φ u v XAB + b * dA2 * dB2 := by
          simp only [biqEval, map_add, map_mul, hφ_C]; ring
        rw [hlin, hXAB_val]; dsimp only [dA2, dB2]; ring
      have hterm2b : biqEval φ u v
          (Ssum.1 + C (dA2 * dB2 * xQ), Ssum.2.1, Ssum.2.2.1, Ssum.2.2.2) =
          dA2 * dB2 * (xA + xB + xQ) := by
        have hlin : biqEval φ u v
            (Ssum.1 + C (dA2 * dB2 * xQ), Ssum.2.1, Ssum.2.2.1, Ssum.2.2.2) =
            biqEval φ u v Ssum + dA2 * dB2 * xQ := by
          simp only [biqEval, map_add, hφ_C]; ring
        rw [hlin, hSsum_val]; dsimp only [dA2, dB2]; ring
      change biqEval φ u v (XAB.1 + C xQ * Ssum.1 - C (a * dA2 * dB2), XAB.2.1 + C xQ * Ssum.2.1,
            XAB.2.2.1 + C xQ * Ssum.2.2.1, XAB.2.2.2 + C xQ * Ssum.2.2.2) *
          biqEval φ u v (XAB.1 + C xQ * Ssum.1 - C (a * dA2 * dB2), XAB.2.1 + C xQ * Ssum.2.1,
            XAB.2.2.1 + C xQ * Ssum.2.2.1, XAB.2.2.2 + C xQ * Ssum.2.2.2) -
          4 * (biqEval φ u v (C xQ * XAB.1 + C (b * dA2 * dB2), C xQ * XAB.2.1, C xQ * XAB.2.2.1, C xQ * XAB.2.2.2) *
            biqEval φ u v (Ssum.1 + C (dA2 * dB2 * xQ), Ssum.2.1, Ssum.2.2.1, Ssum.2.2.2)) = 0
      rw [hterm1, hterm2a, hterm2b]
      have hid : (dA2 * dB2 * (xA * xB + xB * xQ + xQ * xA - a)) *
            (dA2 * dB2 * (xA * xB + xB * xQ + xQ * xA - a)) -
            4 * ((dA2 * dB2 * (xA * xB * xQ + b)) *
            (dA2 * dB2 * (xA + xB + xQ))) =
            (dA2 ^ 2 * dB2 ^ 2) * semaevS3 a b xA xB xQ := by
        unfold semaevS3; ring
      rw [hid, hS3_zero, mul_zero]
    calc (swEightPointEvenYFiber (n := n) G h1 h2 Δ).card
        ≤ (tildePhiQ a b xQ h1 h2).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (tildePhiQ a b xQ h1 h2).roots.card := Multiset.toFinset_card_le _
      _ ≤ (tildePhiQ a b xQ h1 h2).natDegree := Polynomial.card_roots' _
      _ = 32 := hdegQ

/-- `j = 0` alias matching `j0_eight_point_fiber_le_32`. -/
theorem j0_eight_point_fiber_le_32 {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} {G : (swAffCurve p 0 b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    {h1 h2 : ZMod p} (hh1 : h1 ≠ 0) (hh2 : h2 ≠ 0) (hne : h1 ≠ h2) (hsum : h1 + h2 ≠ 0)
    (Δ : ZMod n) :
    (swEightPointEvenYFiber (n := n) G h1 h2 Δ).card ≤ if Δ = 0 then 8 else 32 :=
  sw_eight_point_fiber_le_32 hp5 hn3 hord hh1 hh2 hne hsum Δ

/-- **Special Diagonal `h₁ = h₂ = h ≠ 0` 8-Point Fiber Bound (`≤ 24`, `≤ 8` at `Δ = 0`):**
On ANY prime-order short Weierstrass curve `y² = x³ + a x + b` (`p ≥ 5`), when `h1 = h2 = h ≠ 0`,
canonical even-`y` points have `P1 = P2` identically, giving `P0 + P3 - 2 P1 = Q_Δ` and degree `24`
(`8` at `Δ = 0`). -/
theorem sw_eight_point_fiber_eq_le_24 {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    {h : ZMod p} (hh : h ≠ 0) (Δ : ZMod n) :
    (swEightPointEvenYFiber (n := n) G h h Δ).card ≤ if Δ = 0 then 8 else 24 := by
  classical
  have hn_prime : Nat.Prime n := Fact.out
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0; have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have h2h_ne : 2 * h ≠ 0 := mul_ne_zero h2_ne hh
  have hpt_rel : ∀ (k0 k1 k2 k3 : ℕ),
      ((k0 : ZMod n) - (k1 : ZMod n) - (k2 : ZMod n) + (k3 : ZMod n) = Δ) →
      (k0 • G + k3 • G) - (k1 • G + k2 • G) = Δ.val • G := by
    intro k0 k1 k2 k3 hrel
    have hz : ((k0 + k3 : ℕ) : ZMod n) = ((k1 + k2 + Δ.val : ℕ) : ZMod n) := by
      push_cast; rw [ZMod.natCast_zmod_val]; linear_combination hrel
    have hdvd : (n : ℤ) ∣ ((k0 + k3 : ℕ) : ℤ) - ((k1 + k2 + Δ.val : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp (by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; exact sub_eq_zero.mpr hz)
    have hsmul : (k0 + k3) • G = (k1 + k2 + Δ.val) • G := by
      have h1 : (((k0 + k3 : ℕ) : ℤ) - ((k1 + k2 + Δ.val : ℕ) : ℤ)) • G = 0 := by
        rcases hdvd with ⟨q, hq⟩
        rw [hq, mul_zsmul, zsmul_comm, natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero, zsmul_zero]
      rw [sub_zsmul, natCast_zsmul, natCast_zsmul] at h1
      exact sub_eq_zero.mp h1
    rw [← add_nsmul, hsmul, add_nsmul, add_nsmul]; abel
  -- Helper: doubling `x`-coordinate on `y² = x³ + a x + b`.
  have hdbl_x : ∀ {x1 y1 : ZMod p} {hns1 : (swAffCurve p a b).Nonsingular x1 y1} (hy1_ne : y1 ≠ 0),
      ∃ (xB yB : ZMod p) (hnsB : (swAffCurve p a b).Nonsingular xB yB),
        (WeierstrassCurve.Affine.Point.some x1 y1 hns1 +
         WeierstrassCurve.Affine.Point.some x1 y1 hns1) = WeierstrassCurve.Affine.Point.some xB yB hnsB ∧
        4 * (x1 ^ 3 + a * x1 + b) * xB = x1 ^ 4 - 2 * a * x1 ^ 2 - 8 * b * x1 + a ^ 2 := by
    intro x1 y1 hns1 hy1_ne
    have heq1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b := by
      have h1 := hns1.1; rw [WeierstrassCurve.Affine.equation_iff] at h1
      simp only [swAffCurve, swCurve, WeierstrassCurve.toAffine] at h1; linear_combination h1
    have hnot_opp : ¬ (x1 = x1 ∧ y1 = (swAffCurve p a b).negY x1 y1) := by
      intro h1; simp only [WeierstrassCurve.Affine.negY, swAffCurve, swCurve, WeierstrassCurve.toAffine] at h1
      have h2y : 2 * y1 = 0 := by linear_combination h1.2
      exact hy1_ne ((mul_eq_zero.mp h2y).resolve_left h2_ne)
    refine ⟨_, _, _, WeierstrassCurve.Affine.Point.add_some hnot_opp (h₁ := hns1) (h₂ := hns1), ?_⟩
    rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl (fun h => hnot_opp ⟨rfl, h⟩)]
    simp only [WeierstrassCurve.Affine.negY, swAffCurve, swCurve, WeierstrassCurve.toAffine,
      zero_mul, add_zero, sub_zero, sub_neg_eq_add]
    rw [show y1 + y1 = 2 * y1 by ring]
    have hden_ne : 2 * y1 ≠ 0 := mul_ne_zero h2_ne hy1_ne
    have h1 : 4 * y1 ^ 2 * (((3 * x1 ^ 2 + a) / (2 * y1)) ^ 2 - x1 - x1) =
        (3 * x1 ^ 2 + a) ^ 2 - 8 * x1 * y1 ^ 2 := by
      rw [div_pow, show (2 * y1) ^ 2 = 4 * y1 ^ 2 by ring]
      have h4_ne : (4 : ZMod p) ≠ 0 := by
        rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero h2_ne h2_ne
      have h4y : 4 * y1 ^ 2 ≠ 0 := mul_ne_zero h4_ne (pow_ne_zero 2 hy1_ne)
      field_simp [h4_ne, hy1_ne, h4y]; ring
    linear_combination h1 - 4 * (((3 * x1 ^ 2 + a) / (2 * y1)) ^ 2 - x1 - x1) * heq1 - 8 * x1 * heq1
  by_cases hΔ : Δ = 0
  · rw [ite_eq_left hΔ]
    obtain ⟨hdeg0, _, hne0⟩ := tildePhi0Eq_deg_and_lc hp5 a b h hh
    have hsub : swEightPointEvenYFiber (n := n) G h h Δ ⊆ (tildePhi0Eq a b h).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0]
      simp only [swEightPointEvenYFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨k0, hk0, k1, hk1, k2, hk2, k3, hk3, _, hev1, hev2, _, hx0, hx1, hx2, hx3, hrel⟩
      have hk0i := Finset.mem_Icc.mp hk0; have hk1i := Finset.mem_Icc.mp hk1
      have hk2i := Finset.mem_Icc.mp hk2; have hk3i := Finset.mem_Icc.mp hk3
      -- Since `k1, k2` BOTH have even `y` and `swPtX G k1 = x + h = swPtX G k2`, `k1 = k2`!
      have hk12 : k1 = k2 := by
        have hinj := (sw_evenY_card_and_inj hp5 hn_prime hn3 hord).1
        exact hinj (Finset.mem_filter.mpr ⟨hk1, hev1⟩) (Finset.mem_filter.mpr ⟨hk2, hev2⟩) (hx1.trans hx2.symm)
      subst hk12
      obtain ⟨hns0, hP0, heq0, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk0i.1 (by omega)
      obtain ⟨hns1, hP1, heq1, hy1_ne⟩ := swPt_spec hp5 hn_prime hn3 hord hk1i.1 (by omega)
      obtain ⟨hns3, hP3, heq3, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk3i.1 (by omega)
      have hx03_ne : swPtX G k0 ≠ swPtX G k3 := by
        rw [hx0, hx3]; intro h1; exact h2h_ne (by linear_combination -h1)
      obtain ⟨xA, yA, hnsA, hA_eq, hxA_clr⟩ := sw_chord_x_cleared (hnsP := hns0) (hnsQ := hns3) hx03_ne
      obtain ⟨xB, yB, hnsB, hB_eq, hxB_clr⟩ := hdbl_x (hns1 := hns1) hy1_ne
      have hAB_eq : k0 • G + k3 • G = k1 • G + k1 • G := by
        have h1 := hpt_rel k0 k1 k1 k3 hrel
        rw [hΔ, ZMod.val_zero, zero_nsmul, sub_eq_zero] at h1; exact h1
      rw [hP0, hP3, hP1, hA_eq, hB_eq] at hAB_eq
      have hxAB : xA = xB := (WeierstrassCurve.Affine.Point.some.inj hAB_eq).1
      rw [hx0, hx3] at hxA_clr; rw [hx0] at heq0; rw [hx3] at heq3
      rw [hx1] at hxB_clr heq1
      set u := swPtY G k0 * swPtY G k3
      have hu2 : u ^ 2 = (swCubicPoly a b 0).eval x * (swCubicPoly a b (2 * h)).eval x := by
        simp only [u, swCubicPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, add_zero]
        rw [mul_pow, heq0, heq3]; ring
      have hB0_eq : ((C 4 * swCubicPoly a b h) *
          (swCubicPoly a b 0 + swCubicPoly a b (2 * h) - C (4 * h ^ 2) * (C 2 * X + C (2 * h))) -
          C (4 * h ^ 2) * ((X + C h) ^ 4 - C (2 * a) * (X + C h) ^ 2 - C (8 * b) * (X + C h) + C (a ^ 2))).eval x =
          2 * (4 * ((x + h) ^ 3 + a * (x + h) + b)) * u := by
        simp only [swCubicPoly, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, add_zero]
        have hxA' : 4 * h ^ 2 * xA = (x ^ 3 + a * x + b) + ((x + 2 * h) ^ 3 + a * (x + 2 * h) + b) -
            4 * h ^ 2 * (2 * x + 2 * h) - 2 * u := by
          dsimp only [u]; linear_combination hxA_clr
        rw [hxAB] at hxA'
        linear_combination -4 * ((x + h) ^ 3 + a * (x + h) + b) * hxA' + 4 * h ^ 2 * hxB_clr
      rw [Polynomial.IsRoot.def]
      unfold tildePhi0Eq; dsimp only
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, hB0_eq, Polynomial.eval_mul, Polynomial.eval_mul, ← hu2]
      simp only [swCubicPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]; ring
    calc (swEightPointEvenYFiber (n := n) G h h Δ).card
        ≤ (tildePhi0Eq a b h).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (tildePhi0Eq a b h).roots.card := Multiset.toFinset_card_le _
      _ ≤ (tildePhi0Eq a b h).natDegree := Polynomial.card_roots' _
      _ = 8 := hdeg0
  · rw [ite_eq_right hΔ]
    have hΔ1 : 1 ≤ Δ.val := Nat.pos_of_ne_zero fun h0 =>
      hΔ (by rw [← ZMod.natCast_zmod_val Δ, h0]; simp)
    have hΔn : Δ.val < n := ZMod.val_lt Δ
    obtain ⟨hnsQ, hQ_eq, _, _⟩ := swPt_spec hp5 hn_prime hn3 hord hΔ1 hΔn
    set xQ := swPtX G Δ.val
    obtain ⟨hdegQ, _, hneQ⟩ := tildePhiQEq_deg_and_lc hp5 a b xQ h hh
    have hsub : swEightPointEvenYFiber (n := n) G h h Δ ⊆ (tildePhiQEq a b xQ h).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hneQ]
      simp only [swEightPointEvenYFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨k0, hk0, k1, hk1, k2, hk2, k3, hk3, _, hev1, hev2, _, hx0, hx1, hx2, hx3, hrel⟩
      have hk0i := Finset.mem_Icc.mp hk0; have hk1i := Finset.mem_Icc.mp hk1
      have hk2i := Finset.mem_Icc.mp hk2; have hk3i := Finset.mem_Icc.mp hk3
      have hk12 : k1 = k2 := by
        have hinj := (sw_evenY_card_and_inj hp5 hn_prime hn3 hord).1
        exact hinj (Finset.mem_filter.mpr ⟨hk1, hev1⟩) (Finset.mem_filter.mpr ⟨hk2, hev2⟩) (hx1.trans hx2.symm)
      subst hk12
      obtain ⟨hns0, hP0, heq0, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk0i.1 (by omega)
      obtain ⟨hns1, hP1, heq1, hy1_ne⟩ := swPt_spec hp5 hn_prime hn3 hord hk1i.1 (by omega)
      obtain ⟨hns3, hP3, heq3, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk3i.1 (by omega)
      have hx03_ne : swPtX G k0 ≠ swPtX G k3 := by
        rw [hx0, hx3]; intro h1; exact h2h_ne (by linear_combination -h1)
      obtain ⟨xA, yA, hnsA, hA_eq, hxA_clr⟩ := sw_chord_x_cleared (hnsP := hns0) (hnsQ := hns3) hx03_ne
      obtain ⟨xB, yB, hnsB, hB_eq, hxB_clr⟩ := hdbl_x (hns1 := hns1) hy1_ne
      have hABQ : (k0 • G + k3 • G) - (k1 • G + k1 • G) = Δ.val • G := hpt_rel k0 k1 k1 k3 hrel
      have hS3_zero : semaevS3 a b xA xB xQ = 0 :=
        sw_sub_eq_implies_semaevS3_eq_zero hp5 (by rw [hP0, hP3]; exact hA_eq)
          (by rw [hP1]; exact hB_eq) hQ_eq hABQ
      rw [hx0, hx3] at hxA_clr; rw [hx0] at heq0; rw [hx3] at heq3
      rw [hx1] at hxB_clr heq1
      set u := swPtY G k0 * swPtY G k3
      have hu2 : u ^ 2 = (swCubicPoly a b 0 * swCubicPoly a b (2 * h)).eval x := by
        simp only [u, swCubicPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, add_zero]
        rw [mul_pow, heq0, heq3]; ring
      set D2v := 4 * ((x + h) ^ 3 + a * (x + h) + b)
      set N2v := (x + h) ^ 4 - 2 * a * (x + h) ^ 2 - 8 * b * (x + h) + a ^ 2
      have hXA_v : (swCubicPoly a b 0 + swCubicPoly a b (2 * h) - C (4 * h ^ 2) * (C 2 * X + C (2 * h))).eval x -
          2 * u = 4 * h ^ 2 * xA := by
        simp only [swCubicPoly, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, add_zero]
        dsimp only [u]; linear_combination -hxA_clr
      have hNB_v : N2v = D2v * xB := hxB_clr.symm
      rw [Polynomial.IsRoot.def]
      unfold tildePhiQEq; dsimp only
      rw [Polynomial.eval_mul] at hu2
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [← hu2]
      set rAv := (swCubicPoly a b 0).eval x + (swCubicPoly a b (2 * h)).eval x - 4 * h ^ 2 * (2 * x + 2 * h)
      have hrAv_eq : rAv = (swCubicPoly a b 0 + swCubicPoly a b (2 * h) - C (4 * h ^ 2) * (C 2 * X + C (2 * h))).eval x := by
        simp only [rAv, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [← hrAv_eq] at hXA_v
      have hD2_ev : 4 * (swCubicPoly a b h).eval x = D2v := by
        simp only [swCubicPoly, D2v, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]
      rw [hD2_ev]
      change (((rAv * N2v + xQ * (D2v * rAv + 4 * h ^ 2 * N2v) - 4 * a * h ^ 2 * D2v) ^ 2 +
          (-2 * N2v + xQ * (D2v * -2)) ^ 2 * u ^ 2 -
          4 * ((xQ * (rAv * N2v) + 4 * b * h ^ 2 * D2v) * (D2v * rAv + 4 * h ^ 2 * N2v + 4 * h ^ 2 * xQ * D2v) +
            xQ * (-2 * N2v) * (D2v * -2) * u ^ 2)) ^ 2 -
        (2 * (rAv * N2v + xQ * (D2v * rAv + 4 * h ^ 2 * N2v) - 4 * a * h ^ 2 * D2v) *
            (-2 * N2v + xQ * (D2v * -2)) -
          4 * ((xQ * (rAv * N2v) + 4 * b * h ^ 2 * D2v) * (D2v * -2) +
            xQ * (-2 * N2v) * (D2v * rAv + 4 * h ^ 2 * N2v + 4 * h ^ 2 * xQ * D2v))) ^ 2 * u ^ 2) = 0
      -- Factor `B0² - B1² u² = (B0 + B1 u)(B0 - B1 u)` and show `B0 + B1 u = (4 h² D2v)² * semaevS3 = 0`!
      set T1_0 := rAv * N2v + xQ * (D2v * rAv + 4 * h ^ 2 * N2v) - 4 * a * h ^ 2 * D2v
      set T1_1 := -2 * N2v + xQ * (D2v * -2)
      set T2a_0 := xQ * (rAv * N2v) + 4 * b * h ^ 2 * D2v
      set T2a_1 := xQ * (-2 * N2v)
      set T2b_0 := D2v * rAv + 4 * h ^ 2 * N2v + 4 * h ^ 2 * xQ * D2v
      set T2b_1 := D2v * -2
      have hfac_gen : ∀ (a0 a1 b0 b1 c0 c1 u0 : ZMod p),
          ((a0 ^ 2 + a1 ^ 2 * u0 ^ 2) - 4 * (b0 * c0 + b1 * c1 * u0 ^ 2)) ^ 2 -
            (2 * a0 * a1 - 4 * (b0 * c1 + b1 * c0)) ^ 2 * u0 ^ 2 =
          ((a0 + a1 * u0) ^ 2 - 4 * (b0 + b1 * u0) * (c0 + c1 * u0)) *
          ((a0 - a1 * u0) ^ 2 - 4 * (b0 - b1 * u0) * (c0 - c1 * u0)) := fun _ _ _ _ _ _ _ => by ring
      have hfac := hfac_gen T1_0 T1_1 T2a_0 T2a_1 T2b_0 T2b_1 u
      have hfirst0 : (T1_0 + T1_1 * u) ^ 2 - 4 * (T2a_0 + T2a_1 * u) * (T2b_0 + T2b_1 * u) = 0 := by
        have hT1 : T1_0 + T1_1 * u = 4 * h ^ 2 * D2v * (xA * xB + xB * xQ + xQ * xA - a) := by
          dsimp only [T1_0, T1_1]; rw [hNB_v]
          linear_combination (D2v * xB + xQ * D2v) * hXA_v
        have hT2a : T2a_0 + T2a_1 * u = 4 * h ^ 2 * D2v * (xA * xB * xQ + b) := by
          dsimp only [T2a_0, T2a_1]; rw [hNB_v]
          linear_combination xQ * D2v * xB * hXA_v
        have hT2b : T2b_0 + T2b_1 * u = 4 * h ^ 2 * D2v * (xA + xB + xQ) := by
          dsimp only [T2b_0, T2b_1]; rw [hNB_v]
          linear_combination D2v * hXA_v
        rw [hT1, hT2a, hT2b]
        have hid : (4 * h ^ 2 * D2v * (xA * xB + xB * xQ + xQ * xA - a)) ^ 2 -
            4 * (4 * h ^ 2 * D2v * (xA * xB * xQ + b)) * (4 * h ^ 2 * D2v * (xA + xB + xQ)) =
            (4 * h ^ 2 * D2v) ^ 2 * semaevS3 a b xA xB xQ := by unfold semaevS3; ring
        rw [hid, hS3_zero, mul_zero]
      have hlhs : ((T1_0 ^ 2 + T1_1 ^ 2 * u ^ 2) - 4 * (T2a_0 * T2b_0 + T2a_1 * T2b_1 * u ^ 2)) ^ 2 -
          (2 * T1_0 * T1_1 - 4 * (T2a_0 * T2b_1 + T2a_1 * T2b_0)) ^ 2 * u ^ 2 = 0 := by
        rw [hfac, hfirst0, zero_mul]
      convert hlhs using 2
    calc (swEightPointEvenYFiber (n := n) G h h Δ).card
        ≤ (tildePhiQEq a b xQ h).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (tildePhiQEq a b xQ h).roots.card := Multiset.toFinset_card_le _
      _ ≤ (tildePhiQEq a b xQ h).natDegree := Polynomial.card_roots' _
      _ = 24 := hdegQ

end Section1SemaevBezout8Pt

/-! ## Section 2: 3-Way Box Norm, Gowers–Cauchy–Schwarz, `‖T‖_{□³} ≤ ‖T‖_{L₄}`, Ramp Smoothing, & Parseval Generator-Average -/

section Section2Box3AndRampSmoothing

/-- Normalized 3-way octahedral / BNS box-norm 8th power of `T : Fin X1 → Fin X2 → Fin X3 → ℂ`. -/
noncomputable def box3NormPow8 {X1 X2 X3 : ℕ} (T : Fin X1 → Fin X2 → Fin X3 → ℂ) : ℝ :=
  ((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ *
    ∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
      ‖∑ u : Fin X1,
        T u v0 w0 * starRingEnd ℂ (T u v1 w0) * starRingEnd ℂ (T u v0 w1) * T u v1 w1‖ ^ 2

/-- Normalized 3-way box norm `‖T‖_{□³} = (box3NormPow8 T) ^ (1 / 8)`. -/
noncomputable def box3Norm {X1 X2 X3 : ℕ} (T : Fin X1 → Fin X2 → Fin X3 → ℂ) : ℝ :=
  (box3NormPow8 T) ^ ((1 : ℝ) / 8)

theorem box3NormPow8_nonneg {X1 X2 X3 : ℕ} (T : Fin X1 → Fin X2 → Fin X3 → ℂ) :
    0 ≤ box3NormPow8 T := by
  unfold box3NormPow8
  refine mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) ?_
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem box3Norm_nonneg {X1 X2 X3 : ℕ} (T : Fin X1 → Fin X2 → Fin X3 → ℂ) :
    0 ≤ box3Norm T := Real.rpow_nonneg (box3NormPow8_nonneg T) _

theorem box3Norm_pow8 {X1 X2 X3 : ℕ} (T : Fin X1 → Fin X2 → Fin X3 → ℂ) :
    (box3Norm T) ^ 8 = box3NormPow8 T := by
  unfold box3Norm
  rw [← Real.rpow_natCast, ← Real.rpow_mul (box3NormPow8_nonneg T)]
  norm_num

theorem box3Norm_smul {X1 X2 X3 : ℕ} (c : ℂ) (T : Fin X1 → Fin X2 → Fin X3 → ℂ) :
    box3Norm (fun u v w => c * T u v w) = ‖c‖ * box3Norm T := by
  have h8 : box3NormPow8 (fun u v w => c * T u v w) = ‖c‖ ^ 8 * box3NormPow8 T := by
    unfold box3NormPow8
    have hterm : ∀ v0 v1 w0 w1,
        ‖∑ u : Fin X1, (c * T u v0 w0) * starRingEnd ℂ (c * T u v1 w0) *
          starRingEnd ℂ (c * T u v0 w1) * (c * T u v1 w1)‖ ^ 2 =
        ‖c‖ ^ 8 * ‖∑ u : Fin X1,
          T u v0 w0 * starRingEnd ℂ (T u v1 w0) * starRingEnd ℂ (T u v0 w1) * T u v1 w1‖ ^ 2 := fun v0 v1 w0 w1 => by
      have hfac : (∑ u : Fin X1, (c * T u v0 w0) * starRingEnd ℂ (c * T u v1 w0) *
          starRingEnd ℂ (c * T u v0 w1) * (c * T u v1 w1)) =
          (c * starRingEnd ℂ c * starRingEnd ℂ c * c) *
          ∑ u : Fin X1, T u v0 w0 * starRingEnd ℂ (T u v1 w0) * starRingEnd ℂ (T u v0 w1) * T u v1 w1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_; simp only [map_mul]; ring
      rw [hfac, norm_mul, mul_pow]
      have hc4 : ‖c * starRingEnd ℂ c * starRingEnd ℂ c * c‖ ^ 2 = ‖c‖ ^ 8 := by
        simp only [norm_mul, Complex.norm_conj]; ring
      rw [hc4]
    simp_rw [hterm, ← Finset.mul_sum]; ring
  unfold box3Norm
  rw [h8, Real.mul_rpow (pow_nonneg (norm_nonneg c) 8) (box3NormPow8_nonneg T),
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg c)]
  norm_num

/-- Real-valued 8-way Cauchy–Schwarz helper for finite sums of complex numbers:
`‖∑ i ∈ s, a i * b i‖ ^ 2 ≤ (∑ i ∈ s, ‖a i‖ ^ 2) * (∑ i ∈ s, ‖b i‖ ^ 2)`. -/
private theorem complex_sum_mul_norm_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤ (∑ i ∈ s, ‖a i‖ ^ 2) * (∑ i ∈ s, ‖b i‖ ^ 2) := by
  calc ‖∑ i ∈ s, a i * b i‖ ^ 2
      ≤ (∑ i ∈ s, ‖a i * b i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s _) 2
    _ = (∑ i ∈ s, ‖a i‖ * ‖b i‖) ^ 2 := by simp_rw [norm_mul]
    _ ≤ (∑ i ∈ s, ‖a i‖ ^ 2) * (∑ i ∈ s, ‖b i‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq s _ _

/-- Normalized 8-function Gowers inner product `⟨T_000, ..., T_111⟩_{□³}`! -/
noncomputable def box3Inner8 {X1 X2 X3 : ℕ}
    (T000 T100 T010 T110 T001 T101 T011 T111 : Fin X1 → Fin X2 → Fin X3 → ℂ) : ℂ :=
  (((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ : ℂ) *
    ∑ u0 : Fin X1, ∑ u1 : Fin X1, ∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
      T000 u0 v0 w0 * starRingEnd ℂ (T100 u1 v0 w0) *
      starRingEnd ℂ (T010 u0 v1 w0) * T110 u1 v1 w0 *
      starRingEnd ℂ (T001 u0 v0 w1) * T101 u1 v0 w1 *
      T011 u0 v1 w1 * starRingEnd ℂ (T111 u1 v1 w1)

theorem box3Inner8_self {X1 X2 X3 : ℕ} (T : Fin X1 → Fin X2 → Fin X3 → ℂ) :
    box3Inner8 T T T T T T T T = (box3NormPow8 T : ℂ) := by
  unfold box3Inner8 box3NormPow8
  push_cast
  congr 1
  have hswap : (∑ u0 : Fin X1, ∑ u1 : Fin X1, ∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
      T u0 v0 w0 * starRingEnd ℂ (T u1 v0 w0) * starRingEnd ℂ (T u0 v1 w0) * T u1 v1 w0 *
      starRingEnd ℂ (T u0 v0 w1) * T u1 v0 w1 * T u0 v1 w1 * starRingEnd ℂ (T u1 v1 w1)) =
      ∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
        (∑ u0 : Fin X1, T u0 v0 w0 * starRingEnd ℂ (T u0 v1 w0) * starRingEnd ℂ (T u0 v0 w1) * T u0 v1 w1) *
        starRingEnd ℂ (∑ u1 : Fin X1, T u1 v0 w0 * starRingEnd ℂ (T u1 v1 w0) * starRingEnd ℂ (T u1 v0 w1) * T u1 v1 w1) := by
    let f : Fin X1 → Fin X1 → Fin X2 → Fin X2 → Fin X3 → Fin X3 → ℂ := fun u0 u1 v0 v1 w0 w1 =>
      T u0 v0 w0 * starRingEnd ℂ (T u1 v0 w0) * starRingEnd ℂ (T u0 v1 w0) * T u1 v1 w0 *
      starRingEnd ℂ (T u0 v0 w1) * T u1 v0 w1 * T u0 v1 w1 * starRingEnd ℂ (T u1 v1 w1)
    have hcomm : (∑ u0, ∑ u1, ∑ v0, ∑ v1, ∑ w0, ∑ w1, f u0 u1 v0 v1 w0 w1) =
        ∑ v0, ∑ v1, ∑ w0, ∑ w1, ∑ u0, ∑ u1, f u0 u1 v0 v1 w0 w1 := by
      -- Move `u0, u1` inside `v0, v1, w0, w1` via 4 `Finset.sum_comm` swaps each!
      have h1 : ∀ u0 : Fin X1, (∑ u1, ∑ v0, ∑ v1, ∑ w0, ∑ w1, f u0 u1 v0 v1 w0 w1) =
          ∑ v0, ∑ v1, ∑ w0, ∑ w1, ∑ u1, f u0 u1 v0 v1 w0 w1 := fun u0 => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v0 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w0 _ => ?_
        rw [Finset.sum_comm]
      simp_rw [h1]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v0 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v1 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w0 _ => ?_
      rw [Finset.sum_comm]
    rw [hcomm]
    refine Finset.sum_congr rfl fun v0 _ => Finset.sum_congr rfl fun v1 _ =>
      Finset.sum_congr rfl fun w0 _ => Finset.sum_congr rfl fun w1 _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u1 _ => ?_
    dsimp only [f]; simp only [map_mul, starRingEnd_self_apply]; ring
  rw [hswap]
  refine Finset.sum_congr rfl fun v0 _ => Finset.sum_congr rfl fun v1 _ =>
    Finset.sum_congr rfl fun w0 _ => Finset.sum_congr rfl fun w1 _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- **8-Function 3-Way Gowers–Cauchy–Schwarz Inequality (`box3Inner8_norm_le`):**
`‖⟨T_000, ..., T_111⟩_{□³}‖ ≤ ∏_{ε ∈ {0,1}³} ‖T_ε‖_{□³}`! -/
theorem box3Inner8_norm_le {X1 X2 X3 : ℕ}
    (T000 T100 T010 T110 T001 T101 T011 T111 : Fin X1 → Fin X2 → Fin X3 → ℂ) :
    ‖box3Inner8 T000 T100 T010 T110 T001 T101 T011 T111‖ ≤
      box3Norm T000 * box3Norm T100 * box3Norm T010 * box3Norm T110 *
      box3Norm T001 * box3Norm T101 * box3Norm T011 * box3Norm T111 := by
  by_cases hvol0 : (X1 * X2 * X3 : ℝ) = 0
  · have h0 : ((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ = 0 := by rw [hvol0]; simp
    unfold box3Inner8 box3Norm box3NormPow8; simp [h0]
  have hvol_pos : (0 : ℝ) < (X1 * X2 * X3 : ℝ) ^ 2 := sq_pos_of_ne_zero hvol0
  -- Helper: Cauchy–Schwarz step along `u` (splits `(T_0**, T_1**)` into `T_0**` vs `T_1**`!).
  have hcs_u : ∀ (A00 B00 A10 B10 A01 B01 A11 B11 : Fin X1 → Fin X2 → Fin X3 → ℂ),
      ‖box3Inner8 A00 B00 A10 B10 A01 B01 A11 B11‖ ^ 2 ≤
        ‖box3Inner8 A00 A00 A10 A10 A01 A01 A11 A11‖ *
        ‖box3Inner8 B00 B00 B10 B10 B01 B01 B11 B11‖ := by
    intro A00 B00 A10 B10 A01 B01 A11 B11
    let fA : Fin X2 × Fin X2 × Fin X3 × Fin X3 → ℂ := fun p =>
      ∑ u0 : Fin X1, A00 u0 p.1 p.2.2.1 * starRingEnd ℂ (A10 u0 p.2.1 p.2.2.1) *
        starRingEnd ℂ (A01 u0 p.1 p.2.2.2) * A11 u0 p.2.1 p.2.2.2
    let fB : Fin X2 × Fin X2 × Fin X3 × Fin X3 → ℂ := fun p =>
      ∑ u1 : Fin X1, B00 u1 p.1 p.2.2.1 * starRingEnd ℂ (B10 u1 p.2.1 p.2.2.1) *
        starRingEnd ℂ (B01 u1 p.1 p.2.2.2) * B11 u1 p.2.1 p.2.2.2
    have hid : ∀ (X00 Y00 X10 Y10 X01 Y01 X11 Y11 : Fin X1 → Fin X2 → Fin X3 → ℂ),
        box3Inner8 X00 Y00 X10 Y10 X01 Y01 X11 Y11 =
        (((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ : ℂ) *
          ∑ p : Fin X2 × Fin X2 × Fin X3 × Fin X3,
            (∑ u0 : Fin X1, X00 u0 p.1 p.2.2.1 * starRingEnd ℂ (X10 u0 p.2.1 p.2.2.1) *
              starRingEnd ℂ (X01 u0 p.1 p.2.2.2) * X11 u0 p.2.1 p.2.2.2) *
            starRingEnd ℂ (∑ u1 : Fin X1, Y00 u1 p.1 p.2.2.1 * starRingEnd ℂ (Y10 u1 p.2.1 p.2.2.1) *
              starRingEnd ℂ (Y01 u1 p.1 p.2.2.2) * Y11 u1 p.2.1 p.2.2.2) := by
      intro X00 Y00 X10 Y10 X01 Y01 X11 Y11
      unfold box3Inner8; congr 1
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      let g : Fin X1 → Fin X1 → Fin X2 → Fin X2 → Fin X3 → Fin X3 → ℂ := fun u0 u1 v0 v1 w0 w1 =>
        X00 u0 v0 w0 * starRingEnd ℂ (Y00 u1 v0 w0) * starRingEnd ℂ (X10 u0 v1 w0) * Y10 u1 v1 w0 *
        starRingEnd ℂ (X01 u0 v0 w1) * Y01 u1 v0 w1 * X11 u0 v1 w1 * starRingEnd ℂ (Y11 u1 v1 w1)
      have hcomm : (∑ u0, ∑ u1, ∑ v0, ∑ v1, ∑ w0, ∑ w1, g u0 u1 v0 v1 w0 w1) =
          ∑ v0, ∑ v1, ∑ w0, ∑ w1, ∑ u0, ∑ u1, g u0 u1 v0 v1 w0 w1 := by
        have h1 : ∀ u0 : Fin X1, (∑ u1, ∑ v0, ∑ v1, ∑ w0, ∑ w1, g u0 u1 v0 v1 w0 w1) =
            ∑ v0, ∑ v1, ∑ w0, ∑ w1, ∑ u1, g u0 u1 v0 v1 w0 w1 := fun u0 => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v0 _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v1 _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w0 _ => ?_
          rw [Finset.sum_comm]
        simp_rw [h1]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v0 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w0 _ => ?_
        rw [Finset.sum_comm]
      rw [hcomm]
      refine Finset.sum_congr rfl fun v0 _ => Finset.sum_congr rfl fun v1 _ =>
        Finset.sum_congr rfl fun w0 _ => Finset.sum_congr rfl fun w1 _ => ?_
      rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun u0 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u1 _ => ?_
      dsimp only [g]; simp only [map_mul, starRingEnd_self_apply]; ring
    rw [hid A00 B00 A10 B10 A01 B01 A11 B11, hid A00 A00 A10 A10 A01 A01 A11 A11,
      hid B00 B00 B10 B10 B01 B01 B11 B11]
    change ‖(((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ : ℂ) * ∑ p, fA p * starRingEnd ℂ (fB p)‖ ^ 2 ≤
      ‖(((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ : ℂ) * ∑ p, fA p * starRingEnd ℂ (fA p)‖ *
      ‖(((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ : ℂ) * ∑ p, fB p * starRingEnd ℂ (fB p)‖
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm_sc : ‖(((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ : ℂ)‖ = ((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ := by
      rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, norm_mul, norm_mul, hnorm_sc, mul_pow]
    have hA_re : ‖(∑ p, ((‖fA p‖ ^ 2 : ℝ) : ℂ))‖ = ∑ p, ‖fA p‖ ^ 2 := by
      rw [← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hB_re : ‖(∑ p, ((‖fB p‖ ^ 2 : ℝ) : ℂ))‖ = ∑ p, ‖fB p‖ ^ 2 := by
      rw [← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [hA_re, hB_re]
    have hcs := complex_sum_mul_norm_sq_le Finset.univ fA (fun p => starRingEnd ℂ (fB p))
    simp_rw [Complex.norm_conj] at hcs
    calc ((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ ^ 2 * ‖∑ p, fA p * starRingEnd ℂ (fB p)‖ ^ 2
        ≤ ((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ ^ 2 * ((∑ p, ‖fA p‖ ^ 2) * (∑ p, ‖fB p‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = _ := by ring
  -- Symmetry along `v` and `w` via identical Cauchy–Schwarz steps!
  have hcs_v : ∀ (A00 A10 B00 B10 A01 A11 B01 B11 : Fin X1 → Fin X2 → Fin X3 → ℂ),
      ‖box3Inner8 A00 A10 B00 B10 A01 A11 B01 B11‖ ^ 2 ≤
        ‖box3Inner8 A00 A10 A00 A10 A01 A11 A01 A11‖ *
        ‖box3Inner8 B00 B10 B00 B10 B01 B11 B01 B11‖ := by
    intro A00 A10 B00 B10 A01 A11 B01 B11
    -- Transpose coordinates `(u, v, w) ↦ (v, u, w)`!
    let tr : (Fin X1 → Fin X2 → Fin X3 → ℂ) → (Fin X2 → Fin X1 → Fin X3 → ℂ) :=
      fun T v u w => T u v w
    have htr : ∀ (X00 X10 Y00 Y10 X01 X11 Y01 Y11 : Fin X1 → Fin X2 → Fin X3 → ℂ),
        box3Inner8 X00 X10 Y00 Y10 X01 X11 Y01 Y11 =
        box3Inner8 (tr X00) (tr Y00) (tr X10) (tr Y10) (tr X01) (tr Y01) (tr X11) (tr Y11) := by
      intro X00 X10 Y00 Y10 X01 X11 Y01 Y11
      unfold box3Inner8
      have hsc : (((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ : ℂ) = (((X2 * X1 * X3 : ℝ) ^ 2)⁻¹ : ℂ) := by
        rw [mul_comm (X1 : ℝ) (X2 : ℝ)]
      rw [hsc]; congr 1
      let e : (Fin X1 × Fin X1) × (Fin X2 × Fin X2) × (Fin X3 × Fin X3) ≃
              (Fin X2 × Fin X2) × (Fin X1 × Fin X1) × (Fin X3 × Fin X3) :=
        { toFun := fun ⟨u, v, w⟩ => ⟨v, u, w⟩
          invFun := fun ⟨v, u, w⟩ => ⟨u, v, w⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      have hL : (∑ u0 : Fin X1, ∑ u1 : Fin X1, ∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
          X00 u0 v0 w0 * starRingEnd ℂ (X10 u1 v0 w0) * starRingEnd ℂ (Y00 u0 v1 w0) * Y10 u1 v1 w0 *
          starRingEnd ℂ (X01 u0 v0 w1) * X11 u1 v0 w1 * Y01 u0 v1 w1 * starRingEnd ℂ (Y11 u1 v1 w1)) =
          ∑ p : (Fin X1 × Fin X1) × (Fin X2 × Fin X2) × (Fin X3 × Fin X3),
            X00 p.1.1 p.2.1.1 p.2.2.1 * starRingEnd ℂ (X10 p.1.2 p.2.1.1 p.2.2.1) *
            starRingEnd ℂ (Y00 p.1.1 p.2.1.2 p.2.2.1) * Y10 p.1.2 p.2.1.2 p.2.2.1 *
            starRingEnd ℂ (X01 p.1.1 p.2.1.1 p.2.2.2) * X11 p.1.2 p.2.1.1 p.2.2.2 *
            Y01 p.1.1 p.2.1.2 p.2.2.2 * starRingEnd ℂ (Y11 p.1.2 p.2.1.2 p.2.2.2) := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hR : (∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ u0 : Fin X1, ∑ u1 : Fin X1, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
          tr X00 v0 u0 w0 * starRingEnd ℂ (tr Y00 v1 u0 w0) * starRingEnd ℂ (tr X10 v0 u1 w0) * tr Y10 v1 u1 w0 *
          starRingEnd ℂ (tr X01 v0 u0 w1) * tr Y01 v1 u0 w1 * tr X11 v0 u1 w1 * starRingEnd ℂ (tr Y11 v1 u1 w1)) =
          ∑ q : (Fin X2 × Fin X2) × (Fin X1 × Fin X1) × (Fin X3 × Fin X3),
            tr X00 q.1.1 q.2.1.1 q.2.2.1 * starRingEnd ℂ (tr Y00 q.1.2 q.2.1.1 q.2.2.1) *
            starRingEnd ℂ (tr X10 q.1.1 q.2.1.2 q.2.2.1) * tr Y10 q.1.2 q.2.1.2 q.2.2.1 *
            starRingEnd ℂ (tr X01 q.1.1 q.2.1.1 q.2.2.2) * tr Y01 q.1.2 q.2.1.1 q.2.2.2 *
            tr X11 q.1.1 q.2.1.2 q.2.2.2 * starRingEnd ℂ (tr Y11 q.1.2 q.2.1.2 q.2.2.2) := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [hL, hR]
      refine Fintype.sum_equiv e _ _ fun ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩⟩ => ?_
      simp only [e, tr, Equiv.coe_fn_mk]; ring
    rw [htr A00 A10 B00 B10 A01 A11 B01 B11, htr A00 A10 A00 A10 A01 A11 A01 A11,
      htr B00 B10 B00 B10 B01 B11 B01 B11]
    -- Apply `hcs_u` on transposed `(X2, X1, X3)`!
    let fA : Fin X1 × Fin X1 × Fin X3 × Fin X3 → ℂ := fun p =>
      ∑ v0 : Fin X2, tr A00 v0 p.1 p.2.2.1 * starRingEnd ℂ (tr A10 v0 p.2.1 p.2.2.1) *
        starRingEnd ℂ (tr A01 v0 p.1 p.2.2.2) * tr A11 v0 p.2.1 p.2.2.2
    let fB : Fin X1 × Fin X1 × Fin X3 × Fin X3 → ℂ := fun p =>
      ∑ v1 : Fin X2, tr B00 v1 p.1 p.2.2.1 * starRingEnd ℂ (tr B10 v1 p.2.1 p.2.2.1) *
        starRingEnd ℂ (tr B01 v1 p.1 p.2.2.2) * tr B11 v1 p.2.1 p.2.2.2
    have hid2 : ∀ (X00 Y00 X10 Y10 X01 Y01 X11 Y11 : Fin X2 → Fin X1 → Fin X3 → ℂ),
        box3Inner8 X00 Y00 X10 Y10 X01 Y01 X11 Y11 =
        (((X2 * X1 * X3 : ℝ) ^ 2)⁻¹ : ℂ) *
          ∑ p : Fin X1 × Fin X1 × Fin X3 × Fin X3,
            (∑ v0 : Fin X2, X00 v0 p.1 p.2.2.1 * starRingEnd ℂ (X10 v0 p.2.1 p.2.2.1) *
              starRingEnd ℂ (X01 v0 p.1 p.2.2.2) * X11 v0 p.2.1 p.2.2.2) *
            starRingEnd ℂ (∑ v1 : Fin X2, Y00 v1 p.1 p.2.2.1 * starRingEnd ℂ (Y10 v1 p.2.1 p.2.2.1) *
              starRingEnd ℂ (Y01 v1 p.1 p.2.2.2) * Y11 v1 p.2.1 p.2.2.2) := by
      intro X00 Y00 X10 Y10 X01 Y01 X11 Y11
      unfold box3Inner8; congr 1
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      let g : Fin X2 → Fin X2 → Fin X1 → Fin X1 → Fin X3 → Fin X3 → ℂ := fun u0 u1 v0 v1 w0 w1 =>
        X00 u0 v0 w0 * starRingEnd ℂ (Y00 u1 v0 w0) * starRingEnd ℂ (X10 u0 v1 w0) * Y10 u1 v1 w0 *
        starRingEnd ℂ (X01 u0 v0 w1) * Y01 u1 v0 w1 * X11 u0 v1 w1 * starRingEnd ℂ (Y11 u1 v1 w1)
      have hcomm : (∑ u0, ∑ u1, ∑ v0, ∑ v1, ∑ w0, ∑ w1, g u0 u1 v0 v1 w0 w1) =
          ∑ v0, ∑ v1, ∑ w0, ∑ w1, ∑ u0, ∑ u1, g u0 u1 v0 v1 w0 w1 := by
        have h1 : ∀ u0 : Fin X2, (∑ u1, ∑ v0, ∑ v1, ∑ w0, ∑ w1, g u0 u1 v0 v1 w0 w1) =
            ∑ v0, ∑ v1, ∑ w0, ∑ w1, ∑ u1, g u0 u1 v0 v1 w0 w1 := fun u0 => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v0 _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v1 _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w0 _ => ?_
          rw [Finset.sum_comm]
        simp_rw [h1]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v0 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w0 _ => ?_
        rw [Finset.sum_comm]
      rw [hcomm]
      refine Finset.sum_congr rfl fun v0 _ => Finset.sum_congr rfl fun v1 _ =>
        Finset.sum_congr rfl fun w0 _ => Finset.sum_congr rfl fun w1 _ => ?_
      rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun u0 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u1 _ => ?_
      dsimp only [g]; simp only [map_mul, starRingEnd_self_apply]; ring
    rw [hid2 (tr A00) (tr B00) (tr A10) (tr B10) (tr A01) (tr B01) (tr A11) (tr B11),
      hid2 (tr A00) (tr A00) (tr A10) (tr A10) (tr A01) (tr A01) (tr A11) (tr A11),
      hid2 (tr B00) (tr B00) (tr B10) (tr B10) (tr B01) (tr B01) (tr B11) (tr B11)]
    change ‖(((X2 * X1 * X3 : ℝ) ^ 2)⁻¹ : ℂ) * ∑ p, fA p * starRingEnd ℂ (fB p)‖ ^ 2 ≤
      ‖(((X2 * X1 * X3 : ℝ) ^ 2)⁻¹ : ℂ) * ∑ p, fA p * starRingEnd ℂ (fA p)‖ *
      ‖(((X2 * X1 * X3 : ℝ) ^ 2)⁻¹ : ℂ) * ∑ p, fB p * starRingEnd ℂ (fB p)‖
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm_sc : ‖(((X2 * X1 * X3 : ℝ) ^ 2)⁻¹ : ℂ)‖ = ((X2 * X1 * X3 : ℝ) ^ 2)⁻¹ := by
      rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, norm_mul, norm_mul, hnorm_sc, mul_pow]
    have hA_re : ‖(∑ p, ((‖fA p‖ ^ 2 : ℝ) : ℂ))‖ = ∑ p, ‖fA p‖ ^ 2 := by
      rw [← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hB_re : ‖(∑ p, ((‖fB p‖ ^ 2 : ℝ) : ℂ))‖ = ∑ p, ‖fB p‖ ^ 2 := by
      rw [← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [hA_re, hB_re]
    have hcs := complex_sum_mul_norm_sq_le Finset.univ fA (fun p => starRingEnd ℂ (fB p))
    simp_rw [Complex.norm_conj] at hcs
    calc ((X2 * X1 * X3 : ℝ) ^ 2)⁻¹ ^ 2 * ‖∑ p, fA p * starRingEnd ℂ (fB p)‖ ^ 2
        ≤ ((X2 * X1 * X3 : ℝ) ^ 2)⁻¹ ^ 2 * ((∑ p, ‖fA p‖ ^ 2) * (∑ p, ‖fB p‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = _ := by ring
  have hcs_w : ∀ (A00 A10 A01 A11 B00 B10 B01 B11 : Fin X1 → Fin X2 → Fin X3 → ℂ),
      ‖box3Inner8 A00 A10 A01 A11 B00 B10 B01 B11‖ ^ 2 ≤
        ‖box3Inner8 A00 A10 A01 A11 A00 A10 A01 A11‖ *
        ‖box3Inner8 B00 B10 B01 B11 B00 B10 B01 B11‖ := by
    intro A00 A10 A01 A11 B00 B10 B01 B11
    let tr : (Fin X1 → Fin X2 → Fin X3 → ℂ) → (Fin X3 → Fin X2 → Fin X1 → ℂ) :=
      fun T w v u => T u v w
    have htr : ∀ (X00 X10 X01 X11 Y00 Y10 Y01 Y11 : Fin X1 → Fin X2 → Fin X3 → ℂ),
        box3Inner8 X00 X10 X01 X11 Y00 Y10 Y01 Y11 =
        box3Inner8 (tr X00) (tr Y00) (tr X01) (tr Y01) (tr X10) (tr Y10) (tr X11) (tr Y11) := by
      intro X00 X10 X01 X11 Y00 Y10 Y01 Y11
      unfold box3Inner8
      have hsc : (((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ : ℂ) = (((X3 * X2 * X1 : ℝ) ^ 2)⁻¹ : ℂ) := by
        have h : (X1 * X2 * X3 : ℝ) = X3 * X2 * X1 := by ring
        rw [h]
      rw [hsc]; congr 1
      let e : (Fin X1 × Fin X1) × (Fin X2 × Fin X2) × (Fin X3 × Fin X3) ≃
              (Fin X3 × Fin X3) × (Fin X2 × Fin X2) × (Fin X1 × Fin X1) :=
        { toFun := fun ⟨u, v, w⟩ => ⟨w, v, u⟩
          invFun := fun ⟨w, v, u⟩ => ⟨u, v, w⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      have hL : (∑ u0 : Fin X1, ∑ u1 : Fin X1, ∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
          X00 u0 v0 w0 * starRingEnd ℂ (X10 u1 v0 w0) * starRingEnd ℂ (X01 u0 v1 w0) * X11 u1 v1 w0 *
          starRingEnd ℂ (Y00 u0 v0 w1) * Y10 u1 v0 w1 * Y01 u0 v1 w1 * starRingEnd ℂ (Y11 u1 v1 w1)) =
          ∑ p : (Fin X1 × Fin X1) × (Fin X2 × Fin X2) × (Fin X3 × Fin X3),
            X00 p.1.1 p.2.1.1 p.2.2.1 * starRingEnd ℂ (X10 p.1.2 p.2.1.1 p.2.2.1) *
            starRingEnd ℂ (X01 p.1.1 p.2.1.2 p.2.2.1) * X11 p.1.2 p.2.1.2 p.2.2.1 *
            starRingEnd ℂ (Y00 p.1.1 p.2.1.1 p.2.2.2) * Y10 p.1.2 p.2.1.1 p.2.2.2 *
            Y01 p.1.1 p.2.1.2 p.2.2.2 * starRingEnd ℂ (Y11 p.1.2 p.2.1.2 p.2.2.2) := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hR : (∑ w0 : Fin X3, ∑ w1 : Fin X3, ∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ u0 : Fin X1, ∑ u1 : Fin X1,
          tr X00 w0 v0 u0 * starRingEnd ℂ (tr Y00 w1 v0 u0) * starRingEnd ℂ (tr X01 w0 v1 u0) * tr Y01 w1 v1 u0 *
          starRingEnd ℂ (tr X10 w0 v0 u1) * tr Y10 w1 v0 u1 * tr X11 w0 v1 u1 * starRingEnd ℂ (tr Y11 w1 v1 u1)) =
          ∑ q : (Fin X3 × Fin X3) × (Fin X2 × Fin X2) × (Fin X1 × Fin X1),
            tr X00 q.1.1 q.2.1.1 q.2.2.1 * starRingEnd ℂ (tr Y00 q.1.2 q.2.1.1 q.2.2.1) *
            starRingEnd ℂ (tr X01 q.1.1 q.2.1.2 q.2.2.1) * tr Y01 q.1.2 q.2.1.2 q.2.2.1 *
            starRingEnd ℂ (tr X10 q.1.1 q.2.1.1 q.2.2.2) * tr Y10 q.1.2 q.2.1.1 q.2.2.2 *
            tr X11 q.1.1 q.2.1.2 q.2.2.2 * starRingEnd ℂ (tr Y11 q.1.2 q.2.1.2 q.2.2.2) := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [hL, hR]
      refine Fintype.sum_equiv e _ _ fun ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩⟩ => ?_
      simp only [e, tr, Equiv.coe_fn_mk]; ring
    rw [htr A00 A10 A01 A11 B00 B10 B01 B11, htr A00 A10 A01 A11 A00 A10 A01 A11,
      htr B00 B10 B01 B11 B00 B10 B01 B11]
    let fA : Fin X2 × Fin X2 × Fin X1 × Fin X1 → ℂ := fun p =>
      ∑ w0 : Fin X3, tr A00 w0 p.1 p.2.2.1 * starRingEnd ℂ (tr A01 w0 p.2.1 p.2.2.1) *
        starRingEnd ℂ (tr A10 w0 p.1 p.2.2.2) * tr A11 w0 p.2.1 p.2.2.2
    let fB : Fin X2 × Fin X2 × Fin X1 × Fin X1 → ℂ := fun p =>
      ∑ w1 : Fin X3, tr B00 w1 p.1 p.2.2.1 * starRingEnd ℂ (tr B01 w1 p.2.1 p.2.2.1) *
        starRingEnd ℂ (tr B10 w1 p.1 p.2.2.2) * tr B11 w1 p.2.1 p.2.2.2
    have hid3 : ∀ (X00 Y00 X10 Y10 X01 Y01 X11 Y11 : Fin X3 → Fin X2 → Fin X1 → ℂ),
        box3Inner8 X00 Y00 X10 Y10 X01 Y01 X11 Y11 =
        (((X3 * X2 * X1 : ℝ) ^ 2)⁻¹ : ℂ) *
          ∑ p : Fin X2 × Fin X2 × Fin X1 × Fin X1,
            (∑ w0 : Fin X3, X00 w0 p.1 p.2.2.1 * starRingEnd ℂ (X10 w0 p.2.1 p.2.2.1) *
              starRingEnd ℂ (X01 w0 p.1 p.2.2.2) * X11 w0 p.2.1 p.2.2.2) *
            starRingEnd ℂ (∑ w1 : Fin X3, Y00 w1 p.1 p.2.2.1 * starRingEnd ℂ (Y10 w1 p.2.1 p.2.2.1) *
              starRingEnd ℂ (Y01 w1 p.1 p.2.2.2) * Y11 w1 p.2.1 p.2.2.2) := by
      intro X00 Y00 X10 Y10 X01 Y01 X11 Y11
      unfold box3Inner8; congr 1
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      let g : Fin X3 → Fin X3 → Fin X2 → Fin X2 → Fin X1 → Fin X1 → ℂ := fun u0 u1 v0 v1 w0 w1 =>
        X00 u0 v0 w0 * starRingEnd ℂ (Y00 u1 v0 w0) * starRingEnd ℂ (X10 u0 v1 w0) * Y10 u1 v1 w0 *
        starRingEnd ℂ (X01 u0 v0 w1) * Y01 u1 v0 w1 * X11 u0 v1 w1 * starRingEnd ℂ (Y11 u1 v1 w1)
      have hcomm : (∑ u0, ∑ u1, ∑ v0, ∑ v1, ∑ w0, ∑ w1, g u0 u1 v0 v1 w0 w1) =
          ∑ v0, ∑ v1, ∑ w0, ∑ w1, ∑ u0, ∑ u1, g u0 u1 v0 v1 w0 w1 := by
        have h1 : ∀ u0 : Fin X3, (∑ u1, ∑ v0, ∑ v1, ∑ w0, ∑ w1, g u0 u1 v0 v1 w0 w1) =
            ∑ v0, ∑ v1, ∑ w0, ∑ w1, ∑ u1, g u0 u1 v0 v1 w0 w1 := fun u0 => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v0 _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v1 _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w0 _ => ?_
          rw [Finset.sum_comm]
        simp_rw [h1]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v0 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w0 _ => ?_
        rw [Finset.sum_comm]
      rw [hcomm]
      refine Finset.sum_congr rfl fun v0 _ => Finset.sum_congr rfl fun v1 _ =>
        Finset.sum_congr rfl fun w0 _ => Finset.sum_congr rfl fun w1 _ => ?_
      rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun u0 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u1 _ => ?_
      dsimp only [g]; simp only [map_mul, starRingEnd_self_apply]; ring
    rw [hid3 (tr A00) (tr B00) (tr A01) (tr B01) (tr A10) (tr B10) (tr A11) (tr B11),
      hid3 (tr A00) (tr A00) (tr A01) (tr A01) (tr A10) (tr A10) (tr A11) (tr A11),
      hid3 (tr B00) (tr B00) (tr B01) (tr B01) (tr B10) (tr B10) (tr B11) (tr B11)]
    change ‖(((X3 * X2 * X1 : ℝ) ^ 2)⁻¹ : ℂ) * ∑ p, fA p * starRingEnd ℂ (fB p)‖ ^ 2 ≤
      ‖(((X3 * X2 * X1 : ℝ) ^ 2)⁻¹ : ℂ) * ∑ p, fA p * starRingEnd ℂ (fA p)‖ *
      ‖(((X3 * X2 * X1 : ℝ) ^ 2)⁻¹ : ℂ) * ∑ p, fB p * starRingEnd ℂ (fB p)‖
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm_sc : ‖(((X3 * X2 * X1 : ℝ) ^ 2)⁻¹ : ℂ)‖ = ((X3 * X2 * X1 : ℝ) ^ 2)⁻¹ := by
      rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, norm_mul, norm_mul, hnorm_sc, mul_pow]
    have hA_re : ‖(∑ p, ((‖fA p‖ ^ 2 : ℝ) : ℂ))‖ = ∑ p, ‖fA p‖ ^ 2 := by
      rw [← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hB_re : ‖(∑ p, ((‖fB p‖ ^ 2 : ℝ) : ℂ))‖ = ∑ p, ‖fB p‖ ^ 2 := by
      rw [← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [hA_re, hB_re]
    have hcs := complex_sum_mul_norm_sq_le Finset.univ fA (fun p => starRingEnd ℂ (fB p))
    simp_rw [Complex.norm_conj] at hcs
    calc ((X3 * X2 * X1 : ℝ) ^ 2)⁻¹ ^ 2 * ‖∑ p, fA p * starRingEnd ℂ (fB p)‖ ^ 2
        ≤ ((X3 * X2 * X1 : ℝ) ^ 2)⁻¹ ^ 2 * ((∑ p, ‖fA p‖ ^ 2) * (∑ p, ‖fB p‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = _ := by ring
  -- Chain `hcs_u` -> `hcs_v` -> `hcs_w` to get `‖inner8‖ ^ 8 ≤ ∏ ‖T_ε‖_{□³}^8`!
  have h8 : ‖box3Inner8 T000 T100 T010 T110 T001 T101 T011 T111‖ ^ 8 ≤
      (box3Norm T000 * box3Norm T100 * box3Norm T010 * box3Norm T110 *
       box3Norm T001 * box3Norm T101 * box3Norm T011 * box3Norm T111) ^ 8 := by
    have hu := hcs_u T000 T100 T010 T110 T001 T101 T011 T111
    have hv0 := hcs_v T000 T000 T010 T010 T001 T001 T011 T011
    have hv1 := hcs_v T100 T100 T110 T110 T101 T101 T111 T111
    have hw00 := hcs_w T000 T000 T000 T000 T001 T001 T001 T001
    have hw01 := hcs_w T010 T010 T010 T010 T011 T011 T011 T011
    have hw10 := hcs_w T100 T100 T100 T100 T101 T101 T101 T101
    have hw11 := hcs_w T110 T110 T110 T110 T111 T111 T111 T111
    have hself : ∀ T : Fin X1 → Fin X2 → Fin X3 → ℂ,
        ‖box3Inner8 T T T T T T T T‖ = box3Norm T ^ 8 := fun T => by
      rw [box3Inner8_self, Complex.norm_real, Real.norm_of_nonneg (box3NormPow8_nonneg T), box3Norm_pow8]
    simp_rw [hself] at hw00 hw01 hw10 hw11
    have hstep1 : ‖box3Inner8 T000 T100 T010 T110 T001 T101 T011 T111‖ ^ 8 =
        ((‖box3Inner8 T000 T100 T010 T110 T001 T101 T011 T111‖ ^ 2) ^ 2) ^ 2 := by ring
    rw [hstep1]
    have h4 : (‖box3Inner8 T000 T100 T010 T110 T001 T101 T011 T111‖ ^ 2) ^ 2 ≤
        (‖box3Inner8 T000 T000 T010 T010 T001 T001 T011 T011‖ ^ 2) *
        (‖box3Inner8 T100 T100 T110 T110 T101 T101 T111 T111‖ ^ 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (sq_nonneg _) hu 2
    have h4' : (‖box3Inner8 T000 T000 T010 T010 T001 T001 T011 T011‖ ^ 2) *
        (‖box3Inner8 T100 T100 T110 T110 T101 T101 T111 T111‖ ^ 2) ≤
        (‖box3Inner8 T000 T000 T000 T000 T001 T001 T001 T001‖ *
         ‖box3Inner8 T010 T010 T010 T010 T011 T011 T011 T011‖) *
        (‖box3Inner8 T100 T100 T100 T100 T101 T101 T101 T101‖ *
         ‖box3Inner8 T110 T110 T110 T110 T111 T111 T111 T111‖) :=
      mul_le_mul hv0 hv1 (sq_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have h8a := pow_le_pow_left₀ (sq_nonneg _) (h4.trans h4') 2
    refine h8a.trans ?_
    have hsq_prod : ((‖box3Inner8 T000 T000 T000 T000 T001 T001 T001 T001‖ *
        ‖box3Inner8 T010 T010 T010 T010 T011 T011 T011 T011‖) *
       (‖box3Inner8 T100 T100 T100 T100 T101 T101 T101 T101‖ *
        ‖box3Inner8 T110 T110 T110 T110 T111 T111 T111 T111‖)) ^ 2 =
        (‖box3Inner8 T000 T000 T000 T000 T001 T001 T001 T001‖ ^ 2 *
         ‖box3Inner8 T010 T010 T010 T010 T011 T011 T011 T011‖ ^ 2) *
        (‖box3Inner8 T100 T100 T100 T100 T101 T101 T101 T101‖ ^ 2 *
         ‖box3Inner8 T110 T110 T110 T110 T111 T111 T111 T111‖ ^ 2) := by ring
    rw [hsq_prod]
    have hmul0 := mul_le_mul hw00 hw01 (sq_nonneg _) (mul_nonneg (pow_nonneg (box3Norm_nonneg _) _) (pow_nonneg (box3Norm_nonneg _) _))
    have hmul1 := mul_le_mul hw10 hw11 (sq_nonneg _) (mul_nonneg (pow_nonneg (box3Norm_nonneg _) _) (pow_nonneg (box3Norm_nonneg _) _))
    exact (mul_le_mul hmul0 hmul1 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (pow_nonneg (box3Norm_nonneg _) _) (pow_nonneg (box3Norm_nonneg _) _))
        (mul_nonneg (pow_nonneg (box3Norm_nonneg _) _) (pow_nonneg (box3Norm_nonneg _) _)))).trans_eq (by ring)
  exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (box3Norm_nonneg _) (box3Norm_nonneg _)) (box3Norm_nonneg _)) (box3Norm_nonneg _))
      (box3Norm_nonneg _)) (box3Norm_nonneg _)) (box3Norm_nonneg _)) (box3Norm_nonneg _)) h8

/-- **Triangle Inequality for the 3-Way Box Norm (`box3Norm_add_le`):**
`‖S + T‖_{□³} ≤ ‖S‖_{□³} + ‖T‖_{□³}` (via 8-function Gowers–Cauchy–Schwarz)! -/
theorem box3Norm_add_le {X1 X2 X3 : ℕ} (S T : Fin X1 → Fin X2 → Fin X3 → ℂ) :
    box3Norm (fun u v w => S u v w + T u v w) ≤ box3Norm S + box3Norm T := by
  have h8 : (box3Norm (fun u v w => S u v w + T u v w)) ^ 8 ≤ (box3Norm S + box3Norm T) ^ 8 := by
    rw [box3Norm_pow8]
    have hS_nn := box3Norm_nonneg S
    have hT_nn := box3Norm_nonneg T
    -- Index the `2^8` choices of `{S, T}` on the 8 cube corners by `b : Fin 8 → Bool`.
    let ch : Bool → (Fin X1 → Fin X2 → Fin X3 → ℂ) := fun bit => if bit then T else S
    let val : Bool → ℝ := fun bit => if bit then box3Norm T else box3Norm S
    have hexpand : (box3NormPow8 (fun u v w => S u v w + T u v w) : ℂ) =
        ∑ b : Fin 8 → Bool,
          box3Inner8 (ch (b 0)) (ch (b 1)) (ch (b 2)) (ch (b 3))
            (ch (b 4)) (ch (b 5)) (ch (b 6)) (ch (b 7)) := by
      rw [← box3Inner8_self]
      unfold box3Inner8
      rw [← Finset.mul_sum]; congr 1
      have hcomm2 : ∀ u0 : Fin X1, (∑ b : Fin 8 → Bool, ∑ u1 : Fin X1, ∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
          ch (b 0) u0 v0 w0 * starRingEnd ℂ (ch (b 1) u1 v0 w0) * starRingEnd ℂ (ch (b 2) u0 v1 w0) * ch (b 3) u1 v1 w0 *
          starRingEnd ℂ (ch (b 4) u0 v0 w1) * ch (b 5) u1 v0 w1 * ch (b 6) u0 v1 w1 * starRingEnd ℂ (ch (b 7) u1 v1 w1)) =
          ∑ u1 : Fin X1, ∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3, ∑ b : Fin 8 → Bool,
            ch (b 0) u0 v0 w0 * starRingEnd ℂ (ch (b 1) u1 v0 w0) * starRingEnd ℂ (ch (b 2) u0 v1 w0) * ch (b 3) u1 v1 w0 *
            starRingEnd ℂ (ch (b 4) u0 v0 w1) * ch (b 5) u1 v0 w1 * ch (b 6) u0 v1 w1 * starRingEnd ℂ (ch (b 7) u1 v1 w1) := fun u0 => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v0 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w0 _ => ?_
        rw [Finset.sum_comm]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 8 → Bool))) (t := (Finset.univ : Finset (Fin X1)))]
      refine Finset.sum_congr rfl fun (u0 : Fin X1) _ => ?_
      rw [hcomm2 u0]
      refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun v0 _ =>
        Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun w0 _ =>
        Finset.sum_congr rfl fun w1 _ => ?_
      -- Expand product of 8 sums `(a_k + b_k)` over `Fin 8 → Bool`!
      let a : Fin 8 → ℂ := ![
        S u0 v0 w0, starRingEnd ℂ (S u1 v0 w0), starRingEnd ℂ (S u0 v1 w0), S u1 v1 w0,
        starRingEnd ℂ (S u0 v0 w1), S u1 v0 w1, S u0 v1 w1, starRingEnd ℂ (S u1 v1 w1)]
      let c : Fin 8 → ℂ := ![
        T u0 v0 w0, starRingEnd ℂ (T u1 v0 w0), starRingEnd ℂ (T u0 v1 w0), T u1 v1 w0,
        starRingEnd ℂ (T u0 v0 w1), T u1 v0 w1, T u0 v1 w1, starRingEnd ℂ (T u1 v1 w1)]
      have hprod_sum : (∏ i : Fin 8, (a i + c i)) =
          ∑ b : Fin 8 → Bool, ∏ i : Fin 8, (if b i = true then c i else a i) := by
        have hstep : (∏ i : Fin 8, (a i + c i)) =
            ∏ i : Fin 8, ∑ bit : Bool, (if bit = true then c i else a i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [add_comm]
        rw [hstep, Fintype.prod_sum (fun i bit => if bit = true then c i else a i)]
      have hL_eq : (S u0 v0 w0 + T u0 v0 w0) * starRingEnd ℂ (S u1 v0 w0 + T u1 v0 w0) *
          starRingEnd ℂ (S u0 v1 w0 + T u0 v1 w0) * (S u1 v1 w0 + T u1 v1 w0) *
          starRingEnd ℂ (S u0 v0 w1 + T u0 v0 w1) * (S u1 v0 w1 + T u1 v0 w1) *
          (S u0 v1 w1 + T u0 v1 w1) * starRingEnd ℂ (S u1 v1 w1 + T u1 v1 w1) =
          ∏ i : Fin 8, (a i + c i) := by
        simp only [Fin.prod_univ_eight, a, c, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, map_add]
      rw [hL_eq, hprod_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hconj : ∀ (bit : Bool) (z₁ z₂ : ℂ),
          (if bit = true then starRingEnd ℂ z₂ else starRingEnd ℂ z₁) =
            starRingEnd ℂ (if bit = true then z₂ else z₁) := fun bit _ _ => by cases bit <;> rfl
      have hite_app : ∀ (bit : Bool) (u : Fin X1) (v : Fin X2) (w : Fin X3),
          (if bit = true then T else S) u v w = if bit = true then T u v w else S u v w :=
        fun bit _ _ _ => by cases bit <;> rfl
      simp only [Fin.prod_univ_eight, a, c, ch, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hconj, hite_app, mul_assoc]
    have hnorm_le : box3NormPow8 (fun u v w => S u v w + T u v w) ≤
        ∑ b : Fin 8 → Bool, ∏ i : Fin 8, val (b i) := by
      calc box3NormPow8 (fun u v w => S u v w + T u v w)
          = ‖(box3NormPow8 (fun u v w => S u v w + T u v w) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (box3NormPow8_nonneg _)]
        _ = ‖∑ b : Fin 8 → Bool, box3Inner8 (ch (b 0)) (ch (b 1)) (ch (b 2)) (ch (b 3))
              (ch (b 4)) (ch (b 5)) (ch (b 6)) (ch (b 7))‖ := by rw [hexpand]
        _ ≤ ∑ b : Fin 8 → Bool, ‖box3Inner8 (ch (b 0)) (ch (b 1)) (ch (b 2)) (ch (b 3))
              (ch (b 4)) (ch (b 5)) (ch (b 6)) (ch (b 7))‖ := norm_sum_le _ _
        _ ≤ ∑ b : Fin 8 → Bool, ∏ i : Fin 8, val (b i) := by
            refine Finset.sum_le_sum fun b _ => ?_
            have hb := box3Inner8_norm_le (ch (b 0)) (ch (b 1)) (ch (b 2)) (ch (b 3))
              (ch (b 4)) (ch (b 5)) (ch (b 6)) (ch (b 7))
            have hval_eq : ∀ bit, box3Norm (ch bit) = val bit := fun bit => by cases bit <;> rfl
            simp only [Fin.prod_univ_eight, ← hval_eq]
            exact hb
    have hsum_eq : (∑ b : Fin 8 → Bool, ∏ i : Fin 8, val (b i)) = (box3Norm S + box3Norm T) ^ 8 := by
      rw [← Fintype.prod_sum (fun (_ : Fin 8) bit => val bit)]
      simp [val, add_comm]
    exact hnorm_le.trans_eq hsum_eq
  exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0)
    (add_nonneg (box3Norm_nonneg S) (box3Norm_nonneg T)) h8

theorem box3Norm_zero {X1 X2 X3 : ℕ} :
    box3Norm (fun (_ : Fin X1) (_ : Fin X2) (_ : Fin X3) => (0 : ℂ)) = 0 := by
  have h0 : box3NormPow8 (fun (_ : Fin X1) (_ : Fin X2) (_ : Fin X3) => (0 : ℂ)) = 0 := by
    unfold box3NormPow8; simp
  unfold box3Norm; rw [h0, Real.zero_rpow (by norm_num)]

/-- Finite-sum triangle inequality for `box3Norm`! -/
theorem box3Norm_sum_le {ι : Type*} {X1 X2 X3 : ℕ} (s : Finset ι)
    (c : ι → ℂ) (T : ι → Fin X1 → Fin X2 → Fin X3 → ℂ) :
    box3Norm (fun u v w => ∑ i ∈ s, c i * T i u v w) ≤
      ∑ i ∈ s, ‖c i‖ * box3Norm (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, box3Norm_zero, le_rfl]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    refine (box3Norm_add_le (fun u v w => c a * T a u v w)
      (fun u v w => ∑ i ∈ s, c i * T i u v w)).trans ?_
    rw [box3Norm_smul]
    exact add_le_add le_rfl ih

/-- **3-Way Gowers–Cauchy–Schwarz (Unit-Modulus Complex Cylinders, Exact Constant `1`):**
For ANY `g1(v,w), g2(u,w), g3(u,v) : ℂ` with `‖gᵢ‖ ≤ 1`,
`‖(X1 X2 X3)⁻¹ ∑_{u,v,w} T(u,v,w) g1(v,w) g2(u,w) g3(u,v)‖ ≤ box3Norm T`! -/
theorem box3_gowers_cauchy_schwarz {X1 X2 X3 : ℕ} (h1 : 0 < X1) (h2 : 0 < X2) (h3 : 0 < X3)
    (T : Fin X1 → Fin X2 → Fin X3 → ℂ)
    (g1 : Fin X2 → Fin X3 → ℂ) (g2 : Fin X1 → Fin X3 → ℂ) (g3 : Fin X1 → Fin X2 → ℂ)
    (hg1 : ∀ v w, ‖g1 v w‖ ≤ 1) (hg2 : ∀ u w, ‖g2 u w‖ ≤ 1) (hg3 : ∀ u v, ‖g3 u v‖ ≤ 1) :
    ‖(((X1 * X2 * X3 : ℝ)⁻¹ : ℂ)) *
        ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, T u v w * g1 v w * g2 u w * g3 u v‖ ≤
      box3Norm T := by
  have hX1 : (0 : ℝ) < X1 := Nat.cast_pos.mpr h1
  have hX2 : (0 : ℝ) < X2 := Nat.cast_pos.mpr h2
  have hX3 : (0 : ℝ) < X3 := Nat.cast_pos.mpr h3
  have hvol_pos : (0 : ℝ) < (X1 * X2 * X3 : ℝ) := by positivity
  -- Step 1: Eliminate `g1(v, w)` by Cauchy–Schwarz over `(v, w)`!
  have hstep1 : ‖∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, T u v w * g1 v w * g2 u w * g3 u v‖ ^ 2 ≤
      (X2 * X3 : ℝ) * ∑ v : Fin X2, ∑ w : Fin X3,
        ‖∑ u : Fin X1, T u v w * g2 u w * g3 u v‖ ^ 2 := by
    have hrew : (∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, T u v w * g1 v w * g2 u w * g3 u v) =
        ∑ p : Fin X2 × Fin X3, g1 p.1 p.2 * (∑ u : Fin X1, T u p.1 p.2 * g2 u p.2 * g3 u p.1) := by
      rw [Fintype.sum_prod_type]
      have hcomm : (∑ u, ∑ v, ∑ w, T u v w * g1 v w * g2 u w * g3 u v) =
          ∑ v, ∑ w, ∑ u, T u v w * g1 v w * g2 u w * g3 u v := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
    rw [hrew]
    have hcs := complex_sum_mul_norm_sq_le Finset.univ
      (fun p : Fin X2 × Fin X3 => g1 p.1 p.2)
      (fun p : Fin X2 × Fin X3 => ∑ u : Fin X1, T u p.1 p.2 * g2 u p.2 * g3 u p.1)
    have hg1_sum : (∑ p : Fin X2 × Fin X3, ‖g1 p.1 p.2‖ ^ 2) ≤ (X2 * X3 : ℝ) := by
      calc ∑ p : Fin X2 × Fin X3, ‖g1 p.1 p.2‖ ^ 2
          ≤ ∑ _p : Fin X2 × Fin X3, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
            have := hg1 p.1 p.2; nlinarith [norm_nonneg (g1 p.1 p.2)]
        _ = (X2 * X3 : ℝ) := by simp [Fintype.card_prod]
    have h2 : (∑ p : Fin X2 × Fin X3, ‖∑ u : Fin X1, T u p.1 p.2 * g2 u p.2 * g3 u p.1‖ ^ 2) =
        ∑ v : Fin X2, ∑ w : Fin X3, ‖∑ u : Fin X1, T u v w * g2 u w * g3 u v‖ ^ 2 :=
      Fintype.sum_prod_type _
    rw [h2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hg1_sum
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- Step 2: Expand `‖∑_u ...‖^2`, swap to sum over `(u0, u1, w)`, eliminate `g2(u0, w) * conj(g2(u1, w))`!
  have hstep2 : (∑ v : Fin X2, ∑ w : Fin X3, ‖∑ u : Fin X1, T u v w * g2 u w * g3 u v‖ ^ 2) ^ 2 ≤
      ((X1 : ℝ) ^ 2 * X3) * ∑ u0 : Fin X1, ∑ u1 : Fin X1, ∑ w : Fin X3,
        ‖∑ v : Fin X2, T u0 v w * starRingEnd ℂ (T u1 v w) * g3 u0 v * starRingEnd ℂ (g3 u1 v)‖ ^ 2 := by
    have hrewC : ((∑ v : Fin X2, ∑ w : Fin X3, ‖∑ u : Fin X1, T u v w * g2 u w * g3 u v‖ ^ 2 : ℝ) : ℂ) =
        ∑ p : (Fin X1 × Fin X1) × Fin X3,
          (g2 p.1.1 p.2 * starRingEnd ℂ (g2 p.1.2 p.2)) *
          (∑ v : Fin X2, T p.1.1 v p.2 * starRingEnd ℂ (T p.1.2 v p.2) *
            g3 p.1.1 v * starRingEnd ℂ (g3 p.1.2 v)) := by
      rw [Complex.ofReal_sum]; simp_rw [Complex.ofReal_sum]
      have h1 : ∀ (v : Fin X2) (w : Fin X3),
          ((‖∑ u : Fin X1, T u v w * g2 u w * g3 u v‖ ^ 2 : ℝ) : ℂ) =
          ∑ u0 : Fin X1, ∑ u1 : Fin X1,
            (g2 u0 w * starRingEnd ℂ (g2 u1 w)) *
            (T u0 v w * starRingEnd ℂ (T u1 v w) * g3 u0 v * starRingEnd ℂ (g3 u1 v)) := fun v w => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u0 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u1 _ => ?_
        simp only [map_mul]; ring
      simp_rw [h1]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      let f : Fin X2 → Fin X3 → Fin X1 → Fin X1 → ℂ := fun v w u0 u1 =>
        (g2 u0 w * starRingEnd ℂ (g2 u1 w)) *
        (T u0 v w * starRingEnd ℂ (T u1 v w) * g3 u0 v * starRingEnd ℂ (g3 u1 v))
      have hcomm : (∑ v, ∑ w, ∑ u0, ∑ u1, f v w u0 u1) = ∑ u0, ∑ u1, ∑ w, ∑ v, f v w u0 u1 := by
        rw [Finset.sum_comm]
        have ha : ∀ w : Fin X3, (∑ v : Fin X2, ∑ u0 : Fin X1, ∑ u1 : Fin X1, f v w u0 u1) =
            ∑ u0 : Fin X1, ∑ u1 : Fin X1, ∑ v : Fin X2, f v w u0 u1 := fun w => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u0 _ => Finset.sum_comm
        simp_rw [ha]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u0 _ => Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_congr rfl fun u0 _ => Finset.sum_congr rfl fun u1 _ =>
        Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
    have hnn : 0 ≤ ∑ v : Fin X2, ∑ w : Fin X3, ‖∑ u : Fin X1, T u v w * g2 u w * g3 u v‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm_eq : (∑ v : Fin X2, ∑ w : Fin X3, ‖∑ u : Fin X1, T u v w * g2 u w * g3 u v‖ ^ 2) =
        ‖((∑ v : Fin X2, ∑ w : Fin X3, ‖∑ u : Fin X1, T u v w * g2 u w * g3 u v‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [hnorm_eq, hrewC]
    have hcs := complex_sum_mul_norm_sq_le Finset.univ
      (fun p : (Fin X1 × Fin X1) × Fin X3 => g2 p.1.1 p.2 * starRingEnd ℂ (g2 p.1.2 p.2))
      (fun p : (Fin X1 × Fin X1) × Fin X3 =>
        ∑ v : Fin X2, T p.1.1 v p.2 * starRingEnd ℂ (T p.1.2 v p.2) *
          g3 p.1.1 v * starRingEnd ℂ (g3 p.1.2 v))
    have hg2_sum : (∑ p : (Fin X1 × Fin X1) × Fin X3,
        ‖g2 p.1.1 p.2 * starRingEnd ℂ (g2 p.1.2 p.2)‖ ^ 2) ≤ (X1 : ℝ) ^ 2 * X3 := by
      calc _ ≤ ∑ _p : (Fin X1 × Fin X1) × Fin X3, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
            rw [norm_mul, Complex.norm_conj]
            have h1 := hg2 p.1.1 p.2; have h2 := hg2 p.1.2 p.2
            have hm : ‖g2 p.1.1 p.2‖ * ‖g2 p.1.2 p.2‖ ≤ 1 := by
              calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            nlinarith [mul_nonneg (norm_nonneg (g2 p.1.1 p.2)) (norm_nonneg (g2 p.1.2 p.2))]
        _ = (X1 : ℝ) ^ 2 * X3 := by simp [Fintype.card_prod, sq]
    have h2 : (∑ p : (Fin X1 × Fin X1) × Fin X3,
          ‖∑ v : Fin X2, T p.1.1 v p.2 * starRingEnd ℂ (T p.1.2 v p.2) *
            g3 p.1.1 v * starRingEnd ℂ (g3 p.1.2 v)‖ ^ 2) =
        ∑ u0 : Fin X1, ∑ u1 : Fin X1, ∑ w : Fin X3,
          ‖∑ v : Fin X2, T u0 v w * starRingEnd ℂ (T u1 v w) * g3 u0 v * starRingEnd ℂ (g3 u1 v)‖ ^ 2 := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    rw [h2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hg2_sum
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- Step 3: Expand `‖∑_v ...‖^2`, swap to `(u0, u1, v0, v1)`, eliminate `g3`, and match `box3NormPow8`!
  have hstep3 : (∑ u0 : Fin X1, ∑ u1 : Fin X1, ∑ w : Fin X3,
        ‖∑ v : Fin X2, T u0 v w * starRingEnd ℂ (T u1 v w) * g3 u0 v * starRingEnd ℂ (g3 u1 v)‖ ^ 2) ^ 2 ≤
      ((X1 : ℝ) ^ 2 * (X2 : ℝ) ^ 2) * ((X1 * X2 * X3 : ℝ) ^ 2 * box3NormPow8 T) := by
    have hrewC : ((∑ u0 : Fin X1, ∑ u1 : Fin X1, ∑ w : Fin X3,
        ‖∑ v : Fin X2, T u0 v w * starRingEnd ℂ (T u1 v w) * g3 u0 v * starRingEnd ℂ (g3 u1 v)‖ ^ 2 : ℝ) : ℂ) =
        ∑ p : (Fin X1 × Fin X1) × (Fin X2 × Fin X2),
          (g3 p.1.1 p.2.1 * starRingEnd ℂ (g3 p.1.2 p.2.1) *
            starRingEnd ℂ (g3 p.1.1 p.2.2) * g3 p.1.2 p.2.2) *
          (∑ w : Fin X3, T p.1.1 p.2.1 w * starRingEnd ℂ (T p.1.2 p.2.1 w) *
            starRingEnd ℂ (T p.1.1 p.2.2 w) * T p.1.2 p.2.2 w) := by
      rw [Complex.ofReal_sum]; simp_rw [Complex.ofReal_sum]
      have h1 : ∀ (u0 u1 : Fin X1) (w : Fin X3),
          ((‖∑ v : Fin X2, T u0 v w * starRingEnd ℂ (T u1 v w) * g3 u0 v * starRingEnd ℂ (g3 u1 v)‖ ^ 2 : ℝ) : ℂ) =
          ∑ v0 : Fin X2, ∑ v1 : Fin X2,
            (g3 u0 v0 * starRingEnd ℂ (g3 u1 v0) * starRingEnd ℂ (g3 u0 v1) * g3 u1 v1) *
            (T u0 v0 w * starRingEnd ℂ (T u1 v0 w) * starRingEnd ℂ (T u0 v1 w) * T u1 v1 w) := fun u0 u1 w => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v0 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v1 _ => ?_
        simp only [map_mul, starRingEnd_self_apply]; ring
      simp_rw [h1]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u0 _ => Finset.sum_congr rfl fun u1 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v0 _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v1 _ => (Finset.mul_sum _ _ _).symm
    have hnn : 0 ≤ ∑ u0 : Fin X1, ∑ u1 : Fin X1, ∑ w : Fin X3,
        ‖∑ v : Fin X2, T u0 v w * starRingEnd ℂ (T u1 v w) * g3 u0 v * starRingEnd ℂ (g3 u1 v)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm_eq : (∑ u0 : Fin X1, ∑ u1 : Fin X1, ∑ w : Fin X3,
        ‖∑ v : Fin X2, T u0 v w * starRingEnd ℂ (T u1 v w) * g3 u0 v * starRingEnd ℂ (g3 u1 v)‖ ^ 2) =
        ‖((∑ u0 : Fin X1, ∑ u1 : Fin X1, ∑ w : Fin X3,
          ‖∑ v : Fin X2, T u0 v w * starRingEnd ℂ (T u1 v w) * g3 u0 v * starRingEnd ℂ (g3 u1 v)‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [hnorm_eq, hrewC]
    have hcs := complex_sum_mul_norm_sq_le Finset.univ
      (fun p : (Fin X1 × Fin X1) × (Fin X2 × Fin X2) =>
        g3 p.1.1 p.2.1 * starRingEnd ℂ (g3 p.1.2 p.2.1) *
          starRingEnd ℂ (g3 p.1.1 p.2.2) * g3 p.1.2 p.2.2)
      (fun p : (Fin X1 × Fin X1) × (Fin X2 × Fin X2) =>
        ∑ w : Fin X3, T p.1.1 p.2.1 w * starRingEnd ℂ (T p.1.2 p.2.1 w) *
          starRingEnd ℂ (T p.1.1 p.2.2 w) * T p.1.2 p.2.2 w)
    have hg3_sum : (∑ p : (Fin X1 × Fin X1) × (Fin X2 × Fin X2),
        ‖g3 p.1.1 p.2.1 * starRingEnd ℂ (g3 p.1.2 p.2.1) *
          starRingEnd ℂ (g3 p.1.1 p.2.2) * g3 p.1.2 p.2.2‖ ^ 2) ≤ (X1 : ℝ) ^ 2 * (X2 : ℝ) ^ 2 := by
      calc _ ≤ ∑ _p : (Fin X1 × Fin X1) × (Fin X2 × Fin X2), (1 : ℝ) := Finset.sum_le_sum fun p _ => by
            simp only [norm_mul, Complex.norm_conj]
            have hm1 := mul_le_mul (hg3 p.1.1 p.2.1) (hg3 p.1.2 p.2.1) (norm_nonneg _) zero_le_one
            have hm2 := mul_le_mul (hg3 p.1.1 p.2.2) (hg3 p.1.2 p.2.2) (norm_nonneg _) zero_le_one
            have hm := mul_le_mul hm1 hm2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
            have hnn' : 0 ≤ ‖g3 p.1.1 p.2.1‖ * ‖g3 p.1.2 p.2.1‖ * ‖g3 p.1.1 p.2.2‖ * ‖g3 p.1.2 p.2.2‖ := by positivity
            nlinarith
        _ = (X1 : ℝ) ^ 2 * (X2 : ℝ) ^ 2 := by simp [Fintype.card_prod, sq]
    -- Show the second sum equals `(X1 * X2 * X3)^2 * box3NormPow8 T` (via `box3Inner8_self`)!
    have hbox_eq : (∑ p : (Fin X1 × Fin X1) × (Fin X2 × Fin X2),
        ‖∑ w : Fin X3, T p.1.1 p.2.1 w * starRingEnd ℂ (T p.1.2 p.2.1 w) *
          starRingEnd ℂ (T p.1.1 p.2.2 w) * T p.1.2 p.2.2 w‖ ^ 2) =
        (X1 * X2 * X3 : ℝ) ^ 2 * box3NormPow8 T := by
      have hC : ((∑ p : (Fin X1 × Fin X1) × (Fin X2 × Fin X2),
          ‖∑ w : Fin X3, T p.1.1 p.2.1 w * starRingEnd ℂ (T p.1.2 p.2.1 w) *
            starRingEnd ℂ (T p.1.1 p.2.2 w) * T p.1.2 p.2.2 w‖ ^ 2 : ℝ) : ℂ) =
          (((X1 * X2 * X3 : ℝ) ^ 2 * box3NormPow8 T : ℝ) : ℂ) := by
        have hself := box3Inner8_self T
        unfold box3Inner8 at hself
        have hmul_self : (((X1 * X2 * X3 : ℝ) ^ 2 : ℝ) : ℂ) * (box3NormPow8 T : ℂ) =
            ∑ u0 : Fin X1, ∑ u1 : Fin X1, ∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
              T u0 v0 w0 * starRingEnd ℂ (T u1 v0 w0) * starRingEnd ℂ (T u0 v1 w0) * T u1 v1 w0 *
              starRingEnd ℂ (T u0 v0 w1) * T u1 v0 w1 * T u0 v1 w1 * starRingEnd ℂ (T u1 v1 w1) := by
          rw [← hself, ← mul_assoc]
          have hne : ((((X1 * X2 * X3 : ℝ) ^ 2 : ℝ) : ℂ)) ≠ 0 := by
            exact_mod_cast (sq_pos_of_pos hvol_pos).ne'
          rw [show ((((X1 * X2 * X3 : ℝ) ^ 2 : ℝ) : ℂ)) = (((X1 * X2 * X3 : ℝ) : ℂ) ^ 2) by push_cast; rfl] at hne ⊢
          rw [mul_inv_cancel₀ hne, one_mul]
        rw [Complex.ofReal_mul, hmul_self, Complex.ofReal_sum, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u0 _ => Finset.sum_congr rfl fun u1 _ =>
          Finset.sum_congr rfl fun v0 _ => Finset.sum_congr rfl fun v1 _ => ?_
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w0 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w1 _ => ?_
        simp only [map_mul, starRingEnd_self_apply]; ring
      exact_mod_cast hC
    rw [hbox_eq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hg3_sum (mul_nonneg (sq_nonneg _) (box3NormPow8_nonneg T)))
  -- Combine Steps 1, 2, 3 to get `(‖(vol⁻¹) * ∑ ...‖)^8 ≤ box3NormPow8 T`!
  have h8 : ‖(((X1 * X2 * X3 : ℝ)⁻¹ : ℂ)) *
      ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, T u v w * g1 v w * g2 u w * g3 u v‖ ^ 8 ≤
      (box3Norm T) ^ 8 := by
    rw [box3Norm_pow8, norm_mul, mul_pow]
    have hinv : ‖(((X1 * X2 * X3 : ℝ)⁻¹ : ℂ))‖ ^ 8 = ((X1 * X2 * X3 : ℝ) ^ 8)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hvol_pos.le, inv_pow]
    rw [hinv]
    have hS8 : ‖∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, T u v w * g1 v w * g2 u w * g3 u v‖ ^ 8 ≤
        (X1 * X2 * X3 : ℝ) ^ 8 * box3NormPow8 T := by
      have hpow1 : (‖∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, T u v w * g1 v w * g2 u w * g3 u v‖ ^ 2) ^ 4 ≤
          ((X2 * X3 : ℝ) * ∑ v : Fin X2, ∑ w : Fin X3, ‖∑ u : Fin X1, T u v w * g2 u w * g3 u v‖ ^ 2) ^ 4 :=
        pow_le_pow_left₀ (sq_nonneg _) hstep1 4
      have hpow2 : ((∑ v : Fin X2, ∑ w : Fin X3, ‖∑ u : Fin X1, T u v w * g2 u w * g3 u v‖ ^ 2) ^ 2) ^ 2 ≤
          (((X1 : ℝ) ^ 2 * X3) * ∑ u0 : Fin X1, ∑ u1 : Fin X1, ∑ w : Fin X3,
            ‖∑ v : Fin X2, T u0 v w * starRingEnd ℂ (T u1 v w) * g3 u0 v * starRingEnd ℂ (g3 u1 v)‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hstep2 2
      calc ‖∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, T u v w * g1 v w * g2 u w * g3 u v‖ ^ 8
          = (‖∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, T u v w * g1 v w * g2 u w * g3 u v‖ ^ 2) ^ 4 := by ring
        _ ≤ ((X2 * X3 : ℝ) * ∑ v : Fin X2, ∑ w : Fin X3, ‖∑ u : Fin X1, T u v w * g2 u w * g3 u v‖ ^ 2) ^ 4 := hpow1
        _ = (X2 * X3 : ℝ) ^ 4 * ((∑ v : Fin X2, ∑ w : Fin X3, ‖∑ u : Fin X1, T u v w * g2 u w * g3 u v‖ ^ 2) ^ 2) ^ 2 := by ring
        _ ≤ (X2 * X3 : ℝ) ^ 4 * (((X1 : ℝ) ^ 2 * X3) * ∑ u0 : Fin X1, ∑ u1 : Fin X1, ∑ w : Fin X3,
              ‖∑ v : Fin X2, T u0 v w * starRingEnd ℂ (T u1 v w) * g3 u0 v * starRingEnd ℂ (g3 u1 v)‖ ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hpow2 (by positivity)
        _ = (X2 * X3 : ℝ) ^ 4 * ((X1 : ℝ) ^ 2 * X3) ^ 2 *
              (∑ u0 : Fin X1, ∑ u1 : Fin X1, ∑ w : Fin X3,
                ‖∑ v : Fin X2, T u0 v w * starRingEnd ℂ (T u1 v w) * g3 u0 v * starRingEnd ℂ (g3 u1 v)‖ ^ 2) ^ 2 := by ring
        _ ≤ (X2 * X3 : ℝ) ^ 4 * ((X1 : ℝ) ^ 2 * X3) ^ 2 *
              (((X1 : ℝ) ^ 2 * (X2 : ℝ) ^ 2) * ((X1 * X2 * X3 : ℝ) ^ 2 * box3NormPow8 T)) :=
            mul_le_mul_of_nonneg_left hstep3 (by positivity)
        _ = (X1 * X2 * X3 : ℝ) ^ 8 * box3NormPow8 T := by ring
    calc ((X1 * X2 * X3 : ℝ) ^ 8)⁻¹ *
          ‖∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, T u v w * g1 v w * g2 u w * g3 u v‖ ^ 8
        ≤ ((X1 * X2 * X3 : ℝ) ^ 8)⁻¹ * ((X1 * X2 * X3 : ℝ) ^ 8 * box3NormPow8 T) :=
          mul_le_mul_of_nonneg_left hS8 (by positivity)
      _ = box3NormPow8 T := by rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 8 hvol_pos.ne'), one_mul]
  exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (box3Norm_nonneg T) h8

/-- **3-Line Tensor Domination Lemma (`box3Norm_le_L4`):**
For EVERY complex 3-tensor `T : Fin X1 → Fin X2 → Fin X3 → ℂ`,
`box3Norm T ≤ ((X1 * X2 * X3)⁻¹ * ∑ u, ∑ v, ∑ w, ‖T u v w‖ ^ 4) ^ (1 / 4)`! -/
theorem box3Norm_le_L4 {X1 X2 X3 : ℕ} (h1 : 0 < X1) (h2 : 0 < X2) (h3 : 0 < X3)
    (T : Fin X1 → Fin X2 → Fin X3 → ℂ) :
    box3Norm T ≤
      (((X1 * X2 * X3 : ℝ)⁻¹ * ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, ‖T u v w‖ ^ 4) ^ ((1 : ℝ) / 4)) := by
  have hX1 : (0 : ℝ) < X1 := Nat.cast_pos.mpr h1
  have hX2 : (0 : ℝ) < X2 := Nat.cast_pos.mpr h2
  have hX3 : (0 : ℝ) < X3 := Nat.cast_pos.mpr h3
  have hvol_pos : (0 : ℝ) < (X1 * X2 * X3 : ℝ) := by positivity
  have hL4_nn : 0 ≤ (X1 * X2 * X3 : ℝ)⁻¹ * ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, ‖T u v w‖ ^ 4 :=
    mul_nonneg (inv_nonneg.mpr hvol_pos.le)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) 4)
  -- Show `box3NormPow8 T ≤ ((vol⁻¹) * ∑ ‖T‖^4)^2`, then take 8th roots!
  have h8 : box3NormPow8 T ≤
      ((X1 * X2 * X3 : ℝ)⁻¹ * ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, ‖T u v w‖ ^ 4) ^ 2 := by
    unfold box3NormPow8
    rw [mul_pow ((X1 * X2 * X3 : ℝ)⁻¹), ← inv_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    -- 4-way Hölder via 2× Cauchy–Schwarz:
    -- `‖∑_u a_u b_u c_u d_u‖^2 ≤ (∑_u ‖a_u‖^2 ‖b_u‖^2) * (∑_u ‖c_u‖^2 ‖d_u‖^2)`!
    have hinner : ∀ v0 v1 w0 w1,
        ‖∑ u : Fin X1, T u v0 w0 * starRingEnd ℂ (T u v1 w0) * starRingEnd ℂ (T u v0 w1) * T u v1 w1‖ ^ 2 ≤
        (∑ u : Fin X1, ‖T u v0 w0‖ ^ 2 * ‖T u v1 w0‖ ^ 2) *
        (∑ u : Fin X1, ‖T u v0 w1‖ ^ 2 * ‖T u v1 w1‖ ^ 2) := fun v0 v1 w0 w1 => by
      have hcs := complex_sum_mul_norm_sq_le Finset.univ
        (fun u : Fin X1 => T u v0 w0 * starRingEnd ℂ (T u v1 w0))
        (fun u : Fin X1 => starRingEnd ℂ (T u v0 w1) * T u v1 w1)
      have hrew : (∑ u : Fin X1, (T u v0 w0 * starRingEnd ℂ (T u v1 w0)) *
          (starRingEnd ℂ (T u v0 w1) * T u v1 w1)) =
          ∑ u : Fin X1, T u v0 w0 * starRingEnd ℂ (T u v1 w0) * starRingEnd ℂ (T u v0 w1) * T u v1 w1 :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew] at hcs
      refine hcs.trans_eq ?_
      congr 1 <;> refine Finset.sum_congr rfl fun u _ => by simp only [norm_mul, Complex.norm_conj, mul_pow]
    calc ∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
            ‖∑ u : Fin X1, T u v0 w0 * starRingEnd ℂ (T u v1 w0) * starRingEnd ℂ (T u v0 w1) * T u v1 w1‖ ^ 2
        ≤ ∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
            (∑ u : Fin X1, ‖T u v0 w0‖ ^ 2 * ‖T u v1 w0‖ ^ 2) *
            (∑ u : Fin X1, ‖T u v0 w1‖ ^ 2 * ‖T u v1 w1‖ ^ 2) :=
          Finset.sum_le_sum fun v0 _ => Finset.sum_le_sum fun v1 _ =>
            Finset.sum_le_sum fun w0 _ => Finset.sum_le_sum fun w1 _ => hinner v0 v1 w0 w1
      _ = ∑ v0 : Fin X2, ∑ v1 : Fin X2,
            (∑ w : Fin X3, ∑ u : Fin X1, ‖T u v0 w‖ ^ 2 * ‖T u v1 w‖ ^ 2) ^ 2 := by
          refine Finset.sum_congr rfl fun v0 _ => Finset.sum_congr rfl fun v1 _ => ?_
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun w0 _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ v0 : Fin X2, ∑ v1 : Fin X2,
            (∑ w : Fin X3, ∑ u : Fin X1, ‖T u v0 w‖ ^ 4) *
            (∑ w : Fin X3, ∑ u : Fin X1, ‖T u v1 w‖ ^ 4) := by
          refine Finset.sum_le_sum fun v0 _ => Finset.sum_le_sum fun v1 _ => ?_
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin X3 × Fin X1))
            (fun p => ‖T p.2 v0 p.1‖ ^ 2) (fun p => ‖T p.2 v1 p.1‖ ^ 2)
          rw [Fintype.sum_prod_type] at hcs
          have hpow4 : ∀ (v : Fin X2), (∑ p : Fin X3 × Fin X1, (‖T p.2 v p.1‖ ^ 2) ^ 2) =
              ∑ w : Fin X3, ∑ u : Fin X1, ‖T u v w‖ ^ 4 := fun v => by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => by ring
          rw [hpow4 v0, hpow4 v1] at hcs
          exact hcs
      _ = (∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, ‖T u v w‖ ^ 4) ^ 2 := by
          have hfac : (∑ v0 : Fin X2, ∑ v1 : Fin X2,
              (∑ w : Fin X3, ∑ u : Fin X1, ‖T u v0 w‖ ^ 4) *
              (∑ w : Fin X3, ∑ u : Fin X1, ‖T u v1 w‖ ^ 4)) =
              (∑ v : Fin X2, ∑ w : Fin X3, ∑ u : Fin X1, ‖T u v w‖ ^ 4) ^ 2 := by
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun v0 _ => (Finset.mul_sum _ _ _).symm
          rw [hfac]; congr 1
          have hsw : (∑ v : Fin X2, ∑ w : Fin X3, ∑ u : Fin X1, ‖T u v w‖ ^ 4) =
              ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, ‖T u v w‖ ^ 4 := by
            have h1 : ∀ v : Fin X2, (∑ w : Fin X3, ∑ u : Fin X1, ‖T u v w‖ ^ 4) =
                ∑ u : Fin X1, ∑ w : Fin X3, ‖T u v w‖ ^ 4 := fun _ => Finset.sum_comm
            simp_rw [h1]; exact Finset.sum_comm
          rw [hsw]
  have h8' : (box3Norm T) ^ 8 ≤
      (((X1 * X2 * X3 : ℝ)⁻¹ * ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, ‖T u v w‖ ^ 4) ^ ((1 : ℝ) / 4)) ^ 8 := by
    rw [box3Norm_pow8, ← Real.rpow_natCast, ← Real.rpow_mul hL4_nn,
      show ((1 : ℝ) / 4) * ((8 : ℕ) : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    exact h8
  exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (Real.rpow_nonneg hL4_nn _) h8'

/-! ### 2A. Exact Discrete Ramp Convolution Smoothing `w_L = a_L * b_L` on `ZMod n` -/

/-- First convolution factor `a_L(t) = 1_{1 ≤ t ≤ n - L} · (-1)^t` on `ZMod n`. -/
def discreteRampA (n L : ℕ) (t : ZMod n) : ℝ :=
  if 1 ≤ t.val ∧ t.val ≤ n - L then (-1 : ℝ) ^ t.val else 0

/-- Second convolution factor `b_L(j) = L⁻¹ · 1_{j < L} · (-1)^j` on `ZMod n`. -/
noncomputable def discreteRampB (n L : ℕ) (j : ZMod n) : ℝ :=
  if j.val < L then (-1 : ℝ) ^ j.val / (L : ℝ) else 0

/-- Discrete ramp convolution `w_L = a_L * b_L` on `ZMod n`. -/
noncomputable def discreteRampConv (n L : ℕ) [NeZero n] (m : ZMod n) : ℝ :=
  ∑ j : ZMod n, discreteRampA n L (m - j) * discreteRampB n L j

/-- Linear ramp weight `r_L(m) ∈ [0, 1]` (`0` at `0`, ramps `m/L` on `1..L-1`, `1` on `L..n-L`,
ramps `(n-m)/L` on `n-L+1..n-1`). -/
noncomputable def discreteRampWeight (n L : ℕ) (m : ℕ) : ℝ :=
  if m = 0 then 0
  else if m < L then (m : ℝ) / (L : ℝ)
  else if m ≤ n - L then 1
  else ((n - m : ℕ) : ℝ) / (L : ℝ)

/-- Direct ramp-smoothed LSB function `w_L(m) = r_L(m.val) * lsbPhi n m`. -/
noncomputable def discreteRampDirect (n L : ℕ) (m : ZMod n) : ℝ :=
  discreteRampWeight n L m.val * lsbPhi n m

/-- Fourier coefficient `ŵ_L(β) = n⁻¹ ∑_m w_L(m) e^{-2π i β m / n}`. -/
noncomputable def discreteRampHat (n L : ℕ) [NeZero n] (β : ZMod n) : ℂ :=
  ((n : ℝ)⁻¹ : ℂ) * ∑ m : ZMod n, (discreteRampConv n L m : ℂ) * ZMod.stdAddChar (-(β * m))

/-- Nonzero Fourier `L₁` norm `L₁(w_L) = ∑_{β ≠ 0} ‖ŵ_L(β)‖`. -/
noncomputable def discreteRampL1 (n L : ℕ) [NeZero n] : ℝ :=
  ∑ β ∈ (Finset.univ : Finset (ZMod n)).erase 0, ‖discreteRampHat n L β‖

/-- Elementary 4th-power sum bound `∑_{j=0}^{L-1} j^4 < L^5 / 5` (for `L ≥ 1`). -/
private theorem sum_range_pow_four_lt (L : ℕ) (hL : 1 ≤ L) :
    (∑ j ∈ Finset.range L, ((j : ℝ) ^ 4)) < (L : ℝ) ^ 5 / 5 := by
  have h30 : 30 * (∑ j ∈ Finset.range L, (j : ℝ) ^ 4) =
      ((L : ℝ) - 1) * (L : ℝ) * (2 * (L : ℝ) - 1) * (3 * (L : ℝ) ^ 2 - 3 * (L : ℝ) - 1) := by
    induction L with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k'
      · simp
      · rw [Finset.sum_range_succ, mul_add, ih (by omega)]
        push_cast; ring
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have h1 : ((L : ℝ) - 1) * (L : ℝ) * (2 * (L : ℝ) - 1) * (3 * (L : ℝ) ^ 2 - 3 * (L : ℝ) - 1) <
      6 * (L : ℝ) ^ 5 := by
    have hexp : 6 * (L : ℝ) ^ 5 -
        ((L : ℝ) - 1) * (L : ℝ) * (2 * (L : ℝ) - 1) * (3 * (L : ℝ) ^ 2 - 3 * (L : ℝ) - 1) =
        (L : ℝ) * (15 * (L : ℝ) ^ 3 - 10 * (L : ℝ) ^ 2 + 1) := by ring
    have hpos : 0 < 15 * (L : ℝ) ^ 3 - 10 * (L : ℝ) ^ 2 + 1 := by
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      have h3 : 10 * (L : ℝ) ^ 2 ≤ 15 * (L : ℝ) ^ 3 := by nlinarith
      linarith
    have hmul : 0 < (L : ℝ) * (15 * (L : ℝ) ^ 3 - 10 * (L : ℝ) ^ 2 + 1) := mul_pos hL_pos hpos
    linarith
  linarith

/-- **Exact Discrete Ramp Convolution Specification (`discrete_ramp_conv_spec`):**
For odd `n ≥ 5` and even `L` with `2 ≤ L` and `2 * L ≤ n - 1`:
1. Pointwise identity `discreteRampConv n L m = discreteRampDirect n L m`;
2. Exact zero DC mode `∑ m : ZMod n, discreteRampConv n L m = 0`;
3. Exact Fourier inversion `discreteRampConv n L m = ∑_{β ≠ 0} discreteRampHat n L β * stdAddChar(β * m)`;
4. Exact `L₄⁴` error bound `∑_{m=1}^{n-1} (1 - discreteRampWeight n L m)^4 < 2 * L / 5`! -/
theorem discrete_ramp_conv_spec {n L : ℕ} [NeZero n] (_hn_odd : Odd n) (hL_even : Even L)
    (hL2 : 2 ≤ L) (hLn : 2 * L ≤ n - 1) :
    (∀ m : ZMod n, discreteRampConv n L m = discreteRampDirect n L m) ∧
    (∑ m : ZMod n, discreteRampConv n L m = 0) ∧
    (∀ m : ZMod n, (discreteRampConv n L m : ℂ) =
      ∑ β ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        discreteRampHat n L β * ZMod.stdAddChar (β * m)) ∧
    (∑ m ∈ Finset.Icc 1 (n - 1), (1 - discreteRampWeight n L m) ^ 4 < (2 * L : ℝ) / 5) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ m : ZMod n, discreteRampConv n L m = discreteRampDirect n L m := fun m => by
    unfold discreteRampConv discreteRampDirect discreteRampA discreteRampB discreteRampWeight lsbPhi
    -- Reindex `j : ZMod n` with `j.val < L` as `j ∈ range L`!
    have hsumL : (∑ j : ZMod n,
        (if 1 ≤ (m - j).val ∧ (m - j).val ≤ n - L then (-1 : ℝ) ^ (m - j).val else 0) *
        (if j.val < L then (-1 : ℝ) ^ j.val / (L : ℝ) else 0)) =
        ∑ j ∈ Finset.range L,
          (if 1 ≤ (m - (j : ZMod n)).val ∧ (m - (j : ZMod n)).val ≤ n - L
            then (-1 : ℝ) ^ (m - (j : ZMod n)).val * ((-1 : ℝ) ^ j / (L : ℝ)) else 0) := by
      have h1 : (∑ j : ZMod n,
          (if 1 ≤ (m - j).val ∧ (m - j).val ≤ n - L then (-1 : ℝ) ^ (m - j).val else 0) *
          (if j.val < L then (-1 : ℝ) ^ j.val / (L : ℝ) else 0)) =
          ∑ j ∈ Finset.univ.filter (fun z : ZMod n => z.val < L),
            (if 1 ≤ (m - j).val ∧ (m - j).val ≤ n - L
              then (-1 : ℝ) ^ (m - j).val * ((-1 : ℝ) ^ j.val / (L : ℝ)) else 0) := by
        calc (∑ j : ZMod n,
              (if 1 ≤ (m - j).val ∧ (m - j).val ≤ n - L then (-1 : ℝ) ^ (m - j).val else 0) *
              (if j.val < L then (-1 : ℝ) ^ j.val / (L : ℝ) else 0))
            = ∑ j ∈ Finset.univ.filter (fun z : ZMod n => z.val < L),
                (if 1 ≤ (m - j).val ∧ (m - j).val ≤ n - L then (-1 : ℝ) ^ (m - j).val else 0) *
                (if j.val < L then (-1 : ℝ) ^ j.val / (L : ℝ) else 0) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
              have hge : ¬ j.val < L := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp only [hge, ↓reduceIte, mul_zero]
          _ = _ := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hlt : j.val < L := (Finset.mem_filter.mp hj).2
              simp only [hlt, ↓reduceIte]; split_ifs <;> ring
      rw [h1]
      refine Finset.sum_bij (fun z _ => z.val) ?_ ?_ ?_ ?_
      · intro z hz; exact Finset.mem_range.mpr (Finset.mem_filter.mp hz).2
      · intro z₁ _ z₂ _ h; exact ZMod.val_injective n h
      · intro j hj
        have hlt : j < L := Finset.mem_range.mp hj
        exact ⟨(j : ZMod n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [ZMod.val_natCast_of_lt (by omega)]; exact hlt⟩, ZMod.val_natCast_of_lt (by omega)⟩
      · intro z _; rw [ZMod.natCast_zmod_val]
    rw [hsumL]
    have hm_lt : m.val < n := ZMod.val_lt m
    -- Key fact: for `j < L`, if `j ≤ m.val`, `(m - j).val = m.val - j`; if `j > m.val`, `(m - j).val = n + m.val - j`!
    have hsub_val : ∀ j < L, (m - (j : ZMod n)).val =
        if j ≤ m.val then m.val - j else n + m.val - j := fun j hj => by
      by_cases hjm : j ≤ m.val
      · rw [ite_eq_left hjm]
        have h1 : m - (j : ZMod n) = ((m.val - j : ℕ) : ZMod n) := by
          rw [Nat.cast_sub hjm, ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
      · rw [ite_eq_right hjm]
        have h1 : m - (j : ZMod n) = ((n + m.val - j : ℕ) : ZMod n) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
    have hneg_add : ∀ a b : ℕ, (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = (-1 : ℝ) ^ (a + b) := fun a b => (pow_add _ _ _).symm
    have hparity : ∀ a b : ℕ, a ≤ b → (-1 : ℝ) ^ (b - a) * (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := fun a b hab => by
      rw [← pow_add, Nat.sub_add_cancel hab]
    -- Also for `m = 0` (`m.val = 0`), every `j < L` has `(0 - j).val = 0` (at `j=0`) or `n - j > n - L` (at `1 ≤ j < L`)!
    by_cases hm0 : m = 0
    · subst hm0; simp only [ZMod.val_zero, ↓reduceIte, zero_mul]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_lt : j < L := Finset.mem_range.mp hj
      rw [hsub_val j hj_lt]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp
      · have hgt : ¬ j ≤ 0 := by omega
        rw [ZMod.val_zero, ite_eq_right hgt]; simp only [add_zero]
        have hbad : ¬ (1 ≤ n - j ∧ n - j ≤ n - L) := by omega
        rw [ite_eq_right hbad]
    · have hm_pos : 1 ≤ m.val := Nat.pos_of_ne_zero fun h0 =>
        hm0 (by rw [← ZMod.natCast_zmod_val m, h0]; simp)
      have hm_ne0 : m.val ≠ 0 := by omega
      have hlsb : (if m = 0 then (0 : ℝ) else (-1 : ℝ) ^ m.val) = (-1 : ℝ) ^ m.val := by
        simp [hm0]
      -- Note: `lsbPhi n m = if m = 0 then 0 else if m.val % 2 = 1 then -1 else 1 = (-1)^m.val`!
      have hphi_pow : (if m = 0 then (0 : ℝ) else (boolSign (decide (m.val % 2 = 1)) : ℝ)) = (-1 : ℝ) ^ m.val := by
        simp only [hm0, ↓reduceIte, boolSign]
        rcases Nat.mod_two_eq_zero_or_one m.val with h | h
        · simp [h, Even.neg_one_pow (Nat.even_iff.mpr h)]
        · simp [h, Odd.neg_one_pow (Nat.odd_iff.mpr h)]
      rw [hphi_pow, ite_eq_right hm_ne0]
      -- For every `j < L`, the condition `1 ≤ (m - j).val ≤ n - L` holds iff `j < m.val ∧ m.val - (n - L) ≤ j`!
      -- Specifically: since `2 * L ≤ n - 1`, if `j > m.val` then `n + m.val - j > n - L`, so ONLY `j ≤ m.val` can ever satisfy it!
      have hterm : ∀ j ∈ Finset.range L,
          (if 1 ≤ (m - (j : ZMod n)).val ∧ (m - (j : ZMod n)).val ≤ n - L
            then (-1 : ℝ) ^ (m - (j : ZMod n)).val * ((-1 : ℝ) ^ j / (L : ℝ)) else 0) =
          (if j < m.val ∧ m.val ≤ j + (n - L) then (-1 : ℝ) ^ m.val / (L : ℝ) else 0) := fun j hj => by
        have hj_lt : j < L := Finset.mem_range.mp hj
        rw [hsub_val j hj_lt]
        by_cases hjm : j ≤ m.val
        · rw [ite_eq_left hjm]
          have hiff : (1 ≤ m.val - j ∧ m.val - j ≤ n - L) ↔ (j < m.val ∧ m.val ≤ j + (n - L)) := by omega
          by_cases hc : j < m.val ∧ m.val ≤ j + (n - L)
          · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, ← mul_div_assoc, hparity j m.val hjm]
          · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
        · rw [ite_eq_right hjm]
          have h1 : ¬ (1 ≤ n + m.val - j ∧ n + m.val - j ≤ n - L) := by omega
          have h2 : ¬ (j < m.val ∧ m.val ≤ j + (n - L)) := by omega
          rw [ite_eq_right h1, ite_eq_right h2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      -- Count `#{j ∈ range L | j < m.val ∧ m.val ≤ j + (n - L)}` in the 3 ranges of `m.val`!
      by_cases hmL : m.val < L
      · rw [ite_eq_left hmL]
        have hf : (Finset.range L).filter (fun j => j < m.val ∧ m.val ≤ j + (n - L)) = Finset.range m.val := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hf, Finset.card_range]; ring
      · rw [ite_eq_right hmL]
        by_cases hmMid : m.val ≤ n - L
        · rw [ite_eq_left hmMid]
          have hf : (Finset.range L).filter (fun j => j < m.val ∧ m.val ≤ j + (n - L)) = Finset.range L := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hf, Finset.card_range]; field_simp [hL_pos.ne']
        · rw [ite_eq_right hmMid]
          have hf : (Finset.range L).filter (fun j => j < m.val ∧ m.val ≤ j + (n - L)) =
              Finset.Ico (m.val - (n - L)) L := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hf, Nat.card_Ico, show L - (m.val - (n - L)) = n - m.val by omega]; ring
  -- Part 2: Exact zero DC mode `∑_m w_L(m) = (∑_t a_L(t)) * (∑_j b_L(j)) = 0` because `L` is even!
  have hdc : ∑ m : ZMod n, discreteRampConv n L m = 0 := by
    unfold discreteRampConv
    rw [Finset.sum_comm]
    have hinner : ∀ j : ZMod n, (∑ m : ZMod n, discreteRampA n L (m - j) * discreteRampB n L j) =
        (∑ t : ZMod n, discreteRampA n L t) * discreteRampB n L j := fun j => by
      rw [← Finset.sum_mul]
      congr 1
      exact Fintype.sum_equiv (Equiv.subRight j) _ _ fun _ => rfl
    simp_rw [hinner, ← Finset.mul_sum]
    suffices hB0 : ∑ j : ZMod n, discreteRampB n L j = 0 by rw [hB0, mul_zero]
    unfold discreteRampB
    have hsumB : (∑ j : ZMod n, if j.val < L then (-1 : ℝ) ^ j.val / (L : ℝ) else 0) =
        (∑ j ∈ Finset.range L, (-1 : ℝ) ^ j) / (L : ℝ) := by
      rw [Finset.sum_div]
      have h1 : (∑ j : ZMod n, if j.val < L then (-1 : ℝ) ^ j.val / (L : ℝ) else 0) =
          ∑ j ∈ Finset.univ.filter (fun z : ZMod n => z.val < L), (-1 : ℝ) ^ j.val / (L : ℝ) := by
        rw [Finset.sum_filter]
      rw [h1]
      refine Finset.sum_bij (fun z _ => z.val) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro z hz; exact Finset.mem_range.mpr (Finset.mem_filter.mp hz).2
      · intro z₁ _ z₂ _ h; exact ZMod.val_injective n h
      · intro j hj
        have hlt : j < L := Finset.mem_range.mp hj
        exact ⟨(j : ZMod n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [ZMod.val_natCast_of_lt (by omega)]; exact hlt⟩, ZMod.val_natCast_of_lt (by omega)⟩
    rw [hsumB]
    rcases hL_even with ⟨k, rfl⟩
    have hpair : ∀ m : ℕ, ∑ j ∈ Finset.range (m + m), (-1 : ℝ) ^ j = 0 := fun m => by
      induction m with
      | zero => simp
      | succ r ih =>
        rw [show (r + 1) + (r + 1) = (r + r) + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, zero_add]
        have he : (-1 : ℝ) ^ (r + r) = 1 := Even.neg_one_pow ⟨r, rfl⟩
        have ho : (-1 : ℝ) ^ (r + r + 1) = -1 := Odd.neg_one_pow ⟨r, by omega⟩
        rw [he, ho]; ring
    rw [hpair k, zero_div]
  -- Part 3: Exact Fourier inversion (with `β = 0` term zero by `hdc`!).
  have hinv : ∀ m : ZMod n, (discreteRampConv n L m : ℂ) =
      ∑ β ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        discreteRampHat n L β * ZMod.stdAddChar (β * m) := fun m => by
    have hhat0 : discreteRampHat n L 0 = 0 := by
      unfold discreteRampHat
      simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one, ← Complex.ofReal_sum, hdc,
        Complex.ofReal_zero, mul_zero]
    have htot : (∑ β ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        discreteRampHat n L β * ZMod.stdAddChar (β * m)) =
        ∑ β : ZMod n, discreteRampHat n L β * ZMod.stdAddChar (β * m) := by
      rw [← Finset.add_sum_erase (Finset.univ : Finset (ZMod n))
          (fun β => discreteRampHat n L β * ZMod.stdAddChar (β * m)) (Finset.mem_univ (0 : ZMod n)),
        hhat0, zero_mul, zero_add]
    rw [htot]
    unfold discreteRampHat
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have hswap : (∑ β : ZMod n, (∑ t : ZMod n, (discreteRampConv n L t : ℂ) * ZMod.stdAddChar (-(β * t))) *
        ZMod.stdAddChar (β * m)) =
        ∑ t : ZMod n, (discreteRampConv n L t : ℂ) * ∑ β : ZMod n, ZMod.stdAddChar (β * (m - t)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [mul_assoc]; congr 1
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [hswap]
    have hinner : ∀ t : ZMod n, (discreteRampConv n L t : ℂ) * ∑ β : ZMod n, ZMod.stdAddChar (β * (m - t)) =
        if t = m then (discreteRampConv n L m : ℂ) * (n : ℂ) else 0 := fun t => by
      rw [sum_stdAddChar_mul_right (m - t)]
      by_cases htm : t = m
      · subst htm; simp
      · have hne : m - t ≠ 0 := sub_ne_zero.mpr (Ne.symm htm)
        simp [htm, hne]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ m)]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    simp only [Complex.ofReal_natCast]
    field_simp [hn_ne]
  -- Part 4: Exact `L₄⁴` error `< 2 * L / 5`!
  have hL4 : ∑ m ∈ Finset.Icc 1 (n - 1), (1 - discreteRampWeight n L m) ^ 4 < (2 * L : ℝ) / 5 := by
    have hsplit : Finset.Icc 1 (n - 1) =
        Finset.Ico 1 L ∪ (Finset.Icc L (n - L) ∪ Finset.Icc (n - L + 1) (n - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
    have hd1 : Disjoint (Finset.Ico 1 L) (Finset.Icc L (n - L) ∪ Finset.Icc (n - L + 1) (n - 1)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
    have hd2 : Disjoint (Finset.Icc L (n - L)) (Finset.Icc (n - L + 1) (n - 1)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
    have hmid : ∑ m ∈ Finset.Icc L (n - L), (1 - discreteRampWeight n L m) ^ 4 = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
      unfold discreteRampWeight
      have hne0 : m ≠ 0 := by omega
      have hgeL : ¬ m < L := by omega
      rw [ite_eq_right hne0, ite_eq_right hgeL, ite_eq_left h2]; ring
    have hleft' : ∑ m ∈ Finset.Ico 1 L, (1 - discreteRampWeight n L m) ^ 4 =
        (∑ j ∈ Finset.range L, (j : ℝ) ^ 4) / (L : ℝ) ^ 4 := by
      have hrange : (∑ j ∈ Finset.range L, (j : ℝ) ^ 4) = ∑ j ∈ Finset.Ico 1 L, (j : ℝ) ^ 4 := by
        have h0 : Finset.range L = insert 0 (Finset.Ico 1 L) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [h0, Finset.sum_insert (by simp)]; norm_num
      rw [hrange, Finset.sum_div]
      refine Finset.sum_bij (fun m _ => L - m) ?_ ?_ ?_ ?_
      · intro m hm; rcases Finset.mem_Ico.mp hm with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro m₁ h₁ m₂ h₂ heq
        rcases Finset.mem_Ico.mp h₁ with ⟨_, h1b⟩; rcases Finset.mem_Ico.mp h₂ with ⟨_, h2b⟩; omega
      · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
        exact ⟨L - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        rcases Finset.mem_Ico.mp hm with ⟨h1, h2⟩
        unfold discreteRampWeight
        rw [ite_eq_right (by omega), ite_eq_left h2, Nat.cast_sub (le_of_lt h2), ← div_pow]
        congr 1; field_simp [hL_pos.ne']
    have hright' : ∑ m ∈ Finset.Icc (n - L + 1) (n - 1), (1 - discreteRampWeight n L m) ^ 4 =
        (∑ j ∈ Finset.range L, (j : ℝ) ^ 4) / (L : ℝ) ^ 4 := by
      rw [← hleft']
      refine Finset.sum_bij (fun m _ => n - m) ?_ ?_ ?_ ?_
      · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro m₁ h₁ m₂ h₂ heq
        rcases Finset.mem_Icc.mp h₁ with ⟨_, h1b⟩; rcases Finset.mem_Icc.mp h₂ with ⟨_, h2b⟩; omega
      · intro k hk; rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
        exact ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
        unfold discreteRampWeight
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [hmid, zero_add, hleft', hright']
    have hlt := sum_range_pow_four_lt L (by omega)
    have hdiv_lt : (∑ j ∈ Finset.range L, (j : ℝ) ^ 4) / (L : ℝ) ^ 4 < (L : ℝ) / 5 := by
      rw [div_lt_iff₀ (pow_pos hL_pos 4)]
      calc ∑ j ∈ Finset.range L, (j : ℝ) ^ 4 < (L : ℝ) ^ 5 / 5 := hlt
        _ = (L : ℝ) / 5 * (L : ℝ) ^ 4 := by ring
    linarith
  exact ⟨hpt, hdc, hinv, hL4⟩

/-- Elementary trigonometric inequality `|sin (m * θ)| ≤ m * sin θ` for `m : ℕ` and `0 ≤ sin θ`. -/
private theorem abs_sin_nat_mul_le (m : ℕ) {θ : ℝ} (hsin : 0 ≤ Real.sin θ) :
    |Real.sin ((m : ℝ) * θ)| ≤ (m : ℝ) * Real.sin θ := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add]
    calc |Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ|
        ≤ |Real.sin ((k : ℝ) * θ) * Real.cos θ| + |Real.cos ((k : ℝ) * θ) * Real.sin θ| := abs_add_le _ _
      _ = |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((k : ℝ) * θ)| * |Real.sin θ| := by
          rw [abs_mul, abs_mul]
      _ ≤ ((k : ℝ) * Real.sin θ) * 1 + 1 * Real.sin θ := by
          have h1 := mul_le_mul ih (Real.abs_cos_le_one θ) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg k) hsin)
          have h2 : |Real.cos ((k : ℝ) * θ)| * |Real.sin θ| ≤ 1 * Real.sin θ := by
            rw [abs_of_nonneg hsin]
            exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hsin
          exact add_le_add h1 h2
      _ = ((k : ℝ) + 1) * Real.sin θ := by ring

/-- Elementary telescoping sum `∑ k ∈ Ico K M, (f (k + 1) - f k) = f M - f K` for `K ≤ M`. -/
private theorem sum_Ico_sub_succ {K M : ℕ} (f : ℕ → ℝ) (hKM : K ≤ M) :
    ∑ k ∈ Finset.Ico K M, (f (k + 1) - f k) = f M - f K := by
  induction M with
  | zero =>
    have hK0 : K = 0 := by omega
    subst hK0; simp
  | succ m ih =>
    by_cases hKm : K ≤ m
    · rw [Finset.sum_Ico_succ_top hKm, ih hKm]; ring
    · have hKm' : K = m + 1 := by omega
      subst hKm'; simp

/-- Telescoping tail bound `∑_{k=K}^{M-1} 1 / (2k + 1)^2 ≤ 1 / (4 K)` for `1 ≤ K`. -/
private theorem sum_inv_odd_sq_tail_le {K M : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Ico K M, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) ≤ 1 / (4 * (K : ℝ)) := by
  by_cases hKM : K ≤ M
  · have hterm : ∀ k ∈ Finset.Ico K M,
        (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) ≤
        (1 / 4 : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := fun k hk => by
      have hk1 : 1 ≤ k := le_trans hK (Finset.mem_Ico.mp hk).1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hdiff : (1 / 4 : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) =
          1 / (4 * (k : ℝ) * ((k : ℝ) + 1)) := by
        push_cast; field_simp [hk_pos.ne', (by linarith : (k : ℝ) + 1 ≠ 0)]; ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have htele : ∑ k ∈ Finset.Ico K M, ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) =
        (1 : ℝ) / (K : ℝ) - (1 : ℝ) / (M : ℝ) := by
      have h1 := sum_Ico_sub_succ (fun k : ℕ => -((1 : ℝ) / (k : ℝ))) hKM
      have hcongr : (∑ k ∈ Finset.Ico K M, ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ))) =
          ∑ k ∈ Finset.Ico K M, (-((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) - -((1 : ℝ) / (k : ℝ))) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hcongr, h1]; ring
    calc ∑ k ∈ Finset.Ico K M, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)
        ≤ ∑ k ∈ Finset.Ico K M, (1 / 4 : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (1 / 4 : ℝ) * ∑ k ∈ Finset.Ico K M, ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (1 / 4 : ℝ) * ((1 : ℝ) / (K : ℝ) - (1 : ℝ) / (M : ℝ)) := by rw [htele]
      _ ≤ (1 / 4 : ℝ) * ((1 : ℝ) / (K : ℝ)) := by
          have hM_nn : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by positivity
          linarith
      _ = 1 / (4 * (K : ℝ)) := by ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity

/-- Closed-form modulus bound & analytic `L₁` cap `discreteRampL1 n L ≤ (2 / π) * log (n / L) + 2`
for EVERY odd `n ≥ 5` and even `L` with `4 ≤ L` and `8 * L ≤ n`! -/
theorem discreteRampL1_le {n L : ℕ} [NeZero n] (hn_odd : Odd n) (_hL_even : Even L)
    (hL4 : 4 ≤ L) (h8L : 8 * L ≤ n) :
    discreteRampL1 n L ≤ (2 / Real.pi) * Real.log ((n : ℝ) / (L : ℝ)) + 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  -- Step 1: Compute exact norm `‖discreteRampHat n L β‖ = |sin((n-L)θ) * sin(Lθ)| / (n L sin² θ)`
  -- where `θ = π/2 - π * β.val / n`!
  have hhat_norm : ∀ β : ZMod n, β ≠ 0 →
      ‖discreteRampHat n L β‖ =
        |Real.sin (((n - L : ℕ) : ℝ) * (Real.pi / 2 - Real.pi * (β.val : ℝ) / (n : ℝ))) *
         Real.sin ((L : ℝ) * (Real.pi / 2 - Real.pi * (β.val : ℝ) / (n : ℝ)))| /
        ((n : ℝ) * (L : ℝ) * (Real.sin (Real.pi / 2 - Real.pi * (β.val : ℝ) / (n : ℝ))) ^ 2) := by
    intro β hβ
    set θ : ℝ := Real.pi / 2 - Real.pi * (β.val : ℝ) / (n : ℝ)
    have hβ1 : 1 ≤ β.val := Nat.pos_of_ne_zero fun h0 =>
      hβ (by rw [← ZMod.natCast_zmod_val β, h0]; simp)
    have hβn : β.val < n := ZMod.val_lt β
    have hsin_ne : Real.sin θ ≠ 0 := by
      have hlo : -(Real.pi / 2) < θ := by
        dsimp only [θ]
        have hlt : (β.val : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hβn)
        rw [mul_div_assoc]
        nlinarith [Real.pi_pos]
      have hhi : θ < Real.pi / 2 := by
        dsimp only [θ]
        have hpos : 0 < (β.val : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hβ1) hn_pos
        rw [mul_div_assoc]
        nlinarith [Real.pi_pos]
      have hne0 : θ ≠ 0 := by
        intro h0
        have h1 : Real.pi * (β.val : ℝ) / (n : ℝ) = Real.pi / 2 := by
          have h0' : Real.pi / 2 - Real.pi * (β.val : ℝ) / (n : ℝ) = 0 := h0
          linarith
        have h2 : 2 * (β.val : ℝ) = (n : ℝ) := by
          have : (β.val : ℝ) / (n : ℝ) = 1 / 2 := by
            have := congrArg (· / Real.pi) h1
            field_simp [Real.pi_ne_zero, hn_pos.ne'] at this ⊢; linarith
          field_simp [hn_pos.ne'] at this; linarith
        have h2N : 2 * β.val = n := by exact_mod_cast h2
        rcases hn_odd with ⟨r, rfl⟩; omega
      rcases lt_or_gt_of_ne hne0 with hlt0 | hgt0
      · have hneg : Real.sin θ < 0 := by
          rw [show Real.sin θ = -Real.sin (-θ) by rw [Real.sin_neg]; ring]
          have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -θ) (by linarith [Real.pi_pos] : -θ < Real.pi)
          linarith
        exact hneg.ne
      · exact (Real.sin_pos_of_pos_of_lt_pi hgt0 (by linarith [Real.pi_pos])).ne'
    -- Factor `discreteRampHat n L β = n⁻¹ * (∑ a_L(t) χ(-βt)) * (∑ b_L(j) χ(-βj))`!
    have hfac : discreteRampHat n L β =
        ((n : ℝ)⁻¹ : ℂ) *
        ((∑ t : ZMod n, (discreteRampA n L t : ℂ) * ZMod.stdAddChar (-(β * t))) *
         (∑ j : ZMod n, (discreteRampB n L j : ℂ) * ZMod.stdAddChar (-(β * j)))) := by
      unfold discreteRampHat discreteRampConv
      congr 1
      calc (∑ m : ZMod n, ((∑ j : ZMod n, discreteRampA n L (m - j) * discreteRampB n L j : ℝ) : ℂ) *
              ZMod.stdAddChar (-(β * m)))
          = ∑ m : ZMod n, ∑ j : ZMod n,
              (discreteRampA n L (m - j) : ℂ) * (discreteRampB n L j : ℂ) * ZMod.stdAddChar (-(β * m)) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
        _ = ∑ j : ZMod n, ∑ m : ZMod n,
              (discreteRampA n L (m - j) : ℂ) * (discreteRampB n L j : ℂ) * ZMod.stdAddChar (-(β * m)) :=
            Finset.sum_comm
        _ = ∑ j : ZMod n, (∑ t : ZMod n, (discreteRampA n L t : ℂ) * ZMod.stdAddChar (-(β * t))) *
              ((discreteRampB n L j : ℂ) * ZMod.stdAddChar (-(β * j))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Fintype.sum_equiv (Equiv.subRight j) _ _ fun m => ?_
            have hsub : Equiv.subRight j m = m - j := by simp [Equiv.subRight, sub_eq_add_neg, add_comm]
            have hch : (ZMod.stdAddChar (-(β * m)) : ℂ) =
                ZMod.stdAddChar (-(β * (m - j))) * ZMod.stdAddChar (-(β * j)) := by
              rw [← AddChar.map_add_eq_mul]; congr 1; ring
            rw [hsub, hch]; ring
        _ = (∑ t : ZMod n, (discreteRampA n L t : ℂ) * ZMod.stdAddChar (-(β * t))) *
              (∑ j : ZMod n, (discreteRampB n L j : ℂ) * ZMod.stdAddChar (-(β * j))) :=
            (Finset.mul_sum _ _ _).symm
    -- Geometric sum norm helper: `‖∑_{k=0}^{M-1} exp(2i k θ)‖ = |sin(M θ)| / |sin θ|`!
    have hgeom_norm : ∀ (M : ℕ),
        ‖∑ k ∈ Finset.range M, Complex.exp (((2 * (k : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ =
        |Real.sin ((M : ℝ) * θ)| / |Real.sin θ| := fun M => by
      set z : ℂ := Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)
      have hpow : ∀ k : ℕ, Complex.exp (((2 * (k : ℝ) * θ : ℝ) : ℂ) * Complex.I) = z ^ k := fun k => by
        dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      simp_rw [hpow]
      have h1mz_norm : ∀ (α : ℝ), ‖(1 : ℂ) - Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I)‖ =
          2 * |Real.sin α| := fun α => by
        have h1 : (1 : ℂ) - Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((α : ℂ) * Complex.I) *
            (Complex.exp ((-α : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I)) := by
          rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
          have ha1 : (α : ℂ) * Complex.I + (-α : ℂ) * Complex.I = 0 := by ring
          have ha2 : (α : ℂ) * Complex.I + (α : ℂ) * Complex.I = ((2 * α : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [ha1, ha2, Complex.exp_zero]
        have h2 : Complex.exp ((-α : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I) =
            (-2 * Real.sin α : ℝ) * Complex.I := by
          rw [show (-α : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
          push_cast; ring
        rw [h1, h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos two_pos]
      have hz_ne1 : z ≠ 1 := by
        intro h1
        have h0 : ‖(1 : ℂ) - z‖ = 0 := by rw [h1, sub_self, norm_zero]
        rw [h1mz_norm θ] at h0
        have : |Real.sin θ| = 0 := by linarith
        exact hsin_ne (abs_eq_zero.mp this)
      have hsum_eq : (∑ k ∈ Finset.range M, z ^ k) = (1 - z ^ M) / (1 - z) := by
        rw [geom_sum_eq hz_ne1]
        have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
        have hne' : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne1.symm
        field_simp [hne, hne']; ring
      rw [hsum_eq, norm_div, show z ^ M = Complex.exp (((2 * ((M : ℝ) * θ) : ℝ) : ℂ) * Complex.I) by
          dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
        h1mz_norm ((M : ℝ) * θ), h1mz_norm θ]
      field_simp [abs_ne_zero.mpr hsin_ne]
    -- Show `(-1)^k * stdAddChar(-(β * k)) = exp(2i k θ)`!
    have hchar_eq : ∀ k : ℕ, ((-1 : ℝ) ^ k : ℂ) * ZMod.stdAddChar (-(β * (k : ZMod n))) =
        Complex.exp (((2 * (k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := fun k => by
      have hneg1 : ((-1 : ℝ) : ℂ) = Complex.exp ((Real.pi : ℂ) * Complex.I) := by
        rw [Complex.exp_pi_mul_I]; norm_num
      have hstd : (ZMod.stdAddChar (-(β * (k : ZMod n))) : ℂ) =
          Complex.exp (((-2 * Real.pi * (β.val : ℝ) * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
        have hcast : -(β * (k : ZMod n)) = (((-(β.val * k : ℤ)) : ℤ) : ZMod n) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hcast, ZMod.stdAddChar_coe]
        congr 1; push_cast; ring
      rw [show ((-1 : ℝ) ^ k : ℂ) = ((-1 : ℝ) : ℂ) ^ k by push_cast; rfl, hneg1,
        ← Complex.exp_nat_mul, hstd, ← Complex.exp_add]
      congr 1; dsimp only [θ]; push_cast; field_simp [hn_pos.ne']; ring
    -- Evaluate `‖∑ a_L(t) χ(-βt)‖` and `‖∑ b_L(j) χ(-βj)‖`!
    have hnormA : ‖∑ t : ZMod n, (discreteRampA n L t : ℂ) * ZMod.stdAddChar (-(β * t))‖ =
        |Real.sin (((n - L : ℕ) : ℝ) * θ)| / |Real.sin θ| := by
      have hsumA : (∑ t : ZMod n, (discreteRampA n L t : ℂ) * ZMod.stdAddChar (-(β * t))) =
          Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) *
          ∑ k ∈ Finset.range (n - L), Complex.exp (((2 * (k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        unfold discreteRampA
        have hfilt : (∑ t : ZMod n, (↑(if 1 ≤ t.val ∧ t.val ≤ n - L then (-1 : ℝ) ^ t.val else 0) : ℂ) *
            ZMod.stdAddChar (-(β * t))) =
            ∑ t ∈ Finset.univ.filter (fun z : ZMod n => 1 ≤ z.val ∧ z.val ≤ n - L),
              ((-1 : ℝ) ^ t.val : ℂ) * ZMod.stdAddChar (-(β * t)) := by
          calc (∑ t : ZMod n, (↑(if 1 ≤ t.val ∧ t.val ≤ n - L then (-1 : ℝ) ^ t.val else 0) : ℂ) *
                ZMod.stdAddChar (-(β * t)))
              = ∑ t ∈ Finset.univ.filter (fun z : ZMod n => 1 ≤ z.val ∧ z.val ≤ n - L),
                  (↑(if 1 ≤ t.val ∧ t.val ≤ n - L then (-1 : ℝ) ^ t.val else 0) : ℂ) *
                  ZMod.stdAddChar (-(β * t)) := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ hnot => ?_
                have hc : ¬ (1 ≤ t.val ∧ t.val ≤ n - L) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                simp only [hc, ↓reduceIte, Complex.ofReal_zero, zero_mul]
            _ = _ := by
                refine Finset.sum_congr rfl fun t ht => ?_
                have hc := (Finset.mem_filter.mp ht).2
                rw [ite_eq_left hc]
                simp only [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
        rw [hfilt, Finset.mul_sum]
        refine Finset.sum_bij (fun t _ => t.val - 1) ?_ ?_ ?_ ?_
        · intro t ht; rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
        · intro t₁ h₁ t₂ h₂ heq
          rcases (Finset.mem_filter.mp h₁).2 with ⟨h1a, _⟩; rcases (Finset.mem_filter.mp h₂).2 with ⟨h2a, _⟩
          exact ZMod.val_injective n (by omega)
        · intro k hk
          have hlt : k < n - L := Finset.mem_range.mp hk
          exact ⟨((k + 1 : ℕ) : ZMod n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [ZMod.val_natCast_of_lt (by omega)]; omega⟩, by rw [ZMod.val_natCast_of_lt (by omega)]; omega⟩
        · intro t ht
          rcases (Finset.mem_filter.mp ht).2 with ⟨h1, _⟩
          have htv : ((t.val : ℕ) : ZMod n) = t := ZMod.natCast_zmod_val t
          have hceq := hchar_eq t.val
          rw [htv] at hceq
          rw [hceq, ← Complex.exp_add]
          congr 1; rw [Nat.cast_sub h1]; push_cast; ring
      rw [hsumA, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hgeom_norm (n - L)]
    have hnormB : ‖∑ j : ZMod n, (discreteRampB n L j : ℂ) * ZMod.stdAddChar (-(β * j))‖ =
        |Real.sin ((L : ℝ) * θ)| / ((L : ℝ) * |Real.sin θ|) := by
      have hsumB : (∑ j : ZMod n, (discreteRampB n L j : ℂ) * ZMod.stdAddChar (-(β * j))) =
          ((L : ℝ)⁻¹ : ℂ) *
          ∑ k ∈ Finset.range L, Complex.exp (((2 * (k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        unfold discreteRampB
        have hfilt : (∑ j : ZMod n, (↑(if j.val < L then (-1 : ℝ) ^ j.val / (L : ℝ) else 0) : ℂ) *
            ZMod.stdAddChar (-(β * j))) =
            ∑ j ∈ Finset.univ.filter (fun z : ZMod n => z.val < L),
              ((L : ℝ)⁻¹ : ℂ) * (((-1 : ℝ) ^ j.val : ℂ) * ZMod.stdAddChar (-(β * j))) := by
          calc (∑ j : ZMod n, (↑(if j.val < L then (-1 : ℝ) ^ j.val / (L : ℝ) else 0) : ℂ) *
                ZMod.stdAddChar (-(β * j)))
              = ∑ j ∈ Finset.univ.filter (fun z : ZMod n => z.val < L),
                  (↑(if j.val < L then (-1 : ℝ) ^ j.val / (L : ℝ) else 0) : ℂ) *
                  ZMod.stdAddChar (-(β * j)) := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
                have hc : ¬ j.val < L := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                simp only [hc, ↓reduceIte, Complex.ofReal_zero, zero_mul]
            _ = _ := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have hc := (Finset.mem_filter.mp hj).2
                simp only [hc, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
                rw [div_eq_inv_mul]; ring
        rw [hfilt, Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ heq; exact ZMod.val_injective n heq
        · intro k hk
          have hlt : k < L := Finset.mem_range.mp hk
          exact ⟨(k : ZMod n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [ZMod.val_natCast_of_lt (by omega)]; exact hlt⟩, ZMod.val_natCast_of_lt (by omega)⟩
        · intro j _
          have hjv : ((j.val : ℕ) : ZMod n) = j := ZMod.natCast_zmod_val j
          have hceq := hchar_eq j.val
          rw [hjv] at hceq
          rw [hceq]
      rw [hsumB, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hL_pos.le,
        hgeom_norm L]; ring
    rw [hfac, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn_pos.le,
      hnormA, hnormB, abs_mul]
    have hsq : |Real.sin θ| * |Real.sin θ| = Real.sin θ ^ 2 := by rw [← abs_mul, ← sq, abs_sq]
    calc (n : ℝ)⁻¹ * ((|Real.sin (((n - L : ℕ) : ℝ) * θ)| / |Real.sin θ|) *
          (|Real.sin ((L : ℝ) * θ)| / ((L : ℝ) * |Real.sin θ|)))
        = (|Real.sin (((n - L : ℕ) : ℝ) * θ)| * |Real.sin ((L : ℝ) * θ)|) /
          ((n : ℝ) * (L : ℝ) * (|Real.sin θ| * |Real.sin θ|)) := by ring
      _ = _ := by rw [hsq]
  -- Step 2: Pair `β` and `-β` to rewrite `discreteRampL1 n L` as `2 * ∑_{k=0}^{(n-3)/2} term(θ_k)`
  -- where `θ_k = π (2k + 1) / (2 n) ∈ (0, π/2)`!
  set H : ℕ := (n - 1) / 2
  have hn_eq : n = 2 * H + 1 := by rcases hn_odd with ⟨r, rfl⟩; omega
  let θk : ℕ → ℝ := fun k => Real.pi * (2 * (k : ℝ) + 1) / (2 * (n : ℝ))
  have hsum_pair : discreteRampL1 n L =
      ∑ k ∈ Finset.range H,
        2 * |Real.sin (((n - L : ℕ) : ℝ) * θk k) * Real.sin ((L : ℝ) * θk k)| /
          ((n : ℝ) * (L : ℝ) * Real.sin (θk k) ^ 2) := by
    unfold discreteRampL1
    have hpart : (Finset.univ : Finset (ZMod n)).erase 0 =
        (Finset.range H).image (fun k => ((H - k : ℕ) : ZMod n)) ∪
        (Finset.range H).image (fun k => ((H + 1 + k : ℕ) : ZMod n)) := by
      ext β
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_image, Finset.mem_range]
      constructor
      · intro hβ
        have hβ1 : 1 ≤ β.val := Nat.pos_of_ne_zero fun h0 =>
          hβ (by rw [← ZMod.natCast_zmod_val β, h0]; simp)
        have hβn : β.val < n := ZMod.val_lt β
        by_cases hle : β.val ≤ H
        · left; refine ⟨H - β.val, by omega, ?_⟩
          rw [show H - (H - β.val) = β.val by omega, ZMod.natCast_zmod_val]
        · right; refine ⟨β.val - H - 1, by omega, ?_⟩
          rw [show H + 1 + (β.val - H - 1) = β.val by omega, ZMod.natCast_zmod_val]
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
        · intro h0; have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
        · intro h0; have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
    have hdisj : Disjoint
        ((Finset.range H).image (fun k => ((H - k : ℕ) : ZMod n)))
        ((Finset.range H).image (fun k => ((H + 1 + k : ℕ) : ZMod n))) := by
      rw [Finset.disjoint_left]; intro β h1 h2
      rcases Finset.mem_image.mp h1 with ⟨k1, hk1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨k2, hk2, heq⟩
      have hv := congrArg ZMod.val heq
      rw [Finset.mem_range] at hk1 hk2
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
    have hinj1 : Set.InjOn (fun k : ℕ => ((H - k : ℕ) : ZMod n)) (Finset.range H) := by
      intro k1 h1 k2 h2 heq
      have hv := congrArg ZMod.val heq
      rw [Finset.mem_coe, Finset.mem_range] at h1 h2
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
    have hinj2 : Set.InjOn (fun k : ℕ => ((H + 1 + k : ℕ) : ZMod n)) (Finset.range H) := by
      intro k1 h1 k2 h2 heq
      have hv := congrArg ZMod.val heq
      rw [Finset.mem_coe, Finset.mem_range] at h1 h2
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj1, Finset.sum_image hinj2,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k < H := Finset.mem_range.mp hk
    have hne1 : ((H - k : ℕ) : ZMod n) ≠ 0 := fun h0 => by
      have hv := congrArg ZMod.val h0; rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
    have hne2 : ((H + 1 + k : ℕ) : ZMod n) ≠ 0 := fun h0 => by
      have hv := congrArg ZMod.val h0; rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
    rw [hhat_norm _ hne1, hhat_norm _ hne2, ZMod.val_natCast_of_lt (by omega),
      ZMod.val_natCast_of_lt (by omega)]
    have hang1 : Real.pi / 2 - Real.pi * ((H - k : ℕ) : ℝ) / (n : ℝ) = θk k := by
      dsimp only [θk]; rw [Nat.cast_sub (by omega), show (n : ℝ) = 2 * (H : ℝ) + 1 by exact_mod_cast hn_eq]
      field_simp [hn_pos.ne']; ring
    have hang2 : Real.pi / 2 - Real.pi * ((H + 1 + k : ℕ) : ℝ) / (n : ℝ) = -θk k := by
      dsimp only [θk]; push_cast; rw [show (n : ℝ) = 2 * (H : ℝ) + 1 by exact_mod_cast hn_eq]
      field_simp [hn_pos.ne']; ring
    rw [hang1, hang2, mul_neg, mul_neg, Real.sin_neg, Real.sin_neg, Real.sin_neg, neg_mul_neg, neg_sq]; ring
  -- Step 3: Split `Finset.range H` at `K := (3 * n) / (4 * L) + 1`!
  -- Since `4 ≤ L` and `8 * L ≤ n`, `n ≥ 32` and `K ≤ (3 * n) / 16 + 1 ≤ (n - 1) / 2 = H`.
  set K : ℕ := (3 * n) / (4 * L) + 1
  have hK_le_H : K ≤ H := by
    have h1 : (3 * n) / (4 * L) ≤ (3 * n) / 16 := Nat.div_le_div_left (by omega) (by decide)
    have h2 : 32 ≤ n := by omega
    have h3 : (3 * n) / 16 + 1 ≤ (n - 1) / 2 := by omega
    calc K = (3 * n) / (4 * L) + 1 := rfl
      _ ≤ (3 * n) / 16 + 1 := Nat.add_le_add_right h1 1
      _ ≤ H := h3
  have hK_pos : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hsplit : Finset.range H = Finset.range K ∪ Finset.Ico K H := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range K) (Finset.Ico K H) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsum_pair, hsplit, Finset.sum_union hdisj]
  have hθ_range : ∀ k < H, 0 < θk k ∧ θk k ≤ Real.pi / 2 := fun k hk => by
    dsimp only [θk]
    constructor
    · positivity
    · rw [div_le_div_iff₀ (by positivity) two_pos]
      have hle : 2 * (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ n)
      nlinarith [Real.pi_pos]
  -- Region A (`k < K`): `|sin(L θ_k)| ≤ L * sin(θ_k)` -> term `≤ 2 / (n sin θ_k)`!
  -- Using `1 / sin θ_k ≤ 1 / θ_k + (2 / 7) θ_k` and `∑_{k=0}^{K-1} (2k + 1) = K^2`!
  have hA_le : ∑ k ∈ Finset.range K,
      2 * |Real.sin (((n - L : ℕ) : ℝ) * θk k) * Real.sin ((L : ℝ) * θk k)| /
        ((n : ℝ) * (L : ℝ) * Real.sin (θk k) ^ 2) ≤
      (2 / Real.pi) * Real.log ((n : ℝ) / (L : ℝ)) + 1.32 := by
    have htermA : ∀ k ∈ Finset.range K,
        2 * |Real.sin (((n - L : ℕ) : ℝ) * θk k) * Real.sin ((L : ℝ) * θk k)| /
          ((n : ℝ) * (L : ℝ) * Real.sin (θk k) ^ 2) ≤
        (4 / Real.pi) * (1 / (2 * (k : ℝ) + 1)) +
          (2 * Real.pi / (7 * (n : ℝ) ^ 2)) * (2 * (k : ℝ) + 1) := fun k hk => by
      have hkH : k < H := lt_of_lt_of_le (Finset.mem_range.mp hk) hK_le_H
      have hθ := hθ_range k hkH
      have hsin_pos : 0 < Real.sin (θk k) :=
        Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
      have hnum : |Real.sin (((n - L : ℕ) : ℝ) * θk k) * Real.sin ((L : ℝ) * θk k)| ≤
          (L : ℝ) * Real.sin (θk k) := by
        rw [abs_mul]
        calc _ ≤ 1 * ((L : ℝ) * Real.sin (θk k)) :=
              mul_le_mul (Real.abs_sin_le_one _) (abs_sin_nat_mul_le L hsin_pos.le) (abs_nonneg _) zero_le_one
          _ = (L : ℝ) * Real.sin (θk k) := one_mul _
      have hstep1 : 2 * |Real.sin (((n - L : ℕ) : ℝ) * θk k) * Real.sin ((L : ℝ) * θk k)| /
            ((n : ℝ) * (L : ℝ) * Real.sin (θk k) ^ 2) ≤ (2 / (n : ℝ)) * (1 / Real.sin (θk k)) := by
        calc _ ≤ 2 * ((L : ℝ) * Real.sin (θk k)) / ((n : ℝ) * (L : ℝ) * Real.sin (θk k) ^ 2) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum zero_le_two) (by positivity)
          _ = (2 / (n : ℝ)) * (1 / Real.sin (θk k)) := by field_simp [hn_pos.ne', hL_pos.ne', hsin_pos.ne']
      refine hstep1.trans ?_
      have hinv := inv_sin_le_inv_add_two_sevenths hθ.1 hθ.2
      have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ))
      refine hmul.trans_eq ?_
      dsimp only [θk]
      field_simp [hn_pos.ne', Real.pi_ne_zero, (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1).ne']
      ring
    have hsum_odd : ∑ k ∈ Finset.range K, (2 * (k : ℝ) + 1) = (K : ℝ) ^ 2 := by
      clear hK_le_H hK_pos hsplit hdisj htermA
      induction K with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    calc ∑ k ∈ Finset.range K,
            2 * |Real.sin (((n - L : ℕ) : ℝ) * θk k) * Real.sin ((L : ℝ) * θk k)| /
              ((n : ℝ) * (L : ℝ) * Real.sin (θk k) ^ 2)
        ≤ ∑ k ∈ Finset.range K, ((4 / Real.pi) * (1 / (2 * (k : ℝ) + 1)) +
              (2 * Real.pi / (7 * (n : ℝ) ^ 2)) * (2 * (k : ℝ) + 1)) :=
          Finset.sum_le_sum htermA
      _ = (4 / Real.pi) * (∑ k ∈ Finset.range K, 1 / (2 * (k : ℝ) + 1)) +
            (2 * Real.pi / 7) * ((K : ℝ) / (n : ℝ)) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_odd]; ring
      _ ≤ (4 / Real.pi) * (1 + (1 / 2) * Real.log (K : ℝ)) +
            (2 * Real.pi / 7) * ((K : ℝ) / (n : ℝ)) ^ 2 := by
          have hharm : ∑ k ∈ Finset.range K, (1 : ℝ) / (2 * (k : ℝ) + 1) ≤ 1 + (1 / 2) * Real.log (K : ℝ) := by
            have h0 : Finset.range K = insert 0 (Finset.Ico 1 K) := by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [h0, Finset.sum_insert (by simp)]
            have htail : ∑ k ∈ Finset.Ico 1 K, (1 : ℝ) / (2 * (k : ℝ) + 1) ≤ (1 / 2) * Real.log (K : ℝ) := by
              have hterm : ∀ k ∈ Finset.Ico 1 K, (1 : ℝ) / (2 * (k : ℝ) + 1) ≤
                  (1 / 2) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := fun k hk => by
                have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
                have h2 := two_div_odd_le_log_ratio k hk1
                have hdiv : (2 : ℝ) / (2 * (k : ℝ) + 1) = 2 * ((1 : ℝ) / (2 * (k : ℝ) + 1)) := by ring
                rw [Nat.cast_add, Nat.cast_one]; linarith
              calc ∑ k ∈ Finset.Ico 1 K, (1 : ℝ) / (2 * (k : ℝ) + 1)
                  ≤ ∑ k ∈ Finset.Ico 1 K, (1 / 2) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) :=
                    Finset.sum_le_sum hterm
                _ = (1 / 2) * ∑ k ∈ Finset.Ico 1 K, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) :=
                    (Finset.mul_sum _ _ _).symm
                _ = (1 / 2) * (Real.log (K : ℝ) - Real.log ((1 : ℕ) : ℝ)) := by
                    rw [sum_Ico_sub_succ (fun m : ℕ => Real.log (m : ℝ)) hK_pos]
                _ = (1 / 2) * Real.log (K : ℝ) := by simp
            have h0v : (1 : ℝ) / (2 * ((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
            rw [h0v]; linarith
          exact add_le_add (mul_le_mul_of_nonneg_left hharm (by positivity)) le_rfl
      _ ≤ (2 / Real.pi) * Real.log ((n : ℝ) / (L : ℝ)) + 1.32 := by
          have hK_ub : (K : ℝ) ≤ (7 / 8 : ℝ) * ((n : ℝ) / (L : ℝ)) := by
            have hdiv_le : (((3 * n) / (4 * L) : ℕ) : ℝ) ≤ (3 / 4 : ℝ) * ((n : ℝ) / (L : ℝ)) := by
              rw [show (3 / 4 : ℝ) * ((n : ℝ) / (L : ℝ)) = (3 * (n : ℝ)) / (4 * (L : ℝ)) by ring,
                le_div_iff₀ (by positivity)]
              exact_mod_cast Nat.div_mul_le_self (3 * n) (4 * L)
            have h1_le : (1 : ℝ) ≤ (1 / 8 : ℝ) * ((n : ℝ) / (L : ℝ)) := by
              rw [show (1 / 8 : ℝ) * ((n : ℝ) / (L : ℝ)) = (n : ℝ) / (8 * (L : ℝ)) by ring,
                le_div_iff₀ (by positivity)]
              exact_mod_cast (by omega : 1 * (8 * L) ≤ n)
            dsimp only [K]; push_cast; linarith
          have hlogK : Real.log (K : ℝ) ≤ Real.log ((n : ℝ) / (L : ℝ)) - 1 / 8 := by
            have h1 := Real.log_le_log (Nat.cast_pos.mpr hK_pos) hK_ub
            rw [Real.log_mul (by norm_num) (div_pos hn_pos hL_pos).ne'] at h1
            have hlog78 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 8)
            linarith
          have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
          have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
          have h4pi : 4 / Real.pi ≤ 1.2733 := by rw [div_le_iff₀ Real.pi_pos]; linarith
          have hneg : (2 / Real.pi) * (-1 / 8 : ℝ) ≤ -0.0795 := by
            have h1 : (0.0795 : ℝ) * (4 * Real.pi) ≤ 1 := by linarith
            have h2 : (0.0795 : ℝ) ≤ 1 / (4 * Real.pi) := (le_div_iff₀ (by positivity)).mpr h1
            have h3 : (2 / Real.pi) * (-1 / 8 : ℝ) = -(1 / (4 * Real.pi)) := by ring
            linarith
          have hKn : (2 * Real.pi / 7) * ((K : ℝ) / (n : ℝ)) ^ 2 ≤ 0.045 := by
            have hKn_le : (K : ℝ) / (n : ℝ) ≤ 7 / 32 := by
              rw [div_le_iff₀ hn_pos]
              have hL4R : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
              have h1 : (n : ℝ) / (L : ℝ) ≤ (n : ℝ) / 4 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hL4R
              linarith
            have hsq : ((K : ℝ) / (n : ℝ)) ^ 2 ≤ (7 / 32 : ℝ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hKn_le 2
            nlinarith [Real.pi_pos]
          have h2pi_log : (4 / Real.pi) * (1 + (1 / 2) * Real.log (K : ℝ)) ≤
              (2 / Real.pi) * Real.log ((n : ℝ) / (L : ℝ)) + 4 / Real.pi + (2 / Real.pi) * (-1 / 8) := by
            have hmul := mul_le_mul_of_nonneg_left hlogK (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
            have hexp : (4 / Real.pi) * (1 + (1 / 2) * Real.log (K : ℝ)) =
                4 / Real.pi + (2 / Real.pi) * Real.log (K : ℝ) := by ring
            have hexp2 : (2 / Real.pi) * (Real.log ((n : ℝ) / (L : ℝ)) - 1 / 8) =
                (2 / Real.pi) * Real.log ((n : ℝ) / (L : ℝ)) + (2 / Real.pi) * (-1 / 8) := by ring
            linarith
          linarith
  -- Region B (`K ≤ k < H`): `sin θ_k ≥ (2 / π) θ_k = (2k + 1) / n` -> term `≤ 2 n / (L (2k+1)^2)`!
  have hB_le : ∑ k ∈ Finset.Ico K H,
      2 * |Real.sin (((n - L : ℕ) : ℝ) * θk k) * Real.sin ((L : ℝ) * θk k)| /
        ((n : ℝ) * (L : ℝ) * Real.sin (θk k) ^ 2) ≤ 2 / 3 := by
    have htermB : ∀ k ∈ Finset.Ico K H,
        2 * |Real.sin (((n - L : ℕ) : ℝ) * θk k) * Real.sin ((L : ℝ) * θk k)| /
          ((n : ℝ) * (L : ℝ) * Real.sin (θk k) ^ 2) ≤
        (2 * (n : ℝ) / (L : ℝ)) * (1 / ((2 * (k : ℝ) + 1) ^ 2)) := fun k hk => by
      have hkH : k < H := (Finset.mem_Ico.mp hk).2
      have hθ := hθ_range k hkH
      have hsin_lb : (2 * (k : ℝ) + 1) / (n : ℝ) ≤ Real.sin (θk k) := by
        have h1 := Real.mul_le_sin hθ.1.le hθ.2
        have h2 : (2 / Real.pi) * θk k = (2 * (k : ℝ) + 1) / (n : ℝ) := by
          dsimp only [θk]; field_simp [Real.pi_ne_zero, hn_pos.ne']
        rwa [h2] at h1
      have hnum : |Real.sin (((n - L : ℕ) : ℝ) * θk k) * Real.sin ((L : ℝ) * θk k)| ≤ 1 := by
        rw [abs_mul]
        calc _ ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hsq_lb : ((2 * (k : ℝ) + 1) / (n : ℝ)) ^ 2 ≤ Real.sin (θk k) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin_lb 2
      have hden_lb : (n : ℝ) * (L : ℝ) * ((2 * (k : ℝ) + 1) / (n : ℝ)) ^ 2 ≤
          (n : ℝ) * (L : ℝ) * Real.sin (θk k) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_lb (by positivity)
      calc 2 * |Real.sin (((n - L : ℕ) : ℝ) * θk k) * Real.sin ((L : ℝ) * θk k)| /
              ((n : ℝ) * (L : ℝ) * Real.sin (θk k) ^ 2)
          ≤ 2 / ((n : ℝ) * (L : ℝ) * Real.sin (θk k) ^ 2) := by
            refine div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 2 / ((n : ℝ) * (L : ℝ) * ((2 * (k : ℝ) + 1) / (n : ℝ)) ^ 2) := by
            exact div_le_div_of_nonneg_left zero_le_two (by positivity) hden_lb
        _ = (2 * (n : ℝ) / (L : ℝ)) * (1 / ((2 * (k : ℝ) + 1) ^ 2)) := by
            field_simp [hn_pos.ne', hL_pos.ne', (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1).ne']
    have hK_lb : 3 * (n : ℝ) ≤ 4 * (L : ℝ) * (K : ℝ) := by
      have hlt : 3 * n < (4 * L) * ((3 * n) / (4 * L) + 1) :=
        Nat.lt_mul_div_succ (3 * n) (by omega : 0 < 4 * L)
      exact_mod_cast hlt.le
    calc ∑ k ∈ Finset.Ico K H,
            2 * |Real.sin (((n - L : ℕ) : ℝ) * θk k) * Real.sin ((L : ℝ) * θk k)| /
              ((n : ℝ) * (L : ℝ) * Real.sin (θk k) ^ 2)
        ≤ ∑ k ∈ Finset.Ico K H, (2 * (n : ℝ) / (L : ℝ)) * (1 / ((2 * (k : ℝ) + 1) ^ 2)) :=
          Finset.sum_le_sum htermB
      _ = (2 * (n : ℝ) / (L : ℝ)) * ∑ k ∈ Finset.Ico K H, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (n : ℝ) / (L : ℝ)) * (1 / (4 * (K : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_inv_odd_sq_tail_le hK_pos) (by positivity)
      _ = (n : ℝ) / (2 * (L : ℝ) * (K : ℝ)) := by ring
      _ ≤ 2 / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  linarith

end Section2Box3AndRampSmoothing

/-! ## Section 2B: 3-Way Parseval, Weil-Density Sharpening, DC-Mode Bound, and Generator-Average `‖T^{lsb}_{G'}‖_{□³}` -/

section Section2BGeneratorAvg

/-- Canonical 3-way radix integer encoding `split3Nat X1 X2 u v w = u + X1·v + X1·X2·w`. -/
def split3Nat {X1 X2 X3 : ℕ} (u : Fin X1) (v : Fin X2) (w : Fin X3) : ℕ :=
  u.val + X1 * v.val + X1 * X2 * w.val

theorem split3Nat_lt {X1 X2 X3 : ℕ} (u : Fin X1) (v : Fin X2) (w : Fin X3) :
    split3Nat u v w < X1 * X2 * X3 := by
  unfold split3Nat
  have hu : u.val < X1 := u.isLt
  have hv : v.val < X2 := v.isLt
  have hw : w.val < X3 := w.isLt
  have h1 : u.val + X1 * v.val < X1 * X2 := by
    calc u.val + X1 * v.val < X1 + X1 * v.val := Nat.add_lt_add_right hu _
      _ = X1 * (v.val + 1) := by ring
      _ ≤ X1 * X2 := Nat.mul_le_mul_left X1 (by omega)
  calc u.val + X1 * v.val + X1 * X2 * w.val
      < X1 * X2 + X1 * X2 * w.val := Nat.add_lt_add_right h1 _
    _ = X1 * X2 * (w.val + 1) := by ring
    _ ≤ X1 * X2 * X3 := Nat.mul_le_mul_left (X1 * X2) (by omega)

/-- Bijection `Fin X1 × Fin X2 ≃ Fin (X1 * X2)` via `u + X1 * v`. -/
def split2Equiv {X1 X2 : ℕ} (h1 : 0 < X1) (_h2 : 0 < X2) : Fin X1 × Fin X2 ≃ Fin (X1 * X2) where
  toFun p := ⟨p.1.val + X1 * p.2.val, by
    calc p.1.val + X1 * p.2.val < X1 + X1 * p.2.val := Nat.add_lt_add_right p.1.isLt _
      _ = X1 * (p.2.val + 1) := by ring
      _ ≤ X1 * X2 := Nat.mul_le_mul_left X1 (by omega)⟩
  invFun z := (⟨z.val % X1, Nat.mod_lt z.val h1⟩, ⟨z.val / X1, Nat.div_lt_of_lt_mul z.isLt⟩)
  left_inv p := by
    ext
    · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
    · simp only [Nat.add_mul_div_left _ _ h1, Nat.div_eq_of_lt p.1.isLt, zero_add]
  right_inv z := by
    ext
    simp only
    have h := Nat.div_add_mod z.val X1
    omega

/-- Bijection `Fin X1 × Fin X2 × Fin X3 ≃ Fin (X1 * X2 * X3)` via `split3Nat`. -/
def split3Equiv {X1 X2 X3 : ℕ} (h1 : 0 < X1) (h2 : 0 < X2) (_h3 : 0 < X3) :
    Fin X1 × Fin X2 × Fin X3 ≃ Fin (X1 * X2 * X3) where
  toFun p := ⟨split3Nat p.1 p.2.1 p.2.2, split3Nat_lt p.1 p.2.1 p.2.2⟩
  invFun z :=
    let q1 := z.val / X1
    (⟨z.val % X1, Nat.mod_lt z.val h1⟩,
     ⟨q1 % X2, Nat.mod_lt q1 h2⟩,
     ⟨q1 / X2, by
       rw [Nat.div_div_eq_div_mul]
       exact Nat.div_lt_of_lt_mul z.isLt⟩)
  left_inv p := by
    rcases p with ⟨u, v, w⟩
    have h12 : 0 < X1 * X2 := Nat.mul_pos h1 h2
    have hq : (u.val + X1 * v.val + X1 * X2 * w.val) / X1 = v.val + X2 * w.val := by
      have hr : u.val + X1 * v.val + X1 * X2 * w.val = u.val + X1 * (v.val + X2 * w.val) := by ring
      rw [hr, Nat.add_mul_div_left _ _ h1, Nat.div_eq_of_lt u.isLt, zero_add]
    ext
    · simp only [split3Nat]
      have hr : u.val + X1 * v.val + X1 * X2 * w.val = u.val + X1 * (v.val + X2 * w.val) := by ring
      rw [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]
    · simp only [split3Nat, hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]
    · simp only [split3Nat, hq, Nat.add_mul_div_left _ _ h2, Nat.div_eq_of_lt v.isLt, zero_add]
  right_inv z := by
    ext
    simp only [split3Nat]
    have h1a := Nat.div_add_mod z.val X1
    have h2a := Nat.div_add_mod (z.val / X1) X2
    nlinarith

theorem split3Nat_injective {X1 X2 X3 : ℕ} (h1 : 0 < X1) (h2 : 0 < X2) (h3 : 0 < X3) :
    Function.Injective (fun p : Fin X1 × Fin X2 × Fin X3 => split3Nat p.1 p.2.1 p.2.2) := by
  intro p q h
  have hfin : split3Equiv h1 h2 h3 p = split3Equiv h1 h2 h3 q := Fin.ext h
  exact (split3Equiv h1 h2 h3).injective hfin

/-- **Automatic Distinctness of 3-Way Radix Shifts in `ZMod p`:**
Whenever `0 < X1`, `X1 * X2 * X3 ≤ p` and `v0 ≠ v1`, `w0 ≠ w1`, the four shift conditions
`h1 ≠ 0`, `h2 ≠ 0`, `h1 ≠ h2`, and `h1 + h2 ≠ 0` hold AUTOMATICALLY in `ZMod p`! -/
theorem split3_shifts_distinct {p X1 X2 X3 : ℕ} [Fact p.Prime] (h1_pos : 0 < X1) (hVol : X1 * X2 * X3 ≤ p)
    {v0 v1 : Fin X2} {w0 w1 : Fin X3} (hv : v0 ≠ v1) (hw : w0 ≠ w1) :
    let h1 : ZMod p := (X1 : ZMod p) * ((v1.val : ZMod p) - (v0.val : ZMod p))
    let h2 : ZMod p := (X1 : ZMod p) * (X2 : ZMod p) * ((w1.val : ZMod p) - (w0.val : ZMod p))
    h1 ≠ 0 ∧ h2 ≠ 0 ∧ h1 ≠ h2 ∧ h1 + h2 ≠ 0 := by
  dsimp only
  have hne_zmod : ∀ m : ℤ, m ≠ 0 → |m| < (p : ℤ) → (m : ZMod p) ≠ 0 := fun m hm hlt h0 => by
    have hdvd : (p : ℤ) ∣ m := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h0
    have hdvd_abs : (p : ℤ) ∣ |m| := by
      rcases abs_choice m with h | h <;> rw [h]
      · exact hdvd
      · exact dvd_neg.mpr hdvd
    have hle : (p : ℤ) ≤ |m| := Int.le_of_dvd (abs_pos.mpr hm) hdvd_abs
    omega
  set dv : ℤ := (v1.val : ℤ) - (v0.val : ℤ)
  set dw : ℤ := (w1.val : ℤ) - (w0.val : ℤ)
  have hX1 : 1 ≤ (X1 : ℤ) := by omega
  have hdv_ne : dv ≠ 0 := fun h0 => hv (Fin.ext (by omega))
  have hdw_ne : dw ≠ 0 := fun h0 => hw (Fin.ext (by omega))
  have hdv_abs : 1 ≤ |dv| ∧ |dv| ≤ (X2 : ℤ) - 1 := by
    have hv0 := v0.isLt; have hv1 := v1.isLt
    constructor
    · exact Int.one_le_abs hdv_ne
    · rw [abs_le]; constructor <;> omega
  have hdw_abs : 1 ≤ |dw| ∧ |dw| ≤ (X3 : ℤ) - 1 := by
    have hw0 := w0.isLt; have hw1 := w1.isLt
    constructor
    · exact Int.one_le_abs hdw_ne
    · rw [abs_le]; constructor <;> omega
  have hVolZ : (X1 : ℤ) * (X2 : ℤ) * (X3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hVol
  have hX2_pos : 1 ≤ (X2 : ℤ) := by have := v0.isLt; omega
  have hX3_pos : 1 ≤ (X3 : ℤ) := by have := w0.isLt; omega
  have hcomb : ∀ sgn : ℤ, |sgn| = 1 →
      (X2 : ℤ) * dw + sgn * dv ≠ 0 ∧ |(X2 : ℤ) * dw + sgn * dv| ≤ (X2 : ℤ) * (X3 : ℤ) - 1 := fun sgn hsgn => by
    have h1 : (X2 : ℤ) ≤ |(X2 : ℤ) * dw| := by
      rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < X2)]; nlinarith
    have h2 : |sgn * dv| ≤ (X2 : ℤ) - 1 := by rw [abs_mul, hsgn, one_mul]; exact hdv_abs.2
    have hlo : 1 ≤ |(X2 : ℤ) * dw + sgn * dv| := by
      have htri := abs_sub_abs_le_abs_sub ((X2 : ℤ) * dw) (-(sgn * dv))
      rw [sub_neg_eq_add, abs_neg] at htri
      linarith
    have hhi : |(X2 : ℤ) * dw + sgn * dv| ≤ (X2 : ℤ) * (X3 : ℤ) - 1 := by
      have htri := abs_add_le ((X2 : ℤ) * dw) (sgn * dv)
      have hmul : |(X2 : ℤ) * dw| ≤ (X2 : ℤ) * ((X3 : ℤ) - 1) := by
        rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < X2)]
        exact mul_le_mul_of_nonneg_left hdw_abs.2 (by omega)
      nlinarith
    exact ⟨fun h0 => by rw [h0, abs_zero] at hlo; omega, hhi⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcast : (((X1 : ℤ) * dv : ℤ) : ZMod p) = (X1 : ZMod p) * ((v1.val : ZMod p) - (v0.val : ZMod p)) := by
      simp only [dv, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    rw [← hcast]
    refine hne_zmod ((X1 : ℤ) * dv) (mul_ne_zero (by omega) hdv_ne) ?_
    rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < X1)]
    have h12 : (X1 : ℤ) * |dv| ≤ (X1 : ℤ) * ((X2 : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left hdv_abs.2 (by omega)
    have h23 : (X1 : ℤ) * (X2 : ℤ) ≤ (X1 : ℤ) * (X2 : ℤ) * (X3 : ℤ) :=
      le_mul_of_one_le_right (by positivity) hX3_pos
    linarith
  · have hcast : (((X1 : ℤ) * (X2 : ℤ) * dw : ℤ) : ZMod p) =
        (X1 : ZMod p) * (X2 : ZMod p) * ((w1.val : ZMod p) - (w0.val : ZMod p)) := by
      simp only [dw, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    rw [← hcast]
    refine hne_zmod ((X1 : ℤ) * (X2 : ℤ) * dw) (mul_ne_zero (mul_ne_zero (by omega) (by omega)) hdw_ne) ?_
    rw [abs_mul, abs_mul, abs_of_pos (by omega : (0 : ℤ) < X1), abs_of_pos (by omega : (0 : ℤ) < X2)]
    have h12 : (X1 : ℤ) * (X2 : ℤ) * |dw| ≤ (X1 : ℤ) * (X2 : ℤ) * ((X3 : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left hdw_abs.2 (by positivity)
    have hpos : (0 : ℤ) < (X1 : ℤ) * (X2 : ℤ) := by positivity
    linarith
  · intro heq
    have hsub : (X1 : ZMod p) * (X2 : ZMod p) * ((w1.val : ZMod p) - (w0.val : ZMod p)) -
        (X1 : ZMod p) * ((v1.val : ZMod p) - (v0.val : ZMod p)) = 0 := sub_eq_zero.mpr heq.symm
    have hcast : (((X1 : ℤ) * ((X2 : ℤ) * dw + (-1 : ℤ) * dv) : ℤ) : ZMod p) = 0 := by
      rw [← hsub]; simp only [dv, dw, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_neg,
        Int.cast_one, Int.cast_natCast]; ring
    obtain ⟨hne0, hle⟩ := hcomb (-1) (by decide)
    exact hne_zmod ((X1 : ℤ) * ((X2 : ℤ) * dw + (-1 : ℤ) * dv)) (mul_ne_zero (by omega) hne0) (by
      rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < X1)]; nlinarith) hcast
  · have hcast : (((X1 : ℤ) * ((X2 : ℤ) * dw + (1 : ℤ) * dv) : ℤ) : ZMod p) =
        (X1 : ZMod p) * ((v1.val : ZMod p) - (v0.val : ZMod p)) +
        (X1 : ZMod p) * (X2 : ZMod p) * ((w1.val : ZMod p) - (w0.val : ZMod p)) := by
      simp only [dv, dw, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_natCast]
      ring
    rw [← hcast]
    obtain ⟨hne0, hle⟩ := hcomb 1 (by decide)
    refine hne_zmod ((X1 : ℤ) * ((X2 : ℤ) * dw + (1 : ℤ) * dv)) (mul_ne_zero (by omega) hne0) ?_
    rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < X1)]; nlinarith

/-- Valid even-`y` curve-point predicate on an integer `x`-coordinate `xNat < p`. -/
def swValid3Pred {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (n : ℕ) (xNat : ℕ) : Prop :=
  xNat < p ∧ ∃ k ∈ Finset.Icc 1 (n - 1), (swPtY G k).val % 2 = 0 ∧ swPtX G k = (xNat : ZMod p)

/-- Number of valid even-`y` curve keys inside the 3-way cube `Fin X1 × Fin X2 × Fin X3`. -/
noncomputable def swValid3Count {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (n X1 X2 X3 : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun q : Fin X1 × Fin X2 × Fin X3 =>
    swValid3Pred G n (split3Nat q.1 q.2.1 q.2.2)).card

/-- 3-way character tensor `T_γ(u, v, w) = 1_V(x) · e_n(γ · dlog_G(x))`. -/
noncomputable def swChar3Tensor {p n : ℕ} [Fact p.Prime] [NeZero n] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (X1 X2 X3 : ℕ) (γ : ZMod n)
    (u : Fin X1) (v : Fin X2) (w : Fin X3) : ℂ := by
  classical
  exact if swValid3Pred G n (split3Nat u v w)
    then ZMod.stdAddChar (γ * swEvenYDlog (n := n) G (split3Nat u v w))
    else 0

/-- 3-way valid-only LSB tensor `T^{lsb}_α(u, v, w) = 1_V(x) · lsbPhi(α · dlog_G(x))`. -/
noncomputable def swLsb3Tensor {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (X1 X2 X3 : ℕ) (α : ZMod n)
    (u : Fin X1) (v : Fin X2) (w : Fin X3) : ℂ := by
  classical
  exact if swValid3Pred G n (split3Nat u v w)
    then (lsbPhi n (α * swEvenYDlog (n := n) G (split3Nat u v w)) : ℂ)
    else 0

/-- 3-way discrete-ramp smoothed tensor `T^{ramp}_{L,α}(u, v, w) = 1_V(x) · w_L(α · dlog_G(x))`. -/
noncomputable def swRamp3Tensor {p n : ℕ} [Fact p.Prime] [NeZero n] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (X1 X2 X3 L : ℕ) (α : ZMod n)
    (u : Fin X1) (v : Fin X2) (w : Fin X3) : ℂ := by
  classical
  exact if swValid3Pred G n (split3Nat u v w)
    then (discreteRampConv n L (α * swEvenYDlog (n := n) G (split3Nat u v w)) : ℂ)
    else 0

/-- 3-way normalized mean `mean3 T = (X1·X2·X3)⁻¹ ∑_{u,v,w} T(u,v,w)`. -/
noncomputable def mean3 {X1 X2 X3 : ℕ} (T : Fin X1 → Fin X2 → Fin X3 → ℂ) : ℂ :=
  ((X1 * X2 * X3 : ℝ)⁻¹ : ℂ) * ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, T u v w

theorem swValid3Pred_dlog_ne_zero {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {xNat : ℕ} (hv : swValid3Pred G n xNat) :
    swEvenYDlog (n := n) G xNat ≠ 0 := by
  rcases hv with ⟨hx_lt, k, hk, hev, hxk⟩
  have hki := Finset.mem_Icc.mp hk
  rw [swEvenYDlog_spec hp5 hn_prime hn3 hord hx_lt hki.1 (by omega) hev hxk]
  intro h0
  have hdvd : n ∣ k := (ZMod.natCast_eq_zero_iff k n).mp h0
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Pointwise valid-indicator upper bound `1_V(x) ≤ (1 + χ(x³ + a x + b)) / 2` (unconditional!). -/
theorem swValid3Pred_ind_le_quadChar {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (xNat : ℕ) [Decidable (swValid3Pred G n xNat)] :
    (if swValid3Pred G n xNat then (1 : ℝ) else 0) ≤
      (1 + (quadraticChar (ZMod p) ((xNat : ZMod p) ^ 3 + a * (xNat : ZMod p) + b) : ℝ)) / 2 := by
  by_cases hv : swValid3Pred G n xNat
  · rw [ite_eq_left hv]
    rcases hv with ⟨_, k, hk, _, hxk⟩
    have hki := Finset.mem_Icc.mp hk
    obtain ⟨_, _, heq, hy_ne⟩ := swPt_spec hp5 hn_prime hn3 hord hki.1 (by omega)
    rw [hxk] at heq
    have hchi : quadraticChar (ZMod p) ((xNat : ZMod p) ^ 3 + a * (xNat : ZMod p) + b) = 1 := by
      rw [← heq, map_pow, quadraticChar_sq_one hy_ne]
    rw [hchi]; norm_num
  · rw [ite_eq_right hv]
    by_cases h0 : (xNat : ZMod p) ^ 3 + a * (xNat : ZMod p) + b = 0
    · rw [h0, MulChar.map_zero]; norm_num
    · rcases quadraticChar_dichotomy h0 with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num

/-- Pair-valid Weil–Stepanov count bound on any contiguous interval `Fin H` (`H ≤ p`) with
distinct shifts `c₁ ≠ c₂` in `ZMod p`! -/
theorem swValid3Pred_pair_sum_le {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {G : (swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {H s1 s2 : ℕ} (hH : H ≤ p) (hs_ne : (s1 : ZMod p) ≠ (s2 : ZMod p))
    [DecidablePred (swValid3Pred G n)] :
    (∑ z : Fin H,
        (if swValid3Pred G n (z.val + s1) then (1 : ℝ) else 0) *
        (if swValid3Pred G n (z.val + s2) then (1 : ℝ) else 0)) ≤
      (H : ℝ) / 4 + ((9 / 4 : ℝ) + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) := by
  let χ : ZMod p → ℝ := fun x => (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ)
  have hpt : ∀ z : Fin H,
      (if swValid3Pred G n (z.val + s1) then (1 : ℝ) else 0) *
      (if swValid3Pred G n (z.val + s2) then (1 : ℝ) else 0) ≤
      (1 / 4 : ℝ) * (1 + χ ((z.val : ZMod p) + (s1 : ZMod p)) +
        χ ((z.val : ZMod p) + (s2 : ZMod p)) +
        χ ((z.val : ZMod p) + (s1 : ZMod p)) * χ ((z.val : ZMod p) + (s2 : ZMod p))) := fun z => by
    have h1 := swValid3Pred_ind_le_quadChar hp5 hn_prime hn3 hord (z.val + s1)
    have h2 := swValid3Pred_ind_le_quadChar hp5 hn_prime hn3 hord (z.val + s2)
    have hnn1 : 0 ≤ if swValid3Pred G n (z.val + s1) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    have hnn2 : 0 ≤ if swValid3Pred G n (z.val + s2) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    have h1' : (if swValid3Pred G n (z.val + s1) then (1 : ℝ) else 0) ≤
        (1 + χ ((z.val : ZMod p) + (s1 : ZMod p))) / 2 := by
      dsimp only [χ]; simpa only [Nat.cast_add] using h1
    have h2' : (if swValid3Pred G n (z.val + s2) then (1 : ℝ) else 0) ≤
        (1 + χ ((z.val : ZMod p) + (s2 : ZMod p))) / 2 := by
      dsimp only [χ]; simpa only [Nat.cast_add] using h2
    calc _ ≤ ((1 + χ ((z.val : ZMod p) + (s1 : ZMod p))) / 2) *
             ((1 + χ ((z.val : ZMod p) + (s2 : ZMod p))) / 2) :=
          mul_le_mul h1' h2' hnn2 (hnn1.trans h1')
      _ = _ := by ring
  have hc1 := weierstrass_cubic_fin_quadChar_le hp5 hdisc (c := (s1 : ZMod p)) hH
  have hc2 := weierstrass_cubic_fin_quadChar_le hp5 hdisc (c := (s2 : ZMod p)) hH
  have hp12 := weierstrass_pair_fin_quadChar_le hp5 hdisc hs_ne hH
  calc (∑ z : Fin H,
          (if swValid3Pred G n (z.val + s1) then (1 : ℝ) else 0) *
          (if swValid3Pred G n (z.val + s2) then (1 : ℝ) else 0))
      ≤ ∑ z : Fin H, (1 / 4 : ℝ) * (1 + χ ((z.val : ZMod p) + (s1 : ZMod p)) +
          χ ((z.val : ZMod p) + (s2 : ZMod p)) +
          χ ((z.val : ZMod p) + (s1 : ZMod p)) * χ ((z.val : ZMod p) + (s2 : ZMod p))) :=
        Finset.sum_le_sum fun z _ => hpt z
    _ = (H : ℝ) / 4 + (1 / 4 : ℝ) *
          ((∑ z : Fin H, χ ((z.val : ZMod p) + (s1 : ZMod p))) +
           (∑ z : Fin H, χ ((z.val : ZMod p) + (s2 : ZMod p))) +
           (∑ z : Fin H, χ ((z.val : ZMod p) + (s1 : ZMod p)) * χ ((z.val : ZMod p) + (s2 : ZMod p)))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
    _ ≤ (H : ℝ) / 4 + (1 / 4 : ℝ) *
          ((2 + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) +
           (2 + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) +
           (5 + 6 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)) := by
        have hle1 : ∑ z : Fin H, χ ((z.val : ZMod p) + (s1 : ZMod p)) ≤ (2 + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) :=
          (le_abs_self _).trans hc1
        have hle2 : ∑ z : Fin H, χ ((z.val : ZMod p) + (s2 : ZMod p)) ≤ (2 + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) :=
          (le_abs_self _).trans hc2
        have hle3 : ∑ z : Fin H, χ ((z.val : ZMod p) + (s1 : ZMod p)) * χ ((z.val : ZMod p) + (s2 : ZMod p)) ≤
            (5 + 6 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) := (le_abs_self _).trans hp12
        linarith
    _ = (H : ℝ) / 4 + ((9 / 4 : ℝ) + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) := by ring

/-- Exact two-sided Weil–Stepanov density of `swValid3Count` on `Fin X1 × Fin X2 × Fin X3`
whenever cofactor-1 holds (`1 + p + (2 + 3 log p) √p < 2 n`). -/
theorem swValid3Count_two_sided_weil {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {G : (swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hwin : (1 : ℝ) + (p : ℝ) + (2 + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) < 2 * (n : ℝ))
    {X1 X2 X3 : ℕ} (h1 : 0 < X1) (h2 : 0 < X2) (h3 : 0 < X3) (hVol : X1 * X2 * X3 ≤ p) :
    |(swValid3Count G n X1 X2 X3 : ℝ) - ((X1 * X2 * X3 : ℕ) : ℝ) / 2| ≤
      (1 + (3 / 2 : ℝ) * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) := by
  classical
  obtain ⟨_, hno2, hiff⟩ := weierstrass_cofactor_one_of_weil hp5 hdisc hn_prime hn3 hord hwin
  have hcard_eq : (swValid3Count G n X1 X2 X3 : ℝ) =
      ∑ z : Fin (X1 * X2 * X3),
        (1 + (quadraticChar (ZMod p) ((z.val : ZMod p) ^ 3 + a * (z.val : ZMod p) + b) : ℝ)) / 2 := by
    unfold swValid3Count
    rw [Finset.card_filter, Nat.cast_sum]
    refine Fintype.sum_equiv (split3Equiv h1 h2 h3) _ _ fun q => ?_
    have hlt : split3Nat q.1 q.2.1 q.2.2 < p := lt_of_lt_of_le (split3Nat_lt q.1 q.2.1 q.2.2) hVol
    have hval : (split3Equiv h1 h2 h3 q).val = split3Nat q.1 q.2.1 q.2.2 := rfl
    rw [hval]
    have hq_ne : (split3Nat q.1 q.2.1 q.2.2 : ZMod p) ^ 3 + a * (split3Nat q.1 q.2.1 q.2.2 : ZMod p) + b ≠ 0 :=
      hno2 _
    by_cases hv : swValid3Pred G n (split3Nat q.1 q.2.1 q.2.2)
    · rw [ite_eq_left hv]; simp only [Nat.cast_one]
      have hchi : quadraticChar (ZMod p) ((split3Nat q.1 q.2.1 q.2.2 : ZMod p) ^ 3 +
          a * (split3Nat q.1 q.2.1 q.2.2 : ZMod p) + b) = 1 := (hiff _).mp hv.2
      rw [hchi]; norm_num
    · rw [ite_eq_right hv]; simp only [Nat.cast_zero]
      have hchi_ne1 : quadraticChar (ZMod p) ((split3Nat q.1 q.2.1 q.2.2 : ZMod p) ^ 3 +
          a * (split3Nat q.1 q.2.1 q.2.2 : ZMod p) + b) ≠ 1 := fun h1 => hv ⟨hlt, (hiff _).mpr h1⟩
      rcases quadraticChar_dichotomy hq_ne with h1 | hm1
      · exact absurd h1 hchi_ne1
      · rw [hm1]; norm_num
  rw [hcard_eq]
  have hsum : (∑ z : Fin (X1 * X2 * X3),
      (1 + (quadraticChar (ZMod p) ((z.val : ZMod p) ^ 3 + a * (z.val : ZMod p) + b) : ℝ)) / 2) -
      ((X1 * X2 * X3 : ℕ) : ℝ) / 2 =
      (1 / 2 : ℝ) * ∑ z : Fin (X1 * X2 * X3),
        (quadraticChar (ZMod p) ((z.val : ZMod p) ^ 3 + a * (z.val : ZMod p) + b) : ℝ) := by
    simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div]; ring
  rw [hsum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hc := weierstrass_cubic_fin_quadChar_le hp5 hdisc (c := (0 : ZMod p)) hVol
  simp only [add_zero] at hc
  linarith

/-- **8th-Root Jensen Inequality (`avg_rpow_eighth_le`):**
`(1/|s|) ∑_{i ∈ s} a_i^{1/8} ≤ ((1/|s|) ∑_{i ∈ s} a_i)^{1/8}` for `a_i ≥ 0`. -/
theorem avg_rpow_eighth_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 8)) / (s.card : ℝ) ≤
      ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ ((1 : ℝ) / 8) := by
  have hm_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => (a i) ^ ((1 : ℝ) / 8))
  have hlhs : (∑ i ∈ s, (1 : ℝ) * (a i) ^ ((1 : ℝ) / 8)) = ∑ i ∈ s, (a i) ^ ((1 : ℝ) / 8) := by simp
  have h1s : (∑ _i ∈ s, (1 : ℝ) ^ 2) = (s.card : ℝ) := by simp
  have hsq : ∀ i ∈ s, ((a i) ^ ((1 : ℝ) / 8)) ^ 2 = (a i) ^ ((1 : ℝ) / 4) := fun i hi => by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (ha i hi)]; congr 1; norm_num
  rw [hlhs, h1s, Finset.sum_congr rfl hsq] at hcs
  have h4 := avg_rpow_quarter_le s hs a ha
  have havg_nn : 0 ≤ (∑ i ∈ s, a i) / (s.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg ha) hm_pos.le
  have hsq_le : ((∑ i ∈ s, (a i) ^ ((1 : ℝ) / 8)) / (s.card : ℝ)) ^ 2 ≤
      (((∑ i ∈ s, a i) / (s.card : ℝ)) ^ ((1 : ℝ) / 8)) ^ 2 := by
    have hpow2 : (((∑ i ∈ s, a i) / (s.card : ℝ)) ^ ((1 : ℝ) / 8)) ^ 2 =
        ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul havg_nn]; congr 1; norm_num
    rw [hpow2, div_pow]
    calc (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 8)) ^ 2 / (s.card : ℝ) ^ 2
        ≤ ((s.card : ℝ) * ∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4)) / (s.card : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hcs (sq_nonneg _)
      _ = (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4)) / (s.card : ℝ) := by field_simp [hm_pos.ne']
      _ ≤ ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ ((1 : ℝ) / 4) := h4
  exact le_of_sq_le_sq hsq_le (Real.rpow_nonneg havg_nn _)

/-- **Square-Root Jensen Inequality (`avg_sqrt_le`):**
`(1/|s|) ∑_{i ∈ s} √(a_i) ≤ √((1/|s|) ∑_{i ∈ s} a_i)` for `a_i ≥ 0`. -/
theorem avg_sqrt_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, Real.sqrt (a i)) / (s.card : ℝ) ≤
      Real.sqrt ((∑ i ∈ s, a i) / (s.card : ℝ)) := by
  have hm_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => Real.sqrt (a i))
  have hlhs : (∑ i ∈ s, (1 : ℝ) * Real.sqrt (a i)) = ∑ i ∈ s, Real.sqrt (a i) := by simp
  have h1s : (∑ _i ∈ s, (1 : ℝ) ^ 2) = (s.card : ℝ) := by simp
  have hsq : ∀ i ∈ s, (Real.sqrt (a i)) ^ 2 = a i := fun i hi => Real.sq_sqrt (ha i hi)
  rw [hlhs, h1s, Finset.sum_congr rfl hsq] at hcs
  have havg_nn : 0 ≤ (∑ i ∈ s, a i) / (s.card : ℝ) := div_nonneg (Finset.sum_nonneg ha) hm_pos.le
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt havg_nn, div_pow]
  calc (∑ i ∈ s, Real.sqrt (a i)) ^ 2 / (s.card : ℝ) ^ 2
      ≤ ((s.card : ℝ) * ∑ i ∈ s, a i) / (s.card : ℝ) ^ 2 := div_le_div_of_nonneg_right hcs (sq_nonneg _)
    _ = (∑ i ∈ s, a i) / (s.card : ℝ) := by field_simp [hm_pos.ne']

private theorem stdAddChar_norm' {n : ℕ} [NeZero n] (x : ZMod n) :
    ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  have hx : ((x.val : ℤ) : ZMod n) = x := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← hx, ZMod.stdAddChar_coe]
  have heq : (2 * ↑Real.pi * Complex.I * ((x.val : ℤ) : ℂ) / (n : ℂ)) =
      ((2 * Real.pi * (x.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private theorem stdAddChar_conj' {n : ℕ} [NeZero n] (x : ZMod n) :
    starRingEnd ℂ (ZMod.stdAddChar x : ℂ) = (ZMod.stdAddChar (-x) : ℂ) := by
  have hmul : (ZMod.stdAddChar x : ℂ) * (ZMod.stdAddChar (-x) : ℂ) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hnorm : (ZMod.stdAddChar x : ℂ) * starRingEnd ℂ (ZMod.stdAddChar x : ℂ) = 1 := by
    rw [Complex.mul_conj', stdAddChar_norm', Complex.ofReal_one, one_pow]
  have hne : (ZMod.stdAddChar x : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hnorm.trans hmul.symm)

private theorem parseval_sum_stdAddChar_norm_sq {ι : Type*} [DecidableEq ι] {n : ℕ} [NeZero n]
    (S : Finset ι) (f : ι → ZMod n) :
    (∑ γ : ZMod n, ‖∑ x ∈ S, (ZMod.stdAddChar (γ * f x) : ℂ)‖ ^ 2) =
      (n : ℝ) * ∑ x ∈ S, ((S.filter fun y => f y = f x).card : ℝ) := by
  have hC : ((∑ γ : ZMod n, ‖∑ x ∈ S, (ZMod.stdAddChar (γ * f x) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      (((n : ℝ) * ∑ x ∈ S, ((S.filter fun y => f y = f x).card : ℝ) : ℝ) : ℂ) := by
    push_cast
    have hnsq : ∀ γ : ZMod n,
        ((‖∑ x ∈ S, (ZMod.stdAddChar (γ * f x) : ℂ)‖ : ℂ) ^ 2) =
        ∑ x ∈ S, ∑ y ∈ S, (ZMod.stdAddChar (γ * (f y - f x)) : ℂ) := fun γ => by
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [stdAddChar_conj', ← AddChar.map_add_eq_mul]; congr 1; ring
    simp_rw [hnsq]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ y ∈ S,
        (∑ γ : ZMod n, (ZMod.stdAddChar (γ * (f y - f x)) : ℂ)) =
        if f y = f x then (n : ℂ) else 0 := fun y _ => by
      rw [sum_stdAddChar_mul_right]
      by_cases h : f y = f x
      · rw [h, sub_self]; simp
      · have hne : f y - f x ≠ 0 := sub_ne_zero.mpr h
        simp [h, hne]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact Complex.ofReal_injective hC

private theorem sw_char3_piece3_w_diag {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {G : (swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {X1 X2 X3 : ℕ} (h1 : 0 < X1) (h2 : 0 < X2) (h3 : 0 < X3) (hVol : X1 * X2 * X3 ≤ p)
    [DecidablePred (swValid3Pred G n)] :
    (∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
      if v0 ≠ v1 ∧ w0 = w1 then
        (X1 : ℝ) * ∑ u : Fin X1,
          (if swValid3Pred G n (split3Nat u v0 w0) then (1 : ℝ) else 0) *
          (if swValid3Pred G n (split3Nat u v1 w0) then (1 : ℝ) else 0)
      else 0) ≤
      (X1 : ℝ) * (X3 : ℝ) *
        ((X1 : ℝ) * (X2 : ℝ) ^ 2 / 4 + 2 * (X2 : ℝ) * (((9 / 4 : ℝ) + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ))) := by
  have hX1_pos : (0 : ℝ) < X1 := Nat.cast_pos.mpr h1
  set E_weil : ℝ := ((9 / 4 : ℝ) + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)
  have hE_nn : 0 ≤ E_weil := by
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    positivity
  let ind1 : Fin X1 → Fin X2 → Fin X3 → ℝ :=
    fun u v w => if swValid3Pred G n (split3Nat u v w) then 1 else 0
  let ind1Nat : ℕ → ℕ → ℕ → ℝ :=
    fun u v w => if swValid3Pred G n (u + X1 * v + X1 * X2 * w) then 1 else 0
  change (∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
      if v0 ≠ v1 ∧ w0 = w1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0) ≤
      (X1 : ℝ) * (X3 : ℝ) * ((X1 : ℝ) * (X2 : ℝ) ^ 2 / 4 + 2 * (X2 : ℝ) * E_weil)
  have hrew_w : (∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
      if v0 ≠ v1 ∧ w0 = w1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0) =
      (X1 : ℝ) * ∑ w0 : Fin X3, ∑ v0 : Fin X2, ∑ v1 : Fin X2,
        if v0 ≠ v1 then ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0 := by
    have h1a : (∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
        if v0 ≠ v1 ∧ w0 = w1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0) =
        ∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3,
          if v0 ≠ v1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0 := by
      refine Finset.sum_congr rfl fun v0 _ => Finset.sum_congr rfl fun v1 _ =>
        Finset.sum_congr rfl fun w0 _ => ?_
      rw [Finset.sum_eq_single w0]
      · simp
      · intro w1 _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ w0) h
    rw [h1a]
    calc (∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3,
            if v0 ≠ v1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0)
        = ∑ v0 : Fin X2, ∑ w0 : Fin X3, ∑ v1 : Fin X2,
            if v0 ≠ v1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ w0 : Fin X3, ∑ v0 : Fin X2, ∑ v1 : Fin X2,
            if v0 ≠ v1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0 := Finset.sum_comm
      _ = (X1 : ℝ) * ∑ w0 : Fin X3, ∑ v0 : Fin X2, ∑ v1 : Fin X2,
            if v0 ≠ v1 then ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w0 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v0 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v1 _ => ?_
          split_ifs <;> ring
  rw [hrew_w]
  have hfix_w0 : ∀ w0 : Fin X3,
      (∑ v0 : Fin X2, ∑ v1 : Fin X2,
        if v0 ≠ v1 then ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0) ≤
      (X1 : ℝ) * (X2 : ℝ) ^ 2 / 4 + 2 * (X2 : ℝ) * E_weil := fun w0 => by
    have hsym : (∑ v0 : Fin X2, ∑ v1 : Fin X2,
        if v0 ≠ v1 then ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0) =
        2 * ∑ v0 : Fin X2, ∑ v1 : Fin X2,
          if v0.val < v1.val then ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0 := by
      have hsplit_lt : ∀ v0 v1 : Fin X2,
          (if v0 ≠ v1 then ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0) =
          (if v0.val < v1.val then ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0) +
          (if v1.val < v0.val then ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0) := fun v0 v1 => by
        rcases lt_trichotomy v0.val v1.val with h | h | h
        · have hne : v0 ≠ v1 := fun heq => by omega
          have hnot : ¬ v1.val < v0.val := by omega
          simp [hne, h, hnot]
        · have heq : v0 = v1 := Fin.ext h
          simp [heq]
        · have hne : v0 ≠ v1 := fun heq => by omega
          have hnot : ¬ v0.val < v1.val := by omega
          simp [hne, h, hnot]
      simp_rw [hsplit_lt, Finset.sum_add_distrib]
      have hswap_v : (∑ v0 : Fin X2, ∑ v1 : Fin X2,
          if v1.val < v0.val then ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0) =
          ∑ v0 : Fin X2, ∑ v1 : Fin X2,
            if v0.val < v1.val then ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun v0 _ => ?_
        split_ifs
        · refine Finset.sum_congr rfl fun u _ => mul_comm _ _
        · rfl
      rw [hswap_v]; ring
    rw [hsym]
    have hreidx : (∑ v0 : Fin X2, ∑ v1 : Fin X2,
        if v0.val < v1.val then ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0) =
        ∑ δ ∈ Finset.Ico 1 X2,
          ∑ z : Fin (X1 * (X2 - δ)),
            (if swValid3Pred G n (z.val + X1 * X2 * w0.val) then (1 : ℝ) else 0) *
            (if swValid3Pred G n (z.val + (X1 * X2 * w0.val + X1 * δ)) then (1 : ℝ) else 0) := by
      have hstep1 : (∑ v0 : Fin X2, ∑ v1 : Fin X2,
          if v0.val < v1.val then ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0) =
          ∑ δ ∈ Finset.Ico 1 X2, ∑ v0 : Fin (X2 - δ),
            ∑ u : Fin X1, ind1Nat u.val v0.val w0.val * ind1Nat u.val (v0.val + δ) w0.val := by
        rw [← Finset.sum_product', ← Finset.sum_filter]
        let S_lt := (Finset.univ : Finset (Fin X2 × Fin X2)).filter fun p => p.1.val < p.2.val
        change (∑ p ∈ S_lt, ∑ u : Fin X1, ind1 u p.1 w0 * ind1 u p.2 w0) = _
        have hsig : (∑ δ ∈ Finset.Ico 1 X2, ∑ v0 : Fin (X2 - δ),
            ∑ u : Fin X1, ind1Nat u.val v0.val w0.val * ind1Nat u.val (v0.val + δ) w0.val) =
            ∑ q ∈ (Finset.Ico 1 X2).sigma (fun δ => (Finset.univ : Finset (Fin (X2 - δ)))),
              ∑ u : Fin X1, ind1Nat u.val q.2.val w0.val * ind1Nat u.val (q.2.val + q.1) w0.val :=
          (Finset.sum_sigma (Finset.Ico 1 X2) (fun δ => (Finset.univ : Finset (Fin (X2 - δ))))
            (fun q => ∑ u : Fin X1, ind1Nat u.val q.2.val w0.val * ind1Nat u.val (q.2.val + q.1) w0.val)).symm
        rw [hsig]
        symm
        refine Finset.sum_bij (fun (q : Σ δ : ℕ, Fin (X2 - δ)) hq =>
            have hδ : 1 ≤ q.1 ∧ q.1 < X2 := Finset.mem_Ico.mp (Finset.mem_sigma.mp hq).1
            (⟨q.2.val, by omega⟩, ⟨q.2.val + q.1, by omega⟩)) ?_ ?_ ?_ ?_
        · intro q hq
          have hδ := Finset.mem_Ico.mp (Finset.mem_sigma.mp hq).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · intro q₁ _ q₂ _ heq
          have h1e := congrArg (fun p : Fin X2 × Fin X2 => p.1.val) heq
          have h2e := congrArg (fun p : Fin X2 × Fin X2 => p.2.val) heq
          dsimp only at h1e h2e
          have hd : q₁.1 = q₂.1 := by omega
          cases q₁; cases q₂; dsimp only at hd h1e; subst hd
          congr; exact Fin.ext h1e
        · intro p hp
          have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
          have h1lt : p.1.val < X2 := p.1.isLt
          have h2lt : p.2.val < X2 := p.2.isLt
          let q0 : Σ δ : ℕ, Fin (X2 - δ) := ⟨p.2.val - p.1.val, ⟨p.1.val, by omega⟩⟩
          have hq0 : q0 ∈ (Finset.Ico 1 X2).sigma (fun δ => (Finset.univ : Finset (Fin (X2 - δ)))) :=
            Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp only [q0]; omega, by dsimp only [q0]; omega⟩, Finset.mem_univ _⟩
          refine ⟨q0, hq0, ?_⟩
          exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only [q0]; omega))
        · intro q _; rfl
      rw [hstep1]
      refine Finset.sum_congr rfl fun δ hδ => ?_
      have hδ_lt : 1 ≤ δ ∧ δ < X2 := Finset.mem_Ico.mp hδ
      have hX2d : 0 < X2 - δ := by omega
      rw [Finset.sum_comm]
      rw [show (∑ u : Fin X1, ∑ v0 : Fin (X2 - δ),
            ind1Nat u.val v0.val w0.val * ind1Nat u.val (v0.val + δ) w0.val) =
          ∑ p : Fin X1 × Fin (X2 - δ),
            ind1Nat p.1.val p.2.val w0.val * ind1Nat p.1.val (p.2.val + δ) w0.val from
        (Fintype.sum_prod_type (fun p : Fin X1 × Fin (X2 - δ) =>
          ind1Nat p.1.val p.2.val w0.val * ind1Nat p.1.val (p.2.val + δ) w0.val)).symm]
      refine Fintype.sum_equiv (split2Equiv h1 hX2d) _ _ fun ⟨u, v0⟩ => ?_
      have h1e : u.val + X1 * v0.val + X1 * X2 * w0.val =
          (split2Equiv h1 hX2d (u, v0)).val + X1 * X2 * w0.val := rfl
      have h2e : u.val + X1 * (v0.val + δ) + X1 * X2 * w0.val =
          (split2Equiv h1 hX2d (u, v0)).val + (X1 * X2 * w0.val + X1 * δ) := by
        simp only [split2Equiv, Equiv.coe_fn_mk]; ring
      simp only [ind1Nat, h1e, h2e]
    rw [hreidx]
    have hterm_δ : ∀ δ ∈ Finset.Ico 1 X2,
        (∑ z : Fin (X1 * (X2 - δ)),
          (if swValid3Pred G n (z.val + X1 * X2 * w0.val) then (1 : ℝ) else 0) *
          (if swValid3Pred G n (z.val + (X1 * X2 * w0.val + X1 * δ)) then (1 : ℝ) else 0)) ≤
        ((X1 * (X2 - δ) : ℕ) : ℝ) / 4 + E_weil := fun δ hδ => by
      have hδi := Finset.mem_Ico.mp hδ
      have hH : X1 * (X2 - δ) ≤ p := le_trans
        (Nat.mul_le_mul_left X1 (Nat.sub_le X2 δ))
        (le_trans (Nat.le_mul_of_pos_right _ h3) hVol)
      have hne_s : ((X1 * X2 * w0.val : ℕ) : ZMod p) ≠ ((X1 * X2 * w0.val + X1 * δ : ℕ) : ZMod p) := by
        intro heq
        have h0 : ((X1 * δ : ℕ) : ZMod p) = 0 := by
          push_cast at heq ⊢; linear_combination -heq
        have hlt : X1 * δ < p := lt_of_lt_of_le
          (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hδi.2 h1) (Nat.le_mul_of_pos_right _ h3)) hVol
        have hval := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
        have : 0 < X1 * δ := Nat.mul_pos h1 (by omega)
        omega
      exact swValid3Pred_pair_sum_le hp5 hdisc hn_prime hn3 hord hH hne_s
    have hsum_tri : (∑ δ ∈ Finset.Ico 1 X2, ((X2 - δ : ℕ) : ℝ)) ≤ (X2 : ℝ) ^ 2 / 2 := by
      have hnat : 2 * ∑ δ ∈ Finset.Ico 1 X2, (X2 - δ) = X2 * (X2 - 1) := by
        have hbij' : (∑ δ ∈ Finset.Ico 1 X2, (X2 - δ)) = ∑ k ∈ Finset.Ico 1 X2, k := by
          refine Finset.sum_bij (fun δ _ => X2 - δ) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro δ hδ; rw [Finset.mem_Ico] at hδ ⊢; omega
          · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
          · intro k hk; rw [Finset.mem_Ico] at hk
            exact ⟨X2 - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        rw [hbij']
        have h0 : ∑ k ∈ Finset.Ico 1 X2, k = ∑ k ∈ Finset.range X2, k := by
          have hr : Finset.range X2 = insert 0 (Finset.Ico 1 X2) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hr, Finset.sum_insert (by simp), zero_add]
        rw [h0, mul_comm, Finset.sum_range_id_mul_two]
      have hR : 2 * ∑ δ ∈ Finset.Ico 1 X2, ((X2 - δ : ℕ) : ℝ) = ((X2 * (X2 - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hle : ((X2 * (X2 - 1) : ℕ) : ℝ) ≤ (X2 : ℝ) ^ 2 := by
        have : X2 * (X2 - 1) ≤ X2 * X2 := Nat.mul_le_mul_left X2 (Nat.sub_le X2 1)
        rw [sq]; exact_mod_cast this
      linarith
    have hcard_Ico : ((Finset.Ico 1 X2).card : ℝ) ≤ (X2 : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le X2 1
    calc 2 * ∑ δ ∈ Finset.Ico 1 X2,
            ∑ z : Fin (X1 * (X2 - δ)),
              (if swValid3Pred G n (z.val + X1 * X2 * w0.val) then (1 : ℝ) else 0) *
              (if swValid3Pred G n (z.val + (X1 * X2 * w0.val + X1 * δ)) then (1 : ℝ) else 0)
        ≤ 2 * ∑ δ ∈ Finset.Ico 1 X2, (((X1 * (X2 - δ) : ℕ) : ℝ) / 4 + E_weil) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_δ) zero_le_two
      _ = (X1 : ℝ) / 2 * (∑ δ ∈ Finset.Ico 1 X2, ((X2 - δ : ℕ) : ℝ)) +
          2 * ((Finset.Ico 1 X2).card : ℝ) * E_weil := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          simp_rw [Nat.cast_mul, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]; ring
      _ ≤ (X1 : ℝ) / 2 * ((X2 : ℝ) ^ 2 / 2) + 2 * (X2 : ℝ) * E_weil := by
          gcongr
      _ = (X1 : ℝ) * (X2 : ℝ) ^ 2 / 4 + 2 * (X2 : ℝ) * E_weil := by ring
  calc (X1 : ℝ) * ∑ w0 : Fin X3, ∑ v0 : Fin X2, ∑ v1 : Fin X2,
          (if v0 ≠ v1 then ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0)
      ≤ (X1 : ℝ) * ∑ _w0 : Fin X3, ((X1 : ℝ) * (X2 : ℝ) ^ 2 / 4 + 2 * (X2 : ℝ) * E_weil) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w0 _ => hfix_w0 w0) hX1_pos.le
    _ = (X1 : ℝ) * (X3 : ℝ) * ((X1 : ℝ) * (X2 : ℝ) ^ 2 / 4 + 2 * (X2 : ℝ) * E_weil) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Master 3-Way Parseval Identity & Weil-Density-Sharpened `E_{γ ≠ 0}[‖T_γ‖_{□³}⁸]` Theorem:**
Combines our exact degree-32 8-point fiber bound `sw_eight_point_fiber_le_32` with
`weierstrass_pair_fin_quadChar_le` on the contiguous blocks `Fin (X1 * X2)` and `Fin (X1 * (X2 - δ))`
to prove the sharp Row-D density bound (`1/(4 X2) + 1/(4 X3) + (n/(n-1)) · 8/X1 + 1/(2 X2 X3) + E_weil`)
for EVERY short Weierstrass curve `y² = x³ + a x + b` (`p ≥ 5`, `4 a³ + 27 b² ≠ 0`)! -/
theorem sw_char3_box3_parseval_avg_le {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {G : (swAffCurve p a b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    {X1 X2 X3 : ℕ} (h1 : 0 < X1) (h2 : 0 < X2) (h3 : 0 < X3) (hVol : X1 * X2 * X3 ≤ p) :
    letI : NeZero n := ⟨Nat.Prime.ne_zero (Fact.out : Nat.Prime n)⟩
    let E_weil : ℝ := ((9 / 4 : ℝ) + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)
    ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ γ ∈ Finset.univ.erase (0 : ZMod n),
        box3NormPow8 (swChar3Tensor (n := n) G X1 X2 X3 γ) ≤
      (1 : ℝ) / (4 * (X2 : ℝ)) + (1 : ℝ) / (4 * (X3 : ℝ)) +
      ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ((8 : ℝ) / (X1 : ℝ)) +
      (1 : ℝ) / (2 * (X2 : ℝ) * (X3 : ℝ)) +
      E_weil * (1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) + 2 / ((X1 : ℝ) * (X2 : ℝ) * (X3 : ℝ)) +
        ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (32 / ((X1 : ℝ) ^ 2 * (X2 : ℝ))) +
        1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2 * (X3 : ℝ) ^ 2)) := by
  classical
  have hn_prime : Nat.Prime n := Fact.out
  have : NeZero n := ⟨hn_prime.ne_zero⟩
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX1_pos : (0 : ℝ) < X1 := Nat.cast_pos.mpr h1
  have hX2_pos : (0 : ℝ) < X2 := Nat.cast_pos.mpr h2
  have hX3_pos : (0 : ℝ) < X3 := Nat.cast_pos.mpr h3
  set E_weil : ℝ := ((9 / 4 : ℝ) + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)
  have hE_nn : 0 ≤ E_weil := by
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    positivity
  -- Helper notation for 4-corner validity indicator and phase difference `D`.
  let valid1 : Fin X1 → Fin X2 → Fin X3 → Prop := fun u v w => swValid3Pred G n (split3Nat u v w)
  let ind1 : Fin X1 → Fin X2 → Fin X3 → ℝ := fun u v w => if valid1 u v w then 1 else 0
  let valid4 : Fin X1 → Fin X2 → Fin X2 → Fin X3 → Fin X3 → Prop :=
    fun u v0 v1 w0 w1 => valid1 u v0 w0 ∧ valid1 u v1 w0 ∧ valid1 u v0 w1 ∧ valid1 u v1 w1
  let d4 : Fin X1 → Fin X2 → Fin X2 → Fin X3 → Fin X3 → ZMod n :=
    fun u v0 v1 w0 w1 =>
      swEvenYDlog (n := n) G (split3Nat u v0 w0) - swEvenYDlog (n := n) G (split3Nat u v1 w0) -
      swEvenYDlog (n := n) G (split3Nat u v0 w1) + swEvenYDlog (n := n) G (split3Nat u v1 w1)
  -- Step 1: Simplify the inner `u`-sum of `swChar3Tensor` for fixed `(γ, v0, v1, w0, w1)`.
  have hinner_eq : ∀ (γ : ZMod n) (v0 v1 : Fin X2) (w0 w1 : Fin X3),
      (∑ u : Fin X1,
        swChar3Tensor (n := n) G X1 X2 X3 γ u v0 w0 *
        starRingEnd ℂ (swChar3Tensor (n := n) G X1 X2 X3 γ u v1 w0) *
        starRingEnd ℂ (swChar3Tensor (n := n) G X1 X2 X3 γ u v0 w1) *
        swChar3Tensor (n := n) G X1 X2 X3 γ u v1 w1) =
      ∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (ZMod.stdAddChar (γ * d4 u v0 v1 w0 w1) : ℂ) else 0 := by
    intro γ v0 v1 w0 w1
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [swChar3Tensor, valid4, valid1, d4]
    by_cases h00 : swValid3Pred G n (split3Nat u v0 w0) <;>
    by_cases h10 : swValid3Pred G n (split3Nat u v1 w0) <;>
    by_cases h01 : swValid3Pred G n (split3Nat u v0 w1) <;>
    by_cases h11 : swValid3Pred G n (split3Nat u v1 w1) <;>
    simp only [h00, h10, h01, h11, ↓reduceIte, map_zero, mul_zero, zero_mul, and_self, and_false, false_and]
    rw [stdAddChar_conj', stdAddChar_conj', ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1; ring
  -- Step 2: Pull `∑_{γ ≠ 0}` INSIDE `∑_{v0, v1, w0, w1}`!
  have hswap :
      ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ γ ∈ Finset.univ.erase (0 : ZMod n),
        box3NormPow8 (swChar3Tensor (n := n) G X1 X2 X3 γ) =
      ((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ * ∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
        (((n - 1 : ℕ) : ℝ)⁻¹ * ∑ γ ∈ Finset.univ.erase (0 : ZMod n),
          ‖∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (ZMod.stdAddChar (γ * d4 u v0 v1 w0 w1) : ℂ) else 0‖ ^ 2) := by
    unfold box3NormPow8
    simp_rw [hinner_eq]
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v0 _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v1 _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w0 _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hswap]
  -- Step 3: Pointwise Parseval bound for fixed `(v0, v1, w0, w1)`:
  have hparseval_nondiag : ∀ {v0 v1 : Fin X2} {w0 w1 : Fin X3}, v0 ≠ v1 → w0 ≠ w1 →
      ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ γ ∈ Finset.univ.erase (0 : ZMod n),
        ‖∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (ZMod.stdAddChar (γ * d4 u v0 v1 w0 w1) : ℂ) else 0‖ ^ 2 ≤
      ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * 32 * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 := by
    intro v0 v1 w0 w1 hv hw
    set S : Finset (Fin X1) := Finset.univ.filter fun u => valid4 u v0 v1 w0 w1
    have hS_sum : ∀ γ : ZMod n,
        (∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (ZMod.stdAddChar (γ * d4 u v0 v1 w0 w1) : ℂ) else 0) =
        ∑ u ∈ S, (ZMod.stdAddChar (γ * d4 u v0 v1 w0 w1) : ℂ) := fun γ => by
      rw [← Finset.sum_filter]
    simp_rw [hS_sum]
    have hadd0 : (∑ γ ∈ Finset.univ.erase (0 : ZMod n), ‖∑ u ∈ S, (ZMod.stdAddChar (γ * d4 u v0 v1 w0 w1) : ℂ)‖ ^ 2) ≤
        ∑ γ : ZMod n, ‖∑ u ∈ S, (ZMod.stdAddChar (γ * d4 u v0 v1 w0 w1) : ℂ)‖ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod n))]
      linarith [sq_nonneg ‖∑ u ∈ S, (ZMod.stdAddChar ((0 : ZMod n) * d4 u v0 v1 w0 w1) : ℂ)‖]
    have hfull_eq := parseval_sum_stdAddChar_norm_sq S (fun u => d4 u v0 v1 w0 w1)
    obtain ⟨hh1, hh2, hne, hsum⟩ := split3_shifts_distinct h1 hVol hv hw
    set h1_z : ZMod p := (X1 : ZMod p) * ((v1.val : ZMod p) - (v0.val : ZMod p))
    set h2_z : ZMod p := (X1 : ZMod p) * (X2 : ZMod p) * ((w1.val : ZMod p) - (w0.val : ZMod p))
    have hfib : ∀ Δ : ZMod n, (S.filter fun u' => d4 u' v0 v1 w0 w1 = Δ).card ≤ 32 := fun Δ => by
      let φ : Fin X1 → ZMod p := fun u' => ((split3Nat u' v0 w0 : ℕ) : ZMod p)
      have hinj : Set.InjOn φ (S.filter fun u' => d4 u' v0 v1 w0 w1 = Δ) := by
        intro u1 _ u2 _ heq
        have hlt1 : split3Nat u1 v0 w0 < p := lt_of_lt_of_le (split3Nat_lt u1 v0 w0) hVol
        have hlt2 : split3Nat u2 v0 w0 < p := lt_of_lt_of_le (split3Nat_lt u2 v0 w0) hVol
        have hval := congrArg ZMod.val heq
        dsimp only [φ] at hval
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
        exact Fin.ext (by unfold split3Nat at hval; omega)
      have himg : (S.filter fun u' => d4 u' v0 v1 w0 w1 = Δ).image φ ⊆
          swEightPointEvenYFiber (n := n) G h1_z h2_z Δ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u', hu', rfl⟩
        rcases Finset.mem_filter.mp hu' with ⟨huS, hdΔ⟩
        rcases (Finset.mem_filter.mp huS).2 with ⟨⟨hlt0, k0, hk0, hev0, hx0⟩, ⟨hlt1, k1, hk1, hev1, hx1⟩,
          ⟨hlt2, k2, hk2, hev2, hx2⟩, ⟨hlt3, k3, hk3, hev3, hx3⟩⟩
        have hk0i := Finset.mem_Icc.mp hk0; have hk1i := Finset.mem_Icc.mp hk1
        have hk2i := Finset.mem_Icc.mp hk2; have hk3i := Finset.mem_Icc.mp hk3
        simp only [swEightPointEvenYFiber, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨k0, hk0, k1, hk1, k2, hk2, k3, hk3, hev0, hev1, hev2, hev3, hx0, ?_, ?_, ?_, ?_⟩
        · rw [hx1]; dsimp only [φ, h1_z, split3Nat]; push_cast; ring
        · rw [hx2]; dsimp only [φ, h2_z, split3Nat]; push_cast; ring
        · rw [hx3]; dsimp only [φ, h1_z, h2_z, split3Nat]; push_cast; ring
        · rw [← hdΔ]; dsimp only [d4]
          rw [swEvenYDlog_spec hp5 hn_prime hn3 hord hlt0 hk0i.1 (by omega) hev0 hx0,
            swEvenYDlog_spec hp5 hn_prime hn3 hord hlt1 hk1i.1 (by omega) hev1 hx1,
            swEvenYDlog_spec hp5 hn_prime hn3 hord hlt2 hk2i.1 (by omega) hev2 hx2,
            swEvenYDlog_spec hp5 hn_prime hn3 hord hlt3 hk3i.1 (by omega) hev3 hx3]
      calc (S.filter fun u' => d4 u' v0 v1 w0 w1 = Δ).card
          = ((S.filter fun u' => d4 u' v0 v1 w0 w1 = Δ).image φ).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (swEightPointEvenYFiber (n := n) G h1_z h2_z Δ).card := Finset.card_le_card himg
        _ ≤ if Δ = 0 then 8 else 32 := sw_eight_point_fiber_le_32 hp5 hn3 hord hh1 hh2 hne hsum Δ
        _ ≤ 32 := by split_ifs <;> omega
    have hS_le : (S.card : ℝ) ≤ ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 := by
      have hsub : S ⊆ Finset.univ.filter fun u : Fin X1 => valid1 u v0 w0 ∧ valid1 u v0 w1 := by
        intro u hu; rw [Finset.mem_filter] at hu ⊢; exact ⟨Finset.mem_univ _, hu.2.1, hu.2.2.2.1⟩
      have hcard_pair : ((Finset.univ.filter fun u : Fin X1 => valid1 u v0 w0 ∧ valid1 u v0 w1).card : ℝ) =
          ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [ind1]
        by_cases ha : valid1 u v0 w0 <;> by_cases hb : valid1 u v0 w1 <;> simp [ha, hb]
      rw [← hcard_pair]
      exact_mod_cast Finset.card_le_card hsub
    calc ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ γ ∈ Finset.univ.erase (0 : ZMod n),
            ‖∑ u ∈ S, (ZMod.stdAddChar (γ * d4 u v0 v1 w0 w1) : ℂ)‖ ^ 2
        ≤ ((n - 1 : ℕ) : ℝ)⁻¹ * ((n : ℝ) * ∑ u ∈ S, ((S.filter fun u' => d4 u' v0 v1 w0 w1 = d4 u v0 v1 w0 w1).card : ℝ)) := by
          rw [← hfull_eq]; exact mul_le_mul_of_nonneg_left hadd0 (inv_nonneg.mpr hn1_pos.le)
      _ ≤ ((n - 1 : ℕ) : ℝ)⁻¹ * ((n : ℝ) * ∑ _u ∈ S, (32 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u _ => by exact_mod_cast hfib (d4 u v0 v1 w0 w1)) (Nat.cast_nonneg n))
            (inv_nonneg.mpr hn1_pos.le)
      _ = ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * 32 * (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * 32 * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 :=
          mul_le_mul_of_nonneg_left hS_le (by positivity)
  -- Step 4: Trivial diagonal bound (`‖∑_{u} 1_{valid4} χ‖² ≤ X1 · ∑_u 1_{valid4}`)!
  have hdiag_triv : ∀ (v0 v1 : Fin X2) (w0 w1 : Fin X3),
      ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ γ ∈ Finset.univ.erase (0 : ZMod n),
        ‖∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (ZMod.stdAddChar (γ * d4 u v0 v1 w0 w1) : ℂ) else 0‖ ^ 2 ≤
      (X1 : ℝ) * ∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (1 : ℝ) else 0 := by
    intro v0 v1 w0 w1
    have hpt : ∀ γ : ZMod n,
        ‖∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (ZMod.stdAddChar (γ * d4 u v0 v1 w0 w1) : ℂ) else 0‖ ^ 2 ≤
        (X1 : ℝ) * ∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (1 : ℝ) else 0 := fun γ => by
      have h1a : ‖∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (ZMod.stdAddChar (γ * d4 u v0 v1 w0 w1) : ℂ) else 0‖ ≤
          ∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (1 : ℝ) else 0 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        split_ifs
        · exact (stdAddChar_norm' _).le
        · simp
      have h2a : (∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (1 : ℝ) else 0) ≤ (X1 : ℝ) := by
        calc _ ≤ ∑ _u : Fin X1, (1 : ℝ) := Finset.sum_le_sum fun u _ => by split_ifs <;> norm_num
          _ = (X1 : ℝ) := by simp
      have hnn : 0 ≤ ∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun u _ => by split_ifs <;> norm_num
      calc _ ≤ (∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (1 : ℝ) else 0) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1a 2
        _ = (∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (1 : ℝ) else 0) *
            (∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (1 : ℝ) else 0) := sq _
        _ ≤ (X1 : ℝ) * ∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (1 : ℝ) else 0 :=
            mul_le_mul_of_nonneg_right h2a hnn
    have hcard_er : ((Finset.univ.erase (0 : ZMod n)).card : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    calc ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ γ ∈ Finset.univ.erase (0 : ZMod n),
            ‖∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (ZMod.stdAddChar (γ * d4 u v0 v1 w0 w1) : ℂ) else 0‖ ^ 2
        ≤ ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ _γ ∈ Finset.univ.erase (0 : ZMod n),
            ((X1 : ℝ) * ∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ _ => hpt γ) (inv_nonneg.mpr hn1_pos.le)
      _ = (X1 : ℝ) * ∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (1 : ℝ) else 0 := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_er]; field_simp [hn1_pos.ne']
  -- Step 5: Assemble the 4 disjoint cases of `(v0, v1, w0, w1)`!
  let U : Fin X2 → Fin X2 → Fin X3 → Fin X3 → ℝ := fun v0 v1 w0 w1 =>
    if v0 = v1 ∧ w0 = w1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0
    else if v0 = v1 ∧ w0 ≠ w1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1
    else if v0 ≠ v1 ∧ w0 = w1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0
    else ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * 32 * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1
  have hterm_le : ∀ v0 v1 w0 w1,
      ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ γ ∈ Finset.univ.erase (0 : ZMod n),
        ‖∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (ZMod.stdAddChar (γ * d4 u v0 v1 w0 w1) : ℂ) else 0‖ ^ 2 ≤
      U v0 v1 w0 w1 := fun v0 v1 w0 w1 => by
    dsimp only [U]
    by_cases hv : v0 = v1 <;> by_cases hw : w0 = w1
    · subst hv; subst hw
      simp only [and_self, ↓reduceIte]
      refine (hdiag_triv v0 v0 w0 w0).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) hX1_pos.le)
      dsimp only [valid4, ind1]
      by_cases h00 : valid1 u v0 w0 <;> simp [h00]
    · subst hv
      simp only [hw, and_false, ↓reduceIte, true_and]
      rw [ite_eq_left hw]
      refine (hdiag_triv v0 v0 w0 w1).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) hX1_pos.le)
      dsimp only [valid4, ind1]
      by_cases h00 : valid1 u v0 w0 <;> by_cases h01 : valid1 u v0 w1 <;> simp [h00, h01]
    · subst hw
      simp only [hv, false_and, ↓reduceIte, and_true]
      rw [ite_eq_left hv]
      refine (hdiag_triv v0 v1 w0 w0).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) hX1_pos.le)
      dsimp only [valid4, ind1]
      by_cases h00 : valid1 u v0 w0 <;> by_cases h10 : valid1 u v1 w0 <;> simp [h00, h10]
    · simp only [hv, hw, and_self, and_false, false_and, ↓reduceIte]
      exact hparseval_nondiag hv hw
  have hU_split : ∀ v0 v1 w0 w1, U v0 v1 w0 w1 =
      (if v0 = v1 ∧ w0 = w1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 else 0) +
      (if v0 = v1 ∧ w0 ≠ w1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 else 0) +
      (if v0 ≠ v1 ∧ w0 = w1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0) +
      (if v0 ≠ v1 ∧ w0 ≠ w1 then ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * 32 * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 else 0) := by
    intro v0 v1 w0 w1; dsimp only [U]
    by_cases hv : v0 = v1 <;> by_cases hw : w0 = w1 <;> simp [hv, hw]
  -- Piece 1 (`v0 = v1, w0 = w1`):
  have hP1 : (∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
      if v0 = v1 ∧ w0 = w1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 else 0) ≤
      (X1 : ℝ) * ((X1 * X2 * X3 : ℝ) / 2 + E_weil) := by
    have hrew : (∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
        if v0 = v1 ∧ w0 = w1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 else 0) =
        (X1 : ℝ) * ∑ z : Fin (X1 * X2 * X3), (if swValid3Pred G n z.val then (1 : ℝ) else 0) := by
      have h1a : (∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
          if v0 = v1 ∧ w0 = w1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 else 0) =
          (X1 : ℝ) * ∑ v0 : Fin X2, ∑ w0 : Fin X3, ∑ u : Fin X1, ind1 u v0 w0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v0 _ => ?_
        rw [Finset.sum_eq_single v0]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w0 _ => ?_
          rw [Finset.sum_eq_single w0]
          · simp
          · intro w1 _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ w0) h
        · intro v1 _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ v0) h
      rw [h1a]; congr 1
      have hprod : (∑ v0 : Fin X2, ∑ w0 : Fin X3, ∑ u : Fin X1, ind1 u v0 w0) =
          ∑ q : Fin X1 × Fin X2 × Fin X3, ind1 q.1 q.2.1 q.2.2 := by
        calc (∑ v0 : Fin X2, ∑ w0 : Fin X3, ∑ u : Fin X1, ind1 u v0 w0)
            = ∑ v0 : Fin X2, ∑ u : Fin X1, ∑ w0 : Fin X3, ind1 u v0 w0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ u : Fin X1, ∑ v0 : Fin X2, ∑ w0 : Fin X3, ind1 u v0 w0 := Finset.sum_comm
          _ = ∑ q : Fin X1 × Fin X2 × Fin X3, ind1 q.1 q.2.1 q.2.2 := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun _ _ => by rw [Fintype.sum_prod_type]
      rw [hprod]
      exact Fintype.sum_equiv (split3Equiv h1 h2 h3) _ _ fun _ => rfl
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ hX1_pos.le
    have hc := weierstrass_cubic_fin_quadChar_le hp5 hdisc (c := (0 : ZMod p)) hVol
    simp only [add_zero] at hc
    calc (∑ z : Fin (X1 * X2 * X3), if swValid3Pred G n z.val then (1 : ℝ) else 0)
        ≤ ∑ z : Fin (X1 * X2 * X3),
            (1 + (quadraticChar (ZMod p) ((z.val : ZMod p) ^ 3 + a * (z.val : ZMod p) + b) : ℝ)) / 2 :=
          Finset.sum_le_sum fun z _ => swValid3Pred_ind_le_quadChar hp5 hn_prime hn3 hord z.val
      _ = ((X1 * X2 * X3 : ℕ) : ℝ) / 2 + (1 / 2 : ℝ) * ∑ z : Fin (X1 * X2 * X3),
            (quadraticChar (ZMod p) ((z.val : ZMod p) ^ 3 + a * (z.val : ZMod p) + b) : ℝ) := by
          simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.sum_div]; ring
      _ ≤ (X1 * X2 * X3 : ℝ) / 2 + (1 / 2 : ℝ) * ((2 + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)) := by
          have hle := (le_abs_self _).trans hc
          push_cast; linarith
      _ ≤ (X1 * X2 * X3 : ℝ) / 2 + E_weil := by
          dsimp only [E_weil]
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
          nlinarith [Real.sqrt_nonneg (p : ℝ)]
  -- Common pair sum over `(w0 ≠ w1)` and `(u, v0) ∈ Fin (X1 * X2)`!
  have hPairW : (∑ w0 : Fin X3, ∑ w1 : Fin X3,
      if w0 ≠ w1 then ∑ v0 : Fin X2, ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 else 0) ≤
      (X3 : ℝ) ^ 2 * ((X1 * X2 : ℝ) / 4 + E_weil) := by
    have hptW : ∀ w0 w1 : Fin X3,
        (if w0 ≠ w1 then ∑ v0 : Fin X2, ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 else 0) ≤
        (X1 * X2 : ℝ) / 4 + E_weil := fun w0 w1 => by
      by_cases hw : w0 ≠ w1
      · rw [ite_eq_left hw]
        have hrew : (∑ v0 : Fin X2, ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1) =
            ∑ z : Fin (X1 * X2),
              (if swValid3Pred G n (z.val + X1 * X2 * w0.val) then (1 : ℝ) else 0) *
              (if swValid3Pred G n (z.val + X1 * X2 * w1.val) then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          rw [show (∑ u : Fin X1, ∑ v0 : Fin X2, ind1 u v0 w0 * ind1 u v0 w1) =
              ∑ p : Fin X1 × Fin X2, ind1 p.1 p.2 w0 * ind1 p.1 p.2 w1 from
            (Fintype.sum_prod_type (fun p : Fin X1 × Fin X2 => ind1 p.1 p.2 w0 * ind1 p.1 p.2 w1)).symm]
          exact Fintype.sum_equiv (split2Equiv h1 h2) _ _ fun ⟨u, v⟩ => rfl
        rw [hrew]
        have hH : X1 * X2 ≤ p := le_trans (Nat.le_mul_of_pos_right _ h3) hVol
        have hne_s : ((X1 * X2 * w0.val : ℕ) : ZMod p) ≠ ((X1 * X2 * w1.val : ℕ) : ZMod p) := by
          intro heq
          have hlt0 : X1 * X2 * w0.val < p := lt_of_lt_of_le (by
            calc X1 * X2 * w0.val < X1 * X2 * X3 := Nat.mul_lt_mul_of_pos_left w0.isLt (Nat.mul_pos h1 h2)) hVol
          have hlt1 : X1 * X2 * w1.val < p := lt_of_lt_of_le (by
            calc X1 * X2 * w1.val < X1 * X2 * X3 := Nat.mul_lt_mul_of_pos_left w1.isLt (Nat.mul_pos h1 h2)) hVol
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt hlt0, ZMod.val_natCast_of_lt hlt1] at hv
          exact hw (Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos h1 h2) hv))
        have hb := swValid3Pred_pair_sum_le hp5 hdisc hn_prime hn3 hord hH hne_s
        simpa only [Nat.cast_mul] using hb
      · rw [ite_eq_right hw]; positivity
    calc _ ≤ ∑ _w0 : Fin X3, ∑ _w1 : Fin X3, ((X1 * X2 : ℝ) / 4 + E_weil) :=
          Finset.sum_le_sum fun w0 _ => Finset.sum_le_sum fun w1 _ => hptW w0 w1
      _ = (X3 : ℝ) ^ 2 * ((X1 * X2 : ℝ) / 4 + E_weil) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Piece 2 (`v0 = v1, w0 ≠ w1`):
  have hP2 : (∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
      if v0 = v1 ∧ w0 ≠ w1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 else 0) ≤
      (X1 : ℝ) * ((X3 : ℝ) ^ 2 * ((X1 * X2 : ℝ) / 4 + E_weil)) := by
    have hrew : (∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
        if v0 = v1 ∧ w0 ≠ w1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 else 0) =
        (X1 : ℝ) * ∑ w0 : Fin X3, ∑ w1 : Fin X3,
          if w0 ≠ w1 then ∑ v0 : Fin X2, ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 else 0 := by
      have h1a : (∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
          if v0 = v1 ∧ w0 ≠ w1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 else 0) =
          ∑ v0 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
            if w0 ≠ w1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 else 0 := by
        refine Finset.sum_congr rfl fun v0 _ => ?_
        rw [Finset.sum_eq_single v0]
        · simp
        · intro v1 _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ v0) h
      rw [h1a, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w0 _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      by_cases hw : w0 ≠ w1
      · simp_rw [ite_eq_left hw, Finset.mul_sum]
      · simp_rw [ite_eq_right hw]; simp
    rw [hrew]; exact mul_le_mul_of_nonneg_left hPairW hX1_pos.le
  -- Piece 4 (`v0 ≠ v1, w0 ≠ w1`):
  have hP4 : (∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
      if v0 ≠ v1 ∧ w0 ≠ w1 then ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * 32 *
        ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 else 0) ≤
      ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * 32 * (X2 : ℝ) * ((X3 : ℝ) ^ 2 * ((X1 * X2 : ℝ) / 4 + E_weil)) := by
    have hle_drop : (∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
        if v0 ≠ v1 ∧ w0 ≠ w1 then ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * 32 *
          ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 else 0) ≤
        ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * 32 * (X2 : ℝ) *
          ∑ w0 : Fin X3, ∑ w1 : Fin X3,
            if w0 ≠ w1 then ∑ v0 : Fin X2, ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 else 0 := by
      have h1a : (∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
          if v0 ≠ v1 ∧ w0 ≠ w1 then ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * 32 *
            ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 else 0) ≤
          ∑ v0 : Fin X2, ∑ _v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
            if w0 ≠ w1 then ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * 32 *
              ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 else 0 := by
        refine Finset.sum_le_sum fun v0 _ => Finset.sum_le_sum fun v1 _ =>
          Finset.sum_le_sum fun w0 _ => Finset.sum_le_sum fun w1 _ => ?_
        have hnn : 0 ≤ ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * 32 * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => by simp only [ind1]; split_ifs <;> norm_num)
        by_cases hv : v0 ≠ v1 <;> by_cases hw : w0 ≠ w1 <;> simp [hv, hw, hnn]
      refine h1a.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hpull : (∑ w0 : Fin X3, ∑ v0 : Fin X2, ∑ w1 : Fin X3,
          if w0 ≠ w1 then ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * 32 * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 else 0) =
          ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * 32 * ∑ w0 : Fin X3, ∑ w1 : Fin X3,
            if w0 ≠ w1 then ∑ v0 : Fin X2, ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v0 w1 else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w0 _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w1 _ => ?_
        by_cases hw : w0 ≠ w1
        · simp_rw [ite_eq_left hw, Finset.mul_sum]
        · simp_rw [ite_eq_right hw]; simp
      rw [hpull]; ring
    exact hle_drop.trans (mul_le_mul_of_nonneg_left hPairW (by positivity))
  -- Piece 3 (`v0 ≠ v1, w0 = w1`):
  have hP3 : (∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
      if v0 ≠ v1 ∧ w0 = w1 then (X1 : ℝ) * ∑ u : Fin X1, ind1 u v0 w0 * ind1 u v1 w0 else 0) ≤
      (X1 : ℝ) * (X3 : ℝ) * ((X1 : ℝ) * (X2 : ℝ) ^ 2 / 4 + 2 * (X2 : ℝ) * E_weil) :=
    sw_char3_piece3_w_diag hp5 hdisc hn_prime hn3 hord h1 h2 h3 hVol
  -- Combine Pieces 1 + 2 + 3 + 4 and divide by `(X1 * X2 * X3)^2`!
  have hsum_le :
      (∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
        ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ γ ∈ Finset.univ.erase (0 : ZMod n),
          ‖∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (ZMod.stdAddChar (γ * d4 u v0 v1 w0 w1) : ℂ) else 0‖ ^ 2) ≤
      (X1 : ℝ) * ((X1 * X2 * X3 : ℝ) / 2 + E_weil) +
      (X1 : ℝ) * ((X3 : ℝ) ^ 2 * ((X1 * X2 : ℝ) / 4 + E_weil)) +
      (X1 : ℝ) * (X3 : ℝ) * ((X1 : ℝ) * (X2 : ℝ) ^ 2 / 4 + 2 * (X2 : ℝ) * E_weil) +
      ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * 32 * (X2 : ℝ) * ((X3 : ℝ) ^ 2 * ((X1 * X2 : ℝ) / 4 + E_weil)) := by
    calc _ ≤ ∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3, U v0 v1 w0 w1 :=
          Finset.sum_le_sum fun v0 _ => Finset.sum_le_sum fun v1 _ =>
            Finset.sum_le_sum fun w0 _ => Finset.sum_le_sum fun w1 _ => hterm_le v0 v1 w0 w1
      _ = _ := by
          simp_rw [hU_split, Finset.sum_add_distrib]
      _ ≤ _ := add_le_add (add_le_add (add_le_add hP1 hP2) hP3) hP4
  calc ((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ *
          ∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
            ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ γ ∈ Finset.univ.erase (0 : ZMod n),
              ‖∑ u : Fin X1, if valid4 u v0 v1 w0 w1 then (ZMod.stdAddChar (γ * d4 u v0 v1 w0 w1) : ℂ) else 0‖ ^ 2
      ≤ ((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ *
          ((X1 : ℝ) * ((X1 * X2 * X3 : ℝ) / 2 + E_weil) +
           (X1 : ℝ) * ((X3 : ℝ) ^ 2 * ((X1 * X2 : ℝ) / 4 + E_weil)) +
           (X1 : ℝ) * (X3 : ℝ) * ((X1 : ℝ) * (X2 : ℝ) ^ 2 / 4 + 2 * (X2 : ℝ) * E_weil) +
           ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * 32 * (X2 : ℝ) * ((X3 : ℝ) ^ 2 * ((X1 * X2 : ℝ) / 4 + E_weil))) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (sq_nonneg _))
    _ = (1 : ℝ) / (4 * (X2 : ℝ)) + (1 : ℝ) / (4 * (X3 : ℝ)) +
        ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ((8 : ℝ) / (X1 : ℝ)) +
        (1 : ℝ) / (2 * (X2 : ℝ) * (X3 : ℝ)) +
        E_weil * (1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) + 2 / ((X1 : ℝ) * (X2 : ℝ) * (X3 : ℝ)) +
          ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (32 / ((X1 : ℝ) ^ 2 * (X2 : ℝ))) +
          1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2 * (X3 : ℝ) ^ 2)) := by
        field_simp [hX1_pos.ne', hX2_pos.ne', hX3_pos.ne', hn1_pos.ne']; ring

/-- **Exact Generator-Average DC-Mode (`mean3`) Bound via Unsmoothed `lsbPhi_L1_le`:**
`(n - 1)⁻¹ ∑_{α ≠ 0} ‖mean3 (swLsb3Tensor G X1 X2 X3 α)‖ ≤ ((2/π) (log n + 2)) · √((n/(n-1)) · ρ_V / (X1·X2·X3))`!
On `secp256k1` this is `< 2^{-120}` — eliminating the `|2θ - 1 - s|` DC penalty completely! -/
theorem sw_generator_avg_lsb_mean3_le {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    {X1 X2 X3 : ℕ} (h1 : 0 < X1) (h2 : 0 < X2) (h3 : 0 < X3) (_hVol : X1 * X2 * X3 ≤ p) :
    letI : NeZero n := ⟨Nat.Prime.ne_zero (Fact.out : Nat.Prime n)⟩
    let ρV : ℝ := (swValid3Count G n X1 X2 X3 : ℝ) / ((X1 * X2 * X3 : ℕ) : ℝ)
    ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ α ∈ Finset.univ.erase (0 : ZMod n),
        ‖mean3 (swLsb3Tensor (n := n) G X1 X2 X3 α)‖ ≤
      ((2 / Real.pi) * (Real.log (n : ℝ) + 2)) *
        Real.sqrt (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ρV / ((X1 * X2 * X3 : ℕ) : ℝ)) := by
  classical
  have hn_prime : Nat.Prime n := Fact.out
  have : NeZero n := ⟨hn_prime.ne_zero⟩
  have hn_odd : Odd n := hn_prime.odd_of_ne_two (by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hVol_pos : (0 : ℝ) < ((X1 * X2 * X3 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos h1 h2) h3)
  set E_set : Finset (ZMod n) := Finset.univ.erase 0
  have hE_ne : E_set.Nonempty := by
    refine ⟨(1 : ZMod n), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero
  have hE_card : (E_set.card : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  -- Step 1: Parseval on `E_{γ ≠ 0}[‖mean3 (swChar3Tensor γ)‖²] ≤ (n / (n-1)) * |V| / (X1 X2 X3)^2`!
  have hchar_L2 : ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ γ ∈ E_set,
      ‖mean3 (swChar3Tensor (n := n) G X1 X2 X3 γ)‖ ^ 2 ≤
      ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) *
        ((swValid3Count G n X1 X2 X3 : ℝ) / ((X1 * X2 * X3 : ℕ) : ℝ)) / ((X1 * X2 * X3 : ℕ) : ℝ) := by
    let V : Finset (Fin X1 × Fin X2 × Fin X3) :=
      Finset.univ.filter fun q => swValid3Pred G n (split3Nat q.1 q.2.1 q.2.2)
    have hV_card : V.card = swValid3Count G n X1 X2 X3 := rfl
    -- Map `q ∈ V ↦ swEvenYDlog G (split3Nat q)` is INJECTIVE on `V`!
    have hdlog_inj : Set.InjOn (fun q : Fin X1 × Fin X2 × Fin X3 => swEvenYDlog (n := n) G (split3Nat q.1 q.2.1 q.2.2)) V := by
      intro q₁ hq₁ q₂ hq₂ heq
      dsimp only at heq
      rcases (Finset.mem_filter.mp hq₁).2 with ⟨hlt1, k1, hk1, hev1, hx1⟩
      rcases (Finset.mem_filter.mp hq₂).2 with ⟨hlt2, k2, hk2, hev2, hx2⟩
      have hk1i := Finset.mem_Icc.mp hk1; have hk2i := Finset.mem_Icc.mp hk2
      rw [swEvenYDlog_spec hp5 hn_prime hn3 hord hlt1 hk1i.1 (by omega) hev1 hx1,
        swEvenYDlog_spec hp5 hn_prime hn3 hord hlt2 hk2i.1 (by omega) hev2 hx2] at heq
      have hk_eq : k1 = k2 := by
        have hv := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      subst hk_eq
      have hx_eq : ((split3Nat q₁.1 q₁.2.1 q₁.2.2 : ℕ) : ZMod p) = ((split3Nat q₂.1 q₂.2.1 q₂.2.2 : ℕ) : ZMod p) :=
        hx1.symm.trans hx2
      have hvx := congrArg ZMod.val hx_eq
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hvx
      exact split3Nat_injective h1 h2 h3 hvx
    have hmean_eq : ∀ γ : ZMod n,
        ‖mean3 (swChar3Tensor (n := n) G X1 X2 X3 γ)‖ ^ 2 =
        (((X1 * X2 * X3 : ℕ) : ℝ) ^ 2)⁻¹ *
          ‖∑ q ∈ V, (ZMod.stdAddChar (γ * swEvenYDlog (n := n) G (split3Nat q.1 q.2.1 q.2.2)) : ℂ)‖ ^ 2 := fun γ => by
      unfold mean3
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, ← inv_pow]
      congr 1
      · push_cast; rfl
      · congr 1
        have hsum3 : (∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, swChar3Tensor (n := n) G X1 X2 X3 γ u v w) =
            ∑ q : Fin X1 × Fin X2 × Fin X3, swChar3Tensor (n := n) G X1 X2 X3 γ q.1 q.2.1 q.2.2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => by rw [Fintype.sum_prod_type]
        rw [hsum3]
        simp only [swChar3Tensor, ← Finset.sum_filter, V]
    simp_rw [hmean_eq, ← Finset.mul_sum]
    have hparseval : (∑ γ ∈ E_set, ‖∑ q ∈ V, (ZMod.stdAddChar (γ * swEvenYDlog (n := n) G (split3Nat q.1 q.2.1 q.2.2)) : ℂ)‖ ^ 2) ≤
        (n : ℝ) * (V.card : ℝ) := by
      have hle_full : (∑ γ ∈ E_set, ‖∑ q ∈ V, (ZMod.stdAddChar (γ * swEvenYDlog (n := n) G (split3Nat q.1 q.2.1 q.2.2)) : ℂ)‖ ^ 2) ≤
          ∑ γ : ZMod n, ‖∑ q ∈ V, (ZMod.stdAddChar (γ * swEvenYDlog (n := n) G (split3Nat q.1 q.2.1 q.2.2)) : ℂ)‖ ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod n))]
        linarith [sq_nonneg ‖∑ q ∈ V, (ZMod.stdAddChar ((0 : ZMod n) * swEvenYDlog (n := n) G (split3Nat q.1 q.2.1 q.2.2)) : ℂ)‖]
      refine hle_full.trans_eq ?_
      rw [parseval_sum_stdAddChar_norm_sq V (fun q => swEvenYDlog (n := n) G (split3Nat q.1 q.2.1 q.2.2))]
      congr 1
      have hfilt1 : ∀ q ∈ V, ((V.filter fun q' =>
          swEvenYDlog (n := n) G (split3Nat q'.1 q'.2.1 q'.2.2) =
          swEvenYDlog (n := n) G (split3Nat q.1 q.2.1 q.2.2)).card : ℝ) = 1 := fun q hq => by
        have hsing : (V.filter fun q' =>
            swEvenYDlog (n := n) G (split3Nat q'.1 q'.2.1 q'.2.2) =
            swEvenYDlog (n := n) G (split3Nat q.1 q.2.1 q.2.2)) = {q} := by
          ext q'
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hq', heq⟩ => hdlog_inj hq' hq heq, fun h => h.symm ▸ ⟨hq, rfl⟩⟩
        rw [hsing, Finset.card_singleton, Nat.cast_one]
      rw [Finset.sum_congr rfl hfilt1, Finset.sum_const, nsmul_eq_mul, mul_one]
    calc ((n - 1 : ℕ) : ℝ)⁻¹ * ((((X1 * X2 * X3 : ℕ) : ℝ) ^ 2)⁻¹ *
            ∑ γ ∈ E_set, ‖∑ q ∈ V, (ZMod.stdAddChar (γ * swEvenYDlog (n := n) G (split3Nat q.1 q.2.1 q.2.2)) : ℂ)‖ ^ 2)
        ≤ ((n - 1 : ℕ) : ℝ)⁻¹ * ((((X1 * X2 * X3 : ℕ) : ℝ) ^ 2)⁻¹ * ((n : ℝ) * (V.card : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hparseval (inv_nonneg.mpr (sq_nonneg _)))
            (inv_nonneg.mpr hn1_pos.le)
      _ = ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) *
            ((swValid3Count G n X1 X2 X3 : ℝ) / ((X1 * X2 * X3 : ℕ) : ℝ)) / ((X1 * X2 * X3 : ℕ) : ℝ) := by
          rw [hV_card]; field_simp [hn1_pos.ne', hVol_pos.ne']
  -- Step 2: Expand `swLsb3Tensor α` via `lsbPhi_fourier_inversion` and apply triangle + `lsbPhi_L1_le`!
  have hpt : ∀ α ∈ E_set,
      ‖mean3 (swLsb3Tensor (n := n) G X1 X2 X3 α)‖ ≤
        ∑ β ∈ E_set, ‖lsbPhiHat n β‖ * ‖mean3 (swChar3Tensor (n := n) G X1 X2 X3 (β * α))‖ := fun α _ => by
    have hdecomp : mean3 (swLsb3Tensor (n := n) G X1 X2 X3 α) =
        ∑ β ∈ E_set, lsbPhiHat n β * mean3 (swChar3Tensor (n := n) G X1 X2 X3 (β * α)) := by
      unfold mean3
      simp_rw [swLsb3Tensor, swChar3Tensor]
      have hinner : ∀ (u : Fin X1) (v : Fin X2) (w : Fin X3),
          (if swValid3Pred G n (split3Nat u v w) then (lsbPhi n (α * swEvenYDlog (n := n) G (split3Nat u v w)) : ℂ) else 0) =
          ∑ β ∈ E_set, lsbPhiHat n β *
            (if swValid3Pred G n (split3Nat u v w) then ZMod.stdAddChar (β * α * swEvenYDlog (n := n) G (split3Nat u v w)) else 0) := by
        intro u v w
        by_cases hv : swValid3Pred G n (split3Nat u v w)
        · simp only [hv, ↓reduceIte, lsbPhi_fourier_inversion hn_odd, mul_assoc]; rfl
        · simp [hv]
      simp_rw [hinner]
      have hswap3 : (∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, ∑ β ∈ E_set,
            lsbPhiHat n β * (if swValid3Pred G n (split3Nat u v w) then
              ZMod.stdAddChar (β * α * swEvenYDlog (n := n) G (split3Nat u v w)) else 0)) =
          ∑ β ∈ E_set, lsbPhiHat n β *
            (∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3,
              if swValid3Pred G n (split3Nat u v w) then
                ZMod.stdAddChar (β * α * swEvenYDlog (n := n) G (split3Nat u v w)) else 0) := by
        calc _ = ∑ u : Fin X1, ∑ v : Fin X2, ∑ β ∈ E_set, ∑ w : Fin X3, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ u : Fin X1, ∑ β ∈ E_set, ∑ v : Fin X2, ∑ w : Fin X3, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ β ∈ E_set, ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, _ := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun β _ => by simp_rw [← Finset.mul_sum]
      rw [hswap3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    rw [hdecomp]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => (norm_mul _ _).le)
  -- Step 3: Average over `α ∈ E_set` and reindex `β * α ↦ γ`!
  have hreidx : ∀ β ∈ E_set,
      (∑ α ∈ E_set, ‖mean3 (swChar3Tensor (n := n) G X1 X2 X3 (β * α))‖) =
      ∑ γ ∈ E_set, ‖mean3 (swChar3Tensor (n := n) G X1 X2 X3 γ)‖ := fun β hβ => by
    have hβ_ne : β ≠ 0 := (Finset.mem_erase.mp hβ).1
    refine Finset.sum_bij (fun α _ => β * α) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro α hα; exact Finset.mem_erase.mpr ⟨mul_ne_zero hβ_ne (Finset.mem_erase.mp hα).1, Finset.mem_univ _⟩
    · intro α₁ _ α₂ _ h; exact mul_left_cancel₀ hβ_ne h
    · intro γ hγ
      exact ⟨β⁻¹ * γ, Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hβ_ne) (Finset.mem_erase.mp hγ).1,
        Finset.mem_univ _⟩, by rw [← mul_assoc, mul_inv_cancel₀ hβ_ne, one_mul]⟩
  have hchar_L1 : ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ γ ∈ E_set, ‖mean3 (swChar3Tensor (n := n) G X1 X2 X3 γ)‖ ≤
      Real.sqrt (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) *
        ((swValid3Count G n X1 X2 X3 : ℝ) / ((X1 * X2 * X3 : ℕ) : ℝ)) / ((X1 * X2 * X3 : ℕ) : ℝ)) := by
    have hj := avg_sqrt_le E_set hE_ne (fun γ => ‖mean3 (swChar3Tensor (n := n) G X1 X2 X3 γ)‖ ^ 2)
      (fun _ _ => sq_nonneg _)
    simp_rw [Real.sqrt_sq (norm_nonneg _), hE_card, div_eq_inv_mul] at hj
    exact hj.trans (Real.sqrt_le_sqrt hchar_L2)
  calc ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ α ∈ E_set, ‖mean3 (swLsb3Tensor (n := n) G X1 X2 X3 α)‖
      ≤ ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ α ∈ E_set, ∑ β ∈ E_set,
          ‖lsbPhiHat n β‖ * ‖mean3 (swChar3Tensor (n := n) G X1 X2 X3 (β * α))‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (inv_nonneg.mpr hn1_pos.le)
    _ = (∑ β ∈ E_set, ‖lsbPhiHat n β‖) *
          (((n - 1 : ℕ) : ℝ)⁻¹ * ∑ γ ∈ E_set, ‖mean3 (swChar3Tensor (n := n) G X1 X2 X3 γ)‖) := by
        rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β hβ => ?_
        rw [← Finset.mul_sum, hreidx β hβ]; ring
    _ ≤ ((2 / Real.pi) * (Real.log (n : ℝ) + 2)) *
          Real.sqrt (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) *
            ((swValid3Count G n X1 X2 X3 : ℝ) / ((X1 * X2 * X3 : ℕ) : ℝ)) / ((X1 * X2 * X3 : ℕ) : ℝ)) :=
        mul_le_mul (lsbPhi_L1_le hn_odd (by omega)) hchar_L1
          (mul_nonneg (inv_nonneg.mpr hn1_pos.le) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
          (by have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)); positivity)

/-- **Master Generator-Average `‖T^{lsb}_{G'}‖_{□³}` + DC-Mode Theorem (`sw_generator_avg_lsb_box3_le`):**
For ANY prime-order generator `G` on ANY short Weierstrass curve `y² = x³ + a x + b` (`p ≥ 5`,
`4 a³ + 27 b² ≠ 0`), ANY 3-way box `X1 * X2 * X3 ≤ p`, and ANY even ramp width `4 ≤ L` (`8 L ≤ n`):
```
E_{α ≠ 0} [ ‖T^{lsb}_α‖_{□³} ] ≤
  ((2/π) log(n / L) + 2) · B_parseval^{1/8} + (ρ_V · (2 L) / (5 (n - 1)))^{1/4}
```
where `B_parseval` is the Row-D Weil-density-sharpened Parseval bound! -/
theorem sw_generator_avg_lsb_box3_le {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {G : (swAffCurve p a b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    {X1 X2 X3 L : ℕ} (h1 : 0 < X1) (h2 : 0 < X2) (h3 : 0 < X3) (hVol : X1 * X2 * X3 ≤ p)
    (hL_even : Even L) (hL4 : 4 ≤ L) (h8L : 8 * L ≤ n) :
    letI : NeZero n := ⟨Nat.Prime.ne_zero (Fact.out : Nat.Prime n)⟩
    let E_weil : ℝ := ((9 / 4 : ℝ) + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)
    let B_parseval : ℝ :=
      (1 : ℝ) / (4 * (X2 : ℝ)) + (1 : ℝ) / (4 * (X3 : ℝ)) +
      ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ((8 : ℝ) / (X1 : ℝ)) +
      (1 : ℝ) / (2 * (X2 : ℝ) * (X3 : ℝ)) +
      E_weil * (1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) + 2 / ((X1 : ℝ) * (X2 : ℝ) * (X3 : ℝ)) +
        ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (32 / ((X1 : ℝ) ^ 2 * (X2 : ℝ))) +
        1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2 * (X3 : ℝ) ^ 2))
    let ρV : ℝ := (swValid3Count G n X1 X2 X3 : ℝ) / ((X1 * X2 * X3 : ℕ) : ℝ)
    ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ α ∈ Finset.univ.erase (0 : ZMod n),
        box3Norm (swLsb3Tensor (n := n) G X1 X2 X3 α) ≤
      ((2 / Real.pi) * Real.log ((n : ℝ) / (L : ℝ)) + 2) * B_parseval ^ ((1 : ℝ) / 8) +
      (ρV * ((2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ)))) ^ ((1 : ℝ) / 4) := by
  classical
  extract_lets E_weil B_parseval ρV
  have hn_prime : Nat.Prime n := Fact.out
  have : NeZero n := ⟨hn_prime.ne_zero⟩
  have hn_odd : Odd n := hn_prime.odd_of_ne_two (by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hVol_pos : (0 : ℝ) < ((X1 * X2 * X3 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos h1 h2) h3)
  set E_set : Finset (ZMod n) := Finset.univ.erase 0
  have hE_ne : E_set.Nonempty := by
    refine ⟨(1 : ZMod n), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero
  have hE_card : (E_set.card : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  obtain ⟨hpt_ramp, _, hinv_ramp, hL4_ramp⟩ := discrete_ramp_conv_spec hn_odd hL_even (by omega) (by omega)
  have hL1_ramp := discreteRampL1_le hn_odd hL_even hL4 h8L
  -- Define remainder tensor `R_α = T^{lsb}_α - T^{ramp}_{L,α}`!
  let R : ZMod n → Fin X1 → Fin X2 → Fin X3 → ℂ :=
    fun α u v w => swLsb3Tensor (n := n) G X1 X2 X3 α u v w - swRamp3Tensor (n := n) G X1 X2 X3 L α u v w
  -- Step 1: Triangle inequality `box3Norm (T^{lsb}_α) ≤ box3Norm (T^{ramp}_{L,α}) + box3Norm (R_α)`!
  have hsplit_α : ∀ α : ZMod n,
      box3Norm (swLsb3Tensor (n := n) G X1 X2 X3 α) ≤
        box3Norm (swRamp3Tensor (n := n) G X1 X2 X3 L α) + box3Norm (R α) := fun α => by
    have heq : swLsb3Tensor (n := n) G X1 X2 X3 α =
        fun u v w => swRamp3Tensor (n := n) G X1 X2 X3 L α u v w + R α u v w := by
      funext u v w; dsimp only [R]; ring
    rw [heq]; exact box3Norm_add_le _ _
  -- Step 2: Bound `E_{α ≠ 0} [box3Norm (T^{ramp}_{L,α})]` via Fourier expansion + Parseval + 8th-root Jensen!
  have hramp_le : ∀ α : ZMod n,
      box3Norm (swRamp3Tensor (n := n) G X1 X2 X3 L α) ≤
        ∑ β ∈ E_set, ‖discreteRampHat n L β‖ * box3Norm (swChar3Tensor (n := n) G X1 X2 X3 (β * α)) := fun α => by
    have hrew : swRamp3Tensor (n := n) G X1 X2 X3 L α =
        fun u v w => ∑ β ∈ E_set,
          discreteRampHat n L β * swChar3Tensor (n := n) G X1 X2 X3 (β * α) u v w := by
      funext u v w
      simp only [swRamp3Tensor, swChar3Tensor]
      by_cases hv : swValid3Pred G n (split3Nat u v w)
      · simp only [hv, ↓reduceIte, hinv_ramp, mul_assoc]; rfl
      · simp [hv]
    rw [hrew]
    exact box3Norm_sum_le E_set _ _
  have hreidx : ∀ β ∈ E_set,
      (∑ α ∈ E_set, box3Norm (swChar3Tensor (n := n) G X1 X2 X3 (β * α))) =
      ∑ γ ∈ E_set, box3Norm (swChar3Tensor (n := n) G X1 X2 X3 γ) := fun β hβ => by
    have hβ_ne : β ≠ 0 := (Finset.mem_erase.mp hβ).1
    refine Finset.sum_bij (fun α _ => β * α) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro α hα; exact Finset.mem_erase.mpr ⟨mul_ne_zero hβ_ne (Finset.mem_erase.mp hα).1, Finset.mem_univ _⟩
    · intro α₁ _ α₂ _ h; exact mul_left_cancel₀ hβ_ne h
    · intro γ hγ
      exact ⟨β⁻¹ * γ, Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hβ_ne) (Finset.mem_erase.mp hγ).1,
        Finset.mem_univ _⟩, by rw [← mul_assoc, mul_inv_cancel₀ hβ_ne, one_mul]⟩
  have hchar_avg : ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ γ ∈ E_set, box3Norm (swChar3Tensor (n := n) G X1 X2 X3 γ) ≤
      (((n - 1 : ℕ) : ℝ)⁻¹ * ∑ γ ∈ E_set, box3NormPow8 (swChar3Tensor (n := n) G X1 X2 X3 γ)) ^ ((1 : ℝ) / 8) := by
    have hj := avg_rpow_eighth_le E_set hE_ne (fun γ => box3NormPow8 (swChar3Tensor (n := n) G X1 X2 X3 γ))
      (fun _ _ => box3NormPow8_nonneg _)
    rw [hE_card] at hj
    simp only [← div_eq_inv_mul, box3Norm]
    exact hj
  have hparseval : ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ γ ∈ E_set, box3NormPow8 (swChar3Tensor (n := n) G X1 X2 X3 γ) ≤
      B_parseval :=
    sw_char3_box3_parseval_avg_le hp5 hdisc hn3 hord h1 h2 h3 hVol
  have havg_ramp : ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ α ∈ E_set, box3Norm (swRamp3Tensor (n := n) G X1 X2 X3 L α) ≤
      ((2 / Real.pi) * Real.log ((n : ℝ) / (L : ℝ)) + 2) * B_parseval ^ ((1 : ℝ) / 8) := by
    have h1r : ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ γ ∈ E_set, box3Norm (swChar3Tensor (n := n) G X1 X2 X3 γ) ≤
        B_parseval ^ ((1 : ℝ) / 8) :=
      hchar_avg.trans (Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hn1_pos.le)
        (Finset.sum_nonneg fun _ _ => box3NormPow8_nonneg _)) hparseval (by norm_num))
    calc ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ α ∈ E_set, box3Norm (swRamp3Tensor (n := n) G X1 X2 X3 L α)
        ≤ ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ α ∈ E_set, ∑ β ∈ E_set,
            ‖discreteRampHat n L β‖ * box3Norm (swChar3Tensor (n := n) G X1 X2 X3 (β * α)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => hramp_le α) (inv_nonneg.mpr hn1_pos.le)
      _ = discreteRampL1 n L * (((n - 1 : ℕ) : ℝ)⁻¹ * ∑ γ ∈ E_set, box3Norm (swChar3Tensor (n := n) G X1 X2 X3 γ)) := by
          unfold discreteRampL1
          rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun β hβ => ?_
          rw [← Finset.mul_sum, hreidx β hβ]; ring
      _ ≤ ((2 / Real.pi) * Real.log ((n : ℝ) / (L : ℝ)) + 2) * B_parseval ^ ((1 : ℝ) / 8) := by
          have hL1_nn : 0 ≤ (2 / Real.pi) * Real.log ((n : ℝ) / (L : ℝ)) + 2 := by
            have h1ge : (1 : ℝ) ≤ (n : ℝ) / (L : ℝ) := by
              rw [one_le_div (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (by omega : L ≤ n)
            have := Real.log_nonneg h1ge; positivity
          exact mul_le_mul hL1_ramp h1r
            (mul_nonneg (inv_nonneg.mpr hn1_pos.le) (Finset.sum_nonneg fun _ _ => box3Norm_nonneg _)) hL1_nn
  -- Step 3: Bound `E_{α ≠ 0} [box3Norm (R α)]` via `box3Norm_le_L4` + `avg_rpow_quarter_le` + `hL4_ramp`!
  have havg_rem : ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ α ∈ E_set, box3Norm (R α) ≤
      (((swValid3Count G n X1 X2 X3 : ℝ) / ((X1 * X2 * X3 : ℕ) : ℝ)) *
        ((2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ)))) ^ ((1 : ℝ) / 4) := by
    let L4pow : ZMod n → ℝ := fun α =>
      ((X1 * X2 * X3 : ℝ)⁻¹ * ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, ‖R α u v w‖ ^ 4)
    have hL4_nn : ∀ α ∈ E_set, 0 ≤ L4pow α := fun α _ =>
      mul_nonneg (inv_nonneg.mpr (by positivity))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) 4)
    have hstep1 : ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ α ∈ E_set, box3Norm (R α) ≤
        (((n - 1 : ℕ) : ℝ)⁻¹ * ∑ α ∈ E_set, L4pow α) ^ ((1 : ℝ) / 4) := by
      have h1r : ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ α ∈ E_set, box3Norm (R α) ≤
          ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ α ∈ E_set, (L4pow α) ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => box3Norm_le_L4 h1 h2 h3 (R α))
          (inv_nonneg.mpr hn1_pos.le)
      have hj := avg_rpow_quarter_le E_set hE_ne L4pow hL4_nn
      rw [hE_card] at hj
      refine h1r.trans ?_
      simp only [← div_eq_inv_mul]
      exact hj
    refine hstep1.trans (Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hn1_pos.le) (Finset.sum_nonneg hL4_nn)) ?_ (by norm_num))
    -- Compute `((n - 1)⁻¹) * ∑_{α ≠ 0} L4pow α` by swapping `∑_α` inside `∑_{u,v,w}`!
    have hinner_α : ∀ (u : Fin X1) (v : Fin X2) (w : Fin X3),
        (∑ α ∈ E_set, ‖R α u v w‖ ^ 4) ≤
        if swValid3Pred G n (split3Nat u v w) then (2 * (L : ℝ)) / 5 else 0 := fun u v w => by
      by_cases hv : swValid3Pred G n (split3Nat u v w)
      · rw [ite_eq_left hv]
        set k0 : ZMod n := swEvenYDlog (n := n) G (split3Nat u v w)
        have hk0_ne : k0 ≠ 0 := swValid3Pred_dlog_ne_zero hp5 hn_prime hn3 hord hv
        have hterm : ∀ α ∈ E_set, ‖R α u v w‖ ^ 4 = (1 - discreteRampWeight n L (α * k0).val) ^ 4 := fun α hα => by
          have hα_ne : α ≠ 0 := (Finset.mem_erase.mp hα).1
          have hprod_ne : α * k0 ≠ 0 := mul_ne_zero hα_ne hk0_ne
          dsimp only [R, swLsb3Tensor, swRamp3Tensor]
          rw [ite_eq_left hv, ite_eq_left hv, hpt_ramp (α * k0)]
          dsimp only [discreteRampDirect]
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have hlsb_abs : |lsbPhi n (α * k0)| = 1 := by
            rw [lsbPhi_eq_neg_one_pow hprod_ne, abs_pow, abs_neg, abs_one, one_pow]
          have hfac : lsbPhi n (α * k0) - discreteRampWeight n L (α * k0).val * lsbPhi n (α * k0) =
              (1 - discreteRampWeight n L (α * k0).val) * lsbPhi n (α * k0) := by ring
          rw [hfac, abs_mul, hlsb_abs, mul_one]
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
        rw [Finset.sum_congr rfl hterm]
        have hbij : (∑ α ∈ E_set, (1 - discreteRampWeight n L (α * k0).val) ^ 4) =
            ∑ m ∈ Finset.Icc 1 (n - 1), (1 - discreteRampWeight n L m) ^ 4 := by
          refine Finset.sum_bij (fun α _ => (α * k0).val) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro α hα
            have hne : α * k0 ≠ 0 := mul_ne_zero (Finset.mem_erase.mp hα).1 hk0_ne
            have hpos : 1 ≤ (α * k0).val := Nat.pos_of_ne_zero fun h0 =>
              hne (by rw [← ZMod.natCast_zmod_val (α * k0), h0]; simp)
            have hlt : (α * k0).val < n := ZMod.val_lt _
            exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩
          · intro α₁ _ α₂ _ heq
            exact mul_right_cancel₀ hk0_ne (ZMod.val_injective n heq)
          · intro m hm
            have hmi := Finset.mem_Icc.mp hm
            have hm_ne : (m : ZMod n) ≠ 0 := fun h0 => by
              have hval := congrArg ZMod.val h0
              rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval; omega
            refine ⟨(m : ZMod n) * k0⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hm_ne (inv_ne_zero hk0_ne), Finset.mem_univ _⟩, ?_⟩
            rw [mul_assoc, inv_mul_cancel₀ hk0_ne, mul_one, ZMod.val_natCast_of_lt (by omega)]
        rw [hbij]; exact hL4_ramp.le
      · rw [ite_eq_right hv]
        refine Finset.sum_nonpos fun α _ => ?_
        dsimp only [R, swLsb3Tensor, swRamp3Tensor]
        simp [hv]
    have hswap4 : (∑ α ∈ E_set, L4pow α) =
        (X1 * X2 * X3 : ℝ)⁻¹ * ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, ∑ α ∈ E_set, ‖R α u v w‖ ^ 4 := by
      dsimp only [L4pow]
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
    rw [hswap4]
    have hV_sum : (∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3,
        if swValid3Pred G n (split3Nat u v w) then (2 * (L : ℝ)) / 5 else 0) =
        (swValid3Count G n X1 X2 X3 : ℝ) * ((2 * (L : ℝ)) / 5) := by
      have hprod : (∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3,
          if swValid3Pred G n (split3Nat u v w) then (2 * (L : ℝ)) / 5 else 0) =
          ∑ q : Fin X1 × Fin X2 × Fin X3, if swValid3Pred G n (split3Nat q.1 q.2.1 q.2.2) then (2 * (L : ℝ)) / 5 else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun _ _ => by rw [Fintype.sum_prod_type]
      rw [hprod, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; rfl
    calc ((n - 1 : ℕ) : ℝ)⁻¹ * ((X1 * X2 * X3 : ℝ)⁻¹ *
            ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, ∑ α ∈ E_set, ‖R α u v w‖ ^ 4)
        ≤ ((n - 1 : ℕ) : ℝ)⁻¹ * ((X1 * X2 * X3 : ℝ)⁻¹ *
            ((swValid3Count G n X1 X2 X3 : ℝ) * ((2 * (L : ℝ)) / 5))) := by
          rw [← hV_sum]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => hinner_α u v w)
            (inv_nonneg.mpr (by positivity))) (inv_nonneg.mpr hn1_pos.le)
      _ = ((swValid3Count G n X1 X2 X3 : ℝ) / ((X1 * X2 * X3 : ℕ) : ℝ)) *
            ((2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ))) := by
          push_cast; ring
  calc ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ α ∈ E_set, box3Norm (swLsb3Tensor (n := n) G X1 X2 X3 α)
      ≤ ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ α ∈ E_set,
          (box3Norm (swRamp3Tensor (n := n) G X1 X2 X3 L α) + box3Norm (R α)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => hsplit_α α) (inv_nonneg.mpr hn1_pos.le)
    _ = ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ α ∈ E_set, box3Norm (swRamp3Tensor (n := n) G X1 X2 X3 L α) +
        ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ α ∈ E_set, box3Norm (R α) := by
        rw [Finset.sum_add_distrib, mul_add]
    _ ≤ _ := add_le_add havg_ramp havg_rem

/-- **Combined Markov Half-Generator Theorem (`sw_half_generators_box3_and_mean_le`):**
For ANY positive DC weight `K_dc ≥ 0`, at least `(n - 1) / 2` of ALL `n - 1` prime-order generators
`G' = α⁻¹ • G` simultaneously satisfy:
`box3Norm (swLsb3Tensor G X1 X2 X3 α) + K_dc * ‖mean3 (swLsb3Tensor G X1 X2 X3 α)‖ ≤ 2 * (M_box + K_dc * M_mean)`! -/
theorem sw_half_generators_box3_and_mean_le {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {G : (swAffCurve p a b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    {X1 X2 X3 L : ℕ} (h1 : 0 < X1) (h2 : 0 < X2) (h3 : 0 < X3) (hVol : X1 * X2 * X3 ≤ p)
    (hL_even : Even L) (hL4 : 4 ≤ L) (h8L : 8 * L ≤ n)
    {K_dc M_box M_mean : ℝ} (hK : 0 ≤ K_dc)
    (hM_box :
      let E_weil : ℝ := ((9 / 4 : ℝ) + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)
      let B_parseval : ℝ :=
        (1 : ℝ) / (4 * (X2 : ℝ)) + (1 : ℝ) / (4 * (X3 : ℝ)) +
        ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ((8 : ℝ) / (X1 : ℝ)) +
        (1 : ℝ) / (2 * (X2 : ℝ) * (X3 : ℝ)) +
        E_weil * (1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) + 2 / ((X1 : ℝ) * (X2 : ℝ) * (X3 : ℝ)) +
          ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (32 / ((X1 : ℝ) ^ 2 * (X2 : ℝ))) +
          1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2 * (X3 : ℝ) ^ 2))
      let ρV : ℝ := (swValid3Count G n X1 X2 X3 : ℝ) / ((X1 * X2 * X3 : ℕ) : ℝ)
      ((2 / Real.pi) * Real.log ((n : ℝ) / (L : ℝ)) + 2) * B_parseval ^ ((1 : ℝ) / 8) +
        (ρV * ((2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ)))) ^ ((1 : ℝ) / 4) ≤ M_box)
    (hM_mean :
      let ρV : ℝ := (swValid3Count G n X1 X2 X3 : ℝ) / ((X1 * X2 * X3 : ℕ) : ℝ)
      ((2 / Real.pi) * (Real.log (n : ℝ) + 2)) *
        Real.sqrt (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ρV / ((X1 * X2 * X3 : ℕ) : ℝ)) ≤ M_mean) :
    (n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod n)).filter fun α =>
      box3Norm (swLsb3Tensor (n := n) G X1 X2 X3 α) +
        K_dc * ‖mean3 (swLsb3Tensor (n := n) G X1 X2 X3 α)‖ ≤ 2 * (M_box + K_dc * M_mean)).card := by
  classical
  have hn_prime : Nat.Prime n := Fact.out
  have : NeZero n := ⟨hn_prime.ne_zero⟩
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set E_set : Finset (ZMod n) := Finset.univ.erase 0
  have hE_card : E_set.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hbox := (sw_generator_avg_lsb_box3_le hp5 hdisc hn3 hord h1 h2 h3 hVol hL_even hL4 h8L).trans hM_box
  have hmean := (sw_generator_avg_lsb_mean3_le hp5 hn3 hord h1 h2 h3 hVol).trans hM_mean
  have hcomb : ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ α ∈ E_set,
      (box3Norm (swLsb3Tensor (n := n) G X1 X2 X3 α) +
        K_dc * ‖mean3 (swLsb3Tensor (n := n) G X1 X2 X3 α)‖) ≤ M_box + K_dc * M_mean := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    have h2 : ((n - 1 : ℕ) : ℝ)⁻¹ * (K_dc * ∑ α ∈ E_set, ‖mean3 (swLsb3Tensor (n := n) G X1 X2 X3 α)‖) ≤
        K_dc * M_mean := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hmean hK
    linarith
  have hM_nn : 0 ≤ M_box + K_dc * M_mean :=
    (mul_nonneg (inv_nonneg.mpr hn1_pos.le) (Finset.sum_nonneg fun _ _ =>
      add_nonneg (box3Norm_nonneg _) (mul_nonneg hK (norm_nonneg _)))).trans hcomb
  have hsum_le : (∑ α ∈ E_set, (box3Norm (swLsb3Tensor (n := n) G X1 X2 X3 α) +
      K_dc * ‖mean3 (swLsb3Tensor (n := n) G X1 X2 X3 α)‖)) ≤ (M_box + K_dc * M_mean) * (E_set.card : ℝ) := by
    rw [hE_card]
    have hm := mul_le_mul_of_nonneg_left hcomb hn1_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn1_pos.ne', one_mul] at hm
    linarith
  have hmarkov := markov_half_card_le E_set
    (fun α => box3Norm (swLsb3Tensor (n := n) G X1 X2 X3 α) +
      K_dc * ‖mean3 (swLsb3Tensor (n := n) G X1 X2 X3 α)‖)
    (fun _ _ => add_nonneg (box3Norm_nonneg _) (mul_nonneg hK (norm_nonneg _)))
    hM_nn hsum_le
  rwa [hE_card] at hmarkov

end Section2BGeneratorAvg

/-! ## Section 3: Method 2A (`PTF₂^W` Fourier Cylinder Expansion), Muroga `RealPTF₂`, 3-Party NOF, & Total-Extension Transfer -/

section Section3Method2AAndCircuitFloors

/-- Normalized 3-way complex correlation `corr3 T f = (X1·X2·X3)⁻¹ ∑_{u,v,w} T(u,v,w) · f(u,v,w)`. -/
noncomputable def corr3 {X1 X2 X3 : ℕ} (T f : Fin X1 → Fin X2 → Fin X3 → ℂ) : ℂ :=
  ((X1 * X2 * X3 : ℝ)⁻¹ : ℂ) * ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, T u v w * f u v w

theorem corr3_cyl_norm_le {X1 X2 X3 : ℕ} (h1 : 0 < X1) (h2 : 0 < X2) (h3 : 0 < X3)
    (T : Fin X1 → Fin X2 → Fin X3 → ℂ)
    (g1 : Fin X2 → Fin X3 → ℂ) (g2 : Fin X1 → Fin X3 → ℂ) (g3 : Fin X1 → Fin X2 → ℂ)
    (hg1 : ∀ v w, ‖g1 v w‖ ≤ 1) (hg2 : ∀ u w, ‖g2 u w‖ ≤ 1) (hg3 : ∀ u v, ‖g3 u v‖ ≤ 1) :
    ‖corr3 T (fun u v w => g1 v w * g2 u w * g3 u v)‖ ≤ box3Norm T := by
  have heq : corr3 T (fun u v w => g1 v w * g2 u w * g3 u v) =
      (((X1 * X2 * X3 : ℝ)⁻¹ : ℂ)) *
        ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, T u v w * g1 v w * g2 u w * g3 u v := by
    unfold corr3; congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => by ring
  rw [heq]
  exact box3_gowers_cauchy_schwarz h1 h2 h3 T g1 g2 g3 hg1 hg2 hg3

theorem mean3_norm_le_box3Norm {X1 X2 X3 : ℕ} (h1 : 0 < X1) (h2 : 0 < X2) (h3 : 0 < X3)
    (T : Fin X1 → Fin X2 → Fin X3 → ℂ) :
    ‖mean3 T‖ ≤ box3Norm T := by
  have heq : mean3 T = corr3 T (fun _ _ _ => (1 : ℂ) * 1 * 1) := by
    unfold mean3 corr3; simp
  rw [heq]
  exact corr3_cyl_norm_le h1 h2 h3 T (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
    (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)

/-- Canonical 3-way bit-block encoding of `(u, v, w) ∈ Fin (2^b1) × Fin (2^b2) × Fin (2^b3)` into
`Cube N`: bits `0..b1-1` = `u`, bits `b1..b1+b2-1` = `v`, bits `b1+b2..b1+b2+b3-1` = `w`, higher
bits `false`. -/
def split3Bits (b1 b2 b3 N : ℕ) (u : Fin (2 ^ b1)) (v : Fin (2 ^ b2)) (w : Fin (2 ^ b3)) : Cube N :=
  fun i => Nat.testBit (split3Nat u v w) i.val

private theorem testBit_add_two_pow_mul (a b k M : ℕ) (ha : a < 2 ^ b) :
    Nat.testBit (a + 2 ^ b * M) k = if k < b then Nat.testBit a k else Nat.testBit M (k - b) := by
  by_cases hk : k < b
  · rw [ite_eq_left hk, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ b = 2 ^ k * 2 ^ (b - k) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hk)]
    have hdiv : (a + 2 ^ b * M) / 2 ^ k = a / 2 ^ k + 2 ^ (b - k) * M := by
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
    have h2 : 2 ^ (b - k) = 2 * 2 ^ (b - k - 1) := by
      conv_lhs => rw [show b - k = 1 + (b - k - 1) by omega]
      rw [pow_add, pow_one]
    rw [hdiv, h2, mul_assoc, Nat.add_mul_mod_self_left]
  · rw [ite_eq_right hk, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ b * 2 ^ (k - b) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b),
      Nat.div_eq_of_lt ha, zero_add]

theorem split3Bits_eq_pieces (b1 b2 b3 N : ℕ)
    (u : Fin (2 ^ b1)) (v : Fin (2 ^ b2)) (w : Fin (2 ^ b3)) (i : Fin N) :
    split3Bits b1 b2 b3 N u v w i =
      if i.val < b1 then Nat.testBit u.val i.val
      else if i.val < b1 + b2 then Nat.testBit v.val (i.val - b1)
      else if i.val < b1 + b2 + b3 then Nat.testBit w.val (i.val - (b1 + b2))
      else false := by
  unfold split3Bits split3Nat
  have h1 : u.val + 2 ^ b1 * v.val + 2 ^ b1 * 2 ^ b2 * w.val =
      u.val + 2 ^ b1 * (v.val + 2 ^ b2 * w.val) := by ring
  rw [h1, testBit_add_two_pow_mul u.val b1 i.val (v.val + 2 ^ b2 * w.val) u.isLt]
  by_cases hi1 : i.val < b1
  · simp [hi1]
  · simp only [hi1, ↓reduceIte]
    rw [testBit_add_two_pow_mul v.val b2 (i.val - b1) w.val v.isLt]
    by_cases hi2 : i.val < b1 + b2
    · have hlt : i.val - b1 < b2 := by omega
      simp [hi2, hlt]
    · have hge : ¬ i.val - b1 < b2 := by omega
      simp only [hi2, hge, ↓reduceIte, Nat.sub_sub]
      by_cases hi3 : i.val < b1 + b2 + b3
      · simp [hi3]
      · simp only [hi3, ↓reduceIte]
        have hpow : 2 ^ b3 ≤ 2 ^ (i.val - (b1 + b2)) := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le w.isLt hpow)

/-- Party owner `0 (u), 1 (v), 2 (w)` for each input bit index `i : ℕ`. -/
def bitParty (b1 b2 i : ℕ) : ℕ :=
  if i < b1 then 0 else if i < b1 + b2 then 1 else 2

/-- Single-party bit evaluation helpers matching `split3Bits` for party 0, 1, 2. -/
def split3BitParty0 (b1 : ℕ) (u : Fin (2 ^ b1)) (i : ℕ) : Bool := Nat.testBit u.val i
def split3BitParty1 (b1 b2 : ℕ) (v : Fin (2 ^ b2)) (i : ℕ) : Bool := Nat.testBit v.val (i - b1)
def split3BitParty2 (b1 b2 b3 : ℕ) (w : Fin (2 ^ b3)) (i : ℕ) : Bool :=
  if i < b1 + b2 + b3 then Nat.testBit w.val (i - (b1 + b2)) else false

theorem split3Bits_eq_party (b1 b2 b3 N : ℕ)
    (u : Fin (2 ^ b1)) (v : Fin (2 ^ b2)) (w : Fin (2 ^ b3)) (i : Fin N) :
    split3Bits b1 b2 b3 N u v w i =
      if bitParty b1 b2 i.val = 0 then split3BitParty0 b1 u i.val
      else if bitParty b1 b2 i.val = 1 then split3BitParty1 b1 b2 v i.val
      else split3BitParty2 b1 b2 b3 w i.val := by
  rw [split3Bits_eq_pieces]
  unfold bitParty split3BitParty0 split3BitParty1 split3BitParty2
  by_cases h1 : i.val < b1
  · simp [h1]
  · by_cases h2 : i.val < b1 + b2
    · simp [h1, h2]
    · simp [h1, h2]

theorem bitParty_lt_three (b1 b2 i : ℕ) : bitParty b1 b2 i < 3 := by
  unfold bitParty; split_ifs <;> omega

/-! ### 3.1 Interactive 3-Party Deterministic NOF Protocol (`NOF3Protocol`) -/

/-- A genuine `c`-bit deterministic 3-party Number-on-Forehead (NOF) protocol on
`Fin X1 × Fin X2 × Fin X3`: in round `r : Fin c`, `speaker r : Fin 3` sees the OTHER two parties'
inputs and the transcript prefix `Fin r.val → Bool`, and broadcasts 1 bit; after `c` rounds `out`
maps the full `c`-bit transcript to `Bool`. -/
structure NOF3Protocol (X1 X2 X3 c : ℕ) where
  speaker : Fin c → Fin 3
  msg0 : (r : Fin c) → (Fin r.val → Bool) → Fin X2 → Fin X3 → Bool
  msg1 : (r : Fin c) → (Fin r.val → Bool) → Fin X1 → Fin X3 → Bool
  msg2 : (r : Fin c) → (Fin r.val → Bool) → Fin X1 → Fin X2 → Bool
  out : (Fin c → Bool) → Bool

/-- Step bit broadcast by `P` in round `r : Fin c` given transcript prefix `prev`. -/
def NOF3Protocol.stepBit {X1 X2 X3 c : ℕ} (P : NOF3Protocol X1 X2 X3 c)
    (r : Fin c) (prev : Fin r.val → Bool) (u : Fin X1) (v : Fin X2) (w : Fin X3) : Bool :=
  match P.speaker r with
  | ⟨0, _⟩ => P.msg0 r prev v w
  | ⟨1, _⟩ => P.msg1 r prev u w
  | ⟨2, _⟩ => P.msg2 r prev u v

/-- Prefix transcript of length `k ≤ c` generated by `P` on `(u, v, w)`. -/
def NOF3Protocol.prefixTr {X1 X2 X3 c : ℕ} (P : NOF3Protocol X1 X2 X3 c)
    (u : Fin X1) (v : Fin X2) (w : Fin X3) : (k : ℕ) → k ≤ c → (Fin k → Bool)
  | 0, _ => fun i => Fin.elim0 i
  | k + 1, hk =>
    let prev := P.prefixTr u v w k (Nat.le_of_succ_le hk)
    let bit := P.stepBit ⟨k, hk⟩ prev u v w
    fun i => if h : i.val < k then prev ⟨i.val, h⟩ else bit

/-- Full `c`-bit transcript of `P` on `(u, v, w)`. -/
def NOF3Protocol.transcript {X1 X2 X3 c : ℕ} (P : NOF3Protocol X1 X2 X3 c)
    (u : Fin X1) (v : Fin X2) (w : Fin X3) : Fin c → Bool :=
  P.prefixTr u v w c le_rfl

/-- Boolean output of `P` on `(u, v, w)`. -/
def NOF3Protocol.eval {X1 X2 X3 c : ℕ} (P : NOF3Protocol X1 X2 X3 c)
    (u : Fin X1) (v : Fin X2) (w : Fin X3) : Bool :=
  P.out (P.transcript u v w)

private theorem nof3_prefixTr_eq_iff {X1 X2 X3 c : ℕ} (P : NOF3Protocol X1 X2 X3 c)
    (u : Fin X1) (v : Fin X2) (w : Fin X3) (τ : Fin c → Bool) :
    ∀ (k : ℕ) (hk : k ≤ c),
      P.prefixTr u v w k hk = (fun i : Fin k => τ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ↔
        ∀ (j : ℕ) (hj : j < k),
          P.stepBit ⟨j, lt_of_lt_of_le hj hk⟩ (fun i : Fin j => τ ⟨i.val, lt_trans i.isLt (lt_of_lt_of_le hj hk)⟩)
            u v w = τ ⟨j, lt_of_lt_of_le hj hk⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk
    constructor
    · intro _ j hj; omega
    · intro _; funext i; exact Fin.elim0 i
  | succ k ih =>
    intro hk
    have hkle : k ≤ c := Nat.le_of_succ_le hk
    constructor
    · intro heq j hj
      have hprev : P.prefixTr u v w k hkle = (fun i : Fin k => τ ⟨i.val, lt_of_lt_of_le i.isLt hkle⟩) := by
        funext i
        have hi := congrFun heq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        dsimp only [NOF3Protocol.prefixTr] at hi
        rw [dite_eq_left i.isLt] at hi
        exact hi
      by_cases hjk : j < k
      · exact (ih hkle).mp hprev j hjk
      · have hjeq : j = k := by omega
        subst hjeq
        have hlast := congrFun heq ⟨j, Nat.lt_succ_self j⟩
        dsimp only [NOF3Protocol.prefixTr] at hlast
        rw [dite_eq_right (Nat.lt_irrefl j), hprev] at hlast
        exact hlast
    · intro hall
      have hprev : P.prefixTr u v w k hkle = (fun i : Fin k => τ ⟨i.val, lt_of_lt_of_le i.isLt hkle⟩) :=
        (ih hkle).mpr fun j hj => hall j (Nat.lt_succ_of_lt hj)
      funext i
      dsimp only [NOF3Protocol.prefixTr]
      by_cases hik : i.val < k
      · rw [dite_eq_left hik, hprev]
      · have hieq : i.val = k := by omega
        rw [dite_eq_right hik, hprev]
        have hstep := hall k (Nat.lt_succ_self k)
        have hfi : (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin c) = ⟨k, hk⟩ := Fin.ext hieq
        rw [hfi]; exact hstep

/-- **3-Party NOF Correlation Cap (`nof3_corr_le_two_pow_box3`):**
For ANY `c`-bit deterministic 3-party NOF protocol `P`, `‖corr3 T (boolSign ∘ P.eval)‖ ≤ 2^c · ‖T‖_{□³}`! -/
theorem nof3_corr_le_two_pow_box3 {X1 X2 X3 c : ℕ} (h1 : 0 < X1) (h2 : 0 < X2) (h3 : 0 < X3)
    (T : Fin X1 → Fin X2 → Fin X3 → ℂ) (P : NOF3Protocol X1 X2 X3 c) :
    ‖corr3 T (fun u v w => (boolSign (P.eval u v w) : ℂ))‖ ≤ (2 : ℝ) ^ c * box3Norm T := by
  classical
  -- Cylinder factors for each transcript `τ : Fin c → Bool`:
  let g1 : (Fin c → Bool) → Fin X2 → Fin X3 → ℂ := fun τ v w =>
    if ∀ r : Fin c, P.speaker r = ⟨0, by decide⟩ →
      P.msg0 r (fun i : Fin r.val => τ ⟨i.val, lt_trans i.isLt r.isLt⟩) v w = τ r
    then 1 else 0
  let g2 : (Fin c → Bool) → Fin X1 → Fin X3 → ℂ := fun τ u w =>
    if ∀ r : Fin c, P.speaker r = ⟨1, by decide⟩ →
      P.msg1 r (fun i : Fin r.val => τ ⟨i.val, lt_trans i.isLt r.isLt⟩) u w = τ r
    then 1 else 0
  let g3 : (Fin c → Bool) → Fin X1 → Fin X2 → ℂ := fun τ u v =>
    if ∀ r : Fin c, P.speaker r = ⟨2, by decide⟩ →
      P.msg2 r (fun i : Fin r.val => τ ⟨i.val, lt_trans i.isLt r.isLt⟩) u v = τ r
    then 1 else 0
  have hind : ∀ (τ : Fin c → Bool) (u : Fin X1) (v : Fin X2) (w : Fin X3),
      (if P.transcript u v w = τ then (1 : ℂ) else 0) = g1 τ v w * g2 τ u w * g3 τ u v := by
    intro τ u v w
    have hiff : P.transcript u v w = τ ↔
        (∀ r : Fin c, P.speaker r = ⟨0, by decide⟩ →
          P.msg0 r (fun i : Fin r.val => τ ⟨i.val, lt_trans i.isLt r.isLt⟩) v w = τ r) ∧
        (∀ r : Fin c, P.speaker r = ⟨1, by decide⟩ →
          P.msg1 r (fun i : Fin r.val => τ ⟨i.val, lt_trans i.isLt r.isLt⟩) u w = τ r) ∧
        (∀ r : Fin c, P.speaker r = ⟨2, by decide⟩ →
          P.msg2 r (fun i : Fin r.val => τ ⟨i.val, lt_trans i.isLt r.isLt⟩) u v = τ r) := by
      have h0 := nof3_prefixTr_eq_iff P u v w τ c le_rfl
      have htr : P.transcript u v w = τ ↔ P.prefixTr u v w c le_rfl = (fun i : Fin c => τ ⟨i.val, i.isLt⟩) := Iff.rfl
      rw [htr, h0]
      constructor
      · intro hall
        refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
        · have hs := hall r.val r.isLt; unfold NOF3Protocol.stepBit at hs; rw [hr] at hs; exact hs
        · have hs := hall r.val r.isLt; unfold NOF3Protocol.stepBit at hs; rw [hr] at hs; exact hs
        · have hs := hall r.val r.isLt; unfold NOF3Protocol.stepBit at hs; rw [hr] at hs; exact hs
      · rintro ⟨h0a, h1a, h2a⟩ j hj
        unfold NOF3Protocol.stepBit
        match hs : P.speaker ⟨j, hj⟩ with
        | ⟨0, _⟩ => exact h0a ⟨j, hj⟩ hs
        | ⟨1, _⟩ => exact h1a ⟨j, hj⟩ hs
        | ⟨2, _⟩ => exact h2a ⟨j, hj⟩ hs
    dsimp only [g1, g2, g3]
    by_cases hA : ∀ r : Fin c, P.speaker r = ⟨0, by decide⟩ →
        P.msg0 r (fun i : Fin r.val => τ ⟨i.val, lt_trans i.isLt r.isLt⟩) v w = τ r <;>
    by_cases hB : ∀ r : Fin c, P.speaker r = ⟨1, by decide⟩ →
        P.msg1 r (fun i : Fin r.val => τ ⟨i.val, lt_trans i.isLt r.isLt⟩) u w = τ r <;>
    by_cases hC : ∀ r : Fin c, P.speaker r = ⟨2, by decide⟩ →
        P.msg2 r (fun i : Fin r.val => τ ⟨i.val, lt_trans i.isLt r.isLt⟩) u v = τ r
    · rw [ite_eq_left (hiff.mpr ⟨hA, hB, hC⟩), ite_eq_left hA, ite_eq_left hB, ite_eq_left hC]; ring
    · rw [ite_eq_right (fun h => hC (hiff.mp h).2.2), ite_eq_right hC]; ring
    · rw [ite_eq_right (fun h => hB (hiff.mp h).2.1), ite_eq_right hB]; ring
    · rw [ite_eq_right (fun h => hB (hiff.mp h).2.1), ite_eq_right hB]; ring
    · rw [ite_eq_right (fun h => hA (hiff.mp h).1), ite_eq_right hA]; ring
    · rw [ite_eq_right (fun h => hA (hiff.mp h).1), ite_eq_right hA]; ring
    · rw [ite_eq_right (fun h => hA (hiff.mp h).1), ite_eq_right hA]; ring
    · rw [ite_eq_right (fun h => hA (hiff.mp h).1), ite_eq_right hA]; ring
  have hdecomp : corr3 T (fun u v w => (boolSign (P.eval u v w) : ℂ)) =
      ∑ τ : Fin c → Bool, (boolSign (P.out τ) : ℂ) * corr3 T (fun u v w => g1 τ v w * g2 τ u w * g3 τ u v) := by
    unfold corr3
    have hpt : ∀ u v w, T u v w * (boolSign (P.eval u v w) : ℂ) =
        ∑ τ : Fin c → Bool, (boolSign (P.out τ) : ℂ) * (T u v w * (g1 τ v w * g2 τ u w * g3 τ u v)) := by
      intro u v w
      have hs : (boolSign (P.eval u v w) : ℂ) =
          ∑ τ : Fin c → Bool, (boolSign (P.out τ) : ℂ) * (if P.transcript u v w = τ then (1 : ℂ) else 0) := by
        rw [Finset.sum_eq_single (P.transcript u v w)]
        · simp [NOF3Protocol.eval]
        · intro τ _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [hind τ u v w]; ring
    simp_rw [hpt]
    have hswap3 : (∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, ∑ τ : Fin c → Bool,
          (boolSign (P.out τ) : ℂ) * (T u v w * (g1 τ v w * g2 τ u w * g3 τ u v))) =
        ∑ τ : Fin c → Bool, (boolSign (P.out τ) : ℂ) *
          (∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, T u v w * (g1 τ v w * g2 τ u w * g3 τ u v)) := by
      calc _ = ∑ u : Fin X1, ∑ v : Fin X2, ∑ τ : Fin c → Bool, ∑ w : Fin X3, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u : Fin X1, ∑ τ : Fin c → Bool, ∑ v : Fin X2, ∑ w : Fin X3, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ τ : Fin c → Bool, ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, _ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun τ _ => by simp_rw [← Finset.mul_sum]
    rw [hswap3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => by ring
  rw [hdecomp]
  have hg1 : ∀ τ v w, ‖g1 τ v w‖ ≤ 1 := fun τ v w => by dsimp only [g1]; split_ifs <;> simp
  have hg2 : ∀ τ u w, ‖g2 τ u w‖ ≤ 1 := fun τ u w => by dsimp only [g2]; split_ifs <;> simp
  have hg3 : ∀ τ u v, ‖g3 τ u v‖ ≤ 1 := fun τ u v => by dsimp only [g3]; split_ifs <;> simp
  calc ‖∑ τ : Fin c → Bool, (boolSign (P.out τ) : ℂ) * corr3 T (fun u v w => g1 τ v w * g2 τ u w * g3 τ u v)‖
      ≤ ∑ τ : Fin c → Bool, ‖(boolSign (P.out τ) : ℂ) * corr3 T (fun u v w => g1 τ v w * g2 τ u w * g3 τ u v)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _τ : Fin c → Bool, box3Norm T := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [norm_mul]
        have hbs : ‖(boolSign (P.out τ) : ℂ)‖ = 1 := by unfold boolSign; cases P.out τ <;> simp
        rw [hbs, one_mul]
        exact corr3_cyl_norm_le h1 h2 h3 T (g1 τ) (g2 τ) (g3 τ) (hg1 τ) (hg2 τ) (hg3 τ)
    _ = (2 : ℝ) ^ c * box3Norm T := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-! ### 3.2 Degree-2 Circuit Models (`IntPTF2`, `RealPTF2`, `MajOfIntPTF2`, `MajOfRealPTF2`, `Poly2F2`, `MajOfPoly2`, `SymOfAnd2`) -/

/-- Integer-weight degree-2 polynomial threshold gate (`PTF₂^W`) on `Cube N`. -/
structure IntPTF2 (N : ℕ) where
  wLin : Fin N → ℤ
  wQuad : Fin N → Fin N → ℤ
  θ : ℤ

def IntPTF2.poly {N : ℕ} (g : IntPTF2 N) (x : Cube N) : ℤ :=
  (∑ i : Fin N, if x i then g.wLin i else 0) +
  (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val ∧ x i ∧ x j then g.wQuad i j else 0)

def IntPTF2.weightSum {N : ℕ} (g : IntPTF2 N) : ℕ :=
  (∑ i : Fin N, (g.wLin i).natAbs) +
  (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val then (g.wQuad i j).natAbs else 0)

def IntPTF2.eval {N : ℕ} (g : IntPTF2 N) (x : Cube N) : Bool :=
  decide (g.θ ≤ g.poly x)

/-- Arbitrary-real-weight degree-2 polynomial threshold gate (`RealPTF₂`) on `Cube N`. -/
structure RealPTF2 (N : ℕ) where
  wLin : Fin N → ℝ
  wQuad : Fin N → Fin N → ℝ
  θ : ℝ

def RealPTF2.poly {N : ℕ} (g : RealPTF2 N) (x : Cube N) : ℝ :=
  (∑ i : Fin N, if x i then g.wLin i else 0) +
  (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val ∧ x i ∧ x j then g.wQuad i j else 0)

noncomputable def RealPTF2.eval {N : ℕ} (g : RealPTF2 N) (x : Cube N) : Bool := by
  classical
  exact decide (g.θ ≤ g.poly x)

/-- Depth-2 `MAJ_s ∘ PTF₂^W` circuit with arbitrary integer majority threshold `θ : ℤ`. -/
structure MajOfIntPTF2 (N s W : ℕ) where
  gates : Fin s → IntPTF2 N
  weight_le : ∀ j : Fin s, (gates j).weightSum ≤ W
  θ : ℤ

def MajOfIntPTF2.eval {N s W : ℕ} (C : MajOfIntPTF2 N s W) (x : Cube N) : Bool :=
  decide (C.θ ≤ ∑ j : Fin s, if (C.gates j).eval x then (1 : ℤ) else 0)

/-- Depth-2 `MAJ_s ∘ RealPTF₂` circuit (completely unrestricted real weights on all bottom `PTF₂` gates!). -/
structure MajOfRealPTF2 (N s : ℕ) where
  gates : Fin s → RealPTF2 N
  θ : ℤ

noncomputable def MajOfRealPTF2.eval {N s : ℕ} (C : MajOfRealPTF2 N s) (x : Cube N) : Bool :=
  decide (C.θ ≤ ∑ j : Fin s, if (C.gates j).eval x then (1 : ℤ) else 0)

/-- Degree-2 `𝔽₂`-polynomial (`Poly₂` / `XOR ∘ AND₂`) gate on `Cube N`. -/
structure Poly2F2 (N : ℕ) where
  c0 : ZMod 2
  cLin : Fin N → ZMod 2
  cQuad : Fin N → Fin N → ZMod 2

def Poly2F2.poly {N : ℕ} (g : Poly2F2 N) (x : Cube N) : ZMod 2 :=
  g.c0 + (∑ i : Fin N, if x i then g.cLin i else 0) +
  (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val ∧ x i ∧ x j then g.cQuad i j else 0)

def Poly2F2.eval {N : ℕ} (g : Poly2F2 N) (x : Cube N) : Bool :=
  decide (g.poly x = 1)

/-- Depth-2 `MAJ_s ∘ Poly₂` circuit with arbitrary integer majority threshold `θ : ℤ`. -/
structure MajOfPoly2 (N s : ℕ) where
  gates : Fin s → Poly2F2 N
  θ : ℤ

def MajOfPoly2.eval {N s : ℕ} (C : MajOfPoly2 N s) (x : Cube N) : Bool :=
  decide (C.θ ≤ ∑ j : Fin s, if (C.gates j).eval x then (1 : ℤ) else 0)

/-- Fan-in-2 `AND₂` gate over two literals on `Cube N` (allowing negation of either input). -/
structure And2Gate (N : ℕ) where
  i1 : Fin N
  neg1 : Bool
  i2 : Fin N
  neg2 : Bool

def And2Gate.eval {N : ℕ} (g : And2Gate N) (x : Cube N) : Bool :=
  (xor (x g.i1) g.neg1) && (xor (x g.i2) g.neg2)

/-- Depth-2 `SYM ∘ AND₂` circuit with `s` `AND₂` gates and an arbitrary symmetric top gate `top : Fin (s + 1) → Bool`. -/
structure SymOfAnd2 (N s : ℕ) where
  gates : Fin s → And2Gate N
  top : Fin (s + 1) → Bool

def SymOfAnd2.count {N s : ℕ} (C : SymOfAnd2 N s) (x : Cube N) : Fin (s + 1) :=
  ⟨∑ j : Fin s, if (C.gates j).eval x then 1 else 0, by
    have hle : (∑ j : Fin s, if (C.gates j).eval x then 1 else 0) ≤ s := by
      calc _ ≤ ∑ _j : Fin s, 1 := Finset.sum_le_sum fun j _ => by split_ifs <;> omega
        _ = s := by simp
    omega⟩

def SymOfAnd2.eval {N s : ℕ} (C : SymOfAnd2 N s) (x : Cube N) : Bool :=
  C.top (C.count x)

/-! ### 3.3 Method 2A: Exact Odd-Harmonic Step `L₁` Bound & `PTF₂^W` Cylinder Correlation Cap -/

/-- Exact odd-harmonic step `L₁` norm bound:
`(1 / (2W + 1)) ∑_{r=0}^{2W} 1 / sin((2r + 1) π / (2 (2W + 1))) ≤ (2 / π) log(4 W + 1) + 3 / 2`
for EVERY `W : ℕ` (including `W = 0`)! -/
theorem stepL1_oddHarmonic_le (W : ℕ) :
    (1 / ((2 * W + 1 : ℕ) : ℝ)) *
      ∑ r ∈ Finset.range (2 * W + 1),
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * ((2 * W + 1 : ℕ) : ℝ))) ≤
      (2 / Real.pi) * Real.log (4 * (W : ℝ) + 1) + 3 / 2 := by
  by_cases hW0 : W = 0
  · subst hW0
    simp only [mul_zero, zero_add, Nat.cast_one, div_one, one_mul, Finset.range_one,
      Finset.sum_singleton, Nat.cast_zero, mul_one, Real.sin_pi_div_two, Real.log_one]
    norm_num
  · have hW1 : 1 ≤ W := Nat.pos_of_ne_zero hW0
    set m : ℕ := 2 * W + 1
    have hm3 : 3 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
    -- Split `range (2W + 1)` into `range W` + `{W}` + `Ico (W + 1) (2W + 1)`!
    have hpart : Finset.range m = (Finset.range W ∪ {W}) ∪ Finset.Ico (W + 1) m := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
    have hd1 : Disjoint (Finset.range W) {W} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega
    have hd2 : Disjoint (Finset.range W ∪ {W}) (Finset.Ico (W + 1) m) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
    have hmid : 1 / Real.sin ((2 * (W : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) = 1 := by
      have hmR : (m : ℝ) = 2 * (W : ℝ) + 1 := by exact_mod_cast rfl
      rw [hmR, show (2 * (W : ℝ) + 1) * Real.pi / (2 * (2 * (W : ℝ) + 1)) = Real.pi / 2 by
        field_simp [(by positivity : (0 : ℝ) < 2 * (W : ℝ) + 1).ne'], Real.sin_pi_div_two, div_one]
    have hmirror : (∑ r ∈ Finset.Ico (W + 1) m,
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) =
        ∑ k ∈ Finset.range W,
          1 / Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) := by
      refine Finset.sum_bij (fun r _ => 2 * W - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
      · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨2 * W - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        have hri := Finset.mem_Ico.mp hr
        have hang : (2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)) =
            Real.pi - (2 * ((2 * W - r : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ)) := by
          rw [Nat.cast_sub (by omega), show (m : ℝ) = 2 * (W : ℝ) + 1 by exact_mod_cast rfl]
          push_cast; field_simp [(by positivity : (0 : ℝ) < 2 * (W : ℝ) + 1).ne']; ring
        rw [hang, Real.sin_pi_sub]
    have hsum_eq : (∑ r ∈ Finset.range m,
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) =
        1 + 2 * ∑ k ∈ Finset.range W,
          1 / Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) := by
      rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, hmid, hmirror]; ring
    rw [hsum_eq]
    have hterm : ∀ k ∈ Finset.range W,
        1 / Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) ≤
          (2 * (m : ℝ) / Real.pi) * (1 / (2 * (k : ℝ) + 1)) +
          (Real.pi / (7 * (m : ℝ))) * (2 * (k : ℝ) + 1) := fun k hk => by
      have hkW : k < W := Finset.mem_range.mp hk
      set θ : ℝ := (2 * (k : ℝ) + 1) * Real.pi / (2 * (m : ℝ))
      have hθ_pos : 0 < θ := by positivity
      have hθ_le : θ ≤ Real.pi / 2 := by
        dsimp only [θ]; rw [div_le_div_iff₀ (by positivity) two_pos]
        have hle : 2 * (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ m)
        nlinarith [Real.pi_pos]
      refine (inv_sin_le_inv_add_two_sevenths hθ_pos hθ_le).trans_eq ?_
      dsimp only [θ]
      field_simp [hm_pos.ne', Real.pi_ne_zero, (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1).ne']
    have hsum_odd : ∑ k ∈ Finset.range W, (2 * (k : ℝ) + 1) = (W : ℝ) ^ 2 := by
      clear hW0 hW1 hm3 hm_pos hW_pos hpart hd1 hd2 hmid hmirror hsum_eq hterm
      induction W with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hharm : ∑ k ∈ Finset.range W, (1 : ℝ) / (2 * (k : ℝ) + 1) ≤ 1 + (1 / 2) * Real.log (W : ℝ) := by
      have h0 : Finset.range W = insert 0 (Finset.Ico 1 W) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h0, Finset.sum_insert (by simp)]
      have htail : ∑ k ∈ Finset.Ico 1 W, (1 : ℝ) / (2 * (k : ℝ) + 1) ≤ (1 / 2) * Real.log (W : ℝ) := by
        have ht : ∀ k ∈ Finset.Ico 1 W, (1 : ℝ) / (2 * (k : ℝ) + 1) ≤
            (1 / 2) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := fun k hk => by
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have h2 := two_div_odd_le_log_ratio k hk1
          have hdiv : (2 : ℝ) / (2 * (k : ℝ) + 1) = 2 * ((1 : ℝ) / (2 * (k : ℝ) + 1)) := by ring
          rw [Nat.cast_add, Nat.cast_one]; linarith
        calc _ ≤ ∑ k ∈ Finset.Ico 1 W, (1 / 2) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) :=
              Finset.sum_le_sum ht
          _ = (1 / 2) * ∑ k ∈ Finset.Ico 1 W, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) :=
              (Finset.mul_sum _ _ _).symm
          _ = (1 / 2) * (Real.log (W : ℝ) - Real.log ((1 : ℕ) : ℝ)) := by
              rw [sum_Ico_sub_succ (fun r : ℕ => Real.log (r : ℝ)) hW1]
          _ = (1 / 2) * Real.log (W : ℝ) := by simp
      have h0v : (1 : ℝ) / (2 * ((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
      rw [h0v]; linarith
    have hlogW : Real.log (W : ℝ) ≤ Real.log (4 * (W : ℝ) + 1) - 2 * Real.log 2 := by
      have h4W : Real.log (4 * (W : ℝ)) ≤ Real.log (4 * (W : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) hW_pos.ne'] at h4W
      conv_lhs at h4W => rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num]
      rw [Real.log_pow] at h4W
      push_cast at h4W; linarith
    have hWm : ((W : ℝ) / (m : ℝ)) ^ 2 ≤ 1 / 4 := by
      have h1 : (W : ℝ) / (m : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hm_pos two_pos]
        have : 2 * (W : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * W ≤ m)
        linarith
      calc ((W : ℝ) / (m : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 1 / 4 := by norm_num
    have h1m : 1 / (m : ℝ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm3)
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hlog2_lo : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_hi : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
    have hconst : (1 / 3 : ℝ) + (4 / Real.pi) * (1 - Real.log 2) + (2 * Real.pi / 7) * (1 / 4) ≤ 3 / 2 := by
      have h4pi_log : (4 / Real.pi) * (1 - Real.log 2) ≤ 0.40 := by
        have h1 : 1 - Real.log 2 ≤ 0.307 := by linarith
        have h1nn : 0 ≤ 1 - Real.log 2 := by linarith
        have h2 : 4 / Real.pi ≤ 1.274 := by rw [div_le_iff₀ Real.pi_pos]; linarith
        have h2nn : 0 ≤ 4 / Real.pi := by positivity
        nlinarith
      nlinarith [Real.pi_pos]
    calc (1 / (m : ℝ)) * (1 + 2 * ∑ k ∈ Finset.range W,
            1 / Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (2 * (m : ℝ))))
        ≤ (1 / (m : ℝ)) * (1 + 2 * ∑ k ∈ Finset.range W,
            ((2 * (m : ℝ) / Real.pi) * (1 / (2 * (k : ℝ) + 1)) +
              (Real.pi / (7 * (m : ℝ))) * (2 * (k : ℝ) + 1))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum hterm) zero_le_two)) (by positivity)
      _ = 1 / (m : ℝ) + (4 / Real.pi) * (∑ k ∈ Finset.range W, (1 : ℝ) / (2 * (k : ℝ) + 1)) +
            (2 * Real.pi / 7) * ((W : ℝ) / (m : ℝ)) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_odd]
          field_simp [hm_pos.ne', Real.pi_ne_zero]; ring
      _ ≤ 1 / 3 + (4 / Real.pi) * (1 + (1 / 2) * (Real.log (4 * (W : ℝ) + 1) - 2 * Real.log 2)) +
            (2 * Real.pi / 7) * (1 / 4) := by
          have h1 : (4 / Real.pi) * (∑ k ∈ Finset.range W, (1 : ℝ) / (2 * (k : ℝ) + 1)) ≤
              (4 / Real.pi) * (1 + (1 / 2) * (Real.log (4 * (W : ℝ) + 1) - 2 * Real.log 2)) :=
            mul_le_mul_of_nonneg_left (hharm.trans (by linarith only [hlogW])) (by positivity)
          have h2 : (2 * Real.pi / 7) * ((W : ℝ) / (m : ℝ)) ^ 2 ≤ (2 * Real.pi / 7) * (1 / 4) :=
            mul_le_mul_of_nonneg_left hWm (by positivity)
          linarith only [h1m, h1, h2]
      _ = (2 / Real.pi) * Real.log (4 * (W : ℝ) + 1) +
            ((1 / 3 : ℝ) + (4 / Real.pi) * (1 - Real.log 2) + (2 * Real.pi / 7) * (1 / 4)) := by ring
      _ ≤ (2 / Real.pi) * Real.log (4 * (W : ℝ) + 1) + 3 / 2 := by linarith

/-- Every quadratic integer polynomial `g.poly (split3Bits b1 b2 b3 N u v w)` splits as an EXACT
sum `Q_vw(v, w) + Q_wu(u, w) + Q_uv(u, v)` of 3 two-party functions! -/
theorem intPTF2_poly_split3 {b1 b2 b3 N : ℕ} (g : IntPTF2 N) :
    ∃ (Q_vw : Fin (2 ^ b2) → Fin (2 ^ b3) → ℤ)
      (Q_wu : Fin (2 ^ b1) → Fin (2 ^ b3) → ℤ)
      (Q_uv : Fin (2 ^ b1) → Fin (2 ^ b2) → ℤ),
      ∀ u v w, g.poly (split3Bits b1 b2 b3 N u v w) = Q_vw v w + Q_wu u w + Q_uv u v := by
  let b_uv : Fin (2 ^ b1) → Fin (2 ^ b2) → Fin N → Bool := fun u v i =>
    if bitParty b1 b2 i.val = 0 then split3BitParty0 b1 u i.val
    else split3BitParty1 b1 b2 v i.val
  let b_vw : Fin (2 ^ b2) → Fin (2 ^ b3) → Fin N → Bool := fun v w i =>
    if bitParty b1 b2 i.val = 1 then split3BitParty1 b1 b2 v i.val
    else split3BitParty2 b1 b2 b3 w i.val
  let b_wu : Fin (2 ^ b1) → Fin (2 ^ b3) → Fin N → Bool := fun u w i =>
    if bitParty b1 b2 i.val = 0 then split3BitParty0 b1 u i.val
    else split3BitParty2 b1 b2 b3 w i.val
  let Q_uv : Fin (2 ^ b1) → Fin (2 ^ b2) → ℤ := fun u v =>
    (∑ i : Fin N, if bitParty b1 b2 i.val ≠ 2 ∧ b_uv u v i then g.wLin i else 0) +
    (∑ i : Fin N, ∑ j : Fin N,
      if i.val < j.val ∧ bitParty b1 b2 i.val ≠ 2 ∧ bitParty b1 b2 j.val ≠ 2 ∧
        b_uv u v i ∧ b_uv u v j then g.wQuad i j else 0)
  let Q_vw : Fin (2 ^ b2) → Fin (2 ^ b3) → ℤ := fun v w =>
    (∑ i : Fin N, if bitParty b1 b2 i.val = 2 ∧ b_vw v w i then g.wLin i else 0) +
    (∑ i : Fin N, ∑ j : Fin N,
      if i.val < j.val ∧ (bitParty b1 b2 i.val = 2 ∨ bitParty b1 b2 j.val = 2) ∧
        bitParty b1 b2 i.val ≠ 0 ∧ bitParty b1 b2 j.val ≠ 0 ∧
        b_vw v w i ∧ b_vw v w j then g.wQuad i j else 0)
  let Q_wu : Fin (2 ^ b1) → Fin (2 ^ b3) → ℤ := fun u w =>
    ∑ i : Fin N, ∑ j : Fin N,
      if i.val < j.val ∧ (bitParty b1 b2 i.val = 2 ∨ bitParty b1 b2 j.val = 2) ∧
        (bitParty b1 b2 i.val = 0 ∨ bitParty b1 b2 j.val = 0) ∧
        b_wu u w i ∧ b_wu u w j then g.wQuad i j else 0
  refine ⟨Q_vw, Q_wu, Q_uv, fun u v w => ?_⟩
  have hbit_uv : ∀ i : Fin N, bitParty b1 b2 i.val ≠ 2 →
      b_uv u v i = split3Bits b1 b2 b3 N u v w i := fun i hi => by
    rw [split3Bits_eq_party]; dsimp only [b_uv]
    have hlt := bitParty_lt_three b1 b2 i.val
    rcases (by omega : bitParty b1 b2 i.val = 0 ∨ bitParty b1 b2 i.val = 1) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hbit_vw : ∀ i : Fin N, bitParty b1 b2 i.val ≠ 0 →
      b_vw v w i = split3Bits b1 b2 b3 N u v w i := fun i hi => by
    rw [split3Bits_eq_party]; dsimp only [b_vw]
    have hlt := bitParty_lt_three b1 b2 i.val
    rcases (by omega : bitParty b1 b2 i.val = 1 ∨ bitParty b1 b2 i.val = 2) with h1 | h2
    · simp [h1]
    · simp [h2]
  have hbit_wu : ∀ i : Fin N, bitParty b1 b2 i.val ≠ 1 →
      b_wu u w i = split3Bits b1 b2 b3 N u v w i := fun i hi => by
    rw [split3Bits_eq_party]; dsimp only [b_wu]
    have hlt := bitParty_lt_three b1 b2 i.val
    rcases (by omega : bitParty b1 b2 i.val = 0 ∨ bitParty b1 b2 i.val = 2) with h0 | h2
    · simp [h0]
    · simp [h2]
  have hlin : (∑ i : Fin N, if split3Bits b1 b2 b3 N u v w i then g.wLin i else 0) =
      (∑ i : Fin N, if bitParty b1 b2 i.val = 2 ∧ b_vw v w i then g.wLin i else 0) +
      (∑ i : Fin N, if bitParty b1 b2 i.val ≠ 2 ∧ b_uv u v i then g.wLin i else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h2 : bitParty b1 b2 i.val = 2
    · rw [hbit_vw i (by omega)]; by_cases hb : split3Bits b1 b2 b3 N u v w i <;> simp [h2, hb]
    · rw [hbit_uv i h2]; by_cases hb : split3Bits b1 b2 b3 N u v w i <;> simp [h2, hb]
  have hquad : (∑ i : Fin N, ∑ j : Fin N,
        if i.val < j.val ∧ split3Bits b1 b2 b3 N u v w i ∧ split3Bits b1 b2 b3 N u v w j then g.wQuad i j else 0) =
      (∑ i : Fin N, ∑ j : Fin N,
        if i.val < j.val ∧ (bitParty b1 b2 i.val = 2 ∨ bitParty b1 b2 j.val = 2) ∧
          bitParty b1 b2 i.val ≠ 0 ∧ bitParty b1 b2 j.val ≠ 0 ∧
          b_vw v w i ∧ b_vw v w j then g.wQuad i j else 0) +
      (∑ i : Fin N, ∑ j : Fin N,
        if i.val < j.val ∧ (bitParty b1 b2 i.val = 2 ∨ bitParty b1 b2 j.val = 2) ∧
          (bitParty b1 b2 i.val = 0 ∨ bitParty b1 b2 j.val = 0) ∧
          b_wu u w i ∧ b_wu u w j then g.wQuad i j else 0) +
      (∑ i : Fin N, ∑ j : Fin N,
        if i.val < j.val ∧ bitParty b1 b2 i.val ≠ 2 ∧ bitParty b1 b2 j.val ≠ 2 ∧
          b_uv u v i ∧ b_uv u v j then g.wQuad i j else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi_lt := bitParty_lt_three b1 b2 i.val
    have hj_lt := bitParty_lt_three b1 b2 j.val
    rcases (by omega : bitParty b1 b2 i.val = 0 ∨ bitParty b1 b2 i.val = 1 ∨ bitParty b1 b2 i.val = 2) with hi | hi | hi <;>
    rcases (by omega : bitParty b1 b2 j.val = 0 ∨ bitParty b1 b2 j.val = 1 ∨ bitParty b1 b2 j.val = 2) with hj | hj | hj
    · rw [hbit_uv i (by omega), hbit_uv j (by omega)]; simp [hi, hj]
    · rw [hbit_uv i (by omega), hbit_uv j (by omega)]; simp [hi, hj]
    · rw [hbit_wu i (by omega), hbit_wu j (by omega)]; simp [hi, hj]
    · rw [hbit_uv i (by omega), hbit_uv j (by omega)]; simp [hi, hj]
    · rw [hbit_uv i (by omega), hbit_uv j (by omega)]; simp [hi, hj]
    · rw [hbit_vw i (by omega), hbit_vw j (by omega)]; simp [hi, hj]
    · rw [hbit_wu i (by omega), hbit_wu j (by omega)]; simp [hi, hj]
    · rw [hbit_vw i (by omega), hbit_vw j (by omega)]; simp [hi, hj]
    · rw [hbit_vw i (by omega), hbit_vw j (by omega)]; simp [hi, hj]
  unfold IntPTF2.poly; dsimp only [Q_vw, Q_wu, Q_uv]; rw [hlin, hquad]; ring

private theorem intPTF2_poly_abs_le_weightSum {N : ℕ} (g : IntPTF2 N) (x : Cube N) :
    |g.poly x| ≤ (g.weightSum : ℤ) := by
  unfold IntPTF2.poly IntPTF2.weightSum
  have h1 : |∑ i : Fin N, if x i then g.wLin i else 0| ≤ ∑ i : Fin N, ((g.wLin i).natAbs : ℤ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs
    · exact le_of_eq (Int.abs_eq_natAbs _)
    · simp
  have h2 : |∑ i : Fin N, ∑ j : Fin N, if i.val < j.val ∧ x i ∧ x j then g.wQuad i j else 0| ≤
      ∑ i : Fin N, ∑ j : Fin N, if i.val < j.val then ((g.wQuad i j).natAbs : ℤ) else 0 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    by_cases hij : i.val < j.val
    · by_cases hxi : x i = true <;> by_cases hxj : x j = true
      · simp only [hij, hxi, hxj, and_self, ↓reduceIte]; exact le_of_eq (Int.abs_eq_natAbs _)
      · simp [hij, hxi, hxj]
      · simp [hij, hxi, hxj]
      · simp [hij, hxi, hxj]
    · simp [hij]
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  have h3 : (∑ i : Fin N, ((∑ j : Fin N, if i.val < j.val then (g.wQuad i j).natAbs else 0 : ℕ) : ℤ)) =
      ∑ i : Fin N, ∑ j : Fin N, if i.val < j.val then ((g.wQuad i j).natAbs : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [h3]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem oddHarmonic_step_complex_decomp {W : ℕ} {θ q1 q2 q3 : ℤ}
    (hlo : -((2 * W + 1 : ℕ) : ℤ) ≤ q1 + q2 + q3 - θ)
    (hhi : q1 + q2 + q3 - θ < ((2 * W + 1 : ℕ) : ℤ)) :
    let m : ℕ := 2 * W + 1
    let ω : ℕ → ℝ := fun r => (2 * (r : ℝ) + 1) * Real.pi / (m : ℝ)
    let den : ℕ → ℝ := fun r => Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)));
    -(boolSign (decide (θ ≤ q1 + q2 + q3)) : ℂ) =
      ∑ r ∈ Finset.range m,
        (((1 / (m : ℝ)) / den r : ℝ) : ℂ) *
          (((2 * Complex.I)⁻¹ : ℂ) *
            (Complex.exp (((ω r * (1 / 2 - (θ : ℝ)) : ℝ) : ℂ) * Complex.I) *
               (Complex.exp (((ω r * (q1 : ℝ) : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((ω r * (q2 : ℝ) : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((ω r * (q3 : ℝ) : ℝ) : ℂ) * Complex.I)) -
             Complex.exp (((-(ω r * (1 / 2 - (θ : ℝ))) : ℝ) : ℂ) * Complex.I) *
               (Complex.exp (((-(ω r * (q1 : ℝ)) : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((-(ω r * (q2 : ℝ)) : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((-(ω r * (q3 : ℝ)) : ℝ) : ℂ) * Complex.I)))) := by
  extract_lets m ω den
  set d : ℤ := q1 + q2 + q3 - θ
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hreal : -((boolSign (decide (θ ≤ q1 + q2 + q3)) : ℤ) : ℝ) =
      (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, Real.sin (ω r * ((d : ℝ) + 1 / 2)) / den r := by
    have h1s := oddHarmonic_step_eq hm1 hlo hhi
    have hsign : (if 0 ≤ d then (1 : ℝ) else -1) = -((boolSign (decide (θ ≤ q1 + q2 + q3)) : ℤ) : ℝ) := by
      unfold boolSign
      by_cases hge : θ ≤ q1 + q2 + q3
      · have hd0 : 0 ≤ d := by dsimp only [d]; omega
        simp [hge, hd0]
      · have hd0 : ¬ 0 ≤ d := by dsimp only [d]; omega
        simp [hge, hd0]
    rw [← hsign, ← h1s]
    apply congrArg ((1 / (m : ℝ)) * ·)
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [ω, den]
    have harg : (2 * (r : ℝ) + 1) * Real.pi * ((d : ℝ) + 1 / 2) / (m : ℝ) =
        (2 * (r : ℝ) + 1) * Real.pi / (m : ℝ) * ((d : ℝ) + 1 / 2) := by ring
    rw [harg]
  have hrealC : -(boolSign (decide (θ ≤ q1 + q2 + q3)) : ℂ) =
      ((1 / (m : ℝ) : ℝ) : ℂ) * ∑ r ∈ Finset.range m,
        ((Real.sin (ω r * ((d : ℝ) + 1 / 2)) : ℝ) : ℂ) / ((den r : ℝ) : ℂ) := by
    have hcast : ∀ b : Bool, -(boolSign b : ℂ) = ((-((boolSign b : ℤ) : ℝ) : ℝ) : ℂ) := fun b => by
      simp only [Complex.ofReal_neg, Complex.ofReal_intCast]
    rw [hcast, hreal, Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1; refine Finset.sum_congr rfl fun r _ => by rw [Complex.ofReal_div]
  rw [hrealC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hd_split : (d : ℝ) + 1 / 2 = (1 / 2 - (θ : ℝ)) + (q1 : ℝ) + (q2 : ℝ) + (q3 : ℝ) := by
    dsimp only [d]; push_cast; ring
  have hsin_exp : ((Real.sin (ω r * ((d : ℝ) + 1 / 2)) : ℝ) : ℂ) =
      ((2 * Complex.I)⁻¹ : ℂ) *
        (Complex.exp (((ω r * ((d : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I) -
         Complex.exp (((-(ω r * ((d : ℝ) + 1 / 2)) : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_sin, Complex.sin, neg_mul, mul_inv, Complex.inv_I]
    have h2 : (↑(-(ω r * ((d : ℝ) + 1 / 2))) : ℂ) * Complex.I =
        -(↑(ω r * ((d : ℝ) + 1 / 2)) * Complex.I) := by push_cast; ring
    rw [h2]; ring
  have hexp_pos : Complex.exp (((ω r * ((d : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((ω r * (1 / 2 - (θ : ℝ)) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((ω r * (q1 : ℝ) : ℝ) : ℂ) * Complex.I) *
         Complex.exp (((ω r * (q2 : ℝ) : ℝ) : ℂ) * Complex.I) *
         Complex.exp (((ω r * (q3 : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hd_split]; congr 1; push_cast; ring
  have hexp_neg : Complex.exp (((-(ω r * ((d : ℝ) + 1 / 2)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-(ω r * (1 / 2 - (θ : ℝ))) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((-(ω r * (q1 : ℝ)) : ℝ) : ℂ) * Complex.I) *
         Complex.exp (((-(ω r * (q2 : ℝ)) : ℝ) : ℂ) * Complex.I) *
         Complex.exp (((-(ω r * (q3 : ℝ)) : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hd_split]; congr 1; push_cast; ring
  rw [hsin_exp, hexp_pos, hexp_neg]
  simp only [Complex.ofReal_div, Complex.ofReal_one]
  ring

/-- **Method 2A (`PTF₂^W` Odd-Harmonic Fourier Cylinder Bound, Exact Constant `1`):**
For EVERY integer-weight `g : IntPTF2 N` with `g.weightSum ≤ W` and arbitrary threshold `g.θ : ℤ`:
`‖corr3 T (boolSign ∘ g.eval ∘ split3Bits)‖ ≤ ((2 / π) log(4 W + 1) + 3 / 2) · ‖T‖_{□³}`! -/
theorem ptf2_weight_corr_le_logW_box3 {b1 b2 b3 N W : ℕ}
    (T : Fin (2 ^ b1) → Fin (2 ^ b2) → Fin (2 ^ b3) → ℂ)
    (g : IntPTF2 N) (hW : g.weightSum ≤ W) :
    ‖corr3 T (fun u v w => (boolSign (g.eval (split3Bits b1 b2 b3 N u v w)) : ℂ))‖ ≤
      ((2 / Real.pi) * Real.log (4 * (W : ℝ) + 1) + 3 / 2) * box3Norm T := by
  have h1 : 0 < 2 ^ b1 := Nat.two_pow_pos b1
  have h2 : 0 < 2 ^ b2 := Nat.two_pow_pos b2
  have h3 : 0 < 2 ^ b3 := Nat.two_pow_pos b3
  have hC_ge1 : (1 : ℝ) ≤ (2 / Real.pi) * Real.log (4 * (W : ℝ) + 1) + 3 / 2 := by
    have h41 : (1 : ℝ) ≤ 4 * (W : ℝ) + 1 := by
      have hW0 : (0 : ℝ) ≤ 4 * (W : ℝ) := by positivity
      linarith
    have hlog_nn : 0 ≤ Real.log (4 * (W : ℝ) + 1) := Real.log_nonneg h41
    have : 0 ≤ (2 / Real.pi) * Real.log (4 * (W : ℝ) + 1) := by positivity
    linarith
  -- Case 1: Constant-`false` (`W < g.θ`, `boolSign false = 1`) or constant-`true` (`g.θ ≤ -W`, `boolSign true = -1`)!
  by_cases hhi : (W : ℤ) < g.θ
  · have hev : ∀ u v w, (boolSign (g.eval (split3Bits b1 b2 b3 N u v w)) : ℂ) = 1 := fun u v w => by
      have habs := intPTF2_poly_abs_le_weightSum g (split3Bits b1 b2 b3 N u v w)
      have hlt : ¬ g.θ ≤ g.poly (split3Bits b1 b2 b3 N u v w) := by
        have hle := (le_abs_self _).trans habs; omega
      simp [IntPTF2.eval, hlt, boolSign]
    have hcorr : corr3 T (fun u v w => (boolSign (g.eval (split3Bits b1 b2 b3 N u v w)) : ℂ)) = mean3 T := by
      unfold corr3 mean3; simp_rw [hev, mul_one]
    rw [hcorr]
    calc ‖mean3 T‖ ≤ box3Norm T := mean3_norm_le_box3Norm h1 h2 h3 T
      _ = 1 * box3Norm T := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hC_ge1 (box3Norm_nonneg T)
  · by_cases hlo : g.θ ≤ -(W : ℤ)
    · have hev : ∀ u v w, (boolSign (g.eval (split3Bits b1 b2 b3 N u v w)) : ℂ) = -1 := fun u v w => by
        have habs := intPTF2_poly_abs_le_weightSum g (split3Bits b1 b2 b3 N u v w)
        have hge : g.θ ≤ g.poly (split3Bits b1 b2 b3 N u v w) := by
          have := neg_le_of_abs_le habs; omega
        simp [IntPTF2.eval, hge, boolSign]
      have hcorr : corr3 T (fun u v w => (boolSign (g.eval (split3Bits b1 b2 b3 N u v w)) : ℂ)) = -mean3 T := by
        unfold corr3 mean3; simp_rw [hev, mul_neg, mul_one, Finset.sum_neg_distrib, mul_neg]
      rw [hcorr, norm_neg]
      calc ‖mean3 T‖ ≤ box3Norm T := mean3_norm_le_box3Norm h1 h2 h3 T
        _ = 1 * box3Norm T := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hC_ge1 (box3Norm_nonneg T)
    · -- Main nontrivial range `-(W : ℤ) < g.θ ≤ W`: `boolSign(g.eval) = -(if 0 ≤ d then 1 else -1)`!
      set m : ℕ := 2 * W + 1
      have hm1 : 1 ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      obtain ⟨Q_vw, Q_wu, Q_uv, hQ⟩ := intPTF2_poly_split3 (b1 := b1) (b2 := b2) (b3 := b3) g
      let ω : ℕ → ℝ := fun r => (2 * (r : ℝ) + 1) * Real.pi / (m : ℝ)
      let den : ℕ → ℝ := fun r => Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))
      have hden_pos : ∀ r ∈ Finset.range m, 0 < den r := fun r hr => by
        have hrm : r < m := Finset.mem_range.mp hr
        dsimp only [den]
        apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
        rw [div_lt_iff₀ (by positivity)]
        have hlt : 2 * (r : ℝ) + 1 < 2 * (m : ℝ) := by exact_mod_cast (by omega : 2 * r + 1 < 2 * m)
        nlinarith [Real.pi_pos]
      have hstep : ∀ u v w,
          -(boolSign (g.eval (split3Bits b1 b2 b3 N u v w)) : ℂ) =
          ∑ r ∈ Finset.range m,
            (((1 / (m : ℝ)) / den r : ℝ) : ℂ) *
              (((2 * Complex.I)⁻¹ : ℂ) *
                (Complex.exp (((ω r * (1 / 2 - (g.θ : ℝ)) : ℝ) : ℂ) * Complex.I) *
                   (Complex.exp (((ω r * (Q_vw v w : ℝ) : ℝ) : ℂ) * Complex.I) *
                    Complex.exp (((ω r * (Q_wu u w : ℝ) : ℝ) : ℂ) * Complex.I) *
                    Complex.exp (((ω r * (Q_uv u v : ℝ) : ℝ) : ℂ) * Complex.I)) -
                 Complex.exp (((-(ω r * (1 / 2 - (g.θ : ℝ))) : ℝ) : ℂ) * Complex.I) *
                   (Complex.exp (((-(ω r * (Q_vw v w : ℝ)) : ℝ) : ℂ) * Complex.I) *
                    Complex.exp (((-(ω r * (Q_wu u w : ℝ)) : ℝ) : ℂ) * Complex.I) *
                    Complex.exp (((-(ω r * (Q_uv u v : ℝ)) : ℝ) : ℂ) * Complex.I)))) := by
        intro u v w
        have habs := intPTF2_poly_abs_le_weightSum g (split3Bits b1 b2 b3 N u v w)
        have hqeq := hQ u v w
        have hd_lo : -((2 * W + 1 : ℕ) : ℤ) ≤ Q_vw v w + Q_wu u w + Q_uv u v - g.θ := by
          have := neg_le_of_abs_le habs; rw [hqeq] at this; omega
        have hd_hi : Q_vw v w + Q_wu u w + Q_uv u v - g.θ < ((2 * W + 1 : ℕ) : ℤ) := by
          have := (le_abs_self _).trans habs; rw [hqeq] at this; omega
        have hev : g.eval (split3Bits b1 b2 b3 N u v w) = decide (g.θ ≤ Q_vw v w + Q_wu u w + Q_uv u v) := by
          unfold IntPTF2.eval; rw [hqeq]
        rw [hev]
        exact oddHarmonic_step_complex_decomp hd_lo hd_hi
      let Cpos : ℕ → ℂ := fun r =>
        corr3 T (fun u v w =>
          Complex.exp (((ω r * (Q_vw v w : ℝ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((ω r * (Q_wu u w : ℝ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((ω r * (Q_uv u v : ℝ) : ℝ) : ℂ) * Complex.I))
      let Cneg : ℕ → ℂ := fun r =>
        corr3 T (fun u v w =>
          Complex.exp (((-(ω r * (Q_vw v w : ℝ)) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(ω r * (Q_wu u w : ℝ)) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(ω r * (Q_uv u v : ℝ)) : ℝ) : ℂ) * Complex.I))
      have hcorr_eq : -corr3 T (fun u v w => (boolSign (g.eval (split3Bits b1 b2 b3 N u v w)) : ℂ)) =
          ∑ r ∈ Finset.range m,
            (((1 / (m : ℝ)) / den r : ℝ) : ℂ) * ((2 * Complex.I)⁻¹ : ℂ) *
              (Complex.exp (((ω r * (1 / 2 - (g.θ : ℝ)) : ℝ) : ℂ) * Complex.I) * Cpos r -
               Complex.exp (((-(ω r * (1 / 2 - (g.θ : ℝ))) : ℝ) : ℂ) * Complex.I) * Cneg r) := by
        unfold corr3
        rw [← mul_neg, ← Finset.sum_neg_distrib]
        have hneg_in : (∑ u : Fin (2 ^ b1), -(∑ v : Fin (2 ^ b2), ∑ w : Fin (2 ^ b3),
              T u v w * (boolSign (g.eval (split3Bits b1 b2 b3 N u v w)) : ℂ))) =
            ∑ u : Fin (2 ^ b1), ∑ v : Fin (2 ^ b2), ∑ w : Fin (2 ^ b3),
              T u v w * (-(boolSign (g.eval (split3Bits b1 b2 b3 N u v w)) : ℂ)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun w _ => by ring
        rw [hneg_in]
        simp_rw [hstep]
        have hswap3 : ∀ (F : Fin (2 ^ b1) → Fin (2 ^ b2) → Fin (2 ^ b3) → ℕ → ℂ),
            (∑ u : Fin (2 ^ b1), ∑ v : Fin (2 ^ b2), ∑ w : Fin (2 ^ b3), ∑ r ∈ Finset.range m, F u v w r) =
            ∑ r ∈ Finset.range m, ∑ u : Fin (2 ^ b1), ∑ v : Fin (2 ^ b2), ∑ w : Fin (2 ^ b3), F u v w r := by
          intro F
          calc _ = ∑ u, ∑ v, ∑ r ∈ Finset.range m, ∑ w, F u v w r :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ u, ∑ r ∈ Finset.range m, ∑ v, ∑ w, F u v w r :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        have hmul_in : (∑ u : Fin (2 ^ b1), ∑ v : Fin (2 ^ b2), ∑ w : Fin (2 ^ b3),
              T u v w * ∑ r ∈ Finset.range m,
                (((1 / (m : ℝ)) / den r : ℝ) : ℂ) *
                  (((2 * Complex.I)⁻¹ : ℂ) *
                    (Complex.exp (((ω r * (1 / 2 - (g.θ : ℝ)) : ℝ) : ℂ) * Complex.I) *
                       (Complex.exp (((ω r * (Q_vw v w : ℝ) : ℝ) : ℂ) * Complex.I) *
                        Complex.exp (((ω r * (Q_wu u w : ℝ) : ℝ) : ℂ) * Complex.I) *
                        Complex.exp (((ω r * (Q_uv u v : ℝ) : ℝ) : ℂ) * Complex.I)) -
                     Complex.exp (((-(ω r * (1 / 2 - (g.θ : ℝ))) : ℝ) : ℂ) * Complex.I) *
                       (Complex.exp (((-(ω r * (Q_vw v w : ℝ)) : ℝ) : ℂ) * Complex.I) *
                        Complex.exp (((-(ω r * (Q_wu u w : ℝ)) : ℝ) : ℂ) * Complex.I) *
                        Complex.exp (((-(ω r * (Q_uv u v : ℝ)) : ℝ) : ℂ) * Complex.I))))) =
            ∑ r ∈ Finset.range m,
              (((1 / (m : ℝ)) / den r : ℝ) : ℂ) * ((2 * Complex.I)⁻¹ : ℂ) *
                (Complex.exp (((ω r * (1 / 2 - (g.θ : ℝ)) : ℝ) : ℂ) * Complex.I) *
                   (∑ u, ∑ v, ∑ w, T u v w *
                     (Complex.exp (((ω r * (Q_vw v w : ℝ) : ℝ) : ℂ) * Complex.I) *
                      Complex.exp (((ω r * (Q_wu u w : ℝ) : ℝ) : ℂ) * Complex.I) *
                      Complex.exp (((ω r * (Q_uv u v : ℝ) : ℝ) : ℂ) * Complex.I))) -
                 Complex.exp (((-(ω r * (1 / 2 - (g.θ : ℝ))) : ℝ) : ℂ) * Complex.I) *
                   (∑ u, ∑ v, ∑ w, T u v w *
                     (Complex.exp (((-(ω r * (Q_vw v w : ℝ)) : ℝ) : ℂ) * Complex.I) *
                      Complex.exp (((-(ω r * (Q_wu u w : ℝ)) : ℝ) : ℂ) * Complex.I) *
                      Complex.exp (((-(ω r * (Q_uv u v : ℝ)) : ℝ) : ℂ) * Complex.I)))) := by
          simp_rw [Finset.mul_sum]
          rw [hswap3]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
          refine congrArg₂ (· - ·) ?_ ?_ <;>
            (refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
              Finset.sum_congr rfl fun w _ => by ring)
        rw [hmul_in, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by dsimp only [Cpos, Cneg, corr3]; ring
      rw [← norm_neg, hcorr_eq]
      have hterm_r : ∀ r ∈ Finset.range m,
          ‖(((1 / (m : ℝ)) / den r : ℝ) : ℂ) * ((2 * Complex.I)⁻¹ : ℂ) *
            (Complex.exp (((ω r * (1 / 2 - (g.θ : ℝ)) : ℝ) : ℂ) * Complex.I) * Cpos r -
             Complex.exp (((-(ω r * (1 / 2 - (g.θ : ℝ))) : ℝ) : ℂ) * Complex.I) * Cneg r)‖ ≤
          ((1 / (m : ℝ)) / den r) * box3Norm T := fun r hr => by
        have hpos_r : 0 < den r := hden_pos r hr
        have hcpos : ‖Cpos r‖ ≤ box3Norm T :=
          corr3_cyl_norm_le h1 h2 h3 T _ _ _
            (fun _ _ => (Complex.norm_exp_ofReal_mul_I _).le)
            (fun _ _ => (Complex.norm_exp_ofReal_mul_I _).le)
            (fun _ _ => (Complex.norm_exp_ofReal_mul_I _).le)
        have hcneg : ‖Cneg r‖ ≤ box3Norm T :=
          corr3_cyl_norm_le h1 h2 h3 T _ _ _
            (fun _ _ => (Complex.norm_exp_ofReal_mul_I _).le)
            (fun _ _ => (Complex.norm_exp_ofReal_mul_I _).le)
            (fun _ _ => (Complex.norm_exp_ofReal_mul_I _).le)
        have hdiff : ‖Complex.exp (((ω r * (1 / 2 - (g.θ : ℝ)) : ℝ) : ℂ) * Complex.I) * Cpos r -
            Complex.exp (((-(ω r * (1 / 2 - (g.θ : ℝ))) : ℝ) : ℂ) * Complex.I) * Cneg r‖ ≤ 2 * box3Norm T := by
          calc _ ≤ ‖Complex.exp (((ω r * (1 / 2 - (g.θ : ℝ)) : ℝ) : ℂ) * Complex.I) * Cpos r‖ +
                ‖Complex.exp (((-(ω r * (1 / 2 - (g.θ : ℝ))) : ℝ) : ℂ) * Complex.I) * Cneg r‖ :=
                norm_sub_le _ _
            _ = ‖Cpos r‖ + ‖Cneg r‖ := by
                rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
                  one_mul, one_mul]
            _ ≤ 2 * box3Norm T := by linarith
        have h2i : ‖((2 * Complex.I)⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹ := by
          rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), h2i]
        calc ((1 / (m : ℝ)) / den r) * (2 : ℝ)⁻¹ * _ ≤ ((1 / (m : ℝ)) / den r) * (2 : ℝ)⁻¹ * (2 * box3Norm T) :=
              mul_le_mul_of_nonneg_left hdiff (by positivity)
          _ = ((1 / (m : ℝ)) / den r) * box3Norm T := by ring
      calc ‖∑ r ∈ Finset.range m, _‖
          ≤ ∑ r ∈ Finset.range m, ((1 / (m : ℝ)) / den r) * box3Norm T :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_r)
        _ = ((1 / (m : ℝ)) * ∑ r ∈ Finset.range m, 1 / den r) * box3Norm T := by
            rw [← Finset.sum_mul, Finset.mul_sum]; congr 1
            refine Finset.sum_congr rfl fun r _ => by ring
        _ ≤ ((2 / Real.pi) * Real.log (4 * (W : ℝ) + 1) + 3 / 2) * box3Norm T :=
            mul_le_mul_of_nonneg_right (stepL1_oddHarmonic_le W) (box3Norm_nonneg T)

/-! ### 3.4 `Poly₂` (`XOR ∘ AND₂`) & `SYM ∘ AND₂` Correlation Caps -/

/-- Exact correlation cap for ANY degree-2 `𝔽₂`-polynomial `g : Poly2F2 N`:
`‖corr3 T (boolSign ∘ g.eval ∘ split3Bits)‖ ≤ ‖T‖_{□³}`! -/
theorem poly2F2_corr_le_box3 {b1 b2 b3 N : ℕ}
    (T : Fin (2 ^ b1) → Fin (2 ^ b2) → Fin (2 ^ b3) → ℂ) (g : Poly2F2 N) :
    ‖corr3 T (fun u v w => (boolSign (g.eval (split3Bits b1 b2 b3 N u v w)) : ℂ))‖ ≤ box3Norm T := by
  have h1 : 0 < 2 ^ b1 := Nat.two_pow_pos b1
  have h2 : 0 < 2 ^ b2 := Nat.two_pow_pos b2
  have h3 : 0 < 2 ^ b3 := Nat.two_pow_pos b3
  -- Lift `g : Poly2F2 N` to integer coefficients `gZ : IntPTF2 N` and use `intPTF2_poly_split3`!
  let gZ : IntPTF2 N :=
    { wLin := fun i => ((g.cLin i).val : ℤ)
      wQuad := fun i j => ((g.cQuad i j).val : ℤ)
      θ := 0 }
  obtain ⟨Q_vw, Q_wu, Q_uv, hQ⟩ := intPTF2_poly_split3 (b1 := b1) (b2 := b2) (b3 := b3) gZ
  have hmod2 : ∀ u v w, g.poly (split3Bits b1 b2 b3 N u v w) =
      g.c0 + ((Q_vw v w + Q_wu u w + Q_uv u v : ℤ) : ZMod 2) := fun u v w => by
    rw [← hQ u v w]
    unfold Poly2F2.poly IntPTF2.poly; dsimp only [gZ]
    push_cast
    rw [add_assoc]; congr 1
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  let sgnZ : ℤ → ℂ := fun k => (-1 : ℂ) ^ (k.natAbs)
  have hsgn_add : ∀ a b : ℤ, sgnZ (a + b) = sgnZ a * sgnZ b := fun a b => by
    dsimp only [sgnZ]
    have hpar : (a + b).natAbs % 2 = (a.natAbs + b.natAbs) % 2 := by omega
    rw [← pow_add]
    rcases Nat.even_or_odd (a + b).natAbs with ⟨r, hr⟩ | ⟨r, hr⟩
    · have he2 : Even (a.natAbs + b.natAbs) := by
        rw [Nat.even_iff]; omega
      rw [hr, Even.neg_one_pow ⟨r, rfl⟩, Even.neg_one_pow he2]
    · have ho2 : Odd (a.natAbs + b.natAbs) := by
        rw [Nat.odd_iff]; omega
      rw [hr, Odd.neg_one_pow ⟨r, rfl⟩, Odd.neg_one_pow ho2]
  have hsgn_norm : ∀ k : ℤ, ‖sgnZ k‖ ≤ 1 := fun k => by
    dsimp only [sgnZ]; rw [norm_pow, norm_neg, norm_one, one_pow]
  have hpt : ∀ u v w, (boolSign (g.eval (split3Bits b1 b2 b3 N u v w)) : ℂ) =
      ((-1 : ℂ) ^ g.c0.val * sgnZ (Q_vw v w)) * sgnZ (Q_wu u w) * sgnZ (Q_uv u v) := fun u v w => by
    have hm := hmod2 u v w
    set K : ℤ := Q_vw v w + Q_wu u w + Q_uv u v
    have hK : (-1 : ℂ) ^ g.c0.val * sgnZ (Q_vw v w) * sgnZ (Q_wu u w) * sgnZ (Q_uv u v) =
        (-1 : ℂ) ^ g.c0.val * sgnZ K := by
      dsimp only [K]; rw [hsgn_add, hsgn_add]; ring
    have hfin : (boolSign (g.eval (split3Bits b1 b2 b3 N u v w)) : ℂ) = (-1 : ℂ) ^ g.c0.val * sgnZ K := by
      unfold Poly2F2.eval boolSign
      rw [hm]
      have hz2 : (K : ZMod 2) = ((K.natAbs % 2 : ℕ) : ZMod 2) := by
        rcases Int.natAbs_eq K with hKeq | hKeq
        · conv_lhs => rw [hKeq]
          rw [Int.cast_natCast, ← ZMod.natCast_mod]
        · conv_lhs => rw [hKeq]
          rw [Int.cast_neg, Int.cast_natCast, ← ZMod.natCast_mod]
          rcases Nat.mod_two_eq_zero_or_one K.natAbs with h0 | h1m
          · rw [h0]; simp
          · rw [h1m]; decide
      rw [hz2]
      dsimp only [sgnZ]
      generalize g.c0 = c0
      have hc0 : c0 = 0 ∨ c0 = 1 := by
        have hlt2 : c0.val < 2 := c0.isLt
        rcases (by omega : c0.val = 0 ∨ c0.val = 1) with h0 | h1
        · left; exact Fin.ext h0
        · right; exact Fin.ext h1
      have hv0 : ZMod.val (0 : ZMod 2) = 0 := by decide
      have hv1 : ZMod.val (1 : ZMod 2) = 1 := by decide
      have h11 : (1 : ZMod 2) + ((1 : ℕ) : ZMod 2) = 0 := by decide
      rcases Nat.mod_two_eq_zero_or_one K.natAbs with h0 | h1m
      · have he : Even K.natAbs := Nat.even_iff.mpr h0
        rw [h0, Even.neg_one_pow he, mul_one]
        rcases hc0 with rfl | rfl
        · simp [hv0]
        · simp [hv1]
      · have ho : Odd K.natAbs := Nat.odd_iff.mpr h1m
        rw [h1m, Odd.neg_one_pow ho]
        rcases hc0 with rfl | rfl
        · simp [hv0]
        · rw [h11]; simp [hv1]
    rw [hfin, ← hK]
  have heq : corr3 T (fun u v w => (boolSign (g.eval (split3Bits b1 b2 b3 N u v w)) : ℂ)) =
      corr3 T (fun u v w => ((-1 : ℂ) ^ g.c0.val * sgnZ (Q_vw v w)) * sgnZ (Q_wu u w) * sgnZ (Q_uv u v)) := by
    unfold corr3; congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => by dsimp only; rw [hpt u v w]
  rw [heq]
  exact corr3_cyl_norm_le h1 h2 h3 T
    (fun v w => (-1 : ℂ) ^ g.c0.val * sgnZ (Q_vw v w))
    (fun u w => sgnZ (Q_wu u w))
    (fun u v => sgnZ (Q_uv u v))
    (fun v w => by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact hsgn_norm _)
    (fun u w => hsgn_norm _)
    (fun u v => hsgn_norm _)

private theorem stdAddChar_sum {ι : Type*} {n : ℕ} [NeZero n] (s : Finset ι) (f : ι → ZMod n) :
    (ZMod.stdAddChar (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (ZMod.stdAddChar (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private theorem norm_finset_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, norm_mul]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    calc ‖f a‖ * ‖∏ i ∈ s, f i‖ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Exact correlation cap for ANY `SymOfAnd2 N s` (`SYM ∘ AND₂`) circuit:
`‖corr3 T (boolSign ∘ C.eval ∘ split3Bits)‖ ≤ √(s + 1) · ‖T‖_{□³}`! -/
theorem symOfAnd2_corr_le_sqrt_box3 {b1 b2 b3 N s : ℕ}
    (T : Fin (2 ^ b1) → Fin (2 ^ b2) → Fin (2 ^ b3) → ℂ) (C : SymOfAnd2 N s) :
    ‖corr3 T (fun u v w => (boolSign (C.eval (split3Bits b1 b2 b3 N u v w)) : ℂ))‖ ≤
      Real.sqrt ((s : ℝ) + 1) * box3Norm T := by
  have h1 : 0 < 2 ^ b1 := Nat.two_pow_pos b1
  have h2 : 0 < 2 ^ b2 := Nat.two_pow_pos b2
  have h3 : 0 < 2 ^ b3 := Nat.two_pow_pos b3
  set M : ℕ := s + 1
  have : NeZero M := ⟨Nat.succ_ne_zero s⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos s)
  -- Step 1: Each single `And2Gate` depends on at most 2 parties, so `e_M(k · 1_{gate})` is a 3-way cylinder!
  have hgate_cyl : ∀ (g : And2Gate N) (k : ZMod M),
      ∃ (g1 : Fin (2 ^ b2) → Fin (2 ^ b3) → ℂ)
        (g2 : Fin (2 ^ b1) → Fin (2 ^ b3) → ℂ)
        (g3 : Fin (2 ^ b1) → Fin (2 ^ b2) → ℂ),
        (∀ v w, ‖g1 v w‖ ≤ 1) ∧ (∀ u w, ‖g2 u w‖ ≤ 1) ∧ (∀ u v, ‖g3 u v‖ ≤ 1) ∧
        ∀ u v w, (ZMod.stdAddChar (k * (if g.eval (split3Bits b1 b2 b3 N u v w) then (1 : ZMod M) else 0)) : ℂ) =
          g1 v w * g2 u w * g3 u v := by
    intro g k
    let p1 := bitParty b1 b2 g.i1.val
    let p2 := bitParty b1 b2 g.i2.val
    have hp1_lt : p1 < 3 := bitParty_lt_three b1 b2 g.i1.val
    have hp2_lt : p2 < 3 := bitParty_lt_three b1 b2 g.i2.val
    let b_uv : Fin (2 ^ b1) → Fin (2 ^ b2) → Fin N → Bool := fun u v i =>
      if bitParty b1 b2 i.val = 0 then split3BitParty0 b1 u i.val
      else split3BitParty1 b1 b2 v i.val
    let b_vw : Fin (2 ^ b2) → Fin (2 ^ b3) → Fin N → Bool := fun v w i =>
      if bitParty b1 b2 i.val = 1 then split3BitParty1 b1 b2 v i.val
      else split3BitParty2 b1 b2 b3 w i.val
    let b_wu : Fin (2 ^ b1) → Fin (2 ^ b3) → Fin N → Bool := fun u w i =>
      if bitParty b1 b2 i.val = 0 then split3BitParty0 b1 u i.val
      else split3BitParty2 b1 b2 b3 w i.val
    by_cases hnot2 : p1 ≠ 2 ∧ p2 ≠ 2
    · refine ⟨fun _ _ => 1, fun _ _ => 1,
        fun u v => (ZMod.stdAddChar (k * (if g.eval (b_uv u v) then (1 : ZMod M) else 0)) : ℂ),
        fun _ _ => by simp, fun _ _ => by simp, fun _ _ => (stdAddChar_norm' _).le, fun u v w => ?_⟩
      have he1 : b_uv u v g.i1 = split3Bits b1 b2 b3 N u v w g.i1 := by
        rw [split3Bits_eq_party]; dsimp only [b_uv]
        rcases (by omega : bitParty b1 b2 g.i1.val = 0 ∨ bitParty b1 b2 g.i1.val = 1) with h0 | h1a
        · simp [h0]
        · simp [h1a]
      have he2 : b_uv u v g.i2 = split3Bits b1 b2 b3 N u v w g.i2 := by
        rw [split3Bits_eq_party]; dsimp only [b_uv]
        rcases (by omega : bitParty b1 b2 g.i2.val = 0 ∨ bitParty b1 b2 g.i2.val = 1) with h0 | h1a
        · simp [h0]
        · simp [h1a]
      simp only [And2Gate.eval, he1, he2, one_mul]; rfl
    · by_cases hnot0 : p1 ≠ 0 ∧ p2 ≠ 0
      · refine ⟨fun v w => (ZMod.stdAddChar (k * (if g.eval (b_vw v w) then (1 : ZMod M) else 0)) : ℂ),
          fun _ _ => 1, fun _ _ => 1,
          fun _ _ => (stdAddChar_norm' _).le, fun _ _ => by simp, fun _ _ => by simp, fun u v w => ?_⟩
        have he1 : b_vw v w g.i1 = split3Bits b1 b2 b3 N u v w g.i1 := by
          rw [split3Bits_eq_party]; dsimp only [b_vw]
          rcases (by omega : bitParty b1 b2 g.i1.val = 1 ∨ bitParty b1 b2 g.i1.val = 2) with h1a | h2a
          · simp [h1a]
          · simp [h2a]
        have he2 : b_vw v w g.i2 = split3Bits b1 b2 b3 N u v w g.i2 := by
          rw [split3Bits_eq_party]; dsimp only [b_vw]
          rcases (by omega : bitParty b1 b2 g.i2.val = 1 ∨ bitParty b1 b2 g.i2.val = 2) with h1a | h2a
          · simp [h1a]
          · simp [h2a]
        simp only [And2Gate.eval, he1, he2, mul_one]; rfl
      · have hnot1 : p1 ≠ 1 ∧ p2 ≠ 1 := by omega
        refine ⟨fun _ _ => 1,
          fun u w => (ZMod.stdAddChar (k * (if g.eval (b_wu u w) then (1 : ZMod M) else 0)) : ℂ),
          fun _ _ => 1,
          fun _ _ => by simp, fun _ _ => (stdAddChar_norm' _).le, fun _ _ => by simp, fun u v w => ?_⟩
        have he1 : b_wu u w g.i1 = split3Bits b1 b2 b3 N u v w g.i1 := by
          rw [split3Bits_eq_party]; dsimp only [b_wu]
          rcases (by omega : bitParty b1 b2 g.i1.val = 0 ∨ bitParty b1 b2 g.i1.val = 2) with h0 | h2a
          · simp [h0]
          · simp [h2a]
        have he2 : b_wu u w g.i2 = split3Bits b1 b2 b3 N u v w g.i2 := by
          rw [split3Bits_eq_party]; dsimp only [b_wu]
          rcases (by omega : bitParty b1 b2 g.i2.val = 0 ∨ bitParty b1 b2 g.i2.val = 2) with h0 | h2a
          · simp [h0]
          · simp [h2a]
        simp only [And2Gate.eval, he1, he2, one_mul, mul_one]; rfl
  -- Step 2: Therefore `e_M(k · C.count x)` is a product of `s` 3-way cylinders, hence `‖corr3 T (e_M(k · count))‖ ≤ box3Norm T`!
  have hfreq_le : ∀ k : ZMod M,
      ‖corr3 T (fun u v w => (ZMod.stdAddChar (k * ((C.count (split3Bits b1 b2 b3 N u v w)).val : ZMod M)) : ℂ))‖ ≤
        box3Norm T := fun k => by
    choose G1 G2 G3 hG1 hG2 hG3 hGeq using fun j : Fin s => hgate_cyl (C.gates j) k
    have hprod : ∀ u v w,
        (ZMod.stdAddChar (k * ((C.count (split3Bits b1 b2 b3 N u v w)).val : ZMod M)) : ℂ) =
        (∏ j : Fin s, G1 j v w) * (∏ j : Fin s, G2 j u w) * (∏ j : Fin s, G3 j u v) := fun u v w => by
      dsimp only [SymOfAnd2.count]
      have hcast : (((∑ j : Fin s, if (C.gates j).eval (split3Bits b1 b2 b3 N u v w) then 1 else 0 : ℕ) : ZMod M)) =
          ∑ j : Fin s, if (C.gates j).eval (split3Bits b1 b2 b3 N u v w) then (1 : ZMod M) else 0 := by
        rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [hcast, Finset.mul_sum, stdAddChar_sum]
      calc (∏ j : Fin s, (ZMod.stdAddChar (k * if (C.gates j).eval (split3Bits b1 b2 b3 N u v w) then (1 : ZMod M) else 0) : ℂ))
          = ∏ j : Fin s, (G1 j v w * G2 j u w * G3 j u v) := Finset.prod_congr rfl fun j _ => hGeq j u v w
        _ = (∏ j : Fin s, G1 j v w) * (∏ j : Fin s, G2 j u w) * (∏ j : Fin s, G3 j u v) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have heq : corr3 T (fun u v w => (ZMod.stdAddChar (k * ((C.count (split3Bits b1 b2 b3 N u v w)).val : ZMod M)) : ℂ)) =
        corr3 T (fun u v w => (∏ j : Fin s, G1 j v w) * (∏ j : Fin s, G2 j u w) * (∏ j : Fin s, G3 j u v)) := by
      unfold corr3; congr 1
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun w _ => by dsimp only; rw [hprod u v w]
    rw [heq]
    refine corr3_cyl_norm_le h1 h2 h3 T _ _ _ ?_ ?_ ?_
    · intro v w; exact norm_finset_prod_le_one _ _ fun j _ => hG1 j v w
    · intro u w; exact norm_finset_prod_le_one _ _ fun j _ => hG2 j u w
    · intro u v; exact norm_finset_prod_le_one _ _ fun j _ => hG3 j u v
  -- Step 3: Exact DFT of `h(z) = boolSign (C.top ⟨z.val, z.val_lt⟩)` on `ZMod M`, Parseval + Cauchy–Schwarz!
  let hfun : ZMod M → ℂ := fun z => (boolSign (C.top ⟨z.val, ZMod.val_lt z⟩) : ℂ)
  let hhat : ZMod M → ℂ := fun k => ((M : ℝ)⁻¹ : ℂ) * ∑ z : ZMod M, hfun z * (ZMod.stdAddChar (-(k * z)) : ℂ)
  have hinv : ∀ z : ZMod M, hfun z = ∑ k : ZMod M, hhat k * (ZMod.stdAddChar (k * z) : ℂ) := fun z => by
    dsimp only [hhat]
    simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ y : ZMod M,
        (∑ k : ZMod M, hfun y * ((ZMod.stdAddChar (-(k * y)) : ℂ) * (ZMod.stdAddChar (k * z) : ℂ))) =
        if y = z then (M : ℂ) * hfun z else 0 := fun y => by
      rw [← Finset.mul_sum]
      have hchar : ∀ k : ZMod M,
          (ZMod.stdAddChar (-(k * y)) : ℂ) * (ZMod.stdAddChar (k * z) : ℂ) =
          (ZMod.stdAddChar (k * (z - y)) : ℂ) := fun k => by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      simp_rw [hchar, sum_stdAddChar_mul_right]
      by_cases hyz : y = z
      · subst hyz; simp [mul_comm]
      · have hne : z - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyz)
        simp [hyz, hne]
    simp_rw [mul_assoc]
    rw [Finset.sum_congr rfl fun y _ => hinner y, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ z)]
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
    push_cast; field_simp [hM_ne]
  have hparseval : (∑ k : ZMod M, ‖hhat k‖ ^ 2) = 1 := by
    have hC : ((∑ k : ZMod M, ‖hhat k‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast
      have hsq : ∀ k : ZMod M, (‖hhat k‖ : ℂ) ^ 2 =
          ((M : ℂ) ^ 2)⁻¹ * ∑ y : ZMod M, ∑ z : ZMod M,
            hfun y * starRingEnd ℂ (hfun z) * (ZMod.stdAddChar (k * (z - y)) : ℂ) := fun k => by
        rw [← Complex.mul_conj']
        dsimp only [hhat]
        rw [map_mul, map_sum, map_inv₀, Complex.conj_ofReal]
        have h1a : ((M : ℝ)⁻¹ : ℂ) * (∑ y : ZMod M, hfun y * (ZMod.stdAddChar (-(k * y)) : ℂ)) *
            (((M : ℝ)⁻¹ : ℂ) * ∑ z : ZMod M, starRingEnd ℂ (hfun z * (ZMod.stdAddChar (-(k * z)) : ℂ))) =
            ((M : ℂ) ^ 2)⁻¹ * ∑ y : ZMod M, ∑ z : ZMod M,
              (hfun y * (ZMod.stdAddChar (-(k * y)) : ℂ)) *
              starRingEnd ℂ (hfun z * (ZMod.stdAddChar (-(k * z)) : ℂ)) := by
          have hprod : (∑ y : ZMod M, hfun y * (ZMod.stdAddChar (-(k * y)) : ℂ)) *
              (∑ z : ZMod M, starRingEnd ℂ (hfun z * (ZMod.stdAddChar (-(k * z)) : ℂ))) =
              ∑ y : ZMod M, ∑ z : ZMod M,
                (hfun y * (ZMod.stdAddChar (-(k * y)) : ℂ)) *
                starRingEnd ℂ (hfun z * (ZMod.stdAddChar (-(k * z)) : ℂ)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
          have hinvM : ((M : ℝ)⁻¹ : ℂ) * ((M : ℝ)⁻¹ : ℂ) = ((M : ℂ) ^ 2)⁻¹ := by
            push_cast; rw [← mul_inv, sq]
          calc _ = (((M : ℝ)⁻¹ : ℂ) * ((M : ℝ)⁻¹ : ℂ)) *
                  ((∑ y : ZMod M, hfun y * (ZMod.stdAddChar (-(k * y)) : ℂ)) *
                   (∑ z : ZMod M, starRingEnd ℂ (hfun z * (ZMod.stdAddChar (-(k * z)) : ℂ)))) := by ring
            _ = _ := by rw [hinvM, hprod]
        rw [h1a]; congr 1
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        rw [map_mul, stdAddChar_conj', neg_neg]
        calc hfun y * (ZMod.stdAddChar (-(k * y)) : ℂ) * (starRingEnd ℂ (hfun z) * (ZMod.stdAddChar (k * z) : ℂ))
            = hfun y * starRingEnd ℂ (hfun z) * ((ZMod.stdAddChar (-(k * y)) : ℂ) * (ZMod.stdAddChar (k * z) : ℂ)) := by ring
          _ = hfun y * starRingEnd ℂ (hfun z) * (ZMod.stdAddChar (k * (z - y)) : ℂ) := by
              rw [← AddChar.map_add_eq_mul]; congr 2; ring
      simp_rw [hsq, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ y : ZMod M,
          (∑ k : ZMod M, ∑ z : ZMod M, hfun y * starRingEnd ℂ (hfun z) * (ZMod.stdAddChar (k * (z - y)) : ℂ)) =
          (M : ℂ) := fun y => by
        rw [Finset.sum_comm]
        have hz : ∀ z : ZMod M,
            (∑ k : ZMod M, hfun y * starRingEnd ℂ (hfun z) * (ZMod.stdAddChar (k * (z - y)) : ℂ)) =
            if z = y then (M : ℂ) else 0 := fun z => by
          rw [← Finset.mul_sum, sum_stdAddChar_mul_right]
          by_cases hzy : z = y
          · subst hzy
            have h1u : hfun z * starRingEnd ℂ (hfun z) = 1 := by
              dsimp only [hfun, boolSign]; cases C.top ⟨z.val, ZMod.val_lt z⟩ <;> simp
            simp [h1u]
          · have hne : z - y ≠ 0 := sub_ne_zero.mpr hzy
            simp [hzy, hne]
        rw [Finset.sum_congr rfl fun z _ => hz z, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ y)]
      rw [Finset.sum_congr rfl fun y _ => hinner y, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
      field_simp [hM_ne]
    exact Complex.ofReal_injective hC
  have hL1_le : (∑ k : ZMod M, ‖hhat k‖) ≤ Real.sqrt (M : ℝ) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hM_pos.le]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod M)))
      (f := fun k => ‖hhat k‖)
    simpa only [Finset.card_univ, ZMod.card, hparseval, mul_one] using hcs
  have hcorr_decomp : corr3 T (fun u v w => (boolSign (C.eval (split3Bits b1 b2 b3 N u v w)) : ℂ)) =
      ∑ k : ZMod M, hhat k * corr3 T (fun u v w =>
        (ZMod.stdAddChar (k * ((C.count (split3Bits b1 b2 b3 N u v w)).val : ZMod M)) : ℂ)) := by
    unfold corr3
    have hpt : ∀ u v w, (boolSign (C.eval (split3Bits b1 b2 b3 N u v w)) : ℂ) =
        ∑ k : ZMod M, hhat k * (ZMod.stdAddChar (k * ((C.count (split3Bits b1 b2 b3 N u v w)).val : ZMod M)) : ℂ) := by
      intro u v w
      set c := C.count (split3Bits b1 b2 b3 N u v w)
      have h1a : (boolSign (C.eval (split3Bits b1 b2 b3 N u v w)) : ℂ) = hfun (c.val : ZMod M) := by
        dsimp only [SymOfAnd2.eval, hfun]
        rw [show (⟨(c.val : ZMod M).val, ZMod.val_lt _⟩ : Fin M) = c from Fin.ext (ZMod.val_natCast_of_lt c.isLt)]
      rw [h1a, hinv]
    have hpt_mul : ∀ u v w,
        T u v w * (boolSign (C.eval (split3Bits b1 b2 b3 N u v w)) : ℂ) =
        ∑ k : ZMod M, T u v w * (hhat k * (ZMod.stdAddChar (k * ((C.count (split3Bits b1 b2 b3 N u v w)).val : ZMod M)) : ℂ)) :=
      fun u v w => by rw [hpt u v w, Finset.mul_sum]
    simp_rw [hpt_mul]
    have hswap3 : (∑ u : Fin (2 ^ b1), ∑ v : Fin (2 ^ b2), ∑ w : Fin (2 ^ b3), ∑ k : ZMod M,
          T u v w * (hhat k * (ZMod.stdAddChar (k * ((C.count (split3Bits b1 b2 b3 N u v w)).val : ZMod M)) : ℂ))) =
        ∑ k : ZMod M, hhat k *
          (∑ u : Fin (2 ^ b1), ∑ v : Fin (2 ^ b2), ∑ w : Fin (2 ^ b3),
            T u v w * (ZMod.stdAddChar (k * ((C.count (split3Bits b1 b2 b3 N u v w)).val : ZMod M)) : ℂ)) := by
      calc _ = ∑ u, ∑ v, ∑ k : ZMod M, ∑ w, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u, ∑ k : ZMod M, ∑ v, ∑ w, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : ZMod M, ∑ u, ∑ v, ∑ w, _ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun k _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
    rw [hswap3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hcorr_decomp]
  calc ‖∑ k : ZMod M, hhat k * corr3 T (fun u v w =>
          (ZMod.stdAddChar (k * ((C.count (split3Bits b1 b2 b3 N u v w)).val : ZMod M)) : ℂ))‖
      ≤ ∑ k : ZMod M, ‖hhat k‖ * box3Norm T :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hfreq_le k) (norm_nonneg _))
    _ = (∑ k : ZMod M, ‖hhat k‖) * box3Norm T := (Finset.sum_mul _ _ _).symm
    _ ≤ Real.sqrt (M : ℝ) * box3Norm T := mul_le_mul_of_nonneg_right hL1_le (box3Norm_nonneg T)
    _ = Real.sqrt ((s : ℝ) + 1) * box3Norm T := by dsimp only [M]; push_cast; rfl

/-! ### 3.5 Muroga–Toda–Takasu–Hadamard Quantization of `RealPTF₂` (`M = N(N+1)/2`) -/

/-- Canonical set of `N(N+1)/2` unordered degree-`≤ 2` monomials `(i, j)` with `i ≤ j` (`(i, i)` = linear `xᵢ`). -/
def quadPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1.val ≤ p.2.val

theorem card_quadPairs (N : ℕ) : (quadPairs N).card = N * (N + 1) / 2 := by
  induction N with
  | zero => simp [quadPairs]
  | succ k ih =>
    have hsplit : quadPairs (k + 1) =
        (quadPairs k).image (fun p => (p.1.castSucc, p.2.castSucc)) ∪
        (Finset.univ : Finset (Fin (k + 1))).image (fun i => (i, Fin.last k)) := by
      ext ⟨a, b⟩
      simp only [quadPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      constructor
      · intro hle
        by_cases hb : b.val < k
        · left
          refine ⟨(⟨a.val, by omega⟩, ⟨b.val, hb⟩), by dsimp only; omega, ?_⟩
          ext <;> simp
        · right
          have hbe : b = Fin.last k := Fin.ext (by have := b.isLt; have := Fin.val_last k; omega)
          exact ⟨a, by rw [hbe]⟩
      · rintro (⟨p, hp, heq⟩ | ⟨i, heq⟩)
        · have h1 := congrArg (fun q : Fin (k + 1) × Fin (k + 1) => q.1.val) heq
          have h2 := congrArg (fun q : Fin (k + 1) × Fin (k + 1) => q.2.val) heq
          dsimp only at h1 h2; simp only [Fin.val_castSucc] at h1 h2; omega
        · have h2 := congrArg (fun q : Fin (k + 1) × Fin (k + 1) => q.2.val) heq
          dsimp only [Fin.val_last] at h2; have := a.isLt; omega
    have hdisj : Disjoint
        ((quadPairs k).image (fun p => (p.1.castSucc, p.2.castSucc)))
        ((Finset.univ : Finset (Fin (k + 1))).image (fun i => (i, Fin.last k))) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      rcases Finset.mem_image.mp h1 with ⟨p, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨i, _, heq⟩
      have h2e := congrArg (fun r : Fin (k + 1) × Fin (k + 1) => r.2.val) heq
      dsimp only [Fin.val_castSucc, Fin.val_last] at h2e
      have := p.2.isLt; omega
    have hinj1 : Set.InjOn (fun p : Fin k × Fin k => (p.1.castSucc, p.2.castSucc)) (quadPairs k) := by
      intro p₁ _ p₂ _ heq
      have h1 := congrArg (fun r : Fin (k + 1) × Fin (k + 1) => r.1.val) heq
      have h2 := congrArg (fun r : Fin (k + 1) × Fin (k + 1) => r.2.val) heq
      dsimp only [Fin.val_castSucc] at h1 h2
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    have hinj2 : Set.InjOn (fun i : Fin (k + 1) => (i, Fin.last k)) ↑(Finset.univ : Finset (Fin (k + 1))) := by
      intro i₁ _ i₂ _ heq; exact congrArg Prod.fst heq
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
      Finset.card_image_of_injOn hinj2, ih, Finset.card_univ, Fintype.card_fin]
    have heven : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (k + 1), by nlinarith⟩
      · exact ⟨k * (r + 1), by nlinarith⟩
    rcases heven with ⟨t, ht⟩
    have h2 : (k + 1) * (k + 1 + 1) = 2 * (t + (k + 1)) := by nlinarith
    rw [ht, h2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]

/-- **Exact Muroga–Hadamard Quantization of `RealPTF₂`:**
Every arbitrary-real-weight `g : RealPTF2 N` is computed IDENTICALLY on all of `Cube N` by an
integer-weight `g' : IntPTF2 N` with `g'.weightSum ≤ murogaWeightBound (N * (N + 1) / 2)`! -/
theorem realPTF2_to_intPTF2_muroga {N : ℕ} (g : RealPTF2 N) :
    ∃ g' : IntPTF2 N, (∀ x : Cube N, g'.eval x = g.eval x) ∧
      g'.weightSum ≤ murogaWeightBound (N * (N + 1) / 2) := by
  classical
  set M : ℕ := N * (N + 1) / 2
  have hcard : Fintype.card { p : Fin N × Fin N // p ∈ quadPairs N } = M := by
    rw [Fintype.card_coe]; exact card_quadPairs N
  let e : { p : Fin N × Fin N // p ∈ quadPairs N } ≃ Fin M := Fintype.equivFinOfCardEq hcard
  let feat : Cube N → Cube M := fun x k =>
    let p := (e.symm k).1
    x p.1 && x p.2
  let gLTF : RealLTF M :=
    { w := fun k =>
        let p := (e.symm k).1
        if p.1 = p.2 then g.wLin p.1 else g.wQuad p.1 p.2
      θ := g.θ }
  have hlin_eq : ∀ x : Cube N, linSum gLTF.w (feat x) = g.poly x := fun x => by
    unfold linSum RealPTF2.poly; dsimp only [gLTF, feat]
    have hre : (∑ k : Fin M, if (x (e.symm k).1.1 && x (e.symm k).1.2) = true then
          (if (e.symm k).1.1 = (e.symm k).1.2 then g.wLin (e.symm k).1.1 else g.wQuad (e.symm k).1.1 (e.symm k).1.2)
          else 0) =
        ∑ p ∈ quadPairs N,
          if x p.1 ∧ x p.2 then (if p.1 = p.2 then g.wLin p.1 else g.wQuad p.1 p.2) else 0 := by
      have h1a : (∑ k : Fin M, if (x (e.symm k).1.1 && x (e.symm k).1.2) = true then
            (if (e.symm k).1.1 = (e.symm k).1.2 then g.wLin (e.symm k).1.1 else g.wQuad (e.symm k).1.1 (e.symm k).1.2)
            else 0) =
          ∑ q : { p : Fin N × Fin N // p ∈ quadPairs N },
            if x q.1.1 ∧ x q.1.2 then (if q.1.1 = q.1.2 then g.wLin q.1.1 else g.wQuad q.1.1 q.1.2) else 0 := by
        refine Fintype.sum_equiv e.symm _ _ fun k => by simp [Bool.and_eq_true]
      rw [h1a]
      exact Finset.sum_coe_sort (quadPairs N)
        (fun p => if x p.1 ∧ x p.2 then (if p.1 = p.2 then g.wLin p.1 else g.wQuad p.1 p.2) else 0)
    rw [hre]
    have hsplit : quadPairs N =
        ((Finset.univ : Finset (Fin N)).image fun i => (i, i)) ∪
        ((Finset.univ : Finset (Fin N × Fin N)).filter fun p => p.1.val < p.2.val) := by
      ext ⟨a, b⟩
      simp only [quadPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      constructor
      · intro hle
        by_cases hab : a = b
        · left; exact ⟨a, by rw [hab]⟩
        · right; have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega
      · rintro (⟨i, heq⟩ | hlt)
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact le_rfl
        · exact le_of_lt hlt
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin N)).image fun i => (i, i))
        ((Finset.univ : Finset (Fin N × Fin N)).filter fun p => p.1.val < p.2.val) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      have hlt := (Finset.mem_filter.mp h2).2; dsimp only at hlt; omega
    have hinj : Set.InjOn (fun i : Fin N => (i, i)) ↑(Finset.univ : Finset (Fin N)) :=
      fun _ _ _ _ h => congrArg Prod.fst h
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => by simp
    · rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i.val < j.val
      · have hne : i ≠ j := fun h => by subst h; omega
        simp [hij, hne]
      · simp [hij]
  obtain ⟨w', θ', heval, _, _, _, hw_sum⟩ := realLTF_exists_intLTF_hadamard gLTF
  let g' : IntPTF2 N :=
    { wLin := fun i => w' (e ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩)
      wQuad := fun i j =>
        if h : i.val < j.val then w' (e ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩) else 0
      θ := θ' }
  have hpart_sum : ∀ (F : { p : Fin N × Fin N // p ∈ quadPairs N } → ℤ),
      (∑ i : Fin N, F ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩) +
      (∑ i : Fin N, ∑ j : Fin N, if h : i.val < j.val then
        F ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩ else 0) =
      ∑ q : { p : Fin N × Fin N // p ∈ quadPairs N }, F q := fun F => by
    have hsplit : (Finset.univ : Finset { p : Fin N × Fin N // p ∈ quadPairs N }) =
        ((Finset.univ : Finset (Fin N)).image fun i => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩) ∪
        ((Finset.univ : Finset { p : Fin N × Fin N // p ∈ quadPairs N }).filter fun q => q.1.1.val < q.1.2.val) := by
      ext ⟨⟨a, b⟩, hab⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_filter, true_and, true_iff]
      have hle : a.val ≤ b.val := (Finset.mem_filter.mp hab).2
      by_cases he : a = b
      · left; exact ⟨a, Subtype.ext (by ext <;> simp [he])⟩
      · right; have : a.val ≠ b.val := fun h => he (Fin.ext h); omega
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin N)).image fun i => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩)
        ((Finset.univ : Finset { p : Fin N × Fin N // p ∈ quadPairs N }).filter fun q => q.1.1.val < q.1.2.val) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      have hlt := (Finset.mem_filter.mp h2).2; dsimp only at hlt; omega
    have hinj : Set.InjOn (fun i : Fin N =>
        (⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ : { p : Fin N × Fin N // p ∈ quadPairs N }))
        ↑(Finset.univ : Finset (Fin N)) :=
      fun _ _ _ _ h => congrArg (fun r => r.1.1) h
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj]
    congr 1
    rw [show (∑ i : Fin N, ∑ j : Fin N, if h : i.val < j.val then
          F ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩ else 0) =
        ∑ p : Fin N × Fin N, if h : p.1.val < p.2.val then
          F ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩ else 0 from
      (Fintype.sum_prod_type (fun p : Fin N × Fin N => if h : p.1.val < p.2.val then
          F ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩ else 0)).symm]
    have hfilt : (∑ p : Fin N × Fin N, if h : p.1.val < p.2.val then
          F ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩ else 0) =
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1.val < p.2.val),
          if h : p.1.val < p.2.val then
            F ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩ else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
      have hnot : ¬ p.1.val < p.2.val := fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact dite_eq_right hnot
    rw [hfilt]
    refine Finset.sum_bij (fun p hp =>
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hp).2⟩⟩) ?_ ?_ ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro p₁ _ p₂ _ h; exact congrArg Subtype.val h
    · intro q hq; exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩
    · intro p hp; rw [dite_eq_left (Finset.mem_filter.mp hp).2]
  refine ⟨g', fun x => ?_, ?_⟩
  · have hpeq : g'.poly x = ∑ k : Fin M, if feat x k then w' k else 0 := by
      have h1a := hpart_sum (fun q => if x q.1.1 ∧ x q.1.2 then w' (e q) else 0)
      have h1b : (∑ q : { p : Fin N × Fin N // p ∈ quadPairs N }, if x q.1.1 ∧ x q.1.2 then w' (e q) else 0) =
          ∑ k : Fin M, if feat x k then w' k else 0 :=
        Fintype.sum_equiv e _ _ fun q => by dsimp only [feat]; simp [Bool.and_eq_true]
      rw [← h1b, ← h1a]
      unfold IntPTF2.poly; dsimp only [g']
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ => by simp
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i.val < j.val <;> by_cases hxi : x i <;> by_cases hxj : x j <;> simp [hij, hxi, hxj]
    have hev1 : g'.eval x = evalLTF w' θ' (feat x) := by
      unfold IntPTF2.eval evalLTF; rw [hpeq]
    have hev2 : gLTF.eval (feat x) = g.eval x := by
      unfold RealLTF.eval RealPTF2.eval; rw [hlin_eq x]
    rw [hev1, heval (feat x), hev2]
  · have hw_eq : (g'.weightSum : ℤ) = ∑ k : Fin M, ((w' k).natAbs : ℤ) := by
      have h1a := hpart_sum (fun q => ((w' (e q)).natAbs : ℤ))
      have h1b : (∑ q : { p : Fin N × Fin N // p ∈ quadPairs N }, ((w' (e q)).natAbs : ℤ)) =
          ∑ k : Fin M, ((w' k).natAbs : ℤ) :=
        Fintype.sum_equiv e _ _ fun _ => rfl
      rw [← h1b, ← h1a]
      unfold IntPTF2.weightSum; dsimp only [g']
      rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i.val < j.val <;> simp [hij]
    have hw_nat : g'.weightSum = ∑ k : Fin M, (w' k).natAbs := by exact_mod_cast hw_eq
    rw [hw_nat]; exact hw_sum

/-- Exact logarithmic upper bound on `4 * murogaWeightBound m + 1` for every `m ≥ 3`:
`log(4 · W_Muroga(m) + 1) ≤ log(5 m) + ((m + 1) / 2) log(m + 1) - m log 2`! -/
theorem log_four_mul_murogaWeightBound_add_one_le {m : ℕ} (hm : 3 ≤ m) :
    Real.log (4 * (murogaWeightBound m : ℝ) + 1) ≤
      Real.log (5 * (m : ℝ)) + ((m : ℝ) + 1) / 2 * Real.log ((m : ℝ) + 1) - (m : ℝ) * Real.log 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set U : ℝ := (Real.sqrt ((m : ℝ) + 1)) ^ (m + 1) / (2 : ℝ) ^ m
  have hU_pos : 0 < U := by positivity
  have hU_ge2 : (2 : ℝ) ≤ U := by
    have hsq : (2 : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ≤ m + 1))
    have hpow : (2 : ℝ) ^ (m + 1) ≤ (Real.sqrt ((m : ℝ) + 1)) ^ (m + 1) :=
      pow_le_pow_left₀ zero_le_two hsq (m + 1)
    rw [pow_succ'] at hpow
    dsimp only [U]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hc_le : (murogaCoordBound m : ℝ) ≤ U := by
    have h1 : murogaCoordBound m * 2 ^ m ≤ Nat.sqrt ((m + 1) ^ (m + 1)) :=
      Nat.div_mul_le_self _ _
    have h2 : (murogaCoordBound m * 2 ^ m) ^ 2 ≤ (m + 1) ^ (m + 1) :=
      (Nat.pow_le_pow_left h1 2).trans (by rw [sq]; exact Nat.sqrt_le _)
    have h2R : ((murogaCoordBound m : ℝ) * (2 : ℝ) ^ m) ^ 2 ≤ ((m : ℝ) + 1) ^ (m + 1) := by
      exact_mod_cast h2
    have hsqU : (U * (2 : ℝ) ^ m) ^ 2 = ((m : ℝ) + 1) ^ (m + 1) := by
      dsimp only [U]
      rw [div_mul_cancel₀ _ (by positivity), ← pow_mul, mul_comm (m + 1) 2, pow_mul,
        Real.sq_sqrt hm1_pos.le]
    have hle : (murogaCoordBound m : ℝ) * (2 : ℝ) ^ m ≤ U * (2 : ℝ) ^ m :=
      le_of_sq_le_sq (h2R.trans_eq hsqU.symm) (by positivity)
    exact le_of_mul_le_mul_right hle (by positivity)
  have h4W1 : 4 * (murogaWeightBound m : ℝ) + 1 ≤ 5 * (m : ℝ) * U := by
    unfold murogaWeightBound
    push_cast
    have h1 : (m : ℝ) * (murogaCoordBound m : ℝ) ≤ (m : ℝ) * U :=
      mul_le_mul_of_nonneg_left hc_le hm_pos.le
    have h2 : (1 : ℝ) ≤ (m : ℝ) * U := by
      have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    linarith
  calc Real.log (4 * (murogaWeightBound m : ℝ) + 1)
      ≤ Real.log (5 * (m : ℝ) * U) := Real.log_le_log (by positivity) h4W1
    _ = Real.log (5 * (m : ℝ)) + Real.log U := Real.log_mul (by positivity) hU_pos.ne'
    _ = Real.log (5 * (m : ℝ)) + ((m : ℝ) + 1) / 2 * Real.log ((m : ℝ) + 1) - (m : ℝ) * Real.log 2 := by
        dsimp only [U]
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
          Real.log_sqrt hm1_pos.le]
        push_cast; ring

/-! ### 3.6 Universal Arbitrary-Threshold Majority Discriminator & Total-Extension Transfer Theorem -/

/-- Exact universal discriminator inequality for ANY `s`-gate majority circuit with ARBITRARY
integer threshold `θ : ℤ`, against ANY valid-only `±1` tensor `T(u,v,w) = 1_V · boolSign(f)`! -/
theorem maj_discriminator_valid_le {X1 X2 X3 s : ℕ} (h1 : 0 < X1) (h2 : 0 < X2) (h3 : 0 < X3)
    (valid : Fin X1 → Fin X2 → Fin X3 → Prop) [∀ u v w, Decidable (valid u v w)]
    (f : Fin X1 → Fin X2 → Fin X3 → Bool)
    (T : Fin X1 → Fin X2 → Fin X3 → ℂ)
    (hT : ∀ u v w, T u v w = if valid u v w then (boolSign (f u v w) : ℂ) else 0)
    (gates : Fin s → Fin X1 → Fin X2 → Fin X3 → Bool) (θ : ℤ)
    (hagree : ∀ u v w, valid u v w →
      decide (θ ≤ ∑ j : Fin s, if gates j u v w then (1 : ℤ) else 0) = f u v w) :
    (((Finset.univ.filter fun q : Fin X1 × Fin X2 × Fin X3 => valid q.1 q.2.1 q.2.2).card : ℝ) /
      ((X1 * X2 * X3 : ℝ))) ≤
      (∑ j : Fin s, ‖corr3 T (fun u v w => (boolSign (gates j u v w) : ℂ))‖) +
      ((s : ℝ) + 1) * ‖mean3 T‖ := by
  have hVol_pos : (0 : ℝ) < (X1 * X2 * X3 : ℝ) := by positivity
  set V := Finset.univ.filter fun q : Fin X1 × Fin X2 × Fin X3 => valid q.1 q.2.1 q.2.2
  have hV_sum : (V.card : ℝ) / (X1 * X2 * X3 : ℝ) =
      (X1 * X2 * X3 : ℝ)⁻¹ * ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3,
        if valid u v w then (1 : ℝ) else 0 := by
    rw [div_eq_inv_mul]; congr 1
    dsimp only [V]
    rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by
      by_cases hv : valid u v w <;> simp [hv]
  rw [hV_sum]
  by_cases hθ_lo : θ ≤ 0
  · -- Circuit is constant `true` (`boolSign true = -1`), so `ρ_V = -(mean3 T).re ≤ ‖mean3 T‖`!
    have hre : (X1 * X2 * X3 : ℝ)⁻¹ * ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3,
          (if valid u v w then (1 : ℝ) else 0) = -(mean3 T).re := by
      unfold mean3
      rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum, ← mul_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Complex.re_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [Complex.re_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun w _ => ?_
      rw [hT u v w]
      by_cases hv : valid u v w
      · have hf : f u v w = true := by
          rw [← hagree u v w hv, decide_eq_true_eq]
          have hnn : (0 : ℤ) ≤ ∑ j : Fin s, if gates j u v w then (1 : ℤ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          omega
        simp [hv, hf, boolSign]
      · simp [hv]
    rw [hre]
    have h1r : -(mean3 T).re ≤ ‖mean3 T‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have h2r : ‖mean3 T‖ ≤ ((s : ℝ) + 1) * ‖mean3 T‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) s])
    have h3r : 0 ≤ ∑ j : Fin s, ‖corr3 T (fun u v w => (boolSign (gates j u v w) : ℂ))‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  · by_cases hθ_hi : (s : ℤ) < θ
    · -- Circuit is constant `false` (`boolSign false = 1`), so `ρ_V = (mean3 T).re ≤ ‖mean3 T‖`!
      have hre : (X1 * X2 * X3 : ℝ)⁻¹ * ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3,
            (if valid u v w then (1 : ℝ) else 0) = (mean3 T).re := by
        unfold mean3
        rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum]
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Complex.re_sum]; refine Finset.sum_congr rfl fun v _ => ?_
        rw [Complex.re_sum]; refine Finset.sum_congr rfl fun w _ => ?_
        rw [hT u v w]
        by_cases hv : valid u v w
        · have hf : f u v w = false := by
            rw [← hagree u v w hv, decide_eq_false_iff_not]
            have hle : (∑ j : Fin s, if gates j u v w then (1 : ℤ) else 0) ≤ (s : ℤ) := by
              calc _ ≤ ∑ _j : Fin s, (1 : ℤ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
                _ = (s : ℤ) := by simp
            omega
          simp [hv, hf, boolSign]
        · simp [hv]
      rw [hre]
      have h1r : (mean3 T).re ≤ ‖mean3 T‖ := Complex.re_le_norm _
      have h2r : ‖mean3 T‖ ≤ ((s : ℝ) + 1) * ‖mean3 T‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) s])
      have h3r : 0 ≤ ∑ j : Fin s, ‖corr3 T (fun u v w => (boolSign (gates j u v w) : ℂ))‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    · -- Nontrivial range `1 ≤ θ ≤ s`: pointwise `1 ≤ boolSign(M) · (∑_j boolSign(g_j) + (2 θ - 1 - s))`!
      have hθ_range : 1 ≤ θ ∧ θ ≤ (s : ℤ) := ⟨by omega, by omega⟩
      have hpt : ∀ u v w, (if valid u v w then (1 : ℝ) else 0) ≤
          (∑ j : Fin s, (T u v w * (boolSign (gates j u v w) : ℂ)).re) +
            (2 * (θ : ℝ) - 1 - (s : ℝ)) * (T u v w).re := fun u v w => by
        rw [hT u v w]
        by_cases hv : valid u v w
        · rw [ite_eq_left hv, ite_eq_left hv]
          set K : ℤ := ∑ j : Fin s, if gates j u v w then (1 : ℤ) else 0
          have hsum_bs : (∑ j : Fin s, ((boolSign (f u v w) : ℂ) * (boolSign (gates j u v w) : ℂ)).re) =
              ((boolSign (f u v w) : ℤ) : ℝ) * ((s : ℝ) - 2 * (K : ℝ)) := by
            have h1a : ∀ j : Fin s, ((boolSign (f u v w) : ℂ) * (boolSign (gates j u v w) : ℂ)).re =
                ((boolSign (f u v w) : ℤ) : ℝ) * ((boolSign (gates j u v w) : ℤ) : ℝ) := fun j => by
              rw [← Int.cast_mul, ← Complex.ofReal_intCast, Complex.ofReal_re, Int.cast_mul]
            simp_rw [h1a, ← Finset.mul_sum]
            congr 1
            have h2a : (∑ j : Fin s, ((boolSign (gates j u v w) : ℤ) : ℝ)) =
                ∑ j : Fin s, (1 - 2 * (if gates j u v w then (1 : ℝ) else 0)) :=
              Finset.sum_congr rfl fun j _ => by unfold boolSign; cases gates j u v w <;> norm_num
            rw [h2a, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
            congr 2; dsimp only [K]; push_cast
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
          rw [hsum_bs, ← Complex.ofReal_intCast, Complex.ofReal_re]
          have hcomb : ((boolSign (f u v w) : ℤ) : ℝ) * ((s : ℝ) - 2 * (K : ℝ)) +
              (2 * (θ : ℝ) - 1 - (s : ℝ)) * ((boolSign (f u v w) : ℤ) : ℝ) =
              ((boolSign (f u v w) : ℤ) : ℝ) * (2 * (θ : ℝ) - 1 - 2 * (K : ℝ)) := by ring
          rw [hcomb, ← hagree u v w hv]
          change (1 : ℝ) ≤ ((boolSign (decide (θ ≤ K)) : ℤ) : ℝ) * (2 * (θ : ℝ) - 1 - 2 * (K : ℝ))
          unfold boolSign
          by_cases hge : θ ≤ K
          · simp only [hge, decide_true, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_one_mul]
            have : (θ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hge
            linarith
          · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_one, one_mul]
            have : (K : ℝ) ≤ (θ : ℝ) - 1 := by exact_mod_cast (by omega : K ≤ θ - 1)
            linarith
        · simp [hv]
      have hre_corr : ∀ j : Fin s,
          (X1 * X2 * X3 : ℝ)⁻¹ * ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3,
            (T u v w * (boolSign (gates j u v w) : ℂ)).re =
          (corr3 T (fun u v w => (boolSign (gates j u v w) : ℂ))).re := fun j => by
        unfold corr3
        rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum]
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Complex.re_sum]; refine Finset.sum_congr rfl fun v _ => ?_
        rw [Complex.re_sum]
      have hre_mean : (X1 * X2 * X3 : ℝ)⁻¹ * ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, (T u v w).re =
          (mean3 T).re := by
        unfold mean3
        rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum]
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Complex.re_sum]; refine Finset.sum_congr rfl fun v _ => ?_
        rw [Complex.re_sum]
      have hcoeff : |2 * (θ : ℝ) - 1 - (s : ℝ)| ≤ (s : ℝ) + 1 := by
        rw [abs_le]
        have hloR : (1 : ℝ) ≤ (θ : ℝ) := by exact_mod_cast hθ_range.1
        have hhiR : (θ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hθ_range.2
        constructor <;> linarith
      calc (X1 * X2 * X3 : ℝ)⁻¹ * ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3,
              (if valid u v w then (1 : ℝ) else 0)
          ≤ (X1 * X2 * X3 : ℝ)⁻¹ * ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3,
              ((∑ j : Fin s, (T u v w * (boolSign (gates j u v w) : ℂ)).re) +
                (2 * (θ : ℝ) - 1 - (s : ℝ)) * (T u v w).re) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
              Finset.sum_le_sum fun w _ => hpt u v w) (inv_nonneg.mpr hVol_pos.le)
        _ = (∑ j : Fin s, (corr3 T (fun u v w => (boolSign (gates j u v w) : ℂ))).re) +
              (2 * (θ : ℝ) - 1 - (s : ℝ)) * (mean3 T).re := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
            refine congrArg₂ (· + ·) ?_ ?_
            · have hswap : (∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3, ∑ j : Fin s,
                    (T u v w * (boolSign (gates j u v w) : ℂ)).re) =
                  ∑ j : Fin s, ∑ u : Fin X1, ∑ v : Fin X2, ∑ w : Fin X3,
                    (T u v w * (boolSign (gates j u v w) : ℂ)).re := by
                calc _ = ∑ u, ∑ v, ∑ j, ∑ w, _ :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ u, ∑ j, ∑ v, ∑ w, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = _ := Finset.sum_comm
              rw [hswap, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => hre_corr j
            · rw [mul_left_comm, hre_mean]
        _ ≤ (∑ j : Fin s, ‖corr3 T (fun u v w => (boolSign (gates j u v w) : ℂ))‖) +
              ((s : ℝ) + 1) * ‖mean3 T‖ := by
            have h1s := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
              Complex.re_le_norm (corr3 T (fun u v w => (boolSign (gates j u v w) : ℂ)))
            have h2s : (2 * (θ : ℝ) - 1 - (s : ℝ)) * (mean3 T).re ≤ ((s : ℝ) + 1) * ‖mean3 T‖ := by
              calc _ ≤ |(2 * (θ : ℝ) - 1 - (s : ℝ)) * (mean3 T).re| := le_abs_self _
                _ = |2 * (θ : ℝ) - 1 - (s : ℝ)| * |(mean3 T).re| := abs_mul _ _
                _ ≤ ((s : ℝ) + 1) * ‖mean3 T‖ :=
                    mul_le_mul hcoeff (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)
            linarith

/-- **Universal Total-Extension `U³` Circuit Floor Transfer (`total_extension_u3_circuit_floors`):**
Given ANY valid-only `±1` tensor `T` on `Fin (2^b1) × Fin (2^b2) × Fin (2^b3)` with
`box3Norm T ≤ B` and `‖mean3 T‖ ≤ B_dc`, EVERY total Boolean extension agreeing with `f` on `valid`
simultaneously obeys ALL 6 unconditional lower bounds:
1. 3-party deterministic NOF: `ρ_V ≤ 2^c · B`,
2. Single `PTF₂^W`: `ρ_V ≤ ((2/π) log(4 W + 1) + 3/2) · B`,
3. `MAJ_s ∘ PTF₂^W` (arbitrary `θ : ℤ`): `ρ_V ≤ s · ((2/π) log(4 W + 1) + 3/2) · B + (s + 1) · B_dc`,
4. `MAJ_s ∘ RealPTF₂` (arbitrary real weights & `θ : ℤ`): `ρ_V ≤ s · ((2/π) log(4 W_Muroga(N(N+1)/2) + 1) + 3/2) · B + (s + 1) · B_dc`,
5. `MAJ_s ∘ Poly₂` (arbitrary `θ : ℤ`): `ρ_V ≤ s · B + (s + 1) · B_dc`,
6. `SYM ∘ AND₂`: `ρ_V ≤ √(s + 1) · B`! -/
theorem total_extension_u3_circuit_floors {b1 b2 b3 N : ℕ}
    (valid : Fin (2 ^ b1) → Fin (2 ^ b2) → Fin (2 ^ b3) → Prop)
    [∀ u v w, Decidable (valid u v w)]
    (f : Fin (2 ^ b1) → Fin (2 ^ b2) → Fin (2 ^ b3) → Bool)
    (T : Fin (2 ^ b1) → Fin (2 ^ b2) → Fin (2 ^ b3) → ℂ)
    (hT : ∀ u v w, T u v w = if valid u v w then (boolSign (f u v w) : ℂ) else 0)
    {B B_dc : ℝ} (hB : box3Norm T ≤ B) (hBdc : ‖mean3 T‖ ≤ B_dc) :
    let ρV : ℝ :=
      ((Finset.univ.filter fun q : Fin (2 ^ b1) × Fin (2 ^ b2) × Fin (2 ^ b3) => valid q.1 q.2.1 q.2.2).card : ℝ) /
      (((2 ^ b1 : ℕ) * (2 ^ b2 : ℕ) * (2 ^ b3 : ℕ) : ℝ))
    (∀ {c : ℕ} (P : NOF3Protocol (2 ^ b1) (2 ^ b2) (2 ^ b3) c),
      (∀ u v w, valid u v w → P.eval u v w = f u v w) → ρV ≤ (2 : ℝ) ^ c * B) ∧
    (∀ {W : ℕ} (g : IntPTF2 N), g.weightSum ≤ W →
      (∀ u v w, valid u v w → g.eval (split3Bits b1 b2 b3 N u v w) = f u v w) →
      ρV ≤ ((2 / Real.pi) * Real.log (4 * (W : ℝ) + 1) + 3 / 2) * B) ∧
    (∀ {s W : ℕ} (C : MajOfIntPTF2 N s W),
      (∀ u v w, valid u v w → C.eval (split3Bits b1 b2 b3 N u v w) = f u v w) →
      ρV ≤ (s : ℝ) * ((2 / Real.pi) * Real.log (4 * (W : ℝ) + 1) + 3 / 2) * B + ((s : ℝ) + 1) * B_dc) ∧
    (∀ {s : ℕ} (C : MajOfRealPTF2 N s),
      (∀ u v w, valid u v w → C.eval (split3Bits b1 b2 b3 N u v w) = f u v w) →
      ρV ≤ (s : ℝ) * ((2 / Real.pi) * Real.log (4 * (murogaWeightBound (N * (N + 1) / 2) : ℝ) + 1) + 3 / 2) * B +
        ((s : ℝ) + 1) * B_dc) ∧
    (∀ {s : ℕ} (C : MajOfPoly2 N s),
      (∀ u v w, valid u v w → C.eval (split3Bits b1 b2 b3 N u v w) = f u v w) →
      ρV ≤ (s : ℝ) * B + ((s : ℝ) + 1) * B_dc) ∧
    (∀ {s : ℕ} (C : SymOfAnd2 N s),
      (∀ u v w, valid u v w → C.eval (split3Bits b1 b2 b3 N u v w) = f u v w) →
      ρV ≤ Real.sqrt ((s : ℝ) + 1) * B) := by
  extract_lets ρV
  have h1 : 0 < 2 ^ b1 := Nat.two_pow_pos b1
  have h2 : 0 < 2 ^ b2 := Nat.two_pow_pos b2
  have h3 : 0 < 2 ^ b3 := Nat.two_pow_pos b3
  have hρ_eq : ∀ (F : Fin (2 ^ b1) → Fin (2 ^ b2) → Fin (2 ^ b3) → Bool),
      (∀ u v w, valid u v w → F u v w = f u v w) →
      ρV ≤ ‖corr3 T (fun u v w => (boolSign (F u v w) : ℂ))‖ := fun F hF => by
    have hre : ρV = (corr3 T (fun u v w => (boolSign (F u v w) : ℂ))).re := by
      unfold corr3
      rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
      dsimp only [ρV]; rw [div_eq_inv_mul]; congr 1
      rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_prod_type, Complex.re_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hT u v w]
      by_cases hv : valid u v w
      · rw [ite_eq_left hv, ite_eq_left hv, hF u v w hv, ← Int.cast_mul, ← Complex.ofReal_intCast, Complex.ofReal_re]
        unfold boolSign; cases f u v w <;> norm_num
      · simp [hv]
    rw [hre]; exact Complex.re_le_norm _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. 3-party deterministic NOF
    intro c P hP
    exact (hρ_eq P.eval hP).trans ((nof3_corr_le_two_pow_box3 h1 h2 h3 T P).trans
      (mul_le_mul_of_nonneg_left hB (by positivity)))
  · -- 2. Single `IntPTF2`
    intro W g hgW hg
    have hC_nn : 0 ≤ (2 / Real.pi) * Real.log (4 * (W : ℝ) + 1) + 3 / 2 := by
      have h41 : (1 : ℝ) ≤ 4 * (W : ℝ) + 1 := by
        have hW0 : (0 : ℝ) ≤ 4 * (W : ℝ) := by positivity
        linarith
      have hlog_nn : 0 ≤ Real.log (4 * (W : ℝ) + 1) := Real.log_nonneg h41
      positivity
    exact (hρ_eq (fun u v w => g.eval (split3Bits b1 b2 b3 N u v w)) hg).trans
      ((ptf2_weight_corr_le_logW_box3 T g hgW).trans (mul_le_mul_of_nonneg_left hB hC_nn))
  · -- 3. `MajOfIntPTF2`
    intro s W C hC
    have hdisc := maj_discriminator_valid_le h1 h2 h3 valid f T hT
      (fun j u v w => (C.gates j).eval (split3Bits b1 b2 b3 N u v w)) C.θ hC
    have hC_nn : 0 ≤ (2 / Real.pi) * Real.log (4 * (W : ℝ) + 1) + 3 / 2 := by
      have h41 : (1 : ℝ) ≤ 4 * (W : ℝ) + 1 := by
        have hW0 : (0 : ℝ) ≤ 4 * (W : ℝ) := by positivity
        linarith
      have hlog_nn : 0 ≤ Real.log (4 * (W : ℝ) + 1) := Real.log_nonneg h41
      positivity
    refine hdisc.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hBdc (by positivity)))
    calc (∑ j : Fin s, ‖corr3 T (fun u v w => (boolSign ((C.gates j).eval (split3Bits b1 b2 b3 N u v w)) : ℂ))‖)
        ≤ ∑ _j : Fin s, (((2 / Real.pi) * Real.log (4 * (W : ℝ) + 1) + 3 / 2) * B) :=
          Finset.sum_le_sum fun j _ =>
            (ptf2_weight_corr_le_logW_box3 T (C.gates j) (C.weight_le j)).trans
              (mul_le_mul_of_nonneg_left hB hC_nn)
      _ = (s : ℝ) * ((2 / Real.pi) * Real.log (4 * (W : ℝ) + 1) + 3 / 2) * B := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · -- 4. `MajOfRealPTF2` via Muroga quantization
    intro s C hC
    choose g' hg'_eq hg'_w using fun j : Fin s => realPTF2_to_intPTF2_muroga (C.gates j)
    let C' : MajOfIntPTF2 N s (murogaWeightBound (N * (N + 1) / 2)) :=
      { gates := g', weight_le := hg'_w, θ := C.θ }
    have hC' : ∀ u v w, valid u v w → C'.eval (split3Bits b1 b2 b3 N u v w) = f u v w := fun u v w hv => by
      rw [← hC u v w hv]
      unfold MajOfIntPTF2.eval MajOfRealPTF2.eval; dsimp only [C']
      congr 2; refine Finset.sum_congr rfl fun j _ => by rw [hg'_eq j]
    have hdisc := maj_discriminator_valid_le h1 h2 h3 valid f T hT
      (fun j u v w => (C'.gates j).eval (split3Bits b1 b2 b3 N u v w)) C'.θ hC'
    have hC_nn : 0 ≤ (2 / Real.pi) * Real.log (4 * (murogaWeightBound (N * (N + 1) / 2) : ℝ) + 1) + 3 / 2 := by
      have h41 : (1 : ℝ) ≤ 4 * (murogaWeightBound (N * (N + 1) / 2) : ℝ) + 1 := by
        have hW0 : (0 : ℝ) ≤ 4 * (murogaWeightBound (N * (N + 1) / 2) : ℝ) := by positivity
        linarith
      have hlog_nn : 0 ≤ Real.log (4 * (murogaWeightBound (N * (N + 1) / 2) : ℝ) + 1) :=
        Real.log_nonneg h41
      positivity
    refine hdisc.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hBdc (by positivity)))
    calc (∑ j : Fin s, ‖corr3 T (fun u v w => (boolSign ((C'.gates j).eval (split3Bits b1 b2 b3 N u v w)) : ℂ))‖)
        ≤ ∑ _j : Fin s, (((2 / Real.pi) * Real.log (4 * (murogaWeightBound (N * (N + 1) / 2) : ℝ) + 1) + 3 / 2) * B) :=
          Finset.sum_le_sum fun j _ =>
            (ptf2_weight_corr_le_logW_box3 T (C'.gates j) (C'.weight_le j)).trans
              (mul_le_mul_of_nonneg_left hB hC_nn)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · -- 5. `MajOfPoly2`
    intro s C hC
    have hdisc := maj_discriminator_valid_le h1 h2 h3 valid f T hT
      (fun j u v w => (C.gates j).eval (split3Bits b1 b2 b3 N u v w)) C.θ hC
    refine hdisc.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hBdc (by positivity)))
    calc (∑ j : Fin s, ‖corr3 T (fun u v w => (boolSign ((C.gates j).eval (split3Bits b1 b2 b3 N u v w)) : ℂ))‖)
        ≤ ∑ _j : Fin s, B := Finset.sum_le_sum fun j _ => (poly2F2_corr_le_box3 T (C.gates j)).trans hB
      _ = (s : ℝ) * B := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · -- 6. `SymOfAnd2`
    intro s C hC
    exact (hρ_eq (fun u v w => C.eval (split3Bits b1 b2 b3 N u v w)) hC).trans
      ((symOfAnd2_corr_le_sqrt_box3 T C).trans (mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _)))

end Section3Method2AAndCircuitFloors

/-! ## Section 4: 4-Way Shifted Cubic Non-Squareness (`p ≥ 11`) & `j = 0` Validity-Indicator `‖χ_V‖_{□³}` Bound -/

section Section4J0ChiVBox3

private theorem zmod_nat_ne_zero_of_lt {p k : ℕ} [Fact p.Prime] (hk0 : 0 < k) (hkp : k < p) :
    (k : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
  have hle := Nat.le_of_dvd hk0 hdvd
  omega

private theorem cubic_shift_monic_deg {p : ℕ} [Fact p.Prime] (s b : ZMod p) :
    ((X + C s) ^ 3 + C b : (ZMod p)[X]).Monic ∧
    ((X + C s) ^ 3 + C b : (ZMod p)[X]).natDegree = 3 := by
  have h1 : (X + C s : (ZMod p)[X]).Monic := monic_X_add_C s
  have h3 : ((X + C s) ^ 3 : (ZMod p)[X]).Monic := h1.pow 3
  have hdeg3 : ((X + C s) ^ 3 : (ZMod p)[X]).natDegree = 3 := by
    rw [h1.natDegree_pow, natDegree_X_add_C, mul_one]
  have hlt : (C b : (ZMod p)[X]).degree < ((X + C s) ^ 3 : (ZMod p)[X]).degree := by
    calc (C b : (ZMod p)[X]).degree ≤ 0 := degree_C_le
      _ < (3 : WithBot ℕ) := by decide
      _ = ((X + C s) ^ 3 : (ZMod p)[X]).degree := by
        rw [Polynomial.degree_eq_natDegree h3.ne_zero, hdeg3]; rfl
  refine ⟨?_, ?_⟩
  · rw [Polynomial.Monic, leadingCoeff_add_of_degree_lt' hlt, h3.leadingCoeff]
  · rw [natDegree_add_eq_left_of_degree_lt hlt, hdeg3]

private theorem cubic_shift_squarefree {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) (s : ZMod p) :
    Squarefree ((X + C s) ^ 3 + C b : (ZMod p)[X]) := by
  intro d hd
  rcases hd with ⟨q, hq⟩
  set F : (ZMod p)[X] := (X + C s) ^ 3 + C b
  have h3ne : (3 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 3) (by decide) (by omega)
  have hdF : d ∣ F := ⟨d * q, by rw [hq]; ring⟩
  have hderiv_F : Polynomial.derivative F = C 3 * (X + C s) ^ 2 := by
    dsimp only [F]
    rw [map_add, derivative_pow, derivative_X_add_C, derivative_C, add_zero, mul_one]
    simp only [Nat.cast_ofNat]
  have hd_deriv : d ∣ Polynomial.derivative F := by
    rw [hq]
    refine ⟨C 2 * Polynomial.derivative d * q + d * Polynomial.derivative q, ?_⟩
    rw [derivative_mul, derivative_mul]
    simp only [map_ofNat]
    ring
  have hcomb : C 3 * F - (X + C s) * Polynomial.derivative F = C (3 * b) := by
    dsimp only [F]; rw [hderiv_F, map_mul, map_ofNat]; ring
  have hd_const : d ∣ C (3 * b) := by
    rw [← hcomb]
    exact dvd_sub (dvd_mul_of_dvd_right hdF _) (dvd_mul_of_dvd_right hd_deriv _)
  have h3b_ne : (3 * b : ZMod p) ≠ 0 := mul_ne_zero h3ne hb
  have hunit_const : IsUnit (C (3 * b) : (ZMod p)[X]) :=
    isUnit_iff_exists_inv.mpr ⟨C (3 * b)⁻¹, by rw [← C_mul, mul_inv_cancel₀ h3b_ne, map_one]⟩
  exact isUnit_of_dvd_unit hd_const hunit_const

private theorem cubic_shift_gcd_deg_le_one {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p)
    {b : ZMod p} {s t : ZMod p} (hst : s ≠ t)
    {q : (ZMod p)[X]}
    (hs : q ∣ (X + C s) ^ 3 + C b) (ht : q ∣ (X + C t) ^ 3 + C b) :
    q.natDegree ≤ 1 ∧ (1 ≤ q.natDegree → (t - s) ^ 6 = -27 * b ^ 2) := by
  set δ : ZMod p := t - s
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hst.symm
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 2) (by decide) (by omega)
  have h2δ2 : (2 * δ ^ 2 : ZMod p) ≠ 0 := mul_ne_zero h2ne (pow_ne_zero 2 hδ)
  set Fs : (ZMod p)[X] := (X + C s) ^ 3 + C b
  set Ft : (ZMod p)[X] := (X + C t) ^ 3 + C b
  set Q : (ZMod p)[X] := C 3 * (X + C s) ^ 2 + C (3 * δ) * (X + C s) + C (δ ^ 2)
  set L : (ZMod p)[X] := C (2 * δ ^ 2) * (X + C s) + C (δ ^ 3 + 3 * b)
  have hFt_sub : Ft - Fs = C δ * Q := by
    have hts : X + C t = (X + C s) + C δ := by
      dsimp only [δ]; rw [add_assoc, ← C_add, add_sub_cancel]
    dsimp only [Ft, Fs, Q]
    rw [hts]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  have hL_eq : C 3 * Fs - (X + C s - C δ) * Q = L := by
    dsimp only [Fs, Q, L]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hqQ : q ∣ Q := by
    have h1 : q ∣ C δ * Q := by rw [← hFt_sub]; exact dvd_sub ht hs
    have h2 : C δ⁻¹ * (C δ * Q) = Q := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hδ, map_one, one_mul]
    rw [← h2]; exact dvd_mul_of_dvd_right h1 _
  have hqL : q ∣ L := by
    rw [← hL_eq]
    exact dvd_sub (dvd_mul_of_dvd_right hs _) (dvd_mul_of_dvd_right hqQ _)
  have hL_lin : L = C (2 * δ ^ 2) * X + C (2 * δ ^ 2 * s + δ ^ 3 + 3 * b) := by
    dsimp only [L]; simp only [map_add, map_mul]; ring
  have hL_deg : L.natDegree = 1 := by
    rw [hL_lin]
    have hdeg1 : (C (2 * δ ^ 2) * X : (ZMod p)[X]).natDegree = 1 := by
      rw [natDegree_C_mul h2δ2, natDegree_X]
    have hlt : (C (2 * δ ^ 2 * s + δ ^ 3 + 3 * b) : (ZMod p)[X]).natDegree <
        (C (2 * δ ^ 2) * X : (ZMod p)[X]).natDegree := by
      rw [natDegree_C, hdeg1]; decide
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, hdeg1]
  have hL_ne : L ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hL_deg; omega
  have hq_le : q.natDegree ≤ 1 := by
    rw [← hL_deg]; exact natDegree_le_of_dvd hqL hL_ne
  refine ⟨hq_le, fun hq1 => ?_⟩
  have hq_deg : q.natDegree = 1 := by omega
  rcases hqL with ⟨r, hr⟩
  have hq_ne : q ≠ 0 := fun h0 => by rw [h0, zero_mul] at hr; exact hL_ne hr
  have hr_ne : r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hr; exact hL_ne hr
  have hr_deg : r.natDegree = 0 := by
    have hmul_deg : L.natDegree = q.natDegree + r.natDegree := by
      rw [hr, natDegree_mul hq_ne hr_ne]
    omega
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hr_deg
  have hc_ne : c ≠ 0 := fun h0 => hr_ne (by rw [h0, map_zero])
  set x0 : ZMod p := -s - (δ ^ 3 + 3 * b) * (2 * δ ^ 2)⁻¹
  have hLx0 : L.eval x0 = 0 := by
    dsimp only [L, x0]
    simp only [eval_add, eval_mul, eval_X, eval_C]
    have hxs : -s - (δ ^ 3 + 3 * b) * (2 * δ ^ 2)⁻¹ + s = -((δ ^ 3 + 3 * b) * (2 * δ ^ 2)⁻¹) := by ring
    rw [hxs]
    have hmul : 2 * δ ^ 2 * -((δ ^ 3 + 3 * b) * (2 * δ ^ 2)⁻¹) = -(δ ^ 3 + 3 * b) := by
      field_simp [h2δ2]
    rw [hmul]; ring
  have hqx0 : q.eval x0 = 0 := by
    rw [hr, eval_mul, eval_C] at hLx0
    exact (mul_eq_zero.mp hLx0).resolve_right hc_ne
  have hQx0 : Q.eval x0 = 0 := by
    rcases hqQ with ⟨u, hu⟩
    rw [hu, eval_mul, hqx0, zero_mul]
  have hid : (2 * δ ^ 2) ^ 2 * Q.eval x0 = δ ^ 6 + 27 * b ^ 2 := by
    dsimp only [Q, x0]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    have hxs : -s - (δ ^ 3 + 3 * b) * (2 * δ ^ 2)⁻¹ + s = -(δ ^ 3 + 3 * b) * (2 * δ ^ 2)⁻¹ := by ring
    rw [hxs]
    field_simp [h2δ2]; ring
  rw [hQx0, mul_zero] at hid
  linear_combination -hid

private theorem poly_squarefree_dvd_of_dvd_sq {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]}
    (hf : Squarefree f) (hdvd : f ∣ g * g) : f ∣ g := by
  have hf_ne : f ≠ 0 := hf.ne_zero
  set d : (ZMod p)[X] := EuclideanDomain.gcd f g
  have hd_f : d ∣ f := EuclideanDomain.gcd_dvd_left f g
  have hd_g : d ∣ g := EuclideanDomain.gcd_dvd_right f g
  have hd_ne : d ≠ 0 := fun h0 => hf_ne (zero_dvd_iff.mp (h0 ▸ hd_f))
  rcases hd_f with ⟨r, hr⟩
  rcases hd_g with ⟨g', hg'⟩
  have hbez : d = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g :=
    EuclideanDomain.gcd_eq_gcd_ab f g
  have hcop : IsCoprime r g' := by
    refine ⟨EuclideanDomain.gcdA f g, EuclideanDomain.gcdB f g, ?_⟩
    have h1 : d * (EuclideanDomain.gcdA f g * r + EuclideanDomain.gcdB f g * g') = d * 1 := by
      calc d * (EuclideanDomain.gcdA f g * r + EuclideanDomain.gcdB f g * g')
          = (d * r) * EuclideanDomain.gcdA f g + (d * g') * EuclideanDomain.gcdB f g := by ring
        _ = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g := by rw [← hr, ← hg']
        _ = d * 1 := by rw [← hbez, mul_one]
    exact mul_left_cancel₀ hd_ne h1
  have hr_dvd : r ∣ d * (g' * g') := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : d * (d * (g' * g')) = d * (r * k) := by
      calc d * (d * (g' * g')) = (d * g') * (d * g') := by ring
        _ = g * g := by rw [← hg']
        _ = f * k := hk
        _ = d * (r * k) := by rw [hr]; ring
    exact mul_left_cancel₀ hd_ne h1
  have hr_d : r ∣ d := (hcop.mul_right hcop).dvd_of_dvd_mul_right hr_dvd
  have hrr_f : r * r ∣ f := by rw [hr]; exact mul_dvd_mul_right hr_d r
  have hunit_r : IsUnit r := hf r hrr_f
  have hf_d : f ∣ d := by
    rcases hunit_r.exists_right_inv with ⟨u, hu⟩
    exact ⟨u, by rw [hr, mul_assoc, hu, mul_one]⟩
  exact hf_d.trans ⟨g', hg'⟩

private theorem poly_dvd_gcd_mul_gcd {p : ℕ} [Fact p.Prime] {f u v : (ZMod p)[X]}
    (hf_ne : f ≠ 0) (hdvd : f ∣ u * v) :
    f ∣ EuclideanDomain.gcd f u * EuclideanDomain.gcd f v := by
  set d : (ZMod p)[X] := EuclideanDomain.gcd f u
  have hd_f : d ∣ f := EuclideanDomain.gcd_dvd_left f u
  have hd_u : d ∣ u := EuclideanDomain.gcd_dvd_right f u
  have hd_ne : d ≠ 0 := fun h0 => hf_ne (zero_dvd_iff.mp (h0 ▸ hd_f))
  rcases hd_f with ⟨r, hr⟩
  rcases hd_u with ⟨u', hu'⟩
  have hbez : d = f * EuclideanDomain.gcdA f u + u * EuclideanDomain.gcdB f u :=
    EuclideanDomain.gcd_eq_gcd_ab f u
  have hcop : IsCoprime r u' := by
    refine ⟨EuclideanDomain.gcdA f u, EuclideanDomain.gcdB f u, ?_⟩
    have h1 : d * (EuclideanDomain.gcdA f u * r + EuclideanDomain.gcdB f u * u') = d * 1 := by
      calc d * (EuclideanDomain.gcdA f u * r + EuclideanDomain.gcdB f u * u')
          = (d * r) * EuclideanDomain.gcdA f u + (d * u') * EuclideanDomain.gcdB f u := by ring
        _ = f * EuclideanDomain.gcdA f u + u * EuclideanDomain.gcdB f u := by rw [← hr, ← hu']
        _ = d * 1 := by rw [← hbez, mul_one]
    exact mul_left_cancel₀ hd_ne h1
  have hr_uv : r ∣ u' * v := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : d * (u' * v) = d * (r * k) := by
      calc d * (u' * v) = (d * u') * v := by ring
        _ = u * v := by rw [← hu']
        _ = f * k := hk
        _ = d * (r * k) := by rw [hr]; ring
    exact mul_left_cancel₀ hd_ne h1
  have hr_v : r ∣ v := hcop.dvd_of_dvd_mul_left hr_uv
  have hr_f : r ∣ f := ⟨d, by rw [hr, mul_comm]⟩
  have hr_gcd : r ∣ EuclideanDomain.gcd f v := EuclideanDomain.dvd_gcd hr_f hr_v
  conv_lhs => rw [hr]
  exact mul_dvd_mul_left d hr_gcd

/-- **4-Way Shifted Cubic Non-Squareness (`shifted_four_cubic_prod_not_isSquare`, `p ≥ 11`):**
For EVERY prime `p ≥ 11`, EVERY `b ≠ 0`, and EVERY `h1, h2 ∈ ZMod p` with `h1 ≠ 0`, `h2 ≠ 0`,
`h1 ≠ h2`, `h1 + h2 ≠ 0`, the degree-12 monic polynomial
`P(X) = (X^3 + b) ((X + h1)^3 + b) ((X + h2)^3 + b) ((X + h1 + h2)^3 + b)` is NOT a square in `(ZMod p)[X]`! -/
theorem shifted_four_cubic_prod_not_isSquare {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p)
    {b h1 h2 : ZMod p} (hb : b ≠ 0)
    (hh1 : h1 ≠ 0) (hh2 : h2 ≠ 0) (hne : h1 ≠ h2) (hsum : h1 + h2 ≠ 0) :
    let F : ZMod p → (ZMod p)[X] := fun s => (X + C s) ^ 3 + C b
    let P : (ZMod p)[X] := F 0 * F h1 * F h2 * F (h1 + h2)
    P.Monic ∧ P.natDegree = 12 ∧ ¬ IsSquare P := by
  extract_lets F P
  have hM0 := cubic_shift_monic_deg (0 : ZMod p) b
  have hM1 := cubic_shift_monic_deg h1 b
  have hM2 := cubic_shift_monic_deg h2 b
  have hM3 := cubic_shift_monic_deg (h1 + h2) b
  have hP_mon : P.Monic := ((hM0.1.mul hM1.1).mul hM2.1).mul hM3.1
  have hP_deg : P.natDegree = 12 := by
    have h01 : (F 0 * F h1).Monic := hM0.1.mul hM1.1
    have h012 : (F 0 * F h1 * F h2).Monic := h01.mul hM2.1
    dsimp only [P]
    rw [h012.natDegree_mul hM3.1, h01.natDegree_mul hM2.1, hM0.1.natDegree_mul hM1.1,
      hM0.2, hM1.2, hM2.2, hM3.2]
  refine ⟨hP_mon, hP_deg, ?_⟩
  rintro ⟨g, hg⟩
  -- Helper: for any shift `s0` among `{0, h1, h2, h1+h2}` with the 3 other distinct shifts `s1, s2, s3`,
  -- `F s0 ∣ F s1 * F s2 * F s3`, forcing `(s1 - s0)^6 = (s2 - s0)^6 = (s3 - s0)^6 = -27 b^2`!
  have hthree : ∀ (s0 s1 s2 s3 : ZMod p), s0 ≠ s1 → s0 ≠ s2 → s0 ≠ s3 →
      F s0 * F s1 * F s2 * F s3 = g * g →
      (s1 - s0) ^ 6 = -27 * b ^ 2 ∧ (s2 - s0) ^ 6 = -27 * b ^ 2 ∧ (s3 - s0) ^ 6 = -27 * b ^ 2 := by
    intro s0 s1 s2 s3 h01 h02 h03 hprod
    have hsf0 : Squarefree (F s0) := cubic_shift_squarefree hp11 hb s0
    have hf0_ne : F s0 ≠ 0 := hsf0.ne_zero
    have hf0_g : F s0 ∣ g := poly_squarefree_dvd_of_dvd_sq hsf0
      ⟨F s1 * F s2 * F s3, by rw [← hprod]; ring⟩
    rcases hf0_g with ⟨q, hq⟩
    have hf0_rest : F s0 ∣ F s1 * (F s2 * F s3) := by
      refine ⟨q * q, ?_⟩
      have h1a : F s0 * (F s1 * (F s2 * F s3)) = F s0 * (F s0 * (q * q)) := by
        calc F s0 * (F s1 * (F s2 * F s3)) = F s0 * F s1 * F s2 * F s3 := by ring
          _ = g * g := hprod
          _ = F s0 * (F s0 * (q * q)) := by rw [hq]; ring
      exact mul_left_cancel₀ hf0_ne h1a
    set d1 := EuclideanDomain.gcd (F s0) (F s1)
    set d2 := EuclideanDomain.gcd (F s0) (F s2)
    set d3 := EuclideanDomain.gcd (F s0) (F s3)
    have hdvd1 : F s0 ∣ d1 * EuclideanDomain.gcd (F s0) (F s2 * F s3) :=
      poly_dvd_gcd_mul_gcd hf0_ne hf0_rest
    have hgcd23 : EuclideanDomain.gcd (F s0) (F s2 * F s3) ∣ d2 * d3 := by
      set d23 := EuclideanDomain.gcd (F s0) (F s2 * F s3)
      have hd23_f0 : d23 ∣ F s0 := EuclideanDomain.gcd_dvd_left _ _
      have hd23_ne : d23 ≠ 0 := fun h0 => hf0_ne (zero_dvd_iff.mp (h0 ▸ hd23_f0))
      have hd23_23 : d23 ∣ F s2 * F s3 := EuclideanDomain.gcd_dvd_right _ _
      have hstep := poly_dvd_gcd_mul_gcd hd23_ne hd23_23
      exact hstep.trans (mul_dvd_mul
        (EuclideanDomain.dvd_gcd ((EuclideanDomain.gcd_dvd_left _ _).trans hd23_f0) (EuclideanDomain.gcd_dvd_right _ _))
        (EuclideanDomain.dvd_gcd ((EuclideanDomain.gcd_dvd_left _ _).trans hd23_f0) (EuclideanDomain.gcd_dvd_right _ _)))
    have hdvd_all : F s0 ∣ d1 * (d2 * d3) := hdvd1.trans (mul_dvd_mul_left d1 hgcd23)
    have hd1_ne : d1 ≠ 0 := fun h0 => hf0_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left (F s0) (F s1)))
    have hd2_ne : d2 ≠ 0 := fun h0 => hf0_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left (F s0) (F s2)))
    have hd3_ne : d3 ≠ 0 := fun h0 => hf0_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left (F s0) (F s3)))
    have hd123_ne : d1 * (d2 * d3) ≠ 0 := mul_ne_zero hd1_ne (mul_ne_zero hd2_ne hd3_ne)
    have hdeg_le : (F s0).natDegree ≤ d1.natDegree + d2.natDegree + d3.natDegree := by
      have h1a := natDegree_le_of_dvd hdvd_all hd123_ne
      have h2a := natDegree_mul_le (p := d1) (q := d2 * d3)
      have h3a := natDegree_mul_le (p := d2) (q := d3)
      omega
    have hdeg0 : (F s0).natDegree = 3 := (cubic_shift_monic_deg s0 b).2
    obtain ⟨hb1_le, hb1_eq⟩ := cubic_shift_gcd_deg_le_one hp11 h01
      (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
    obtain ⟨hb2_le, hb2_eq⟩ := cubic_shift_gcd_deg_le_one hp11 h02
      (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
    obtain ⟨hb3_le, hb3_eq⟩ := cubic_shift_gcd_deg_le_one hp11 h03
      (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
    change d1.natDegree ≤ 1 at hb1_le
    change d2.natDegree ≤ 1 at hb2_le
    change d3.natDegree ≤ 1 at hb3_le
    have h1d : 1 ≤ d1.natDegree := by omega
    have h2d : 1 ≤ d2.natDegree := by omega
    have h3d : 1 ≤ d3.natDegree := by omega
    exact ⟨hb1_eq h1d, hb2_eq h2d, hb3_eq h3d⟩
  obtain ⟨heq1, heq2, heq3⟩ := hthree 0 h1 h2 (h1 + h2) hh1.symm hh2.symm hsum.symm hg
  simp only [sub_zero] at heq1 heq2 heq3
  have hg_perm : F h1 * F 0 * F h2 * F (h1 + h2) = g * g := by rw [← hg]; ring
  obtain ⟨_, heq4, _⟩ := hthree h1 0 h2 (h1 + h2) hh1 hne (by intro h; exact hh2 (by linear_combination -h)) hg_perm
  -- Set `w = h2 * h1⁻¹`: `w^6 = 1`, `(1 + w)^6 = 1`, `(w - 1)^6 = 1`!
  set w : ZMod p := h2 * h1⁻¹
  have hh1_6 : h1 ^ 6 ≠ 0 := pow_ne_zero 6 hh1
  have hw_ne : w ≠ 0 := mul_ne_zero hh2 (inv_ne_zero hh1)
  have hA : w ^ 6 - 1 = 0 := by
    have h1a : h1 ^ 6 * (w ^ 6 - 1) = h2 ^ 6 - h1 ^ 6 := by
      dsimp only [w]; rw [mul_pow, inv_pow]; field_simp [hh1_6]
    have h2a : h1 ^ 6 * (w ^ 6 - 1) = 0 := by rw [h1a, heq2, heq1, sub_self]
    exact (mul_eq_zero.mp h2a).resolve_left hh1_6
  have hB : (1 + w) ^ 6 - 1 = 0 := by
    have h1a : h1 ^ 6 * ((1 + w) ^ 6 - 1) = (h1 + h2) ^ 6 - h1 ^ 6 := by
      dsimp only [w]
      have hsum_w : h1 * (1 + h2 * h1⁻¹) = h1 + h2 := by field_simp [hh1]
      rw [mul_sub, mul_one, ← mul_pow, hsum_w]
    have h2a : h1 ^ 6 * ((1 + w) ^ 6 - 1) = 0 := by rw [h1a, heq3, heq1, sub_self]
    exact (mul_eq_zero.mp h2a).resolve_left hh1_6
  have hC : (w - 1) ^ 6 - 1 = 0 := by
    have h1a : h1 ^ 6 * ((w - 1) ^ 6 - 1) = (h2 - h1) ^ 6 - h1 ^ 6 := by
      dsimp only [w]
      have hdiff_w : h1 * (h2 * h1⁻¹ - 1) = h2 - h1 := by field_simp [hh1]
      rw [mul_sub, mul_one, ← mul_pow, hdiff_w]
    have h2a : h1 ^ 6 * ((w - 1) ^ 6 - 1) = 0 := by rw [h1a, heq4, heq1, sub_self]
    exact (mul_eq_zero.mp h2a).resolve_left hh1_6
  -- 6-line polynomial elimination proving `(3 : ZMod p) = 0`!
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 2) (by decide) (by omega)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 4) (by decide) (by omega)
  have h7ne : (7 : ZMod p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 7) (by decide) (by omega)
  have hE1 : 3 * w ^ 4 + 10 * w ^ 2 + 3 = 0 := by
    have hmul : 4 * w * (3 * w ^ 4 + 10 * w ^ 2 + 3) = ((1 + w) ^ 6 - 1) - ((w - 1) ^ 6 - 1) := by ring
    rw [hB, hC, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h4ne hw_ne)
  have hE2 : 15 * w ^ 4 + 15 * w ^ 2 + 1 = 0 := by
    have hmul : 2 * (15 * w ^ 4 + 15 * w ^ 2 + 1) = ((1 + w) ^ 6 - 1) + ((w - 1) ^ 6 - 1) - 2 * (w ^ 6 - 1) := by ring
    rw [hA, hB, hC] at hmul
    have h0 : 2 * (15 * w ^ 4 + 15 * w ^ 2 + 1) = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp h0).resolve_left h2ne
  have hE3 : 5 * w ^ 2 + 2 = 0 := by
    have hmul : 7 * (5 * w ^ 2 + 2) = 5 * (3 * w ^ 4 + 10 * w ^ 2 + 3) - (15 * w ^ 4 + 15 * w ^ 2 + 1) := by ring
    rw [hE1, hE2] at hmul
    have h0 : 7 * (5 * w ^ 2 + 2) = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp h0).resolve_left h7ne
  have h13 : (13 : ZMod p) = 0 := by
    linear_combination (15 * w ^ 2 + 44) * hE3 - 25 * hE1
  have h133 : (133 : ZMod p) = 0 := by
    linear_combination (25 * w ^ 4 - 10 * w ^ 2 + 4) * hE3 - 125 * hA
  have h3 : (3 : ZMod p) = 0 := by linear_combination h133 - 10 * h13
  exact (by simpa using zmod_nat_ne_zero_of_lt (p := p) (k := 3) (by decide) (by omega) : (3 : ZMod p) ≠ 0) h3

/-- 3-way quadratic-character validity-indicator tensor `χ_V(u, v, w) = χ_p((split3Nat u v w)^3 + b)`. -/
noncomputable def chiV3Tensor {p : ℕ} [Fact p.Prime] (b : ZMod p) (X1 X2 X3 : ℕ)
    (u : Fin X1) (v : Fin X2) (w : Fin X3) : ℂ :=
  ((quadraticChar (ZMod p) ((split3Nat u v w : ZMod p) ^ 3 + b) : ℤ) : ℂ)

/-- **Unconditional `j = 0` Validity-Indicator `‖χ_V‖_{□³}` Theorem (`j0_chiV_box3_le`):**
For EVERY prime `p ≥ 11`, EVERY `b ≠ 0`, and EVERY 3-way box `X1 * X2 * X3 ≤ p`:
`box3Norm (chiV3Tensor b X1 X2 X3) ≤ (1 / X2 + 1 / X3 + (11 + 12 log p)^2 · p / X1^2) ^ (1 / 8)`! -/
theorem j0_chiV_box3_le {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p)
    {b : ZMod p} (hb : b ≠ 0)
    {X1 X2 X3 : ℕ} (h1 : 0 < X1) (h2 : 0 < X2) (h3 : 0 < X3) (hVol : X1 * X2 * X3 ≤ p) :
    box3Norm (chiV3Tensor b X1 X2 X3) ≤
      ((1 : ℝ) / (X2 : ℝ) + (1 : ℝ) / (X3 : ℝ) +
        ((11 + 12 * Real.log (p : ℝ)) ^ 2 * (p : ℝ)) / (X1 : ℝ) ^ 2) ^ ((1 : ℝ) / 8) := by
  have hX1_pos : (0 : ℝ) < X1 := Nat.cast_pos.mpr h1
  have hX2_pos : (0 : ℝ) < X2 := Nat.cast_pos.mpr h2
  have hX3_pos : (0 : ℝ) < X3 := Nat.cast_pos.mpr h3
  have hX1_le_p : X1 ≤ p := le_trans (Nat.le_mul_of_pos_right _ h2)
    (le_trans (Nat.le_mul_of_pos_right _ h3) hVol)
  unfold box3Norm
  refine Real.rpow_le_rpow (box3NormPow8_nonneg _) ?_ (by norm_num)
  unfold box3NormPow8
  -- Pointwise bound for every `(v0, v1, w0, w1)`:
  have hpt : ∀ (v0 v1 : Fin X2) (w0 w1 : Fin X3),
      ‖∑ u : Fin X1,
        chiV3Tensor b X1 X2 X3 u v0 w0 *
        starRingEnd ℂ (chiV3Tensor b X1 X2 X3 u v1 w0) *
        starRingEnd ℂ (chiV3Tensor b X1 X2 X3 u v0 w1) *
        chiV3Tensor b X1 X2 X3 u v1 w1‖ ^ 2 ≤
      if v0 = v1 ∨ w0 = w1 then (X1 : ℝ) ^ 2
      else (11 + 12 * Real.log (p : ℝ)) ^ 2 * (p : ℝ) := fun v0 v1 w0 w1 => by
    by_cases hdiag : v0 = v1 ∨ w0 = w1
    · rw [ite_eq_left hdiag]
      have htriv : ‖∑ u : Fin X1,
          chiV3Tensor b X1 X2 X3 u v0 w0 *
          starRingEnd ℂ (chiV3Tensor b X1 X2 X3 u v1 w0) *
          starRingEnd ℂ (chiV3Tensor b X1 X2 X3 u v0 w1) *
          chiV3Tensor b X1 X2 X3 u v1 w1‖ ≤ (X1 : ℝ) := by
        have hchi_le : ∀ z : ZMod p, ‖((quadraticChar (ZMod p) z : ℤ) : ℂ)‖ ≤ 1 := fun z => by
          rw [Complex.norm_intCast]
          by_cases hz : z = 0
          · rw [hz, MulChar.map_zero]; simp
          · rcases quadraticChar_dichotomy hz with h1z | hm1z
            · simp [h1z]
            · simp [hm1z]
        calc _ ≤ ∑ u : Fin X1, (1 : ℝ) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
              simp only [chiV3Tensor, norm_mul, Complex.norm_conj]
              have h00 := hchi_le ((split3Nat u v0 w0 : ZMod p) ^ 3 + b)
              have h10 := hchi_le ((split3Nat u v1 w0 : ZMod p) ^ 3 + b)
              have h01 := hchi_le ((split3Nat u v0 w1 : ZMod p) ^ 3 + b)
              have h11 := hchi_le ((split3Nat u v1 w1 : ZMod p) ^ 3 + b)
              have h12 : ‖((quadraticChar (ZMod p) ((split3Nat u v0 w0 : ZMod p) ^ 3 + b) : ℤ) : ℂ)‖ *
                  ‖((quadraticChar (ZMod p) ((split3Nat u v1 w0 : ZMod p) ^ 3 + b) : ℤ) : ℂ)‖ ≤ 1 := by
                simpa using mul_le_mul h00 h10 (norm_nonneg _) zero_le_one
              have h123 : ‖((quadraticChar (ZMod p) ((split3Nat u v0 w0 : ZMod p) ^ 3 + b) : ℤ) : ℂ)‖ *
                  ‖((quadraticChar (ZMod p) ((split3Nat u v1 w0 : ZMod p) ^ 3 + b) : ℤ) : ℂ)‖ *
                  ‖((quadraticChar (ZMod p) ((split3Nat u v0 w1 : ZMod p) ^ 3 + b) : ℤ) : ℂ)‖ ≤ 1 := by
                simpa using mul_le_mul h12 h01 (norm_nonneg _) zero_le_one
              simpa using mul_le_mul h123 h11 (norm_nonneg _) zero_le_one
          _ = (X1 : ℝ) := by simp
      exact pow_le_pow_left₀ (norm_nonneg _) htriv 2
    · rw [ite_eq_right hdiag]
      push Not at hdiag
      rcases hdiag with ⟨hv, hw⟩
      obtain ⟨hh1, hh2, hne, hsum⟩ := split3_shifts_distinct h1 hVol hv hw
      set h1_z : ZMod p := (X1 : ZMod p) * ((v1.val : ZMod p) - (v0.val : ZMod p))
      set h2_z : ZMod p := (X1 : ZMod p) * (X2 : ZMod p) * ((w1.val : ZMod p) - (w0.val : ZMod p))
      set s0 : ZMod p := (X1 : ZMod p) * (v0.val : ZMod p) + (X1 : ZMod p) * (X2 : ZMod p) * (w0.val : ZMod p)
      let F : ZMod p → (ZMod p)[X] := fun s => (X + C s) ^ 3 + C b
      let P0 : (ZMod p)[X] := F 0 * F h1_z * F h2_z * F (h1_z + h2_z)
      obtain ⟨hP0_mon, hP0_deg, hP0_nsq⟩ := shifted_four_cubic_prod_not_isSquare hp11 hb hh1 hh2 hne hsum
      let P : (ZMod p)[X] := P0.comp (X + C s0)
      have hP_mon : P.Monic := hP0_mon.comp (monic_X_add_C s0) (by rw [natDegree_X_add_C]; decide)
      have hP_deg : P.natDegree = 12 := by
        dsimp only [P]
        rw [natDegree_comp, hP0_deg, natDegree_X_add_C, mul_one]
      have hP_nsq : ¬ IsSquare P := by
        rintro ⟨g, hg⟩
        apply hP0_nsq
        refine ⟨g.comp (X - C s0), ?_⟩
        have hcomp : P.comp (X - C s0) = P0 := by
          dsimp only [P]
          rw [Polynomial.comp_assoc]
          have hid : (X + C s0).comp (X - C s0) = (X : (ZMod p)[X]) := by
            rw [add_comp, X_comp, C_comp, sub_add_cancel]
          rw [hid, Polynomial.comp_X]
        change P0 = g.comp (X - C s0) * g.comp (X - C s0)
        rw [← hcomp, hg, mul_comp]
      have hsum_eq : ‖∑ u : Fin X1,
          chiV3Tensor b X1 X2 X3 u v0 w0 *
          starRingEnd ℂ (chiV3Tensor b X1 X2 X3 u v1 w0) *
          starRingEnd ℂ (chiV3Tensor b X1 X2 X3 u v0 w1) *
          chiV3Tensor b X1 X2 X3 u v1 w1‖ =
          |∑ u : Fin X1, (quadraticChar (ZMod p) (P.eval (u.val : ZMod p)) : ℝ)| := by
        have hterm_eq : ∀ u : Fin X1,
            chiV3Tensor b X1 X2 X3 u v0 w0 *
            starRingEnd ℂ (chiV3Tensor b X1 X2 X3 u v1 w0) *
            starRingEnd ℂ (chiV3Tensor b X1 X2 X3 u v0 w1) *
            chiV3Tensor b X1 X2 X3 u v1 w1 =
            ((quadraticChar (ZMod p) (P.eval (u.val : ZMod p)) : ℝ) : ℂ) := fun u => by
          dsimp only [chiV3Tensor]
          rw [map_intCast (starRingEnd ℂ), map_intCast (starRingEnd ℂ)]
          rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul, ← Complex.ofReal_intCast]
          congr 2
          rw [← map_mul, ← map_mul, ← map_mul]
          congr 1
          dsimp only [P, P0, F]
          simp only [eval_comp, eval_mul, eval_add, eval_pow, eval_X, eval_C]
          have hx0 : (split3Nat u v0 w0 : ZMod p) = (u.val : ZMod p) + s0 + 0 := by
            unfold split3Nat; dsimp only [s0]; push_cast; ring
          have hx1 : (split3Nat u v1 w0 : ZMod p) = (u.val : ZMod p) + s0 + h1_z := by
            unfold split3Nat; dsimp only [s0, h1_z]; push_cast; ring
          have hx2 : (split3Nat u v0 w1 : ZMod p) = (u.val : ZMod p) + s0 + h2_z := by
            unfold split3Nat; dsimp only [s0, h2_z]; push_cast; ring
          have hx3 : (split3Nat u v1 w1 : ZMod p) = (u.val : ZMod p) + s0 + (h1_z + h2_z) := by
            unfold split3Nat; dsimp only [s0, h1_z, h2_z]; push_cast; ring
          rw [hx0, hx1, hx2, hx3]
        simp_rw [hterm_eq, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
      rw [hsum_eq]
      have hweil := abs_sum_fin_quadraticChar_eval_le (p := p) (by omega) hP_mon hP_nsq hX1_le_p
      rw [hP_deg] at hweil
      have hweil' : |∑ u : Fin X1, (quadraticChar (ZMod p) (P.eval (u.val : ZMod p)) : ℝ)| ≤
          (11 + 12 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) := by
        refine hweil.trans_eq ?_; norm_num; ring
      calc |∑ u : Fin X1, (quadraticChar (ZMod p) (P.eval (u.val : ZMod p)) : ℝ)| ^ 2
          ≤ ((11 + 12 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hweil' 2
        _ = (11 + 12 * Real.log (p : ℝ)) ^ 2 * (p : ℝ) := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  -- Sum the pointwise bound over `(v0, v1, w0, w1)`!
  have hU_le : ∀ (v0 v1 : Fin X2) (w0 w1 : Fin X3),
      (if v0 = v1 ∨ w0 = w1 then (X1 : ℝ) ^ 2 else (11 + 12 * Real.log (p : ℝ)) ^ 2 * (p : ℝ)) ≤
      (if v0 = v1 then (X1 : ℝ) ^ 2 else 0) + (if w0 = w1 then (X1 : ℝ) ^ 2 else 0) +
      (11 + 12 * Real.log (p : ℝ)) ^ 2 * (p : ℝ) := fun v0 v1 w0 w1 => by
    have hnn : 0 ≤ (11 + 12 * Real.log (p : ℝ)) ^ 2 * (p : ℝ) := by positivity
    have hx1sq : (0 : ℝ) ≤ (X1 : ℝ) ^ 2 := sq_nonneg _
    by_cases hv : v0 = v1 <;> by_cases hw : w0 = w1 <;> simp [hv, hw] <;> linarith
  have hsum1 : (∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ _w0 : Fin X3, ∑ _w1 : Fin X3,
      if v0 = v1 then (X1 : ℝ) ^ 2 else 0) = (X1 : ℝ) ^ 2 * (X2 : ℝ) * (X3 : ℝ) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1a : ∀ v0 : Fin X2, (∑ v1 : Fin X2, (X3 : ℝ) * ((X3 : ℝ) * if v0 = v1 then (X1 : ℝ) ^ 2 else 0)) =
        (X3 : ℝ) * ((X3 : ℝ) * (X1 : ℝ) ^ 2) := fun v0 => by
      rw [Finset.sum_eq_single v0]
      · simp
      · intro v1 _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ v0) h
    simp_rw [h1a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum2 : (∑ _v0 : Fin X2, ∑ _v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
      if w0 = w1 then (X1 : ℝ) ^ 2 else 0) = (X1 : ℝ) ^ 2 * (X2 : ℝ) ^ 2 * (X3 : ℝ) := by
    have h1a : ∀ w0 : Fin X3, (∑ w1 : Fin X3, if w0 = w1 then (X1 : ℝ) ^ 2 else 0) = (X1 : ℝ) ^ 2 := fun w0 => by
      rw [Finset.sum_eq_single w0]
      · simp
      · intro w1 _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ w0) h
    simp_rw [h1a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum3 : (∑ _v0 : Fin X2, ∑ _v1 : Fin X2, ∑ _w0 : Fin X3, ∑ _w1 : Fin X3,
      (11 + 12 * Real.log (p : ℝ)) ^ 2 * (p : ℝ)) =
      (X2 : ℝ) ^ 2 * (X3 : ℝ) ^ 2 * ((11 + 12 * Real.log (p : ℝ)) ^ 2 * (p : ℝ)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc ((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ * ∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
          ‖∑ u : Fin X1,
            chiV3Tensor b X1 X2 X3 u v0 w0 *
            starRingEnd ℂ (chiV3Tensor b X1 X2 X3 u v1 w0) *
            starRingEnd ℂ (chiV3Tensor b X1 X2 X3 u v0 w1) *
            chiV3Tensor b X1 X2 X3 u v1 w1‖ ^ 2
      ≤ ((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ * ∑ v0 : Fin X2, ∑ v1 : Fin X2, ∑ w0 : Fin X3, ∑ w1 : Fin X3,
          ((if v0 = v1 then (X1 : ℝ) ^ 2 else 0) + (if w0 = w1 then (X1 : ℝ) ^ 2 else 0) +
            (11 + 12 * Real.log (p : ℝ)) ^ 2 * (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v0 _ => Finset.sum_le_sum fun v1 _ =>
          Finset.sum_le_sum fun w0 _ => Finset.sum_le_sum fun w1 _ =>
            (hpt v0 v1 w0 w1).trans (hU_le v0 v1 w0 w1)) (inv_nonneg.mpr (sq_nonneg _))
    _ = ((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ *
          ((X1 : ℝ) ^ 2 * (X2 : ℝ) * (X3 : ℝ) ^ 2 + (X1 : ℝ) ^ 2 * (X2 : ℝ) ^ 2 * (X3 : ℝ) +
            (X2 : ℝ) ^ 2 * (X3 : ℝ) ^ 2 * ((11 + 12 * Real.log (p : ℝ)) ^ 2 * (p : ℝ))) := by
        simp_rw [Finset.sum_add_distrib, hsum1, hsum2, hsum3]
    _ = (1 : ℝ) / (X2 : ℝ) + (1 : ℝ) / (X3 : ℝ) +
          ((11 + 12 * Real.log (p : ℝ)) ^ 2 * (p : ℝ)) / (X1 : ℝ) ^ 2 := by
        field_simp [hX1_pos.ne', hX2_pos.ne', hX3_pos.ne']

private theorem log_two_pow_le' (k : ℕ) : Real.log ((2 : ℝ) ^ k) ≤ (k : ℝ) * 0.6932 := by
  rw [Real.log_pow]
  nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) k]

/-- **Concrete `secp256k1` Validity-Indicator `U³` Norm (`≤ 2^(-5)`):** -/
theorem secp256k1_chiV_box3_le :
    box3Norm (chiV3Tensor (p := Secp256k1.p) (7 : ZMod Secp256k1.p) (2 ^ 164) (2 ^ 46) (2 ^ 45)) ≤
      (2 : ℝ) ^ (-5 : ℤ) := by
  have hp11 : 11 ≤ Secp256k1.p := by decide
  have hb7 : (7 : ZMod Secp256k1.p) ≠ 0 := by
    simpa using zmod_nat_ne_zero_of_lt (p := Secp256k1.p) (k := 7) (by decide) (by decide)
  have hVol : 2 ^ 164 * 2 ^ 46 * 2 ^ 45 ≤ Secp256k1.p := by
    have h1 : 2 ^ 164 * 2 ^ 46 * 2 ^ 45 = 2 ^ 128 * 2 ^ 127 := by
      rw [← pow_add, ← pow_add, ← pow_add]
    rw [h1]; decide
  have hbase := j0_chiV_box3_le hp11 hb7 (Nat.two_pow_pos 164) (Nat.two_pow_pos 46)
    (Nat.two_pow_pos 45) hVol
  refine hbase.trans ?_
  have hp_le : (Secp256k1.p : ℝ) ≤ (2 : ℝ) ^ (256 : ℕ) := by
    have h256 : Secp256k1.p ≤ 2 ^ 128 * 2 ^ 128 := by decide
    have h256' : Secp256k1.p ≤ 2 ^ 256 := by
      rw [show (256 : ℕ) = 128 + 128 by decide, pow_add]; exact h256
    exact_mod_cast h256'
  have hlogp : Real.log (Secp256k1.p : ℝ) ≤ 178 := by
    have h1 := (Real.log_le_log (by positivity) hp_le).trans (log_two_pow_le' 256)
    linarith
  have hrad : (1 : ℝ) / ((2 ^ 46 : ℕ) : ℝ) + (1 : ℝ) / ((2 ^ 45 : ℕ) : ℝ) +
      ((11 + 12 * Real.log (Secp256k1.p : ℝ)) ^ 2 * (Secp256k1.p : ℝ)) / ((2 ^ 164 : ℕ) : ℝ) ^ 2 ≤
      ((2 : ℝ) ^ (-5 : ℤ)) ^ (8 : ℕ) := by
    have hrhs : ((2 : ℝ) ^ (-5 : ℤ)) ^ (8 : ℕ) = (1 : ℝ) / (2 : ℝ) ^ (40 : ℕ) := by
      rw [← zpow_natCast, ← zpow_mul, show (-5 : ℤ) * (8 : ℕ) = -(40 : ℤ) by decide,
        zpow_neg, ← one_div]; norm_cast
    rw [hrhs]
    have ht1 : (1 : ℝ) / ((2 ^ 46 : ℕ) : ℝ) ≤ (1 / 64 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (40 : ℕ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, show (46 : ℕ) = 6 + 40 by decide, pow_add,
        show (2 : ℝ) ^ (6 : ℕ) = 64 by norm_num]
      ring_nf; exact le_rfl
    have ht2 : (1 : ℝ) / ((2 ^ 45 : ℕ) : ℝ) ≤ (1 / 32 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (40 : ℕ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, show (45 : ℕ) = 5 + 40 by decide, pow_add,
        show (2 : ℝ) ^ (5 : ℕ) = 32 by norm_num]
      ring_nf; exact le_rfl
    have ht3 : ((11 + 12 * Real.log (Secp256k1.p : ℝ)) ^ 2 * (Secp256k1.p : ℝ)) / ((2 ^ 164 : ℕ) : ℝ) ^ 2 ≤
        (1 / 100 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (40 : ℕ)) := by
      have hlog_nn : 0 ≤ Real.log (Secp256k1.p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Secp256k1.p))
      have hsq : (11 + 12 * Real.log (Secp256k1.p : ℝ)) ^ 2 ≤ (2147 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hden : ((2 ^ 164 : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (256 : ℕ) * (2 : ℝ) ^ (40 : ℕ) * (2 : ℝ) ^ (32 : ℕ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add, ← pow_add]
      rw [hden]
      calc ((11 + 12 * Real.log (Secp256k1.p : ℝ)) ^ 2 * (Secp256k1.p : ℝ)) /
              ((2 : ℝ) ^ (256 : ℕ) * (2 : ℝ) ^ (40 : ℕ) * (2 : ℝ) ^ (32 : ℕ))
          ≤ ((2147 : ℝ) ^ 2 * (2 : ℝ) ^ (256 : ℕ)) /
              ((2 : ℝ) ^ (256 : ℕ) * (2 : ℝ) ^ (40 : ℕ) * (2 : ℝ) ^ (32 : ℕ)) := by gcongr
        _ = ((2147 : ℝ) ^ 2 / (2 : ℝ) ^ (32 : ℕ)) * ((1 : ℝ) / (2 : ℝ) ^ (40 : ℕ)) := by
            have h256 : (2 : ℝ) ^ (256 : ℕ) ≠ 0 := by positivity
            have h40 : (2 : ℝ) ^ (40 : ℕ) ≠ 0 := by positivity
            have h32 : (2 : ℝ) ^ (32 : ℕ) ≠ 0 := by positivity
            field_simp [h256, h40, h32]
        _ ≤ (1 / 100 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (40 : ℕ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            norm_num
    have hpos40 : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ (40 : ℕ) := by positivity
    linarith
  have h8 : (((2 : ℝ) ^ (-5 : ℤ)) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) = (2 : ℝ) ^ (-5 : ℤ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [← h8]
  exact Real.rpow_le_rpow (by positivity) hrad (by norm_num)

/-- **All Five 384-bit `secp384k1` Candidates Validity-Indicator `U³` Norm (`≤ 2^(-8)`):** -/
theorem all_five_secp384k1_chiV_box3_le
    (c : J0CurveParams) (hc : c ∈ allSecp384k1Candidates) [Fact c.p.Prime] :
    box3Norm (chiV3Tensor (p := c.p) (c.b : ZMod c.p) (2 ^ 238) (2 ^ 73) (2 ^ 72)) ≤
      (2 : ℝ) ^ (-8 : ℤ) := by
  have hraw : 11 ≤ c.p ∧ c.p ≤ 2 ^ 192 * 2 ^ 192 ∧ 2 ^ 192 * 2 ^ 191 ≤ c.p ∧ c.b % c.p ≠ 0 := by
    unfold allSecp384k1Candidates at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hraw with ⟨hp11, hp_le0, hp_ge0, hb_mod⟩
  have hp_le : c.p ≤ 2 ^ 384 := by rw [show (384 : ℕ) = 192 + 192 by decide, pow_add]; exact hp_le0
  have hVol : 2 ^ 238 * 2 ^ 73 * 2 ^ 72 ≤ c.p := by
    have h1 : 2 ^ 238 * 2 ^ 73 * 2 ^ 72 = 2 ^ 192 * 2 ^ 191 := by
      rw [← pow_add, ← pow_add, ← pow_add]
    rw [h1]; exact hp_ge0
  have hb_ne : (c.b : ZMod c.p) ≠ 0 := fun h0 =>
    hb_mod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  have hbase := j0_chiV_box3_le hp11 hb_ne (Nat.two_pow_pos 238) (Nat.two_pow_pos 73)
    (Nat.two_pow_pos 72) hVol
  refine hbase.trans ?_
  have hp_leR : (c.p : ℝ) ≤ (2 : ℝ) ^ (384 : ℕ) := by exact_mod_cast hp_le
  have hlogp : Real.log (c.p : ℝ) ≤ 267 := by
    have h1 := (Real.log_le_log (by positivity) hp_leR).trans (log_two_pow_le' 384)
    linarith
  have hrad : (1 : ℝ) / ((2 ^ 73 : ℕ) : ℝ) + (1 : ℝ) / ((2 ^ 72 : ℕ) : ℝ) +
      ((11 + 12 * Real.log (c.p : ℝ)) ^ 2 * (c.p : ℝ)) / ((2 ^ 238 : ℕ) : ℝ) ^ 2 ≤
      ((2 : ℝ) ^ (-8 : ℤ)) ^ (8 : ℕ) := by
    have hrhs : ((2 : ℝ) ^ (-8 : ℤ)) ^ (8 : ℕ) = (1 : ℝ) / (2 : ℝ) ^ (64 : ℕ) := by
      rw [← zpow_natCast, ← zpow_mul, show (-8 : ℤ) * (8 : ℕ) = -(64 : ℤ) by decide,
        zpow_neg, ← one_div]; norm_cast
    rw [hrhs]
    have ht1 : (1 : ℝ) / ((2 ^ 73 : ℕ) : ℝ) ≤ (1 / 512 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (64 : ℕ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, show (73 : ℕ) = 9 + 64 by decide, pow_add,
        show (2 : ℝ) ^ (9 : ℕ) = 512 by norm_num]
      ring_nf; exact le_rfl
    have ht2 : (1 : ℝ) / ((2 ^ 72 : ℕ) : ℝ) ≤ (1 / 256 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (64 : ℕ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, show (72 : ℕ) = 8 + 64 by decide, pow_add,
        show (2 : ℝ) ^ (8 : ℕ) = 256 by norm_num]
      ring_nf; exact le_rfl
    have ht3 : ((11 + 12 * Real.log (c.p : ℝ)) ^ 2 * (c.p : ℝ)) / ((2 ^ 238 : ℕ) : ℝ) ^ 2 ≤
        (1 / 10 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (64 : ℕ)) := by
      have hlog_nn : 0 ≤ Real.log (c.p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c.p))
      have hsq : (11 + 12 * Real.log (c.p : ℝ)) ^ 2 ≤ (3215 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hden : ((2 ^ 238 : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (384 : ℕ) * (2 : ℝ) ^ (64 : ℕ) * (2 : ℝ) ^ (28 : ℕ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add, ← pow_add]
      rw [hden]
      calc ((11 + 12 * Real.log (c.p : ℝ)) ^ 2 * (c.p : ℝ)) /
              ((2 : ℝ) ^ (384 : ℕ) * (2 : ℝ) ^ (64 : ℕ) * (2 : ℝ) ^ (28 : ℕ))
          ≤ ((3215 : ℝ) ^ 2 * (2 : ℝ) ^ (384 : ℕ)) /
              ((2 : ℝ) ^ (384 : ℕ) * (2 : ℝ) ^ (64 : ℕ) * (2 : ℝ) ^ (28 : ℕ)) := by gcongr
        _ = ((3215 : ℝ) ^ 2 / (2 : ℝ) ^ (28 : ℕ)) * ((1 : ℝ) / (2 : ℝ) ^ (64 : ℕ)) := by
            have h384 : (2 : ℝ) ^ (384 : ℕ) ≠ 0 := by positivity
            have h64 : (2 : ℝ) ^ (64 : ℕ) ≠ 0 := by positivity
            have h28 : (2 : ℝ) ^ (28 : ℕ) ≠ 0 := by positivity
            field_simp [h384, h64, h28]
        _ ≤ (1 / 10 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (64 : ℕ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            norm_num
    have hpos64 : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ (64 : ℕ) := by positivity
    linarith
  have h8 : (((2 : ℝ) ^ (-8 : ℤ)) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) = (2 : ℝ) ^ (-8 : ℤ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [← h8]
  exact Real.rpow_le_rpow (by positivity) hrad (by norm_num)

end Section4J0ChiVBox3

/-! ## Section 5: Concrete `secp256k1`, All 5 `secp384k1`, NIST `P-521`, `SW-768`/`SW-1024`, & Asymptotic `N ≥ 768` `MAJ ∘ RealPTF₂` Exponential Floors -/

section Section5ConcreteMilestones

private theorem swLsb3Tensor_eq_ite_boolSign {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    {X1 X2 X3 : ℕ} {α : ZMod n} (hα : α ≠ 0)
    [∀ u : Fin X1, ∀ v : Fin X2, ∀ w : Fin X3, Decidable (swValid3Pred G n (split3Nat u v w))] :
    ∀ u v w, swLsb3Tensor (n := n) G X1 X2 X3 α u v w =
      if swValid3Pred G n (split3Nat u v w)
      then (boolSign (swLsbAtGen (n := n) G α (split3Nat u v w)) : ℂ)
      else 0 := by
  intro u v w
  have hn_prime : Nat.Prime n := Fact.out
  unfold swLsb3Tensor swLsbAtGen lsbPhi
  by_cases hv : swValid3Pred G n (split3Nat u v w)
  · rw [ite_eq_left hv, ite_eq_left hv]
    have hd_ne : swEvenYDlog (n := n) G (split3Nat u v w) ≠ 0 :=
      swValid3Pred_dlog_ne_zero hp5 hn_prime hn3 hord hv
    have hprod_ne : α * swEvenYDlog (n := n) G (split3Nat u v w) ≠ 0 :=
      mul_ne_zero hα hd_ne
    rw [ite_eq_right hprod_ne, Complex.ofReal_intCast]
  · rw [ite_eq_right hv, ite_eq_right hv]

private theorem even_ramp_params {n k : ℕ} (hk3 : 3 ≤ k) (hn : 2 ^ (k + 12) ≤ n) :
    let L : ℕ := 2 * (n / 2 ^ (k + 1))
    Even L ∧ 4 ≤ L ∧ 8 * L ≤ n ∧
      (L : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ k ∧
      Real.log ((n : ℝ) / (L : ℝ)) ≤ (k : ℝ) * 0.6932 + 0.001 := by
  extract_lets L
  have h2k1_pos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
  have hq_ge : 2048 ≤ n / 2 ^ (k + 1) := by
    rw [Nat.le_div_iff_mul_le h2k1_pos]
    have hpow : 2048 * 2 ^ (k + 1) = 2 ^ (k + 12) := by
      rw [show (2048 : ℕ) = 2 ^ 11 by decide, ← pow_add, show 11 + (k + 1) = k + 12 by omega]
    rw [hpow]; exact hn
  have hL_even : Even L := ⟨n / 2 ^ (k + 1), by dsimp only [L]; omega⟩
  have hL4 : 4 ≤ L := by dsimp only [L]; omega
  have hL_mul : L * 2 ^ k ≤ n := by
    dsimp only [L]
    have heq : 2 * (n / 2 ^ (k + 1)) * 2 ^ k = (n / 2 ^ (k + 1)) * 2 ^ (k + 1) := by
      rw [pow_succ]; ring
    rw [heq]; exact Nat.div_mul_le_self n (2 ^ (k + 1))
  have h8L : 8 * L ≤ n := by
    have h8le : 8 ≤ 2 ^ k := by
      calc (8 : ℕ) = 2 ^ 3 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk3
    calc 8 * L = L * 8 := mul_comm _ _
      _ ≤ L * 2 ^ k := Nat.mul_le_mul_left L h8le
      _ ≤ n := hL_mul
  have hL_le : (L : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ k := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hL_mul
  have hlog_le : Real.log ((n : ℝ) / (L : ℝ)) ≤ (k : ℝ) * 0.6932 + 0.001 := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hratio : (n : ℝ) / (L : ℝ) ≤ (2048 / 2047 : ℝ) * (2 : ℝ) ^ k := by
      rw [div_le_iff₀ hL_pos]
      have hdiv_lt : n < (n / 2 ^ (k + 1) + 1) * 2 ^ (k + 1) := by
        have hdm := Nat.div_add_mod n (2 ^ (k + 1))
        have hml := Nat.mod_lt n h2k1_pos
        nlinarith
      have hnat : 2047 * n ≤ 2048 * (L * 2 ^ k) := by
        have heq : L * 2 ^ k = (n / 2 ^ (k + 1)) * 2 ^ (k + 1) := by
          dsimp only [L]; rw [pow_succ]; ring
        rw [heq]
        have h1 : 2047 * n ≤ 2047 * ((n / 2 ^ (k + 1) + 1) * 2 ^ (k + 1)) :=
          Nat.mul_le_mul_left 2047 (le_of_lt hdiv_lt)
        have h2 : 2047 * (n / 2 ^ (k + 1) + 1) ≤ 2048 * (n / 2 ^ (k + 1)) := by omega
        calc 2047 * n ≤ 2047 * ((n / 2 ^ (k + 1) + 1) * 2 ^ (k + 1)) := h1
          _ = (2047 * (n / 2 ^ (k + 1) + 1)) * 2 ^ (k + 1) := by ring
          _ ≤ (2048 * (n / 2 ^ (k + 1))) * 2 ^ (k + 1) := Nat.mul_le_mul_right _ h2
          _ = 2048 * ((n / 2 ^ (k + 1)) * 2 ^ (k + 1)) := by ring
      have hR : (2047 : ℝ) * (n : ℝ) ≤ (2048 : ℝ) * ((L : ℝ) * (2 : ℝ) ^ k) := by
        exact_mod_cast hnat
      linarith
    have hlog1 : Real.log ((n : ℝ) / (L : ℝ)) ≤ Real.log ((2048 / 2047 : ℝ) * (2 : ℝ) ^ k) :=
      Real.log_le_log (by positivity) hratio
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog1
    have hlog_c : Real.log (2048 / 2047 : ℝ) ≤ 0.001 := by
      have hsub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2048 / 2047)
      linarith
    have hlog_2k := log_two_pow_le' k
    linarith
  exact ⟨hL_even, hL4, h8L, hL_le, hlog_le⟩

private theorem rpow_eighth_le_of_pow8 {x c : ℝ} {q : ℕ} (hx : 0 ≤ x) (hc : 0 ≤ c)
    (h : x ≤ c ^ 8 / (2 : ℝ) ^ (8 * q)) :
    x ^ ((1 : ℝ) / 8) ≤ c / (2 : ℝ) ^ q := by
  have hrhs_nn : 0 ≤ c / (2 : ℝ) ^ q := div_nonneg hc (by positivity)
  have hpow : (c / (2 : ℝ) ^ q) ^ (8 : ℕ) = c ^ 8 / (2 : ℝ) ^ (8 * q) := by
    rw [div_pow, ← pow_mul, mul_comm q 8]
  have h8 : ((c / (2 : ℝ) ^ q) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) = c / (2 : ℝ) ^ q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrhs_nn]; norm_num
  rw [← h8]
  exact Real.rpow_le_rpow hx (h.trans_eq hpow.symm) (by norm_num)

private theorem rpow_quarter_le_of_pow4 {x d : ℝ} {r : ℕ} (hx : 0 ≤ x) (hd : 0 ≤ d)
    (h : x ≤ d ^ 4 / (2 : ℝ) ^ (4 * r)) :
    x ^ ((1 : ℝ) / 4) ≤ d / (2 : ℝ) ^ r := by
  have hrhs_nn : 0 ≤ d / (2 : ℝ) ^ r := div_nonneg hd (by positivity)
  have hpow : (d / (2 : ℝ) ^ r) ^ (4 : ℕ) = d ^ 4 / (2 : ℝ) ^ (4 * r) := by
    rw [div_pow, ← pow_mul, mul_comm r 4]
  have h4 : ((d / (2 : ℝ) ^ r) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = d / (2 : ℝ) ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrhs_nn]; norm_num
  rw [← h4]
  exact Real.rpow_le_rpow hx (h.trans_eq hpow.symm) (by norm_num)

private theorem four_mul_le_two_pow {m : ℕ} (hm : 4 ≤ m) : 4 * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h4 : 4 ≤ 2 ^ k := le_trans (by omega : 4 ≤ 4 * k) ih
    rw [pow_succ]; omega

/-- Universal two-sided density estimate `4999/10000 ≤ ρ_V ≤ 5001/10000` for any short Weierstrass
curve of bit-length `N ≥ 256` with `2^(N-1) ≤ 2^(b1+b2+b3) ≤ p ≤ 2^N` and Weil cofactor-1 window. -/
private theorem sw_valid3_density_bounds {p n N b1 b2 b3 : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {G : (swAffCurve p a b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hN256 : 256 ≤ N) (hsum : b1 + b2 + b3 = N - 1)
    (hVol : 2 ^ b1 * 2 ^ b2 * 2 ^ b3 ≤ p) (hp_le : p ≤ 2 ^ N)
    (hwin : (1 : ℝ) + (p : ℝ) + (2 + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) < 2 * (n : ℝ)) :
    let ρV : ℝ := (swValid3Count G n (2 ^ b1) (2 ^ b2) (2 ^ b3) : ℝ) /
      (((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ))
    (4999 / 10000 : ℝ) ≤ ρV ∧ ρV ≤ (5001 / 10000 : ℝ) := by
  extract_lets ρV
  have hn_prime : Nat.Prime n := Fact.out
  have h1 := Nat.two_pow_pos b1
  have h2 := Nat.two_pow_pos b2
  have h3 := Nat.two_pow_pos b3
  have htw := swValid3Count_two_sided_weil hp5 hdisc hn_prime hn3 hord hwin h1 h2 h3 hVol
  have hVol_eq : 2 ^ b1 * 2 ^ b2 * 2 ^ b3 = 2 ^ (N - 1) := by
    rw [← pow_add, ← pow_add, hsum]
  have hVolR : ((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ) = (2 : ℝ) ^ (N - 1) := by
    rw [hVol_eq, Nat.cast_pow, Nat.cast_ofNat]
  have hVol_pos : (0 : ℝ) < (2 : ℝ) ^ (N - 1) := by positivity
  have hp_leR : (p : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hp_le
  have hlogp : Real.log (p : ℝ) ≤ (N : ℝ) := by
    have h1a := (Real.log_le_log (by positivity) hp_leR).trans (log_two_pow_le' N)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hsqrtp : Real.sqrt (p : ℝ) ≤ (2 : ℝ) ^ ((N + 1) / 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Real.sq_sqrt (Nat.cast_nonneg p), ← pow_mul]
    exact hp_leR.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have herr_le : ((1 + (3 / 2 : ℝ) * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)) / (2 : ℝ) ^ (N - 1) ≤
      (1 / 10000 : ℝ) := by
    rw [div_le_iff₀ hVol_pos]
    have hcoeff : 1 + (3 / 2 : ℝ) * Real.log (p : ℝ) ≤ 2 * (N : ℝ) := by
      have hN1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      linarith
    have hrem : 10000 * (2 * N) ≤ 2 ^ (N - 1 - (N + 1) / 2) := by
      set d : ℕ := N - 1 - (N + 1) / 2
      have hd_ge : 126 ≤ d := by dsimp only [d]; omega
      have hN_le : N ≤ 3 * d := by dsimp only [d]; omega
      have h20 : 2 ^ 20 ≤ 2 ^ (d - 20) := Nat.pow_le_pow_right (by decide) (by omega)
      have h4d : 4 * (d - 20) ≤ 2 ^ (d - 20) := four_mul_le_two_pow (by omega)
      have hsplit : 2 ^ d = 2 ^ 20 * 2 ^ (d - 20) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit]
      have hstep : 10000 * (2 * N) ≤ 60000 * d := by omega
      have hd_le : d ≤ 2 * (d - 20) := by omega
      calc 10000 * (2 * N) ≤ 60000 * d := hstep
        _ ≤ 60000 * (2 * (d - 20)) := Nat.mul_le_mul_left _ hd_le
        _ = 30000 * (4 * (d - 20)) := by ring
        _ ≤ 2 ^ 20 * 2 ^ (d - 20) := Nat.mul_le_mul (by decide) h4d
    have hremR : (10000 : ℝ) * (2 * (N : ℝ)) ≤ (2 : ℝ) ^ (N - 1 - (N + 1) / 2) := by
      exact_mod_cast hrem
    have hpow_split : (2 : ℝ) ^ (N - 1) = (2 : ℝ) ^ (N - 1 - (N + 1) / 2) * (2 : ℝ) ^ ((N + 1) / 2) := by
      rw [← pow_add]; congr 1; omega
    calc (1 + (3 / 2 : ℝ) * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)
        ≤ (2 * (N : ℝ)) * (2 : ℝ) ^ ((N + 1) / 2) :=
          mul_le_mul hcoeff hsqrtp (Real.sqrt_nonneg _) (by positivity)
      _ ≤ ((1 / 10000 : ℝ) * (2 : ℝ) ^ (N - 1 - (N + 1) / 2)) * (2 : ℝ) ^ ((N + 1) / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith
      _ = (1 / 10000 : ℝ) * (2 : ℝ) ^ (N - 1) := by rw [hpow_split]; ring
  have habs : |ρV - 1 / 2| ≤ 1 / 10000 := by
    have hsub : ρV - 1 / 2 =
        ((swValid3Count G n (2 ^ b1) (2 ^ b2) (2 ^ b3) : ℝ) -
          ((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ) / 2) / (2 : ℝ) ^ (N - 1) := by
      dsimp only [ρV]; rw [hVolR]; field_simp [hVol_pos.ne']
    rw [hsub, abs_div, abs_of_pos hVol_pos]
    exact (div_le_div_of_nonneg_right htw hVol_pos.le).trans herr_le
  rw [abs_le] at habs
  constructor <;> linarith

/-- Universal `B_parseval` upper bound in units of `2^(-b2)` covering ALL 5 concrete curves AND
asymptotic `N ≥ 768` simultaneously! -/
private theorem sw_B_parseval_le_const_mul_inv_two_pow {p n N b1 b2 b3 : ℕ}
    (hp_pos : 1 ≤ p) (hp_le : p ≤ 2 ^ N) (hn10001 : 10001 ≤ n)
    (hb2_80 : 80 ≤ b2) (hb1_ge : b2 + 4 ≤ b1) (hb3_ge : b2 ≤ b3)
    (hN_le : N ≤ 3 * b2 + 8) :
    let X1 : ℕ := 2 ^ b1
    let X2 : ℕ := 2 ^ b2
    let X3 : ℕ := 2 ^ b3
    let E_weil : ℝ := ((9 / 4 : ℝ) + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)
    let B_parseval : ℝ :=
      (1 : ℝ) / (4 * (X2 : ℝ)) + (1 : ℝ) / (4 * (X3 : ℝ)) +
      ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ((8 : ℝ) / (X1 : ℝ)) +
      (1 : ℝ) / (2 * (X2 : ℝ) * (X3 : ℝ)) +
      E_weil * (1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) + 2 / ((X1 : ℝ) * (X2 : ℝ) * (X3 : ℝ)) +
        ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (32 / ((X1 : ℝ) ^ 2 * (X2 : ℝ))) +
        1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2 * (X3 : ℝ) ^ 2))
    B_parseval ≤
      ((1 / 4 : ℝ) + (1 / 4 : ℝ) / (2 : ℝ) ^ (b3 - b2) +
        (10001 / 10000 : ℝ) * (8 : ℝ) / (2 : ℝ) ^ (b1 - b2) + (2 / 10000 : ℝ)) / (2 : ℝ) ^ b2 := by
  extract_lets X1 X2 X3 E_weil B_parseval
  have hX1 : (X1 : ℝ) = (2 : ℝ) ^ b1 := by dsimp only [X1]; rw [Nat.cast_pow, Nat.cast_ofNat]
  have hX2 : (X2 : ℝ) = (2 : ℝ) ^ b2 := by dsimp only [X2]; rw [Nat.cast_pow, Nat.cast_ofNat]
  have hX3 : (X3 : ℝ) = (2 : ℝ) ^ b3 := by dsimp only [X3]; rw [Nat.cast_pow, Nat.cast_ofNat]
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnn1 : (n : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 10001 / 10000 := by
    rw [div_le_iff₀ hn1_pos]
    have : 10000 * n ≤ 10001 * (n - 1) := by omega
    have hR : (10000 : ℝ) * (n : ℝ) ≤ (10001 : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h1 : (1 : ℝ) / (4 * (X2 : ℝ)) = (1 / 4 : ℝ) / (2 : ℝ) ^ b2 := by rw [hX2]; ring
  have h2 : (1 : ℝ) / (4 * (X3 : ℝ)) = ((1 / 4 : ℝ) / (2 : ℝ) ^ (b3 - b2)) / (2 : ℝ) ^ b2 := by
    rw [hX3, show (2 : ℝ) ^ b3 = (2 : ℝ) ^ (b3 - b2) * (2 : ℝ) ^ b2 by
      rw [← pow_add]; congr 1; omega]
    ring
  have h3 : ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ((8 : ℝ) / (X1 : ℝ)) ≤
      ((10001 / 10000 : ℝ) * (8 : ℝ) / (2 : ℝ) ^ (b1 - b2)) / (2 : ℝ) ^ b2 := by
    rw [hX1, show (2 : ℝ) ^ b1 = (2 : ℝ) ^ (b1 - b2) * (2 : ℝ) ^ b2 by
      rw [← pow_add]; congr 1; omega]
    have hmul := mul_le_mul_of_nonneg_right hnn1
      (by positivity : (0 : ℝ) ≤ (8 : ℝ) / ((2 : ℝ) ^ (b1 - b2) * (2 : ℝ) ^ b2))
    refine hmul.trans_eq ?_; ring
  have h4 : (1 : ℝ) / (2 * (X2 : ℝ) * (X3 : ℝ)) ≤ (1 / 10000 : ℝ) / (2 : ℝ) ^ b2 := by
    rw [hX2, hX3]
    have h2b3 : (5000 : ℝ) ≤ (2 : ℝ) ^ b3 := by
      calc (5000 : ℝ) ≤ (2 : ℝ) ^ (13 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ b3 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hle : (10000 : ℝ) * (2 : ℝ) ^ b2 ≤ 2 * (2 : ℝ) ^ b2 * (2 : ℝ) ^ b3 := by
      have := mul_le_mul_of_nonneg_left h2b3 (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ b2)
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h5 : E_weil * (1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) + 2 / ((X1 : ℝ) * (X2 : ℝ) * (X3 : ℝ)) +
        ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (32 / ((X1 : ℝ) ^ 2 * (X2 : ℝ))) +
        1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2 * (X3 : ℝ) ^ 2)) ≤ (1 / 10000 : ℝ) / (2 : ℝ) ^ b2 := by
    have hE_nn : 0 ≤ E_weil := by
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pos)
      positivity
    have hX2_le_X3 : (X2 : ℝ) ≤ (X3 : ℝ) := by
      rw [hX2, hX3]; exact pow_le_pow_right₀ (by norm_num) hb3_ge
    have h16X2_le_X1 : 16 * (X2 : ℝ) ≤ (X1 : ℝ) := by
      rw [hX1, hX2, show (2 : ℝ) ^ b1 = (2 : ℝ) ^ (b1 - b2) * (2 : ℝ) ^ b2 by
        rw [← pow_add]; congr 1; omega]
      have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (b1 - b2) := by
        calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (b1 - b2) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ b2 by positivity]
    have hX3_ge1 : (1 : ℝ) ≤ (X3 : ℝ) := by
      rw [hX3]; exact one_le_pow₀ (by norm_num)
    have hfac1 : 2 / ((X1 : ℝ) * (X2 : ℝ) * (X3 : ℝ)) ≤ 2 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) := by
      rw [sq, ← mul_assoc]; gcongr
    have hfac2 : ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (32 / ((X1 : ℝ) ^ 2 * (X2 : ℝ))) ≤
        3 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) := by
      have h1a : 32 / ((X1 : ℝ) ^ 2 * (X2 : ℝ)) ≤ 2 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpos : (0 : ℝ) ≤ (X1 : ℝ) * (X2 : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h16X2_le_X1 hpos]
      calc ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (32 / ((X1 : ℝ) ^ 2 * (X2 : ℝ)))
          ≤ (10001 / 10000 : ℝ) * (2 / ((X1 : ℝ) * (X2 : ℝ) ^ 2)) :=
            mul_le_mul hnn1 h1a (by positivity) (by norm_num)
        _ ≤ 3 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) := by
            have hpos : (0 : ℝ) ≤ 1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) := by positivity
            have : (10001 / 10000 : ℝ) * (2 / ((X1 : ℝ) * (X2 : ℝ) ^ 2)) =
                (20002 / 10000 : ℝ) * (1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2)) := by ring
            rw [this, show 3 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) = 3 * (1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2)) by ring]
            nlinarith
    have hfac3 : 1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2 * (X3 : ℝ) ^ 2) ≤ 1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX3_ge1)
    have hsum_fac : 1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) + 2 / ((X1 : ℝ) * (X2 : ℝ) * (X3 : ℝ)) +
        ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (32 / ((X1 : ℝ) ^ 2 * (X2 : ℝ))) +
        1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2 * (X3 : ℝ) ^ 2) ≤ 7 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) := by
      have : 1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) + 2 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) +
          3 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) + 1 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) =
          7 / ((X1 : ℝ) * (X2 : ℝ) ^ 2) := by ring
      linarith
    have hp_leR : (p : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hp_le
    have hlogp : Real.log (p : ℝ) ≤ (N : ℝ) := by
      have h1a := (Real.log_le_log (by positivity) hp_leR).trans (log_two_pow_le' N)
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hsqrtp : Real.sqrt (p : ℝ) ≤ (2 : ℝ) ^ ((N + 1) / 2) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [Real.sq_sqrt (Nat.cast_nonneg p), ← pow_mul]
      exact hp_leR.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hE_hi : E_weil ≤ (3 + 3 * (N : ℝ)) * (2 : ℝ) ^ ((N + 1) / 2) :=
      mul_le_mul (by linarith) hsqrtp (Real.sqrt_nonneg _) (by positivity)
    have hgap : 10000 * (7 * (3 + 3 * N)) ≤ 2 ^ (b1 + b2 - (N + 1) / 2) := by
      set d : ℕ := b1 + b2 - (N + 1) / 2
      have hd_ge : 40 ≤ d := by dsimp only [d]; omega
      have hN_le_d : N ≤ 8 * d := by dsimp only [d]; omega
      have h4d : 4 * (d - 22) ≤ 2 ^ (d - 22) := four_mul_le_two_pow (by omega)
      have hsplit : 2 ^ d = 2 ^ 22 * 2 ^ (d - 22) := by rw [← pow_add]; congr 1; omega
      rw [hsplit]
      have hd_le : d ≤ 3 * (d - 22) := by omega
      calc 10000 * (7 * (3 + 3 * N)) ≤ 70000 * (3 + 24 * d) := by omega
        _ ≤ 70000 * (25 * d) := by omega
        _ ≤ 1750000 * (3 * (d - 22)) := by omega
        _ = 1312500 * (4 * (d - 22)) := by ring
        _ ≤ 2 ^ 22 * 2 ^ (d - 22) := Nat.mul_le_mul (by decide) h4d
    have hgapR : (10000 : ℝ) * (7 * (3 + 3 * (N : ℝ))) ≤ (2 : ℝ) ^ (b1 + b2 - (N + 1) / 2) := by
      exact_mod_cast hgap
    have hden_eq : (X1 : ℝ) * (X2 : ℝ) ^ 2 =
        (2 : ℝ) ^ (b1 + b2 - (N + 1) / 2) * (2 : ℝ) ^ ((N + 1) / 2) * (2 : ℝ) ^ b2 := by
      rw [hX1, hX2, sq, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    calc E_weil * _ ≤ E_weil * (7 / ((X1 : ℝ) * (X2 : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_fac hE_nn
      _ ≤ ((3 + 3 * (N : ℝ)) * (2 : ℝ) ^ ((N + 1) / 2)) * (7 / ((X1 : ℝ) * (X2 : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hE_hi (by positivity)
      _ = (7 * (3 + 3 * (N : ℝ))) * (2 : ℝ) ^ ((N + 1) / 2) /
            ((2 : ℝ) ^ (b1 + b2 - (N + 1) / 2) * (2 : ℝ) ^ ((N + 1) / 2) * (2 : ℝ) ^ b2) := by
            rw [hden_eq]; ring
      _ ≤ (1 / 10000 : ℝ) / (2 : ℝ) ^ b2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hpos : (0 : ℝ) < (2 : ℝ) ^ ((N + 1) / 2) * (2 : ℝ) ^ b2 := by positivity
            have := mul_le_mul_of_nonneg_right hgapR hpos.le
            linarith
  have hsum_rhs : (1 / 4 : ℝ) / (2 : ℝ) ^ b2 +
      ((1 / 4 : ℝ) / (2 : ℝ) ^ (b3 - b2)) / (2 : ℝ) ^ b2 +
      ((10001 / 10000 : ℝ) * (8 : ℝ) / (2 : ℝ) ^ (b1 - b2)) / (2 : ℝ) ^ b2 +
      (1 / 10000 : ℝ) / (2 : ℝ) ^ b2 + (1 / 10000 : ℝ) / (2 : ℝ) ^ b2 =
      ((1 / 4 : ℝ) + (1 / 4 : ℝ) / (2 : ℝ) ^ (b3 - b2) +
        (10001 / 10000 : ℝ) * (8 : ℝ) / (2 : ℝ) ^ (b1 - b2) + (2 / 10000 : ℝ)) / (2 : ℝ) ^ b2 := by
    ring
  dsimp only [B_parseval]
  linarith

/-- Universal DC-mode `K_dc * M_mean ≤ (1 / 1000) / 2^(b2 / 8)` bound with `K_dc = 2^(b2 / 2)`. -/
private theorem sw_Kdc_Mmean_le_inv_1000 {n N b1 b2 b3 : ℕ}
    (hn10001 : 10001 ≤ n) (hn_le : n ≤ 2 ^ N)
    (hb2_80 : 80 ≤ b2) (hb1_ge : b2 + 4 ≤ b1) (hb3_ge : b2 ≤ b3) (hN_le : N ≤ 3 * b2 + 8)
    {ρV : ℝ} (hρ_nn : 0 ≤ ρV) (hρ_le : ρV ≤ 5001 / 10000) :
    (2 : ℝ) ^ (b2 / 2) *
      (((2 / Real.pi) * (Real.log (n : ℝ) + 2)) *
        Real.sqrt (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ρV / (((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ)))) ≤
      (1 / 1000 : ℝ) * (2 : ℝ) ^ (-(b2 : ℝ) / 8) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hn_leR : (n : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hn_le
  have hL1_le : (2 / Real.pi) * (Real.log (n : ℝ) + 2) ≤ (N : ℝ) := by
    have hlogn : Real.log (n : ℝ) ≤ (N : ℝ) * 0.6932 :=
      (Real.log_le_log (by positivity) hn_leR).trans (log_two_pow_le' N)
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    have hN3_nat : 3 ≤ N := by
      by_contra hlt
      have hle4 : 2 ^ N ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3_nat
    nlinarith
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnn1 : (n : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 10001 / 10000 := by
    rw [div_le_iff₀ hn1_pos]
    have : 10000 * n ≤ 10001 * (n - 1) := by omega
    have hR : (10000 : ℝ) * (n : ℝ) ≤ (10001 : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hnum_le1 : ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ρV ≤ 1 := by
    have h1 := mul_le_mul hnn1 hρ_le hρ_nn (by norm_num)
    linarith
  have hsqrt_le : Real.sqrt (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ρV / (((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ))) ≤
      1 / (2 : ℝ) ^ (b2 + b2 / 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Real.sq_sqrt (by positivity), div_pow, one_pow, ← pow_mul]
    have hpow_le : (2 : ℝ) ^ ((b2 + b2 / 2) * 2) ≤ ((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ) := by
      have hnat : 2 ^ ((b2 + b2 / 2) * 2) ≤ 2 ^ b1 * 2 ^ b2 * 2 ^ b3 := by
        rw [← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast hnat
    exact (div_le_div_of_nonneg_right hnum_le1 (by positivity)).trans
      (one_div_le_one_div_of_le (by positivity) hpow_le)
  have hprod_le : (2 : ℝ) ^ (b2 / 2) *
      (((2 / Real.pi) * (Real.log (n : ℝ) + 2)) *
        Real.sqrt (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ρV / (((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ)))) ≤
      (N : ℝ) / (2 : ℝ) ^ b2 := by
    have h1 := mul_le_mul hL1_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (b2 / 2))
    refine h2.trans_eq ?_
    rw [pow_add]
    have hpos : (2 : ℝ) ^ (b2 / 2) ≠ 0 := by positivity
    field_simp [hpos]
  refine hprod_le.trans ?_
  have hN_small : 1000 * N ≤ 2 ^ (b2 / 2) := by
    set m : ℕ := b2 / 4
    have hm20 : 20 ≤ m := by dsimp only [m]; omega
    have h4m : 4 * m ≤ 2 ^ m := four_mul_le_two_pow (by omega)
    have hpow : 2 ^ (b2 / 2) ≥ 2 ^ 20 * 2 ^ m := by
      have : 20 + m ≤ b2 / 2 := by dsimp only [m]; omega
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) this
    have hN_m : N ≤ 13 * m := by dsimp only [m]; omega
    calc 1000 * N ≤ 1000 * (13 * m) := Nat.mul_le_mul_left 1000 hN_m
      _ ≤ 4000 * (4 * m) := by omega
      _ ≤ 2 ^ 20 * 2 ^ m := Nat.mul_le_mul (by decide) h4m
      _ ≤ 2 ^ (b2 / 2) := hpow
  have hN_smallR : (1000 : ℝ) * (N : ℝ) ≤ (2 : ℝ) ^ (b2 / 2) := by exact_mod_cast hN_small
  have hpow_split : (2 : ℝ) ^ b2 = (2 : ℝ) ^ (b2 / 2) * (2 : ℝ) ^ (b2 - b2 / 2) := by
    rw [← pow_add]; congr 1; omega
  have hrpow_le : (2 : ℝ) ^ ((b2 : ℝ) / 8) ≤ (2 : ℝ) ^ (b2 - b2 / 2) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (b2 : ℝ) ≤ 8 * ((b2 - b2 / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : b2 ≤ 8 * (b2 - b2 / 2))
    linarith
  have hneg_eq : (2 : ℝ) ^ (-(b2 : ℝ) / 8) = ((2 : ℝ) ^ ((b2 : ℝ) / 8))⁻¹ := by
    rw [show -(b2 : ℝ) / 8 = -((b2 : ℝ) / 8) by ring, Real.rpow_neg zero_le_two]
  rw [hneg_eq, hpow_split, div_eq_mul_inv, mul_inv]
  calc (N : ℝ) * (((2 : ℝ) ^ (b2 / 2))⁻¹ * ((2 : ℝ) ^ (b2 - b2 / 2))⁻¹)
      = ((N : ℝ) / (2 : ℝ) ^ (b2 / 2)) * ((2 : ℝ) ^ (b2 - b2 / 2))⁻¹ := by ring
    _ ≤ (1 / 1000 : ℝ) * ((2 : ℝ) ^ ((b2 : ℝ) / 8))⁻¹ := by
        refine mul_le_mul ?_ (inv_anti₀ (by positivity) hrpow_le) (by positivity) (by norm_num)
        rw [div_le_iff₀ (by positivity)]
        linarith

/-- Named predicate packaging all 6 total-extension `U³` circuit floors for generator `α`
(prevents `DecidablePred` exponential typeclass search across nested conjunctions). -/
def SwU3AllFloors {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (b1 b2 b3 N : ℕ) (B_eff K_dc ρ_lo : ℝ) (α : ZMod n) : Prop :=
  box3Norm (swLsb3Tensor (n := n) G (2 ^ b1) (2 ^ b2) (2 ^ b3) α) ≤ B_eff ∧
  ‖mean3 (swLsb3Tensor (n := n) G (2 ^ b1) (2 ^ b2) (2 ^ b3) α)‖ ≤ B_eff / K_dc ∧
  (∀ {c : ℕ} (P : NOF3Protocol (2 ^ b1) (2 ^ b2) (2 ^ b3) c),
    (∀ u v w, swValid3Pred G n (split3Nat u v w) →
      P.eval u v w = swLsbAtGen (n := n) G α (split3Nat u v w)) →
    ρ_lo ≤ (2 : ℝ) ^ c * B_eff) ∧
  (∀ {W : ℕ} (g : IntPTF2 N), g.weightSum ≤ W →
    (∀ u v w, swValid3Pred G n (split3Nat u v w) →
      g.eval (split3Bits b1 b2 b3 N u v w) = swLsbAtGen (n := n) G α (split3Nat u v w)) →
    ρ_lo ≤ ((2 / Real.pi) * Real.log (4 * (W : ℝ) + 1) + 3 / 2) * B_eff) ∧
  (∀ {s W : ℕ} (C : MajOfIntPTF2 N s W),
    (∀ u v w, swValid3Pred G n (split3Nat u v w) →
      C.eval (split3Bits b1 b2 b3 N u v w) = swLsbAtGen (n := n) G α (split3Nat u v w)) →
    ρ_lo ≤ (s : ℝ) * ((2 / Real.pi) * Real.log (4 * (W : ℝ) + 1) + 3 / 2) * B_eff +
      ((s : ℝ) + 1) * (B_eff / K_dc)) ∧
  (∀ {s : ℕ} (C : MajOfRealPTF2 N s),
    (∀ u v w, swValid3Pred G n (split3Nat u v w) →
      C.eval (split3Bits b1 b2 b3 N u v w) = swLsbAtGen (n := n) G α (split3Nat u v w)) →
    ρ_lo ≤ (s : ℝ) * ((2 / Real.pi) * Real.log (4 * (murogaWeightBound (N * (N + 1) / 2) : ℝ) + 1) + 3 / 2) * B_eff +
      ((s : ℝ) + 1) * (B_eff / K_dc)) ∧
  (∀ {s : ℕ} (C : MajOfPoly2 N s),
    (∀ u v w, swValid3Pred G n (split3Nat u v w) →
      C.eval (split3Bits b1 b2 b3 N u v w) = swLsbAtGen (n := n) G α (split3Nat u v w)) →
    ρ_lo ≤ (s : ℝ) * B_eff + ((s : ℝ) + 1) * (B_eff / K_dc)) ∧
  (∀ {s : ℕ} (C : SymOfAnd2 N s),
    (∀ u v w, swValid3Pred G n (split3Nat u v w) →
      C.eval (split3Bits b1 b2 b3 N u v w) = swLsbAtGen (n := n) G α (split3Nat u v w)) →
    ρ_lo ≤ Real.sqrt ((s : ℝ) + 1) * B_eff)

open Classical in
/-- **Master Half-Generator `U³` Circuit Floor Transfer (`sw_half_generators_u3_floors_master`):**
Packages `sw_half_generators_box3_and_mean_le` + `swLsb3Tensor_eq_ite_boolSign` +
`total_extension_u3_circuit_floors` into one reusable theorem for every curve and split! -/
theorem sw_half_generators_u3_floors_master {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {G : (swAffCurve p a b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    {b1 b2 b3 N L : ℕ} (hVol : 2 ^ b1 * 2 ^ b2 * 2 ^ b3 ≤ p)
    (hL_even : Even L) (hL4 : 4 ≤ L) (h8L : 8 * L ≤ n)
    {K_dc M_box M_mean B_eff ρ_lo : ℝ} (hK : 0 < K_dc)
    (hM_box :
      let E_weil : ℝ := ((9 / 4 : ℝ) + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)
      let B_parseval : ℝ :=
        (1 : ℝ) / (4 * ((2 ^ b2 : ℕ) : ℝ)) + (1 : ℝ) / (4 * ((2 ^ b3 : ℕ) : ℝ)) +
        ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ((8 : ℝ) / ((2 ^ b1 : ℕ) : ℝ)) +
        (1 : ℝ) / (2 * ((2 ^ b2 : ℕ) : ℝ) * ((2 ^ b3 : ℕ) : ℝ)) +
        E_weil * (1 / (((2 ^ b1 : ℕ) : ℝ) * ((2 ^ b2 : ℕ) : ℝ) ^ 2) +
          2 / (((2 ^ b1 : ℕ) : ℝ) * ((2 ^ b2 : ℕ) : ℝ) * ((2 ^ b3 : ℕ) : ℝ)) +
          ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (32 / (((2 ^ b1 : ℕ) : ℝ) ^ 2 * ((2 ^ b2 : ℕ) : ℝ))) +
          1 / (((2 ^ b1 : ℕ) : ℝ) * ((2 ^ b2 : ℕ) : ℝ) ^ 2 * ((2 ^ b3 : ℕ) : ℝ) ^ 2))
      let ρV : ℝ := (swValid3Count G n (2 ^ b1) (2 ^ b2) (2 ^ b3) : ℝ) /
        (((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ))
      ((2 / Real.pi) * Real.log ((n : ℝ) / (L : ℝ)) + 2) * B_parseval ^ ((1 : ℝ) / 8) +
        (ρV * ((2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ)))) ^ ((1 : ℝ) / 4) ≤ M_box)
    (hM_mean :
      let ρV : ℝ := (swValid3Count G n (2 ^ b1) (2 ^ b2) (2 ^ b3) : ℝ) /
        (((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ))
      ((2 / Real.pi) * (Real.log (n : ℝ) + 2)) *
        Real.sqrt (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ρV / (((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ))) ≤ M_mean)
    (hBeff : 2 * (M_box + K_dc * M_mean) ≤ B_eff)
    (hρ_lo : ρ_lo ≤ (swValid3Count G n (2 ^ b1) (2 ^ b2) (2 ^ b3) : ℝ) /
      (((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ))) :
    (n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod n)).filter fun α =>
      SwU3AllFloors (n := n) G b1 b2 b3 N B_eff K_dc ρ_lo α).card := by
  have hhalf := sw_half_generators_box3_and_mean_le hp5 hdisc hn3 hord
    (Nat.two_pow_pos b1) (Nat.two_pow_pos b2) (Nat.two_pow_pos b3) hVol
    hL_even hL4 h8L hK.le hM_box hM_mean
  refine hhalf.trans (Finset.card_le_card fun α hα => ?_)
  rw [Finset.mem_filter] at hα ⊢
  refine ⟨hα.1, ?_⟩
  have hα_ne : α ≠ 0 := (Finset.mem_erase.mp hα.1).1
  have hsum_le : box3Norm (swLsb3Tensor (n := n) G (2 ^ b1) (2 ^ b2) (2 ^ b3) α) +
      K_dc * ‖mean3 (swLsb3Tensor (n := n) G (2 ^ b1) (2 ^ b2) (2 ^ b3) α)‖ ≤ B_eff :=
    hα.2.trans hBeff
  have hbox_le : box3Norm (swLsb3Tensor (n := n) G (2 ^ b1) (2 ^ b2) (2 ^ b3) α) ≤ B_eff := by
    have : 0 ≤ K_dc * ‖mean3 (swLsb3Tensor (n := n) G (2 ^ b1) (2 ^ b2) (2 ^ b3) α)‖ :=
      mul_nonneg hK.le (norm_nonneg _)
    linarith
  have hmean_le : ‖mean3 (swLsb3Tensor (n := n) G (2 ^ b1) (2 ^ b2) (2 ^ b3) α)‖ ≤ B_eff / K_dc := by
    rw [le_div_iff₀ hK]
    have : 0 ≤ box3Norm (swLsb3Tensor (n := n) G (2 ^ b1) (2 ^ b2) (2 ^ b3) α) := box3Norm_nonneg _
    linarith
  have hT_eq := swLsb3Tensor_eq_ite_boolSign (X1 := 2 ^ b1) (X2 := 2 ^ b2) (X3 := 2 ^ b3)
    hp5 hn3 hord hα_ne
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := total_extension_u3_circuit_floors (N := N)
    (fun u v w => swValid3Pred G n (split3Nat u v w))
    (fun u v w => swLsbAtGen (n := n) G α (split3Nat u v w))
    (swLsb3Tensor (n := n) G (2 ^ b1) (2 ^ b2) (2 ^ b3) α)
    hT_eq hbox_le hmean_le
  have hρ_eq : (((Finset.univ.filter fun q : Fin (2 ^ b1) × Fin (2 ^ b2) × Fin (2 ^ b3) =>
        swValid3Pred G n (split3Nat q.1 q.2.1 q.2.2)).card : ℝ) /
      (((2 ^ b1 : ℕ) * (2 ^ b2 : ℕ) * (2 ^ b3 : ℕ) : ℝ))) =
      (swValid3Count G n (2 ^ b1) (2 ^ b2) (2 ^ b3) : ℝ) /
      (((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ)) := by
    unfold swValid3Count; push_cast; rfl
  rw [hρ_eq] at h1 h2 h3 h4 h5 h6
  exact ⟨hbox_le, hmean_le,
    fun P hP => hρ_lo.trans (h1 P hP),
    fun g hgW hg => hρ_lo.trans (h2 g hgW hg),
    fun C hC => hρ_lo.trans (h3 C hC),
    fun C hC => hρ_lo.trans (h4 C hC),
    fun C hC => hρ_lo.trans (h5 C hC),
    fun C hC => hρ_lo.trans (h6 C hC)⟩

open Classical in
/-- Helper turning concrete `(B_parseval, rem, L1)` bounds into `sw_half_generators_u3_floors_master`! -/
private theorem sw_concrete_u3_floors_of_rationals {p n N b1 b2 b3 k q r : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {G : (swAffCurve p a b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hN256 : 256 ≤ N) (hsum : b1 + b2 + b3 = N - 1)
    (hVol : 2 ^ b1 * 2 ^ b2 * 2 ^ b3 ≤ p) (hp_le : p ≤ 2 ^ N)
    (hn10001 : 10001 ≤ n) (hn_le : n ≤ 2 ^ N)
    (hwin : (1 : ℝ) + (p : ℝ) + (2 + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) < 2 * (n : ℝ))
    (hb2_80 : 80 ≤ b2) (hb1_ge : b2 + 4 ≤ b1) (hb3_ge : b2 ≤ b3) (hN_le : N ≤ 3 * b2 + 8)
    (hk3 : 3 ≤ k) (hnk : 2 ^ (k + 12) ≤ n)
    (hq_le : 8 * q ≤ b2) (hr_le : 4 * r ≤ k) (hr_le_q : r ≤ q)
    {c_bp d_rem L1_hi M_hi : ℝ}
    (hc_nn : 0 ≤ c_bp) (hd_nn : 0 ≤ d_rem) (hL1_nn : 0 ≤ L1_hi)
    (hc_bp : ((1 / 4 : ℝ) + (1 / 4 : ℝ) / (2 : ℝ) ^ (b3 - b2) +
        (10001 / 10000 : ℝ) * (8 : ℝ) / (2 : ℝ) ^ (b1 - b2) + (2 / 10000 : ℝ)) /
        (2 : ℝ) ^ (b2 - 8 * q) ≤ c_bp ^ 8)
    (hd_rem : (2001 / 10000 : ℝ) / (2 : ℝ) ^ (k - 4 * r) ≤ d_rem ^ 4)
    (hL1_hi : (2 / (3.1415 : ℝ)) * ((k : ℝ) * 0.6932 + 0.001) + 2 ≤ L1_hi)
    (hM_hi : L1_hi * c_bp + d_rem * (2 : ℝ) ^ (q - r) ≤ M_hi) :
    let B_eff : ℝ := (2 * (M_hi + 1 / 1000)) / (2 : ℝ) ^ q
    let K_dc : ℝ := (2 : ℝ) ^ (b2 / 2)
    (n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod n)).filter fun α =>
      SwU3AllFloors (n := n) G b1 b2 b3 N B_eff K_dc (4999 / 10000) α).card := by
  extract_lets B_eff K_dc
  obtain ⟨hρ_lo, hρ_hi⟩ := sw_valid3_density_bounds hp5 hdisc hn3 hord hN256 hsum hVol hp_le hwin
  obtain ⟨hL_even, hL4, h8L, hL_le, hlog_nL⟩ := even_ramp_params hk3 hnk
  set L : ℕ := 2 * (n / 2 ^ (k + 1))
  have hρ_nn : 0 ≤ (swValid3Count G n (2 ^ b1) (2 ^ b2) (2 ^ b3) : ℝ) /
      (((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ)) := by positivity
  have hM_box :
      let E_weil : ℝ := ((9 / 4 : ℝ) + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)
      let B_parseval : ℝ :=
        (1 : ℝ) / (4 * ((2 ^ b2 : ℕ) : ℝ)) + (1 : ℝ) / (4 * ((2 ^ b3 : ℕ) : ℝ)) +
        ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ((8 : ℝ) / ((2 ^ b1 : ℕ) : ℝ)) +
        (1 : ℝ) / (2 * ((2 ^ b2 : ℕ) : ℝ) * ((2 ^ b3 : ℕ) : ℝ)) +
        E_weil * (1 / (((2 ^ b1 : ℕ) : ℝ) * ((2 ^ b2 : ℕ) : ℝ) ^ 2) +
          2 / (((2 ^ b1 : ℕ) : ℝ) * ((2 ^ b2 : ℕ) : ℝ) * ((2 ^ b3 : ℕ) : ℝ)) +
          ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (32 / (((2 ^ b1 : ℕ) : ℝ) ^ 2 * ((2 ^ b2 : ℕ) : ℝ))) +
          1 / (((2 ^ b1 : ℕ) : ℝ) * ((2 ^ b2 : ℕ) : ℝ) ^ 2 * ((2 ^ b3 : ℕ) : ℝ) ^ 2))
      let ρV : ℝ := (swValid3Count G n (2 ^ b1) (2 ^ b2) (2 ^ b3) : ℝ) /
        (((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ))
      ((2 / Real.pi) * Real.log ((n : ℝ) / (L : ℝ)) + 2) * B_parseval ^ ((1 : ℝ) / 8) +
        (ρV * ((2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ)))) ^ ((1 : ℝ) / 4) ≤ M_hi / (2 : ℝ) ^ q := by
    extract_lets E_weil B_parseval ρV
    have hBp_nn : 0 ≤ B_parseval := by
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      have hE_nn : 0 ≤ E_weil := by dsimp only [E_weil]; positivity
      dsimp only [B_parseval]; positivity
    have hBp_raw := sw_B_parseval_le_const_mul_inv_two_pow (by omega) hp_le hn10001
      hb2_80 hb1_ge hb3_ge hN_le
    have hBp_8 : B_parseval ^ ((1 : ℝ) / 8) ≤ c_bp / (2 : ℝ) ^ q := by
      refine rpow_eighth_le_of_pow8 hBp_nn hc_nn ?_
      refine hBp_raw.trans ?_
      have hpow_b2 : (2 : ℝ) ^ b2 = (2 : ℝ) ^ (b2 - 8 * q) * (2 : ℝ) ^ (8 * q) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_b2, ← div_div]
      exact div_le_div_of_nonneg_right hc_bp (by positivity)
    have hL1_le : (2 / Real.pi) * Real.log ((n : ℝ) / (L : ℝ)) + 2 ≤ L1_hi := by
      have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hlog_nn : 0 ≤ Real.log ((n : ℝ) / (L : ℝ)) := by
        refine Real.log_nonneg ?_
        rw [one_le_div (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast (by omega : L ≤ n)
      have hdiv : 2 / Real.pi ≤ 2 / (3.1415 : ℝ) :=
        div_le_div_of_nonneg_left zero_le_two (by norm_num) hpi_lo.le
      have hmul := mul_le_mul hdiv hlog_nL hlog_nn (by norm_num)
      linarith
    have hrem_4 : (ρV * ((2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ)))) ^ ((1 : ℝ) / 4) ≤
        d_rem / (2 : ℝ) ^ r := by
      refine rpow_quarter_le_of_pow4 (by positivity) hd_nn ?_
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnn1 : (n : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 10001 / 10000 := by
        rw [div_le_iff₀ hn1_pos]
        have : 10000 * n ≤ 10001 * (n - 1) := by omega
        have hR : (10000 : ℝ) * (n : ℝ) ≤ (10001 : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hstep1 : ρV * ((2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ))) ≤ (2001 / 10000 : ℝ) / (2 : ℝ) ^ k := by
        have hL_frac : (2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ)) ≤
            ((2 / 5 : ℝ) * (10001 / 10000 : ℝ)) / (2 : ℝ) ^ k := by
          calc (2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ))
              ≤ (2 * ((n : ℝ) / (2 : ℝ) ^ k)) / (5 * ((n - 1 : ℕ) : ℝ)) := by gcongr
            _ = (2 / 5 : ℝ) * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) / (2 : ℝ) ^ k := by ring
            _ ≤ (2 / 5 : ℝ) * (10001 / 10000 : ℝ) / (2 : ℝ) ^ k := by gcongr
        calc ρV * ((2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ)))
            ≤ (5001 / 10000 : ℝ) * (((2 / 5 : ℝ) * (10001 / 10000 : ℝ)) / (2 : ℝ) ^ k) :=
              mul_le_mul hρ_hi hL_frac (by positivity) (by norm_num)
          _ = ((5001 / 10000 : ℝ) * (2 / 5 : ℝ) * (10001 / 10000 : ℝ)) / (2 : ℝ) ^ k := by ring
          _ ≤ (2001 / 10000 : ℝ) / (2 : ℝ) ^ k :=
              div_le_div_of_nonneg_right (by norm_num) (by positivity)
      refine hstep1.trans ?_
      have hpow_k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 4 * r) * (2 : ℝ) ^ (4 * r) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_k, ← div_div]
      exact div_le_div_of_nonneg_right hd_rem (by positivity)
    have hrem_q : d_rem / (2 : ℝ) ^ r = (d_rem * (2 : ℝ) ^ (q - r)) / (2 : ℝ) ^ q := by
      have hpow_q : (2 : ℝ) ^ q = (2 : ℝ) ^ (q - r) * (2 : ℝ) ^ r := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_q]
      have hpos1 : (2 : ℝ) ^ (q - r) ≠ 0 := by positivity
      have hpos2 : (2 : ℝ) ^ r ≠ 0 := by positivity
      field_simp [hpos1, hpos2]
    calc ((2 / Real.pi) * Real.log ((n : ℝ) / (L : ℝ)) + 2) * B_parseval ^ ((1 : ℝ) / 8) +
            (ρV * ((2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ)))) ^ ((1 : ℝ) / 4)
        ≤ L1_hi * (c_bp / (2 : ℝ) ^ q) + d_rem / (2 : ℝ) ^ r :=
          add_le_add (mul_le_mul hL1_le hBp_8 (Real.rpow_nonneg hBp_nn _) hL1_nn) hrem_4
      _ = (L1_hi * c_bp + d_rem * (2 : ℝ) ^ (q - r)) / (2 : ℝ) ^ q := by rw [hrem_q]; ring
      _ ≤ M_hi / (2 : ℝ) ^ q := div_le_div_of_nonneg_right hM_hi (by positivity)
  have hM_mean :
      let ρV : ℝ := (swValid3Count G n (2 ^ b1) (2 ^ b2) (2 ^ b3) : ℝ) /
        (((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ))
      ((2 / Real.pi) * (Real.log (n : ℝ) + 2)) *
        Real.sqrt (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ρV / (((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ))) ≤
      ((1 / 1000 : ℝ) / (2 : ℝ) ^ q) / K_dc := by
    extract_lets ρV
    rw [le_div_iff₀ (by dsimp only [K_dc]; positivity), mul_comm]
    have hkm := sw_Kdc_Mmean_le_inv_1000 hn10001 hn_le hb2_80 hb1_ge hb3_ge hN_le hρ_nn hρ_hi
    refine hkm.trans ?_
    have hle_exp : (2 : ℝ) ^ (-(b2 : ℝ) / 8) ≤ 1 / (2 : ℝ) ^ q := by
      rw [show -(b2 : ℝ) / 8 = -((b2 : ℝ) / 8) by ring, Real.rpow_neg zero_le_two, one_div]
      refine inv_anti₀ (by positivity) ?_
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (8 * q : ℝ) ≤ (b2 : ℝ) := by exact_mod_cast hq_le
      linarith
    calc (1 / 1000 : ℝ) * (2 : ℝ) ^ (-(b2 : ℝ) / 8)
        ≤ (1 / 1000 : ℝ) * (1 / (2 : ℝ) ^ q) := mul_le_mul_of_nonneg_left hle_exp (by norm_num)
      _ = (1 / 1000 : ℝ) / (2 : ℝ) ^ q := by ring
  have hBeff_eq : 2 * (M_hi / (2 : ℝ) ^ q + K_dc * (((1 / 1000 : ℝ) / (2 : ℝ) ^ q) / K_dc)) ≤ B_eff := by
    have hK_ne : K_dc ≠ 0 := by dsimp only [K_dc]; positivity
    dsimp only [B_eff]
    rw [mul_div_cancel₀ _ hK_ne]
    linarith [show 2 * (M_hi / (2 : ℝ) ^ q + (1 / 1000 : ℝ) / (2 : ℝ) ^ q) =
      2 * (M_hi + 1 / 1000) / (2 : ℝ) ^ q by ring]
  exact sw_half_generators_u3_floors_master hp5 hdisc hn3 hord hVol hL_even hL4 h8L
    (by dsimp only [K_dc]; positivity) hM_box hM_mean hBeff_eq hρ_lo

open Classical in
/-- **Headline 5.1 — Bitcoin `secp256k1` Concrete `U³` / `PTF₂` / 3-Party NOF / `SYM ∘ AND₂` / `MAJ ∘ Poly₂` Floors:**
For at least `(Secp256k1.n - 1) / 2` (`≥ 50%`) of ALL generators `G' = α⁻¹ • G` of Bitcoin `secp256k1`,
under the `(88, 83, 84)` 3-way split:
1. `box3Norm (swLsb3Tensor G (2^88) (2^83) (2^84) α) ≤ 28.602 / 2^10` (`< 0.02794`, `R_50 > 17.5`),
2. 3-party deterministic NOF: **`5 ≤ c`** (`D^{NOF,3} ≥ 5`),
3. Single integer-weight `PTF₂^W`: **`2 ^ 33 < W`**,
4. `SYM ∘ AND₂` (`SymOfAnd2 256 s`): **`297 < s`**,
5. `MAJ_s ∘ Poly₂` (`MajOfPoly2 256 s`, arbitrary `θ : ℤ`): **`18 ≤ s`**! -/
theorem secp256k1_u3_ptf2_concrete_floors :
    let G : (swAffCurve Secp256k1.p 0 7).Point := Secp256k1.G
    (Secp256k1.n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod Secp256k1.n)).filter fun α =>
      box3Norm (swLsb3Tensor (n := Secp256k1.n) G (2 ^ 88) (2 ^ 83) (2 ^ 84) α) ≤
        (28.602 : ℝ) / (2 : ℝ) ^ (10 : ℕ) ∧
      (∀ {c : ℕ} (P : NOF3Protocol (2 ^ 88) (2 ^ 83) (2 ^ 84) c),
        (∀ u v w, swValid3Pred G Secp256k1.n (split3Nat u v w) →
          P.eval u v w = swLsbAtGen (n := Secp256k1.n) G α (split3Nat u v w)) →
        5 ≤ c) ∧
      (∀ {W : ℕ} (g : IntPTF2 256), g.weightSum ≤ W →
        (∀ u v w, swValid3Pred G Secp256k1.n (split3Nat u v w) →
          g.eval (split3Bits 88 83 84 256 u v w) = swLsbAtGen (n := Secp256k1.n) G α (split3Nat u v w)) →
        2 ^ 33 < W) ∧
      (∀ {s : ℕ} (C : SymOfAnd2 256 s),
        (∀ u v w, swValid3Pred G Secp256k1.n (split3Nat u v w) →
          C.eval (split3Bits 88 83 84 256 u v w) = swLsbAtGen (n := Secp256k1.n) G α (split3Nat u v w)) →
        297 < s) ∧
      (∀ {s : ℕ} (C : MajOfPoly2 256 s),
        (∀ u v w, swValid3Pred G Secp256k1.n (split3Nat u v w) →
          C.eval (split3Bits 88 83 84 256 u v w) = swLsbAtGen (n := Secp256k1.n) G α (split3Nat u v w)) →
        18 ≤ s)).card := by
  extract_lets G
  have hp5 : 5 ≤ Secp256k1.p := by decide
  have hn3 : 3 < Secp256k1.n := by decide
  have hord : addOrderOf G = Secp256k1.n := StructuredScissorBridgeFloor.secp256k1_addOrderOf_G
  have hdisc : 4 * (0 : ZMod Secp256k1.p) ^ 3 + 27 * (7 : ZMod Secp256k1.p) ^ 2 ≠ 0 := by
    have hmod : (27 * 7 ^ 2) % Secp256k1.p ≠ 0 := by decide
    intro h0
    have hnat : ((27 * 7 ^ 2 : ℕ) : ZMod Secp256k1.p) = 0 := by push_cast; linear_combination h0
    exact hmod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hnat))
  have hVol : 2 ^ 88 * 2 ^ 83 * 2 ^ 84 ≤ Secp256k1.p := by
    have h1 : 2 ^ 88 * 2 ^ 83 * 2 ^ 84 = 2 ^ 128 * 2 ^ 127 := by rw [← pow_add, ← pow_add, ← pow_add]
    rw [h1]; decide
  have hp_le : Secp256k1.p ≤ 2 ^ 256 := by
    have h1 : Secp256k1.p ≤ 2 ^ 128 * 2 ^ 128 := by decide
    rw [show (256 : ℕ) = 128 + 128 by decide, pow_add]; exact h1
  have hn10001 : 10001 ≤ Secp256k1.n := by decide
  have hn_le : Secp256k1.n ≤ 2 ^ 256 := by
    have h1 : Secp256k1.n ≤ 2 ^ 128 * 2 ^ 128 := by decide
    rw [show (256 : ℕ) = 128 + 128 by decide, pow_add]; exact h1
  have hnk : 2 ^ (34 + 12) ≤ Secp256k1.n := by decide
  have hwin : (1 : ℝ) + (Secp256k1.p : ℝ) + (2 + 3 * Real.log (Secp256k1.p : ℝ)) * Real.sqrt (Secp256k1.p : ℝ) <
      2 * (Secp256k1.n : ℝ) := by
    have hp_leR : (Secp256k1.p : ℝ) ≤ (2 : ℝ) ^ (256 : ℕ) := by exact_mod_cast hp_le
    have hlogp : Real.log (Secp256k1.p : ℝ) ≤ 178 := by
      have := (Real.log_le_log (by positivity) hp_leR).trans (log_two_pow_le' 256); linarith
    have hsqrtp : Real.sqrt (Secp256k1.p : ℝ) ≤ (2 : ℝ) ^ (128 : ℕ) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul]; exact hp_leR
    have hn_lo : 3 * (2 ^ 128 * 2 ^ 126) < Secp256k1.n := by decide
    have hn_loR : (3 : ℝ) * (2 : ℝ) ^ (254 : ℕ) < (Secp256k1.n : ℝ) := by
      have : 3 * 2 ^ 254 < Secp256k1.n := by
        rw [show (254 : ℕ) = 128 + 126 by decide, pow_add]; exact hn_lo
      exact_mod_cast this
    have h2 : (2 + 3 * Real.log (Secp256k1.p : ℝ)) * Real.sqrt (Secp256k1.p : ℝ) ≤ 536 * (2 : ℝ) ^ (128 : ℕ) :=
      mul_le_mul (by linarith only [hlogp]) hsqrtp (Real.sqrt_nonneg _) (by norm_num)
    have hsmall : (1 : ℝ) + 536 * (2 : ℝ) ^ (128 : ℕ) < (2 : ℝ) ^ (255 : ℕ) := by
      have h1 : (537 : ℝ) * (2 : ℝ) ^ (128 : ℕ) < (2 : ℝ) ^ (255 : ℕ) := by
        rw [show (255 : ℕ) = 127 + 128 by decide, pow_add]
        have hlt : (537 : ℝ) < (2 : ℝ) ^ (127 : ℕ) :=
          calc (537 : ℝ) < (2 : ℝ) ^ (10 : ℕ) := by norm_num
            _ ≤ (2 : ℝ) ^ (127 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
        exact mul_lt_mul_of_pos_right hlt (by positivity)
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (128 : ℕ) := one_le_pow₀ (by norm_num)
      calc (1 : ℝ) + 536 * (2 : ℝ) ^ (128 : ℕ)
          ≤ (2 : ℝ) ^ (128 : ℕ) + 536 * (2 : ℝ) ^ (128 : ℕ) := add_le_add h1le le_rfl
        _ = 537 * (2 : ℝ) ^ (128 : ℕ) := by ring
        _ < (2 : ℝ) ^ (255 : ℕ) := h1
    have h6 : 2 * ((3 : ℝ) * (2 : ℝ) ^ (254 : ℕ)) = (2 : ℝ) ^ (256 : ℕ) + (2 : ℝ) ^ (255 : ℕ) := by
      rw [show (256 : ℕ) = 2 + 254 by decide, show (255 : ℕ) = 1 + 254 by decide, pow_add, pow_add]
      generalize (2 : ℝ) ^ (254 : ℕ) = P; ring
    calc (1 : ℝ) + (Secp256k1.p : ℝ) + (2 + 3 * Real.log (Secp256k1.p : ℝ)) * Real.sqrt (Secp256k1.p : ℝ)
        = (Secp256k1.p : ℝ) + ((1 : ℝ) + (2 + 3 * Real.log (Secp256k1.p : ℝ)) * Real.sqrt (Secp256k1.p : ℝ)) := by ring
      _ < (2 : ℝ) ^ (256 : ℕ) + (2 : ℝ) ^ (255 : ℕ) :=
          add_lt_add_of_le_of_lt hp_leR ((add_le_add le_rfl h2).trans_lt hsmall)
      _ = 2 * ((3 : ℝ) * (2 : ℝ) ^ (254 : ℕ)) := h6.symm
      _ < 2 * (Secp256k1.n : ℝ) := by linarith only [hn_loR]
  have hbase := sw_concrete_u3_floors_of_rationals (N := 256) (b1 := 88) (b2 := 83) (b3 := 84)
    (k := 34) (q := 10) (r := 8) (c_bp := 728 / 1000) (d_rem := 474 / 1000)
    (L1_hi := 1701 / 100) (M_hi := 143 / 10)
    hp5 hdisc hn3 hord (by decide) (by decide) hVol hp_le hn10001 hn_le hwin
    (by decide) (by decide) (by decide) (by decide) (by decide) hnk
    (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine hbase.trans (Finset.card_le_card fun α hα => ?_)
  rw [Finset.mem_filter] at hα ⊢
  rcases hα with ⟨hmem, hbox, _, hnof, hptf, _, _, hpoly, hsym⟩
  have hBeq : (2 * ((143 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (10 : ℕ) = (28.602 : ℝ) / (2 : ℝ) ^ (10 : ℕ) := by
    norm_num
  have hB_pos : (0 : ℝ) < (2 * ((143 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (10 : ℕ) := by positivity
  refine ⟨hmem, hbox.trans_eq hBeq, ?_, ?_, ?_, ?_⟩
  · intro c P hP
    have hc := hnof P hP
    by_contra hlt
    have hle4 : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (4 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnum : (2 : ℝ) ^ (4 : ℕ) * ((2 * ((143 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (10 : ℕ)) < 4999 / 10000 := by
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hle4 hB_pos.le
    linarith only [hc, hmul, hnum]
  · intro W g hgW hg
    have hw := hptf g hgW hg
    by_contra hle
    have hW_le : (4 * (W : ℝ) + 1) ≤ (2 : ℝ) ^ (36 : ℕ) := by
      have : 4 * W + 1 ≤ 2 ^ 36 := by
        have h33 : W ≤ 2 ^ 33 := by omega
        calc 4 * W + 1 ≤ 4 * 2 ^ 33 + 1 := by omega
          _ ≤ 2 ^ 36 := by decide
      exact_mod_cast this
    have hlogW : Real.log (4 * (W : ℝ) + 1) ≤ 36 * 0.6932 :=
      (Real.log_le_log (by positivity) hW_le).trans (log_two_pow_le' 36)
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have h41 : (1 : ℝ) ≤ 4 * (W : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) W]
    have hlog_nn : 0 ≤ Real.log (4 * (W : ℝ) + 1) := Real.log_nonneg h41
    have hcoeff : (2 / Real.pi) * Real.log (4 * (W : ℝ) + 1) + 3 / 2 ≤ 17.4 := by
      have hdiv : 2 / Real.pi ≤ 2 / (3.1415 : ℝ) :=
        div_le_div_of_nonneg_left zero_le_two (by norm_num) hpi_lo.le
      have hmul := mul_le_mul hdiv hlogW hlog_nn (by norm_num)
      linarith only [hmul]
    have hnum : (17.4 : ℝ) * ((2 * ((143 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (10 : ℕ)) < 4999 / 10000 := by
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hcoeff hB_pos.le
    linarith only [hw, hmul, hnum]
  · intro s C hC
    have hs := hsym C hC
    by_contra hle
    have hs_le : (s : ℝ) + 1 ≤ 298 := by exact_mod_cast (by omega : s + 1 ≤ 298)
    have hsq : Real.sqrt ((s : ℝ) + 1) ≤ 17.3 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [Real.sq_sqrt (by positivity)]; linarith only [hs_le]
    have hnum : (17.3 : ℝ) * ((2 * ((143 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (10 : ℕ)) < 4999 / 10000 := by
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hsq hB_pos.le
    linarith only [hs, hmul, hnum]
  · intro s C hC
    have hs := hpoly C hC
    by_contra hlt
    have hs_le : (s : ℝ) ≤ 17 := by exact_mod_cast (by omega : s ≤ 17)
    have hK_ge : (1000000 : ℝ) ≤ (2 : ℝ) ^ (83 / 2) := by
      calc (1000000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (83 / 2) := pow_le_pow_right₀ (by norm_num) (by decide)
    have hdc_le : ((2 * ((143 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (10 : ℕ)) / (2 : ℝ) ^ (83 / 2) ≤
        ((2 * ((143 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (10 : ℕ)) / 1000000 :=
      div_le_div_of_nonneg_left hB_pos.le (by norm_num) hK_ge
    have hnum : (17 : ℝ) * ((2 * ((143 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (10 : ℕ)) +
        18 * (((2 * ((143 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (10 : ℕ)) / 1000000) < 4999 / 10000 := by
      norm_num
    have h1 := mul_le_mul_of_nonneg_right hs_le hB_pos.le
    have h2 := mul_le_mul (show (s : ℝ) + 1 ≤ 18 by linarith only [hs_le]) hdc_le (by positivity) (by norm_num)
    linarith only [hs, h1, h2, hnum]

open Classical in
/-- **Headline 5.2 — All Five 384-bit `secp384k1` Candidates Concrete `U³` / `MAJ ∘ PTF₂^{384²}` / NOF / `SYM ∘ AND₂` / `MAJ ∘ Poly₂` Floors:**
For EVERY `c ∈ allSecp384k1Candidates` (`callebtc384k1`, `roasbeefMain384k1`, `roasbeefSmallC384k1`,
`roasbeefTwistOptB11`, `roasbeefLeanCert384k1`), for at least `(c.n - 1) / 2` generators `G' = α⁻¹ • G`,
under the `(131, 126, 126)` 3-way split:
1. `box3Norm ≤ 33.402 / 2^15` (`R_50 > 480`),
2. 3-party NOF: **`9 ≤ comm`**,
3. Single `IntPTF2 384`: **`2 ^ 1054 < W`**,
4. `MajOfIntPTF2 384 s (384 ^ 2)`: **`47 < s`** (`MAJ_s ∘ PTF₂^{384²}`),
5. `SymOfAnd2 384 s`: **`218782 < s`**,
6. `MajOfPoly2 384 s`: **`468 < s`**! -/
theorem all_five_secp384k1_u3_ptf2_concrete_floors
    (c : J0CurveParams) (hc : c ∈ allSecp384k1Candidates)
    [Fact c.p.Prime] [Fact c.n.Prime]
    (G : (swAffCurve c.p 0 (c.b : ZMod c.p)).Point) (hord : addOrderOf G = c.n) :
    (c.n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod c.n)).filter fun α =>
      box3Norm (swLsb3Tensor (n := c.n) G (2 ^ 131) (2 ^ 126) (2 ^ 126) α) ≤
        (33.402 : ℝ) / (2 : ℝ) ^ (15 : ℕ) ∧
      (∀ {comm : ℕ} (P : NOF3Protocol (2 ^ 131) (2 ^ 126) (2 ^ 126) comm),
        (∀ u v w, swValid3Pred G c.n (split3Nat u v w) →
          P.eval u v w = swLsbAtGen (n := c.n) G α (split3Nat u v w)) →
        9 ≤ comm) ∧
      (∀ {W : ℕ} (g : IntPTF2 384), g.weightSum ≤ W →
        (∀ u v w, swValid3Pred G c.n (split3Nat u v w) →
          g.eval (split3Bits 131 126 126 384 u v w) = swLsbAtGen (n := c.n) G α (split3Nat u v w)) →
        2 ^ 1054 < W) ∧
      (∀ {s : ℕ} (C : MajOfIntPTF2 384 s (384 ^ 2)),
        (∀ u v w, swValid3Pred G c.n (split3Nat u v w) →
          C.eval (split3Bits 131 126 126 384 u v w) = swLsbAtGen (n := c.n) G α (split3Nat u v w)) →
        47 < s) ∧
      (∀ {s : ℕ} (C : SymOfAnd2 384 s),
        (∀ u v w, swValid3Pred G c.n (split3Nat u v w) →
          C.eval (split3Bits 131 126 126 384 u v w) = swLsbAtGen (n := c.n) G α (split3Nat u v w)) →
        218782 < s) ∧
      (∀ {s : ℕ} (C : MajOfPoly2 384 s),
        (∀ u v w, swValid3Pred G c.n (split3Nat u v w) →
          C.eval (split3Bits 131 126 126 384 u v w) = swLsbAtGen (n := c.n) G α (split3Nat u v w)) →
        468 < s)).card := by
  have hraw : 5 ≤ c.p ∧ 3 < c.n ∧ 10001 ≤ c.n ∧
      c.p ≤ 2 ^ 192 * 2 ^ 192 ∧ c.n ≤ 2 ^ 192 * 2 ^ 192 ∧
      2 ^ 192 * 2 ^ 191 ≤ c.p ∧ 3 * (2 ^ 192 * 2 ^ 190) < c.n ∧
      2 ^ 67 ≤ c.n ∧ (27 * c.b ^ 2) % c.p ≠ 0 := by
    unfold allSecp384k1Candidates at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hraw with ⟨hp5, hn3, hn10001, hp_le0, hn_le0, hp_ge0, hn_lo0, hnk, hdisc_mod⟩
  have hp_le : c.p ≤ 2 ^ 384 := by rw [show (384 : ℕ) = 192 + 192 by decide, pow_add]; exact hp_le0
  have hn_le : c.n ≤ 2 ^ 384 := by rw [show (384 : ℕ) = 192 + 192 by decide, pow_add]; exact hn_le0
  have hVol : 2 ^ 131 * 2 ^ 126 * 2 ^ 126 ≤ c.p := by
    have h1 : 2 ^ 131 * 2 ^ 126 * 2 ^ 126 = 2 ^ 192 * 2 ^ 191 := by rw [← pow_add, ← pow_add, ← pow_add]
    rw [h1]; exact hp_ge0
  have hdisc : 4 * (0 : ZMod c.p) ^ 3 + 27 * (c.b : ZMod c.p) ^ 2 ≠ 0 := by
    intro h0
    have hnat : ((27 * c.b ^ 2 : ℕ) : ZMod c.p) = 0 := by push_cast; linear_combination h0
    exact hdisc_mod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hnat))
  have hwin : (1 : ℝ) + (c.p : ℝ) + (2 + 3 * Real.log (c.p : ℝ)) * Real.sqrt (c.p : ℝ) < 2 * (c.n : ℝ) := by
    have hp_leR : (c.p : ℝ) ≤ (2 : ℝ) ^ (384 : ℕ) := by exact_mod_cast hp_le
    have hlogp : Real.log (c.p : ℝ) ≤ 267 := by
      have := (Real.log_le_log (by positivity) hp_leR).trans (log_two_pow_le' 384); linarith
    have hsqrtp : Real.sqrt (c.p : ℝ) ≤ (2 : ℝ) ^ (192 : ℕ) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul]; exact hp_leR
    have hn_loR : (3 : ℝ) * (2 : ℝ) ^ (382 : ℕ) < (c.n : ℝ) := by
      have : 3 * 2 ^ 382 < c.n := by rw [show (382 : ℕ) = 192 + 190 by decide, pow_add]; exact hn_lo0
      exact_mod_cast this
    have h2 : (2 + 3 * Real.log (c.p : ℝ)) * Real.sqrt (c.p : ℝ) ≤ 803 * (2 : ℝ) ^ (192 : ℕ) :=
      mul_le_mul (by linarith only [hlogp]) hsqrtp (Real.sqrt_nonneg _) (by norm_num)
    have hsmall : (1 : ℝ) + 803 * (2 : ℝ) ^ (192 : ℕ) < (2 : ℝ) ^ (383 : ℕ) := by
      have h1 : (804 : ℝ) * (2 : ℝ) ^ (192 : ℕ) < (2 : ℝ) ^ (383 : ℕ) := by
        rw [show (383 : ℕ) = 191 + 192 by decide, pow_add]
        have hlt : (804 : ℝ) < (2 : ℝ) ^ (191 : ℕ) :=
          calc (804 : ℝ) < (2 : ℝ) ^ (10 : ℕ) := by norm_num
            _ ≤ (2 : ℝ) ^ (191 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
        exact mul_lt_mul_of_pos_right hlt (by positivity)
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (192 : ℕ) := one_le_pow₀ (by norm_num)
      calc (1 : ℝ) + 803 * (2 : ℝ) ^ (192 : ℕ)
          ≤ (2 : ℝ) ^ (192 : ℕ) + 803 * (2 : ℝ) ^ (192 : ℕ) := add_le_add h1le le_rfl
        _ = 804 * (2 : ℝ) ^ (192 : ℕ) := by ring
        _ < (2 : ℝ) ^ (383 : ℕ) := h1
    have h6 : 2 * ((3 : ℝ) * (2 : ℝ) ^ (382 : ℕ)) = (2 : ℝ) ^ (384 : ℕ) + (2 : ℝ) ^ (383 : ℕ) := by
      rw [show (384 : ℕ) = 2 + 382 by decide, show (383 : ℕ) = 1 + 382 by decide, pow_add, pow_add]
      generalize (2 : ℝ) ^ (382 : ℕ) = P; ring
    calc (1 : ℝ) + (c.p : ℝ) + (2 + 3 * Real.log (c.p : ℝ)) * Real.sqrt (c.p : ℝ)
        = (c.p : ℝ) + ((1 : ℝ) + (2 + 3 * Real.log (c.p : ℝ)) * Real.sqrt (c.p : ℝ)) := by ring
      _ < (2 : ℝ) ^ (384 : ℕ) + (2 : ℝ) ^ (383 : ℕ) :=
          add_lt_add_of_le_of_lt hp_leR ((add_le_add le_rfl h2).trans_lt hsmall)
      _ = 2 * ((3 : ℝ) * (2 : ℝ) ^ (382 : ℕ)) := h6.symm
      _ < 2 * (c.n : ℝ) := by linarith only [hn_loR]
  have hbase := sw_concrete_u3_floors_of_rationals (N := 384) (b1 := 131) (b2 := 126) (b3 := 126)
    (k := 55) (q := 15) (r := 13) (c_bp := 574 / 1000) (d_rem := 398 / 1000)
    (L1_hi := 2628 / 100) (M_hi := 167 / 10)
    hp5 hdisc hn3 hord (by decide) (by decide) hVol hp_le hn10001 hn_le hwin
    (by decide) (by decide) (by decide) (by decide) (by decide) hnk
    (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine hbase.trans (Finset.card_le_card fun α hα => ?_)
  rw [Finset.mem_filter] at hα ⊢
  rcases hα with ⟨hmem, hbox, _, hnof, hptf, hmaj_ptf, _, hpoly, hsym⟩
  have hBeq : (2 * ((167 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (15 : ℕ) = (33.402 : ℝ) / (2 : ℝ) ^ (15 : ℕ) := by
    norm_num
  have hB_pos : (0 : ℝ) < (2 * ((167 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (15 : ℕ) := by positivity
  have hK_ge : (1000000000 : ℝ) ≤ (2 : ℝ) ^ (126 / 2) := by
    calc (1000000000 : ℝ) ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (126 / 2) := pow_le_pow_right₀ (by norm_num) (by decide)
  have hdc_le : ((2 * ((167 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (15 : ℕ)) / (2 : ℝ) ^ (126 / 2) ≤
      ((2 * ((167 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (15 : ℕ)) / 1000000000 :=
    div_le_div_of_nonneg_left hB_pos.le (by norm_num) hK_ge
  refine ⟨hmem, hbox.trans_eq hBeq, ?_, ?_, ?_, ?_, ?_⟩
  · intro comm P hP
    have hc := hnof P hP
    by_contra hlt
    have hle8 : (2 : ℝ) ^ comm ≤ (2 : ℝ) ^ (8 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnum : (2 : ℝ) ^ (8 : ℕ) * ((2 * ((167 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (15 : ℕ)) < 4999 / 10000 := by
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hle8 hB_pos.le
    linarith only [hc, hmul, hnum]
  · intro W g hgW hg
    have hw := hptf g hgW hg
    by_contra hle
    have hW_le : (4 * (W : ℝ) + 1) ≤ (2 : ℝ) ^ (1057 : ℕ) := by
      have : 4 * W + 1 ≤ 2 ^ 1057 := by
        have h1054 : W ≤ 2 ^ 1054 := by omega
        calc 4 * W + 1 ≤ 4 * 2 ^ 1054 + 1 := by omega
          _ ≤ 2 ^ 1054 * 4 + 2 ^ 1054 := by omega
          _ ≤ 2 ^ 1054 * 8 := by omega
          _ = 2 ^ 1057 := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
      exact_mod_cast this
    have hlogW : Real.log (4 * (W : ℝ) + 1) ≤ 1057 * 0.6932 :=
      (Real.log_le_log (by positivity) hW_le).trans (log_two_pow_le' 1057)
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have h41 : (1 : ℝ) ≤ 4 * (W : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) W]
    have hlog_nn : 0 ≤ Real.log (4 * (W : ℝ) + 1) := Real.log_nonneg h41
    have hcoeff : (2 / Real.pi) * Real.log (4 * (W : ℝ) + 1) + 3 / 2 ≤ 468 := by
      have hdiv : 2 / Real.pi ≤ 2 / (3.1415 : ℝ) :=
        div_le_div_of_nonneg_left zero_le_two (by norm_num) hpi_lo.le
      have hmul := mul_le_mul hdiv hlogW hlog_nn (by norm_num)
      linarith only [hmul]
    have hnum : (468 : ℝ) * ((2 * ((167 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (15 : ℕ)) < 4999 / 10000 := by
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hcoeff hB_pos.le
    linarith only [hw, hmul, hnum]
  · intro s C hC
    have hs := hmaj_ptf C hC
    by_contra hle
    have hs_le : (s : ℝ) ≤ 47 := by exact_mod_cast (by omega : s ≤ 47)
    have hlog384 : Real.log (4 * ((384 ^ 2 : ℕ) : ℝ) + 1) ≤ 13.31 := by
      have hle2 : 4 * ((384 ^ 2 : ℕ) : ℝ) + 1 ≤ (113 / 100 : ℝ) * (2 : ℝ) ^ (19 : ℕ) := by norm_num
      have h1 := Real.log_le_log (by positivity) hle2
      rw [Real.log_mul (by norm_num) (by positivity)] at h1
      have h113 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 113 / 100)
      have h219 := log_two_pow_le' 19
      linarith only [h1, h113, h219]
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hlog_nn : 0 ≤ Real.log (4 * ((384 ^ 2 : ℕ) : ℝ) + 1) :=
      Real.log_nonneg (by norm_num)
    have hC384 : (2 / Real.pi) * Real.log (4 * ((384 ^ 2 : ℕ) : ℝ) + 1) + 3 / 2 ≤ 9.98 := by
      have hdiv : 2 / Real.pi ≤ 2 / (3.1415 : ℝ) :=
        div_le_div_of_nonneg_left zero_le_two (by norm_num) hpi_lo.le
      have hmul := mul_le_mul hdiv hlog384 hlog_nn (by norm_num)
      linarith only [hmul]
    have hnum : (47 : ℝ) * (9.98 : ℝ) * ((2 * ((167 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (15 : ℕ)) +
        48 * (((2 * ((167 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (15 : ℕ)) / 1000000000) < 4999 / 10000 := by
      norm_num
    have hterm1 : (s : ℝ) * ((2 / Real.pi) * Real.log (4 * ((384 ^ 2 : ℕ) : ℝ) + 1) + 3 / 2) *
        ((2 * ((167 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (15 : ℕ)) ≤
        47 * 9.98 * ((2 * ((167 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (15 : ℕ)) := by
      refine mul_le_mul_of_nonneg_right ?_ hB_pos.le
      exact mul_le_mul hs_le hC384 (by positivity) (by norm_num)
    have hterm2 := mul_le_mul (show (s : ℝ) + 1 ≤ 48 by linarith only [hs_le]) hdc_le (by positivity) (by norm_num)
    linarith only [hs, hterm1, hterm2, hnum]
  · intro s C hC
    have hs := hsym C hC
    by_contra hle
    have hs_le : (s : ℝ) + 1 ≤ 218783 := by exact_mod_cast (by omega : s + 1 ≤ 218783)
    have hsq : Real.sqrt ((s : ℝ) + 1) ≤ 468 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [Real.sq_sqrt (by positivity)]; linarith only [hs_le]
    have hnum : (468 : ℝ) * ((2 * ((167 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (15 : ℕ)) < 4999 / 10000 := by
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hsq hB_pos.le
    linarith only [hs, hmul, hnum]
  · intro s C hC
    have hs := hpoly C hC
    by_contra hle
    have hs_le : (s : ℝ) ≤ 468 := by exact_mod_cast (by omega : s ≤ 468)
    have hnum : (468 : ℝ) * ((2 * ((167 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (15 : ℕ)) +
        469 * (((2 * ((167 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (15 : ℕ)) / 1000000000) < 4999 / 10000 := by
      norm_num
    have h1 := mul_le_mul_of_nonneg_right hs_le hB_pos.le
    have h2 := mul_le_mul (show (s : ℝ) + 1 ≤ 469 by linarith only [hs_le]) hdc_le (by positivity) (by norm_num)
    linarith only [hs, h1, h2, hnum]

open Classical in
/-- **Headline 5.3 — NIST `P-521` (`secp521r1`, `y² = x³ - 3x + b`) Concrete `U³` / `MAJ ∘ PTF₂^{521²}` / NOF / `SYM ∘ AND₂` / `MAJ ∘ Poly₂` Floors:**
For at least `(P521.n - 1) / 2` (`≥ 50%`) of ALL generators `G' = α⁻¹ • P521.G`, under `(176, 172, 172)`:
1. `box3Norm ≤ 55.402 / 2^21` (`R_50 > 18500`),
2. 3-party NOF: **`15 ≤ comm`**,
3. Single `IntPTF2 521`: **`2 ^ 40000 < W`**,
4. `MajOfIntPTF2 521 s (521 ^ 2)`: **`1800 < s`**,
5. `SymOfAnd2 521 s`: **`300000000 < s`**,
6. `MajOfPoly2 521 s`: **`18000 < s`**! -/
theorem p521_u3_ptf2_concrete_floors
    [Fact P521.p.Prime] [Fact P521.n.Prime] (hord : addOrderOf P521.G = P521.n) :
    (P521.n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod P521.n)).filter fun α =>
      box3Norm (swLsb3Tensor (n := P521.n) P521.G (2 ^ 176) (2 ^ 172) (2 ^ 172) α) ≤
        (55.402 : ℝ) / (2 : ℝ) ^ (21 : ℕ) ∧
      (∀ {comm : ℕ} (P : NOF3Protocol (2 ^ 176) (2 ^ 172) (2 ^ 172) comm),
        (∀ u v w, swValid3Pred P521.G P521.n (split3Nat u v w) →
          P.eval u v w = swLsbAtGen (n := P521.n) P521.G α (split3Nat u v w)) →
        15 ≤ comm) ∧
      (∀ {W : ℕ} (g : IntPTF2 521), g.weightSum ≤ W →
        (∀ u v w, swValid3Pred P521.G P521.n (split3Nat u v w) →
          g.eval (split3Bits 176 172 172 521 u v w) = swLsbAtGen (n := P521.n) P521.G α (split3Nat u v w)) →
        2 ^ 40000 < W) ∧
      (∀ {s : ℕ} (C : MajOfIntPTF2 521 s (521 ^ 2)),
        (∀ u v w, swValid3Pred P521.G P521.n (split3Nat u v w) →
          C.eval (split3Bits 176 172 172 521 u v w) = swLsbAtGen (n := P521.n) P521.G α (split3Nat u v w)) →
        1800 < s) ∧
      (∀ {s : ℕ} (C : SymOfAnd2 521 s),
        (∀ u v w, swValid3Pred P521.G P521.n (split3Nat u v w) →
          C.eval (split3Bits 176 172 172 521 u v w) = swLsbAtGen (n := P521.n) P521.G α (split3Nat u v w)) →
        300000000 < s) ∧
      (∀ {s : ℕ} (C : MajOfPoly2 521 s),
        (∀ u v w, swValid3Pred P521.G P521.n (split3Nat u v w) →
          C.eval (split3Bits 176 172 172 521 u v w) = swLsbAtGen (n := P521.n) P521.G α (split3Nat u v w)) →
        18000 < s)).card := by
  have hp5 : 5 ≤ P521.p := P521.p_ge_five
  have hn3 : 3 < P521.n := P521.n_gt_three
  have hdisc := P521.disc_ne_zero
  have hp_le : P521.p ≤ 2 ^ 521 := le_of_lt P521.p_lt_2pow521
  have hn_le : P521.n ≤ 2 ^ 521 := le_of_lt (lt_trans P521.n_lt_p P521.p_lt_2pow521)
  have hVol : 2 ^ 176 * 2 ^ 172 * 2 ^ 172 ≤ P521.p := by
    have h1 : 2 ^ 176 * 2 ^ 172 * 2 ^ 172 = 2 ^ 520 := by rw [← pow_add, ← pow_add]
    rw [h1]; exact le_of_lt P521.pow520_lt_p
  have hn10001 : 10001 ≤ P521.n :=
    le_trans (le_trans (by decide : 10001 ≤ 2 ^ 14) (Nat.pow_le_pow_right (by decide) (by decide)))
      (le_of_lt P521.n_gt_2pow520)
  have hnk : 2 ^ (78 + 12) ≤ P521.n :=
    le_trans (Nat.pow_le_pow_right (by decide) (by decide)) (le_of_lt P521.n_gt_2pow520)
  have hwin : (1 : ℝ) + (P521.p : ℝ) + (2 + 3 * Real.log (P521.p : ℝ)) * Real.sqrt (P521.p : ℝ) <
      2 * (P521.n : ℝ) := by
    have hp_leR : (P521.p : ℝ) ≤ (2 : ℝ) ^ (521 : ℕ) := by exact_mod_cast hp_le
    have hlogp : Real.log (P521.p : ℝ) ≤ 362 := by
      have := (Real.log_le_log (by positivity) hp_leR).trans (log_two_pow_le' 521); linarith
    have hsqrtp : Real.sqrt (P521.p : ℝ) ≤ (2 : ℝ) ^ (261 : ℕ) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul]
      exact hp_leR.trans (pow_le_pow_right₀ (by norm_num) (by decide))
    have hn_lo : 3 * (2 ^ 256 * 2 ^ 256 * 2 ^ 7) < P521.n := by decide
    have hn_loR : (3 : ℝ) * (2 : ℝ) ^ (519 : ℕ) < (P521.n : ℝ) := by
      have : 3 * 2 ^ 519 < P521.n := by
        rw [show (519 : ℕ) = 256 + 256 + 7 by decide, pow_add, pow_add]; exact hn_lo
      exact_mod_cast this
    have h2 : (2 + 3 * Real.log (P521.p : ℝ)) * Real.sqrt (P521.p : ℝ) ≤ 1088 * (2 : ℝ) ^ (261 : ℕ) :=
      mul_le_mul (by linarith only [hlogp]) hsqrtp (Real.sqrt_nonneg _) (by norm_num)
    have hsmall : (1 : ℝ) + 1088 * (2 : ℝ) ^ (261 : ℕ) < (2 : ℝ) ^ (520 : ℕ) := by
      have h1 : (1089 : ℝ) * (2 : ℝ) ^ (261 : ℕ) < (2 : ℝ) ^ (520 : ℕ) := by
        rw [show (520 : ℕ) = 259 + 261 by decide, pow_add]
        have hlt : (1089 : ℝ) < (2 : ℝ) ^ (259 : ℕ) :=
          calc (1089 : ℝ) < (2 : ℝ) ^ (11 : ℕ) := by norm_num
            _ ≤ (2 : ℝ) ^ (259 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
        exact mul_lt_mul_of_pos_right hlt (by positivity)
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (261 : ℕ) := one_le_pow₀ (by norm_num)
      calc (1 : ℝ) + 1088 * (2 : ℝ) ^ (261 : ℕ)
          ≤ (2 : ℝ) ^ (261 : ℕ) + 1088 * (2 : ℝ) ^ (261 : ℕ) := add_le_add h1le le_rfl
        _ = 1089 * (2 : ℝ) ^ (261 : ℕ) := by ring
        _ < (2 : ℝ) ^ (520 : ℕ) := h1
    have h6 : 2 * ((3 : ℝ) * (2 : ℝ) ^ (519 : ℕ)) = (2 : ℝ) ^ (521 : ℕ) + (2 : ℝ) ^ (520 : ℕ) := by
      rw [show (521 : ℕ) = 2 + 519 by decide, show (520 : ℕ) = 1 + 519 by decide, pow_add, pow_add]
      generalize (2 : ℝ) ^ (519 : ℕ) = P; ring
    calc (1 : ℝ) + (P521.p : ℝ) + (2 + 3 * Real.log (P521.p : ℝ)) * Real.sqrt (P521.p : ℝ)
        = (P521.p : ℝ) + ((1 : ℝ) + (2 + 3 * Real.log (P521.p : ℝ)) * Real.sqrt (P521.p : ℝ)) := by ring
      _ < (2 : ℝ) ^ (521 : ℕ) + (2 : ℝ) ^ (520 : ℕ) :=
          add_lt_add_of_le_of_lt hp_leR ((add_le_add le_rfl h2).trans_lt hsmall)
      _ = 2 * ((3 : ℝ) * (2 : ℝ) ^ (519 : ℕ)) := h6.symm
      _ < 2 * (P521.n : ℝ) := by linarith only [hn_loR]
  have hbase := sw_concrete_u3_floors_of_rationals (N := 521) (b1 := 176) (b2 := 172) (b3 := 172)
    (k := 78) (q := 21) (r := 19) (c_bp := 708 / 1000) (d_rem := 474 / 1000)
    (L1_hi := 3643 / 100) (M_hi := 277 / 10)
    hp5 hdisc hn3 hord (by decide) (by decide) hVol hp_le hn10001 hn_le hwin
    (by decide) (by decide) (by decide) (by decide) (by decide) hnk
    (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine hbase.trans (Finset.card_le_card fun α hα => ?_)
  rw [Finset.mem_filter] at hα ⊢
  rcases hα with ⟨hmem, hbox, _, hnof, hptf, hmaj_ptf, _, hpoly, hsym⟩
  have hBeq : (2 * ((277 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (21 : ℕ) = (55.402 : ℝ) / (2 : ℝ) ^ (21 : ℕ) := by
    norm_num
  have hB_pos : (0 : ℝ) < (2 * ((277 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (21 : ℕ) := by positivity
  have hK_ge : (1000000000000 : ℝ) ≤ (2 : ℝ) ^ (172 / 2) := by
    calc (1000000000000 : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (172 / 2) := pow_le_pow_right₀ (by norm_num) (by decide)
  have hdc_le : ((2 * ((277 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (21 : ℕ)) / (2 : ℝ) ^ (172 / 2) ≤
      ((2 * ((277 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (21 : ℕ)) / 1000000000000 :=
    div_le_div_of_nonneg_left hB_pos.le (by norm_num) hK_ge
  refine ⟨hmem, hbox.trans_eq hBeq, ?_, ?_, ?_, ?_, ?_⟩
  · intro comm P hP
    have hc := hnof P hP
    by_contra hlt
    have hle14 : (2 : ℝ) ^ comm ≤ (2 : ℝ) ^ (14 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnum : (2 : ℝ) ^ (14 : ℕ) * ((2 * ((277 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (21 : ℕ)) < 4999 / 10000 := by
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hle14 hB_pos.le
    linarith only [hc, hmul, hnum]
  · intro W g hgW hg
    have hw := hptf g hgW hg
    by_contra hle
    have hW_le : (4 * (W : ℝ) + 1) ≤ (2 : ℝ) ^ (40003 : ℕ) := by
      have : 4 * W + 1 ≤ 2 ^ 40003 := by
        have h40k : W ≤ 2 ^ 40000 := by omega
        calc 4 * W + 1 ≤ 4 * 2 ^ 40000 + 1 := by omega
          _ ≤ 2 ^ 40000 * 4 + 2 ^ 40000 := by omega
          _ ≤ 2 ^ 40000 * 8 := by omega
          _ = 2 ^ 40003 := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
      exact_mod_cast this
    have hlogW : Real.log (4 * (W : ℝ) + 1) ≤ 40003 * 0.6932 :=
      (Real.log_le_log (by positivity) hW_le).trans (log_two_pow_le' 40003)
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have h41 : (1 : ℝ) ≤ 4 * (W : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) W]
    have hlog_nn : 0 ≤ Real.log (4 * (W : ℝ) + 1) := Real.log_nonneg h41
    have hcoeff : (2 / Real.pi) * Real.log (4 * (W : ℝ) + 1) + 3 / 2 ≤ 17660 := by
      have hdiv : 2 / Real.pi ≤ 2 / (3.1415 : ℝ) :=
        div_le_div_of_nonneg_left zero_le_two (by norm_num) hpi_lo.le
      have hmul := mul_le_mul hdiv hlogW hlog_nn (by norm_num)
      linarith only [hmul]
    have hnum : (17660 : ℝ) * ((2 * ((277 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (21 : ℕ)) < 4999 / 10000 := by
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hcoeff hB_pos.le
    linarith only [hw, hmul, hnum]
  · intro s C hC
    have hs := hmaj_ptf C hC
    by_contra hle
    have hs_le : (s : ℝ) ≤ 1800 := by exact_mod_cast (by omega : s ≤ 1800)
    have hlog521 : Real.log (4 * ((521 ^ 2 : ℕ) : ℝ) + 1) ≤ 13.91 := by
      have hle2 : 4 * ((521 ^ 2 : ℕ) : ℝ) + 1 ≤ (104 / 100 : ℝ) * (2 : ℝ) ^ (20 : ℕ) := by norm_num
      have h1 := Real.log_le_log (by positivity) hle2
      rw [Real.log_mul (by norm_num) (by positivity)] at h1
      have h104 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 104 / 100)
      have h220 := log_two_pow_le' 20
      linarith only [h1, h104, h220]
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hlog_nn : 0 ≤ Real.log (4 * ((521 ^ 2 : ℕ) : ℝ) + 1) := Real.log_nonneg (by norm_num)
    have hC521 : (2 / Real.pi) * Real.log (4 * ((521 ^ 2 : ℕ) : ℝ) + 1) + 3 / 2 ≤ 10.36 := by
      have hdiv : 2 / Real.pi ≤ 2 / (3.1415 : ℝ) :=
        div_le_div_of_nonneg_left zero_le_two (by norm_num) hpi_lo.le
      have hmul := mul_le_mul hdiv hlog521 hlog_nn (by norm_num)
      linarith only [hmul]
    have hnum : (1800 : ℝ) * (10.36 : ℝ) * ((2 * ((277 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (21 : ℕ)) +
        1801 * (((2 * ((277 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (21 : ℕ)) / 1000000000000) < 4999 / 10000 := by
      norm_num
    have hterm1 : (s : ℝ) * ((2 / Real.pi) * Real.log (4 * ((521 ^ 2 : ℕ) : ℝ) + 1) + 3 / 2) *
        ((2 * ((277 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (21 : ℕ)) ≤
        1800 * 10.36 * ((2 * ((277 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (21 : ℕ)) := by
      refine mul_le_mul_of_nonneg_right ?_ hB_pos.le
      exact mul_le_mul hs_le hC521 (by positivity) (by norm_num)
    have hterm2 := mul_le_mul (show (s : ℝ) + 1 ≤ 1801 by linarith only [hs_le]) hdc_le (by positivity) (by norm_num)
    linarith only [hs, hterm1, hterm2, hnum]
  · intro s C hC
    have hs := hsym C hC
    by_contra hle
    have hs_le : (s : ℝ) + 1 ≤ 300000001 := by exact_mod_cast (by omega : s + 1 ≤ 300000001)
    have hsq : Real.sqrt ((s : ℝ) + 1) ≤ 17321 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [Real.sq_sqrt (by positivity)]; linarith only [hs_le]
    have hnum : (17321 : ℝ) * ((2 * ((277 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (21 : ℕ)) < 4999 / 10000 := by
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hsq hB_pos.le
    linarith only [hs, hmul, hnum]
  · intro s C hC
    have hs := hpoly C hC
    by_contra hle
    have hs_le : (s : ℝ) ≤ 18000 := by exact_mod_cast (by omega : s ≤ 18000)
    have hnum : (18000 : ℝ) * ((2 * ((277 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (21 : ℕ)) +
        18001 * (((2 * ((277 / 10 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (21 : ℕ)) / 1000000000000) < 4999 / 10000 := by
      norm_num
    have h1 := mul_le_mul_of_nonneg_right hs_le hB_pos.le
    have h2 := mul_le_mul (show (s : ℝ) + 1 ≤ 18001 by linarith only [hs_le]) hdc_le (by positivity) (by norm_num)
    linarith only [hs, h1, h2, hnum]

open Classical in
/-- **Headline 5.4A — Concrete 768-bit Short Weierstrass Arbitrary-Real-Weight `MAJ_s ∘ RealPTF₂` Floor (`12 < s`):**
On ANY 768-bit prime-order short Weierstrass curve (`2^767 ≤ p ≤ 2^768`, `2^767 ≤ n ≤ 2^768`,
Weil cofactor-1 window), for at least `(n - 1) / 2` generators `G' = α⁻¹ • G`, EVERY
arbitrary-real-weight `MajOfRealPTF2 768 s` circuit computing `lsb_{G'}` on valid keys in the
`(259, 254, 254)` split satisfies **`12 < s`**! -/
theorem sw_realPTF2_concrete_768 {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {G : (swAffCurve p a b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hp_lo : 2 ^ 767 ≤ p) (hp_le : p ≤ 2 ^ 768)
    (hn_lo : 2 ^ 767 ≤ n) (hn_le : n ≤ 2 ^ 768)
    (hwin : (1 : ℝ) + (p : ℝ) + (2 + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) < 2 * (n : ℝ)) :
    (n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod n)).filter fun α =>
      ∀ {s : ℕ} (C : MajOfRealPTF2 768 s),
        (∀ u v w, swValid3Pred G n (split3Nat u v w) →
          C.eval (split3Bits 259 254 254 768 u v w) = swLsbAtGen (n := n) G α (split3Nat u v w)) →
        12 < s).card := by
  classical
  have hVol : 2 ^ 259 * 2 ^ 254 * 2 ^ 254 ≤ p := by
    have h1 : 2 ^ 259 * 2 ^ 254 * 2 ^ 254 = 2 ^ 767 := by rw [← pow_add, ← pow_add]
    rw [h1]; exact hp_lo
  have hn10001 : 10001 ≤ n :=
    le_trans (le_trans (by decide : 10001 ≤ 2 ^ 14) (Nat.pow_le_pow_right (by decide) (by decide))) hn_lo
  have hnk : 2 ^ (120 + 12) ≤ n := le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hn_lo
  have hbase := sw_concrete_u3_floors_of_rationals (N := 768) (b1 := 259) (b2 := 254) (b3 := 254)
    (k := 120) (q := 31) (r := 30) (c_bp := 574 / 1000) (d_rem := 669 / 1000)
    (L1_hi := 55) (M_hi := 3292 / 100)
    hp5 hdisc hn3 hord (by decide) (by decide) hVol hp_le hn10001 hn_le hwin
    (by decide) (by decide) (by decide) (by decide) (by decide) hnk
    (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine hbase.trans (Finset.card_le_card fun α hα => ?_)
  rw [Finset.mem_filter] at hα ⊢
  rcases hα with ⟨hmem, _, _, _, _, _, hreal_ptf, _, _⟩
  refine ⟨hmem, fun {s} C hC => ?_⟩
  have hs := hreal_ptf C hC
  by_contra hle
  have hs_le : (s : ℝ) ≤ 12 := by exact_mod_cast (by omega : s ≤ 12)
  have hm_eq : 768 * (768 + 1) / 2 = 295296 := by decide
  rw [hm_eq] at hs
  have hlog_mur : Real.log (4 * (murogaWeightBound 295296 : ℝ) + 1) ≤ 1657000 := by
    have h1 := log_four_mul_murogaWeightBound_add_one_le (m := 295296) (by decide)
    have h5m : Real.log (5 * (295296 : ℝ)) ≤ 21 * 0.6932 :=
      (Real.log_le_log (by norm_num) (by norm_num : 5 * (295296 : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ))).trans
        (log_two_pow_le' 21)
    have hm1 : Real.log ((295296 : ℝ) + 1) ≤ 0.13 + 18 * 0.6932 := by
      have h2 := Real.log_le_log (by norm_num)
        (by norm_num : (295296 : ℝ) + 1 ≤ (113 / 100 : ℝ) * (2 : ℝ) ^ (18 : ℕ))
      rw [Real.log_mul (by norm_num) (by positivity)] at h2
      have h113 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 113 / 100)
      have h218 := log_two_pow_le' 18
      linarith only [h2, h113, h218]
    have hlog2_lo : (0.6931 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith only [h1, h5m, hm1, hlog2_lo]
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h41 : (1 : ℝ) ≤ 4 * (murogaWeightBound 295296 : ℝ) + 1 := by
    linarith only [Nat.cast_nonneg (α := ℝ) (murogaWeightBound 295296)]
  have hlog_nn : 0 ≤ Real.log (4 * (murogaWeightBound 295296 : ℝ) + 1) := Real.log_nonneg h41
  have hC_mur : (2 / Real.pi) * Real.log (4 * (murogaWeightBound 295296 : ℝ) + 1) + 3 / 2 ≤ 1055000 := by
    have hdiv : 2 / Real.pi ≤ 2 / (3.1415 : ℝ) :=
      div_le_div_of_nonneg_left zero_le_two (by norm_num) hpi_lo.le
    have hmul := mul_le_mul hdiv hlog_mur hlog_nn (by norm_num)
    linarith only [hmul]
  have hB_pos : (0 : ℝ) < (2 * ((3292 / 100 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (31 : ℕ) := by positivity
  have hK_ge : (1000000000000 : ℝ) ≤ (2 : ℝ) ^ (254 / 2) := by
    calc (1000000000000 : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (254 / 2) := pow_le_pow_right₀ (by norm_num) (by decide)
  have hdc_le : ((2 * ((3292 / 100 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (31 : ℕ)) / (2 : ℝ) ^ (254 / 2) ≤
      ((2 * ((3292 / 100 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (31 : ℕ)) / 1000000000000 :=
    div_le_div_of_nonneg_left hB_pos.le (by norm_num) hK_ge
  have hnum : (12 : ℝ) * (1055000 : ℝ) * ((2 * ((3292 / 100 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (31 : ℕ)) +
      13 * (((2 * ((3292 / 100 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (31 : ℕ)) / 1000000000000) < 4999 / 10000 := by
    norm_num
  have hterm1 : (s : ℝ) * ((2 / Real.pi) * Real.log (4 * (murogaWeightBound 295296 : ℝ) + 1) + 3 / 2) *
      ((2 * ((3292 / 100 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (31 : ℕ)) ≤
      12 * 1055000 * ((2 * ((3292 / 100 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (31 : ℕ)) := by
    refine mul_le_mul_of_nonneg_right ?_ hB_pos.le
    exact mul_le_mul hs_le hC_mur (by positivity) (by norm_num)
  have hterm2 := mul_le_mul (show (s : ℝ) + 1 ≤ 13 by linarith only [hs_le]) hdc_le (by positivity) (by norm_num)
  linarith only [hs, hterm1, hterm2, hnum]

open Classical in
/-- **Headline 5.4B — Concrete 1024-bit Short Weierstrass Arbitrary-Real-Weight `MAJ_s ∘ RealPTF₂` Floor (`7000 < s`):**
On ANY 1024-bit prime-order short Weierstrass curve (`2^1023 ≤ p ≤ 2^1024`, `2^1023 ≤ n ≤ 2^1024`,
Weil cofactor-1 window), for at least `(n - 1) / 2` generators `G' = α⁻¹ • G`, EVERY
arbitrary-real-weight `MajOfRealPTF2 1024 s` circuit computing `lsb_{G'}` on valid keys in the
`(344, 339, 340)` split satisfies **`7000 < s`**! -/
theorem sw_realPTF2_concrete_1024 {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {G : (swAffCurve p a b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hp_lo : 2 ^ 1023 ≤ p) (hp_le : p ≤ 2 ^ 1024)
    (hn_lo : 2 ^ 1023 ≤ n) (hn_le : n ≤ 2 ^ 1024)
    (hwin : (1 : ℝ) + (p : ℝ) + (2 + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) < 2 * (n : ℝ)) :
    (n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod n)).filter fun α =>
      ∀ {s : ℕ} (C : MajOfRealPTF2 1024 s),
        (∀ u v w, swValid3Pred G n (split3Nat u v w) →
          C.eval (split3Bits 344 339 340 1024 u v w) = swLsbAtGen (n := n) G α (split3Nat u v w)) →
        7000 < s).card := by
  classical
  have hVol : 2 ^ 344 * 2 ^ 339 * 2 ^ 340 ≤ p := by
    have h1 : 2 ^ 344 * 2 ^ 339 * 2 ^ 340 = 2 ^ 1023 := by rw [← pow_add, ← pow_add]
    rw [h1]; exact hp_lo
  have hn10001 : 10001 ≤ n :=
    le_trans (le_trans (by decide : 10001 ≤ 2 ^ 14) (Nat.pow_le_pow_right (by decide) (by decide))) hn_lo
  have hnk : 2 ^ (162 + 12) ≤ n := le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hn_lo
  have hbase := sw_concrete_u3_floors_of_rationals (N := 1024) (b1 := 344) (b2 := 339) (b3 := 340)
    (k := 162) (q := 42) (r := 40) (c_bp := 728 / 1000) (d_rem := 474 / 1000)
    (L1_hi := 735 / 10) (M_hi := 5542 / 100)
    hp5 hdisc hn3 hord (by decide) (by decide) hVol hp_le hn10001 hn_le hwin
    (by decide) (by decide) (by decide) (by decide) (by decide) hnk
    (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine hbase.trans (Finset.card_le_card fun α hα => ?_)
  rw [Finset.mem_filter] at hα ⊢
  rcases hα with ⟨hmem, _, _, _, _, _, hreal_ptf, _, _⟩
  refine ⟨hmem, fun {s} C hC => ?_⟩
  have hs := hreal_ptf C hC
  by_contra hle
  have hs_le : (s : ℝ) ≤ 7000 := by exact_mod_cast (by omega : s ≤ 7000)
  have hm_eq : 1024 * (1024 + 1) / 2 = 524800 := by decide
  rw [hm_eq] at hs
  have hlog_mur : Real.log (4 * (murogaWeightBound 524800 : ℝ) + 1) ≤ 3096000 := by
    have h1 := log_four_mul_murogaWeightBound_add_one_le (m := 524800) (by decide)
    have h5m : Real.log (5 * (524800 : ℝ)) ≤ 22 * 0.6932 :=
      (Real.log_le_log (by norm_num) (by norm_num : 5 * (524800 : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ))).trans
        (log_two_pow_le' 22)
    have hm1 : Real.log ((524800 : ℝ) + 1) ≤ 0.01 + 19 * 0.6932 := by
      have h2 := Real.log_le_log (by norm_num)
        (by norm_num : (524800 : ℝ) + 1 ≤ (101 / 100 : ℝ) * (2 : ℝ) ^ (19 : ℕ))
      rw [Real.log_mul (by norm_num) (by positivity)] at h2
      have h101 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100)
      have h219 := log_two_pow_le' 19
      linarith only [h2, h101, h219]
    have hlog2_lo : (0.6931 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith only [h1, h5m, hm1, hlog2_lo]
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h41 : (1 : ℝ) ≤ 4 * (murogaWeightBound 524800 : ℝ) + 1 := by
    linarith only [Nat.cast_nonneg (α := ℝ) (murogaWeightBound 524800)]
  have hlog_nn : 0 ≤ Real.log (4 * (murogaWeightBound 524800 : ℝ) + 1) := Real.log_nonneg h41
  have hC_mur : (2 / Real.pi) * Real.log (4 * (murogaWeightBound 524800 : ℝ) + 1) + 3 / 2 ≤ 1972000 := by
    have hdiv : 2 / Real.pi ≤ 2 / (3.1415 : ℝ) :=
      div_le_div_of_nonneg_left zero_le_two (by norm_num) hpi_lo.le
    have hmul := mul_le_mul hdiv hlog_mur hlog_nn (by norm_num)
    linarith only [hmul]
  have hB_pos : (0 : ℝ) < (2 * ((5542 / 100 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (42 : ℕ) := by positivity
  have hK_ge : (1000000000000 : ℝ) ≤ (2 : ℝ) ^ (339 / 2) := by
    calc (1000000000000 : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (339 / 2) := pow_le_pow_right₀ (by norm_num) (by decide)
  have hdc_le : ((2 * ((5542 / 100 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (42 : ℕ)) / (2 : ℝ) ^ (339 / 2) ≤
      ((2 * ((5542 / 100 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (42 : ℕ)) / 1000000000000 :=
    div_le_div_of_nonneg_left hB_pos.le (by norm_num) hK_ge
  have hnum : (7000 : ℝ) * (1972000 : ℝ) * ((2 * ((5542 / 100 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (42 : ℕ)) +
      7001 * (((2 * ((5542 / 100 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (42 : ℕ)) / 1000000000000) < 4999 / 10000 := by
    norm_num
  have hterm1 : (s : ℝ) * ((2 / Real.pi) * Real.log (4 * (murogaWeightBound 524800 : ℝ) + 1) + 3 / 2) *
      ((2 * ((5542 / 100 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (42 : ℕ)) ≤
      7000 * 1972000 * ((2 * ((5542 / 100 : ℝ) + 1 / 1000)) / (2 : ℝ) ^ (42 : ℕ)) := by
    refine mul_le_mul_of_nonneg_right ?_ hB_pos.le
    exact mul_le_mul hs_le hC_mur (by positivity) (by norm_num)
  have hterm2 := mul_le_mul (show (s : ℝ) + 1 ≤ 7001 by linarith only [hs_le]) hdc_le (by positivity) (by norm_num)
  linarith only [hs, hterm1, hterm2, hnum]

open Classical in
/-- **Headline 5.5 — Asymptotic Exponential `MAJ_s ∘ RealPTF₂` Lower Bound for ALL `N ≥ 768` (`sw_realPTF2_exponential_asymptotic`):**
For EVERY bit-length `N ≥ 768` and EVERY prime-order short Weierstrass curve `(p, n, a, b, G)` with
`2^(N-1) ≤ p ≤ 2^N`, `2^(N-1) ≤ n ≤ 2^N`, and Weil cofactor-1 window `1 + p + (2 + 3 log p) √p < 2 n`,
setting `b2 := (N - 6) / 3`, `b1 := b2 + 5`, `b3 := b2`, for at least `(n - 1) / 2` (`≥ 50%`) of ALL
generators `G' = α⁻¹ • G`, EVERY arbitrary-real-weight `MajOfRealPTF2 N s` circuit computing `lsb_{G'}`
on valid keys in the `(b1, b2, b3)` split satisfies:
**`(1 / 64 : ℝ) * ((2 : ℝ) ^ ((N : ℝ) / 24) / ((N : ℝ) ^ 3 * Real.log (N : ℝ))) ≤ (s : ℝ)`**! -/
theorem sw_realPTF2_exponential_asymptotic {N p n : ℕ} (hN768 : 768 ≤ N)
    [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {G : (swAffCurve p a b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hp_lo : 2 ^ (N - 1) ≤ p) (hp_le : p ≤ 2 ^ N)
    (hn_lo : 2 ^ (N - 1) ≤ n) (hn_le : n ≤ 2 ^ N)
    (hwin : (1 : ℝ) + (p : ℝ) + (2 + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) < 2 * (n : ℝ)) :
    let b2 : ℕ := (N - 6) / 3
    let b1 : ℕ := b2 + 5
    let b3 : ℕ := b2
    (n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod n)).filter fun α =>
      ∀ {s : ℕ} (C : MajOfRealPTF2 N s),
        (∀ u v w, swValid3Pred G n (split3Nat u v w) →
          C.eval (split3Bits b1 b2 b3 N u v w) = swLsbAtGen (n := n) G α (split3Nat u v w)) →
        (1 / 64 : ℝ) * ((2 : ℝ) ^ ((N : ℝ) / 24) / ((N : ℝ) ^ 3 * Real.log (N : ℝ))) ≤ (s : ℝ)).card := by
  classical
  extract_lets b2 b1 b3
  set k : ℕ := b2 / 2
  have hb2_ge : 254 ≤ b2 := by dsimp only [b2]; omega
  have hsum_le : b1 + b2 + b3 ≤ N - 1 := by dsimp only [b1, b2, b3]; omega
  have hsum_ge : N - 3 ≤ b1 + b2 + b3 := by dsimp only [b1, b2, b3]; omega
  have hN_le_3b2 : N ≤ 3 * b2 + 8 := by dsimp only [b2]; omega
  have hVol : 2 ^ b1 * 2 ^ b2 * 2 ^ b3 ≤ p := by
    rw [← pow_add, ← pow_add]
    exact (Nat.pow_le_pow_right (by decide) hsum_le).trans hp_lo
  have hn10001 : 10001 ≤ n :=
    le_trans (le_trans (by decide : 10001 ≤ 2 ^ 14) (Nat.pow_le_pow_right (by decide) (by omega))) hn_lo
  have hk3 : 3 ≤ k := by dsimp only [k]; omega
  have hnk : 2 ^ (k + 12) ≤ n :=
    (Nat.pow_le_pow_right (by decide) (by dsimp only [k, b2]; omega)).trans hn_lo
  -- Two-sided density `4999/10000 ≤ ρV ≤ 5001/10000` (since `N - 3 ≤ b1 + b2 + b3`):
  have hρ_bounds :
      let ρV : ℝ := (swValid3Count G n (2 ^ b1) (2 ^ b2) (2 ^ b3) : ℝ) /
        (((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ))
      (4999 / 10000 : ℝ) ≤ ρV ∧ ρV ≤ (5001 / 10000 : ℝ) := by
    extract_lets ρV
    have hn_prime : Nat.Prime n := Fact.out
    have htw := swValid3Count_two_sided_weil hp5 hdisc hn_prime hn3 hord hwin
      (Nat.two_pow_pos b1) (Nat.two_pow_pos b2) (Nat.two_pow_pos b3) hVol
    have hVolR : ((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ) = (2 : ℝ) ^ (b1 + b2 + b3) := by
      rw [← pow_add, ← pow_add, Nat.cast_pow, Nat.cast_ofNat]
    have hVol_pos : (0 : ℝ) < (2 : ℝ) ^ (b1 + b2 + b3) := by positivity
    have hp_leR : (p : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hp_le
    have hlogp : Real.log (p : ℝ) ≤ (N : ℝ) := by
      have := (Real.log_le_log (by positivity) hp_leR).trans (log_two_pow_le' N)
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hsqrtp : Real.sqrt (p : ℝ) ≤ (2 : ℝ) ^ ((N + 1) / 2) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [Real.sq_sqrt (Nat.cast_nonneg p), ← pow_mul]
      exact hp_leR.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have herr_le : ((1 + (3 / 2 : ℝ) * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)) / (2 : ℝ) ^ (b1 + b2 + b3) ≤
        (1 / 10000 : ℝ) := by
      rw [div_le_iff₀ hVol_pos]
      have hcoeff : 1 + (3 / 2 : ℝ) * Real.log (p : ℝ) ≤ 2 * (N : ℝ) := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
        linarith
      have hrem : 10000 * (2 * N) ≤ 2 ^ (b1 + b2 + b3 - (N + 1) / 2) := by
        set d : ℕ := b1 + b2 + b3 - (N + 1) / 2
        have hd_ge : 300 ≤ d := by dsimp only [d]; omega
        have hN_le : N ≤ 3 * d := by dsimp only [d]; omega
        have h4d : 4 * (d - 20) ≤ 2 ^ (d - 20) := four_mul_le_two_pow (by omega)
        have hsplit : 2 ^ d = 2 ^ 20 * 2 ^ (d - 20) := by rw [← pow_add]; congr 1; omega
        rw [hsplit]
        have hd_le : d ≤ 2 * (d - 20) := by omega
        calc 10000 * (2 * N) ≤ 60000 * d := by omega
          _ ≤ 60000 * (2 * (d - 20)) := Nat.mul_le_mul_left _ hd_le
          _ = 30000 * (4 * (d - 20)) := by ring
          _ ≤ 2 ^ 20 * 2 ^ (d - 20) := Nat.mul_le_mul (by decide) h4d
      have hremR : (10000 : ℝ) * (2 * (N : ℝ)) ≤ (2 : ℝ) ^ (b1 + b2 + b3 - (N + 1) / 2) := by
        exact_mod_cast hrem
      have hpow_split : (2 : ℝ) ^ (b1 + b2 + b3) =
          (2 : ℝ) ^ (b1 + b2 + b3 - (N + 1) / 2) * (2 : ℝ) ^ ((N + 1) / 2) := by
        rw [← pow_add]; congr 1; omega
      calc (1 + (3 / 2 : ℝ) * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)
          ≤ (2 * (N : ℝ)) * (2 : ℝ) ^ ((N + 1) / 2) :=
            mul_le_mul hcoeff hsqrtp (Real.sqrt_nonneg _) (by positivity)
        _ ≤ ((1 / 10000 : ℝ) * (2 : ℝ) ^ (b1 + b2 + b3 - (N + 1) / 2)) * (2 : ℝ) ^ ((N + 1) / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity); linarith
        _ = (1 / 10000 : ℝ) * (2 : ℝ) ^ (b1 + b2 + b3) := by rw [hpow_split]; ring
    have habs : |ρV - 1 / 2| ≤ 1 / 10000 := by
      have hsub : ρV - 1 / 2 =
          ((swValid3Count G n (2 ^ b1) (2 ^ b2) (2 ^ b3) : ℝ) -
            ((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ) / 2) / (2 : ℝ) ^ (b1 + b2 + b3) := by
        dsimp only [ρV]; rw [hVolR]; field_simp [hVol_pos.ne']
      rw [hsub, abs_div, abs_of_pos hVol_pos]
      exact (div_le_div_of_nonneg_right htw hVol_pos.le).trans herr_le
    rw [abs_le] at habs
    constructor <;> linarith
  rcases hρ_bounds with ⟨hρ_lo, hρ_hi⟩
  have hρ_nn : 0 ≤ (swValid3Count G n (2 ^ b1) (2 ^ b2) (2 ^ b3) : ℝ) /
      (((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ)) := by positivity
  obtain ⟨hL_even, hL4, h8L, hL_le, hlog_nL⟩ := even_ramp_params hk3 hnk
  set L : ℕ := 2 * (n / 2 ^ (k + 1))
  set K_dc : ℝ := (2 : ℝ) ^ (b2 / 2)
  have hK_pos : 0 < K_dc := by dsimp only [K_dc]; positivity
  -- Bound `M_box ≤ ((N : ℝ) / 4) * 2^(-(b2 : ℝ) / 8)`:
  have hM_box :
      let E_weil : ℝ := ((9 / 4 : ℝ) + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)
      let B_parseval : ℝ :=
        (1 : ℝ) / (4 * ((2 ^ b2 : ℕ) : ℝ)) + (1 : ℝ) / (4 * ((2 ^ b3 : ℕ) : ℝ)) +
        ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ((8 : ℝ) / ((2 ^ b1 : ℕ) : ℝ)) +
        (1 : ℝ) / (2 * ((2 ^ b2 : ℕ) : ℝ) * ((2 ^ b3 : ℕ) : ℝ)) +
        E_weil * (1 / (((2 ^ b1 : ℕ) : ℝ) * ((2 ^ b2 : ℕ) : ℝ) ^ 2) +
          2 / (((2 ^ b1 : ℕ) : ℝ) * ((2 ^ b2 : ℕ) : ℝ) * ((2 ^ b3 : ℕ) : ℝ)) +
          ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (32 / (((2 ^ b1 : ℕ) : ℝ) ^ 2 * ((2 ^ b2 : ℕ) : ℝ))) +
          1 / (((2 ^ b1 : ℕ) : ℝ) * ((2 ^ b2 : ℕ) : ℝ) ^ 2 * ((2 ^ b3 : ℕ) : ℝ) ^ 2))
      let ρV : ℝ := (swValid3Count G n (2 ^ b1) (2 ^ b2) (2 ^ b3) : ℝ) /
        (((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ))
      ((2 / Real.pi) * Real.log ((n : ℝ) / (L : ℝ)) + 2) * B_parseval ^ ((1 : ℝ) / 8) +
        (ρV * ((2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ)))) ^ ((1 : ℝ) / 4) ≤
      ((N : ℝ) / 4) * (2 : ℝ) ^ (-(b2 : ℝ) / 8) := by
    extract_lets E_weil B_parseval ρV
    have hBp_nn : 0 ≤ B_parseval := by
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      have hE_nn : 0 ≤ E_weil := by dsimp only [E_weil]; positivity
      dsimp only [B_parseval]; positivity
    have hBp_le1 : B_parseval ≤ (2 : ℝ) ^ (-(b2 : ℝ)) := by
      have hb1_ge : b2 + 4 ≤ b1 := by dsimp only [b1]; omega
      have hb3_ge : b2 ≤ b3 := by dsimp only [b3]; omega
      have hraw := sw_B_parseval_le_const_mul_inv_two_pow (N := N) (b1 := b1) (b2 := b2) (b3 := b3)
        (by omega) hp_le hn10001 (by omega) hb1_ge hb3_ge hN_le_3b2
      have hsub1 : b1 - b2 = 5 := by dsimp only [b1]; omega
      have hsub3 : b3 - b2 = 0 := by dsimp only [b3]; omega
      rw [hsub1, hsub3] at hraw
      refine hraw.trans ?_
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← one_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hBp_8 : B_parseval ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (-(b2 : ℝ) / 8) := by
      calc B_parseval ^ ((1 : ℝ) / 8)
          ≤ ((2 : ℝ) ^ (-(b2 : ℝ))) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow hBp_nn hBp_le1 (by norm_num)
        _ = (2 : ℝ) ^ (-(b2 : ℝ) / 8) := by rw [← Real.rpow_mul zero_le_two]; congr 1; ring
    have hL1_le : (2 / Real.pi) * Real.log ((n : ℝ) / (L : ℝ)) + 2 ≤ (N : ℝ) / 4 - 1 := by
      have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hlog_nn : 0 ≤ Real.log ((n : ℝ) / (L : ℝ)) := by
        refine Real.log_nonneg ?_
        rw [one_le_div (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast (by omega : L ≤ n)
      have hdiv : 2 / Real.pi ≤ 2 / (3.1415 : ℝ) :=
        div_le_div_of_nonneg_left zero_le_two (by norm_num) hpi_lo.le
      have hmul := mul_le_mul hdiv hlog_nL hlog_nn (by norm_num)
      have hk_le : (k : ℝ) ≤ (N : ℝ) / 6 := by
        have : 6 * k ≤ N := by dsimp only [k, b2]; omega
        have hR : 6 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
        linarith
      have hN768R : (768 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN768
      linarith
    have hrem_4 : (ρV * ((2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ)))) ^ ((1 : ℝ) / 4) ≤
        (2 : ℝ) ^ (-(b2 : ℝ) / 8) := by
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnn1 : (n : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 10001 / 10000 := by
        rw [div_le_iff₀ hn1_pos]
        have : 10000 * n ≤ 10001 * (n - 1) := by omega
        have hR : (10000 : ℝ) * (n : ℝ) ≤ (10001 : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hstep1 : ρV * ((2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ))) ≤ (2 : ℝ) ^ (-(b2 : ℝ) / 2) := by
        have hL_frac : (2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ)) ≤
            ((2 / 5 : ℝ) * (10001 / 10000 : ℝ)) / (2 : ℝ) ^ k := by
          calc (2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ))
              ≤ (2 * ((n : ℝ) / (2 : ℝ) ^ k)) / (5 * ((n - 1 : ℕ) : ℝ)) := by gcongr
            _ = (2 / 5 : ℝ) * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) / (2 : ℝ) ^ k := by ring
            _ ≤ (2 / 5 : ℝ) * (10001 / 10000 : ℝ) / (2 : ℝ) ^ k := by gcongr
        have h1 : ρV * ((2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ))) ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ k :=
          calc ρV * ((2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ)))
              ≤ (5001 / 10000 : ℝ) * (((2 / 5 : ℝ) * (10001 / 10000 : ℝ)) / (2 : ℝ) ^ k) :=
                mul_le_mul hρ_hi hL_frac (by positivity) (by norm_num)
            _ = ((5001 / 10000 : ℝ) * (2 / 5 : ℝ) * (10001 / 10000 : ℝ)) / (2 : ℝ) ^ k := by ring
            _ ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ k := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        refine h1.trans ?_
        have hpow_le : (2 : ℝ) ^ ((b2 : ℝ) / 2) ≤ 2 * (2 : ℝ) ^ k := by
          rw [show (2 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) by rw [pow_succ]; ring, ← Real.rpow_natCast]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have : b2 ≤ 2 * (k + 1) := by dsimp only [k]; omega
          have hR : (b2 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        rw [show -(b2 : ℝ) / 2 = -((b2 : ℝ) / 2) by ring, Real.rpow_neg zero_le_two,
          show (1 / 2 : ℝ) / (2 : ℝ) ^ k = (2 * (2 : ℝ) ^ k)⁻¹ by field_simp]
        exact inv_anti₀ (by positivity) hpow_le
      calc (ρV * ((2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ)))) ^ ((1 : ℝ) / 4)
          ≤ ((2 : ℝ) ^ (-(b2 : ℝ) / 2)) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hstep1 (by norm_num)
        _ = (2 : ℝ) ^ (-(b2 : ℝ) / 8) := by rw [← Real.rpow_mul zero_le_two]; congr 1; ring
    have hN4_nn : 0 ≤ (N : ℝ) / 4 - 1 := by
      have : (768 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN768
      linarith
    calc ((2 / Real.pi) * Real.log ((n : ℝ) / (L : ℝ)) + 2) * B_parseval ^ ((1 : ℝ) / 8) +
            (ρV * ((2 * (L : ℝ)) / (5 * ((n - 1 : ℕ) : ℝ)))) ^ ((1 : ℝ) / 4)
        ≤ ((N : ℝ) / 4 - 1) * (2 : ℝ) ^ (-(b2 : ℝ) / 8) + (2 : ℝ) ^ (-(b2 : ℝ) / 8) :=
          add_le_add (mul_le_mul hL1_le hBp_8 (Real.rpow_nonneg hBp_nn _) hN4_nn) hrem_4
      _ = ((N : ℝ) / 4) * (2 : ℝ) ^ (-(b2 : ℝ) / 8) := by ring
  have hM_mean :
      let ρV : ℝ := (swValid3Count G n (2 ^ b1) (2 ^ b2) (2 ^ b3) : ℝ) /
        (((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ))
      ((2 / Real.pi) * (Real.log (n : ℝ) + 2)) *
        Real.sqrt (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ρV / (((2 ^ b1 * 2 ^ b2 * 2 ^ b3 : ℕ) : ℝ))) ≤
      ((1 / 1000 : ℝ) * (2 : ℝ) ^ (-(b2 : ℝ) / 8)) / K_dc := by
    extract_lets ρV
    rw [le_div_iff₀ hK_pos, mul_comm]
    have hb1_ge : b2 + 4 ≤ b1 := by dsimp only [b1]; omega
    have hb3_ge : b2 ≤ b3 := by dsimp only [b3]; omega
    exact sw_Kdc_Mmean_le_inv_1000 (N := N) (b1 := b1) (b2 := b2) (b3 := b3)
      hn10001 hn_le (by omega) hb1_ge hb3_ge hN_le_3b2 hρ_nn hρ_hi
  -- Combine into `B_eff := 2 * (N : ℝ) * 2^(-(N : ℝ) / 24)`!
  set B_eff : ℝ := 2 * (N : ℝ) * (2 : ℝ) ^ (-(N : ℝ) / 24)
  have hBeff_le : 2 * (((N : ℝ) / 4) * (2 : ℝ) ^ (-(b2 : ℝ) / 8) +
      K_dc * (((1 / 1000 : ℝ) * (2 : ℝ) ^ (-(b2 : ℝ) / 8)) / K_dc)) ≤ B_eff := by
    rw [mul_div_cancel₀ _ hK_pos.ne']
    have hrpow_cmp : (2 : ℝ) ^ (-(b2 : ℝ) / 8) ≤ 2 * (2 : ℝ) ^ (-(N : ℝ) / 24) := by
      have hexp : -(b2 : ℝ) / 8 ≤ 1 + -(N : ℝ) / 24 := by
        have hR : (N : ℝ) ≤ 3 * (b2 : ℝ) + 8 := by exact_mod_cast hN_le_3b2
        linarith
      calc (2 : ℝ) ^ (-(b2 : ℝ) / 8)
          ≤ (2 : ℝ) ^ (1 + -(N : ℝ) / 24) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = 2 * (2 : ℝ) ^ (-(N : ℝ) / 24) := by rw [Real.rpow_add zero_lt_two, Real.rpow_one]
    have hN768R : (768 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN768
    calc 2 * (((N : ℝ) / 4) * (2 : ℝ) ^ (-(b2 : ℝ) / 8) + (1 / 1000 : ℝ) * (2 : ℝ) ^ (-(b2 : ℝ) / 8))
        = ((N : ℝ) / 2 + 1 / 500) * (2 : ℝ) ^ (-(b2 : ℝ) / 8) := by ring
      _ ≤ (N : ℝ) * (2 * (2 : ℝ) ^ (-(N : ℝ) / 24)) :=
          mul_le_mul (by linarith) hrpow_cmp (by positivity) (by positivity)
      _ = B_eff := by dsimp only [B_eff]; ring
  have hmaster := sw_half_generators_u3_floors_master (N := N) hp5 hdisc hn3 hord hVol
    hL_even hL4 h8L hK_pos hM_box hM_mean hBeff_le hρ_lo
  refine hmaster.trans (Finset.card_le_card fun α hα => ?_)
  rw [Finset.mem_filter] at hα ⊢
  rcases hα with ⟨hmem, _, _, _, _, _, hreal_ptf, _, _⟩
  refine ⟨hmem, fun {s} C hC => ?_⟩
  have hs := hreal_ptf C hC
  have hN768R : (768 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN768
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith only [hN768R, Real.exp_one_lt_d9])
  -- Bound `C_mur(N(N+1)/2) + 1 ≤ (N : ℝ) ^ 2 * Real.log (N : ℝ)`!
  have hCmur_le : ((2 / Real.pi) * Real.log (4 * (murogaWeightBound (N * (N + 1) / 2) : ℝ) + 1) + 3 / 2) + 1 ≤
      (N : ℝ) ^ 2 * Real.log (N : ℝ) := by
    set m : ℕ := N * (N + 1) / 2
    have hm3 : 3 ≤ m := by
      dsimp only [m]
      have : 6 ≤ N * (N + 1) := by nlinarith only [hN768]
      omega
    have hm_le_sq : m + 1 ≤ N ^ 2 := by
      dsimp only [m]
      have : N * (N + 1) + 2 ≤ 2 * N ^ 2 := by nlinarith only [hN768]
      omega
    have h5m_le_cube : 5 * m ≤ N ^ 3 := by
      dsimp only [m]
      have h2 : 5 * (N + 1) ≤ 2 * N ^ 2 := by nlinarith only [hN768]
      have h3 : 5 * (N * (N + 1)) ≤ 2 * N ^ 3 := by
        calc 5 * (N * (N + 1)) = N * (5 * (N + 1)) := by ring
          _ ≤ N * (2 * N ^ 2) := Nat.mul_le_mul_left N h2
          _ = 2 * N ^ 3 := by ring
      omega
    have hlog_m1 : Real.log ((m : ℝ) + 1) ≤ 2 * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hm_le_sq : ((m : ℝ) + 1) ≤ (N : ℝ) ^ (2 : ℕ))
      rw [Real.log_pow] at h1; push_cast at h1; exact h1
    have hlog_5m : Real.log (5 * (m : ℝ)) ≤ 3 * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (by positivity) (by exact_mod_cast h5m_le_cube : 5 * (m : ℝ) ≤ (N : ℝ) ^ (3 : ℕ))
      rw [Real.log_pow] at h1; push_cast at h1; exact h1
    have hlog_mur : Real.log (4 * (murogaWeightBound m : ℝ) + 1) ≤ (N : ℝ) ^ 2 * Real.log (N : ℝ) := by
      have h1 := log_four_mul_murogaWeightBound_add_one_le hm3
      have hm_log2_nn : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg (by norm_num))
      have hm1_le : ((m : ℝ) + 1) / 2 ≤ (N : ℝ) ^ 2 / 3 := by
        have hnat : 3 * (m + 1) ≤ 2 * N ^ 2 := by
          dsimp only [m]
          have : 3 * (N * (N + 1)) + 6 ≤ 4 * N ^ 2 := by nlinarith only [hN768]
          omega
        have hR : 3 * ((m : ℝ) + 1) ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast hnat
        linarith only [hR]
      have hprod := mul_le_mul hm1_le hlog_m1 (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + 1))) (by positivity)
      have h3_le : 3 * Real.log (N : ℝ) ≤ ((1 / 3 : ℝ) * (N : ℝ) ^ 2) * Real.log (N : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hlogN_ge1])
        nlinarith only [hN768R]
      linarith only [h1, hm_log2_nn, hprod, hlog_5m, h3_le]
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have h41 : (1 : ℝ) ≤ 4 * (murogaWeightBound m : ℝ) + 1 := by
      linarith only [Nat.cast_nonneg (α := ℝ) (murogaWeightBound m)]
    have hlog_nn : 0 ≤ Real.log (4 * (murogaWeightBound m : ℝ) + 1) := Real.log_nonneg h41
    have hdiv : 2 / Real.pi ≤ 2 / (3.1415 : ℝ) :=
      div_le_div_of_nonneg_left zero_le_two (by norm_num) hpi_lo.le
    have hmul := mul_le_mul hdiv hlog_mur hlog_nn (by norm_num)
    have h25 : (5 / 2 : ℝ) ≤ (1 / 4 : ℝ) * ((N : ℝ) ^ 2 * Real.log (N : ℝ)) := by
      nlinarith only [hN768R, hlogN_ge1]
    linarith only [hmul, h25]
  -- Bound `B_eff / K_dc ≤ B_eff` AND `B_eff / K_dc ≤ 1 / 1000`!
  have hK_ge1 : (1 : ℝ) ≤ K_dc := by dsimp only [K_dc]; exact one_le_pow₀ (by norm_num)
  have hBeff_pos : 0 < B_eff := by dsimp only [B_eff]; positivity
  have hdc_le_Beff : B_eff / K_dc ≤ B_eff := div_le_self hBeff_pos.le hK_ge1
  have hdc_le_small : B_eff / K_dc ≤ 1 / 1000 := by
    have h2N : 2000 * N ≤ 2 ^ (b2 / 2) := by
      set m : ℕ := b2 / 4
      have hm60 : 60 ≤ m := by dsimp only [m]; omega
      have h4m : 4 * m ≤ 2 ^ m := four_mul_le_two_pow (by omega)
      have hpow : 2 ^ 20 * 2 ^ m ≤ 2 ^ (b2 / 2) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by dsimp only [m]; omega)
      have hN_m : N ≤ 13 * m := by dsimp only [m]; omega
      calc 2000 * N ≤ 2000 * (13 * m) := Nat.mul_le_mul_left 2000 hN_m
        _ ≤ 8000 * (4 * m) := by omega
        _ ≤ 2 ^ 20 * 2 ^ m := Nat.mul_le_mul (by decide) h4m
        _ ≤ 2 ^ (b2 / 2) := hpow
    have h2NR : (2000 : ℝ) * (N : ℝ) ≤ K_dc := by dsimp only [K_dc]; exact_mod_cast h2N
    have hrpow_le1 : (2 : ℝ) ^ (-(N : ℝ) / 24) ≤ 1 := by
      calc (2 : ℝ) ^ (-(N : ℝ) / 24) ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hN768R])
        _ = 1 := Real.rpow_zero 2
    rw [div_le_iff₀ hK_pos]
    dsimp only [B_eff]
    calc 2 * (N : ℝ) * (2 : ℝ) ^ (-(N : ℝ) / 24) ≤ 2 * (N : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hrpow_le1 (by positivity)
      _ ≤ (1 / 1000 : ℝ) * K_dc := by linarith only [h2NR]
  -- Conclude `4989/10000 ≤ s * (2 * N^3 * log N * 2^(-N/24))` → `s ≥ (1/64) * 2^(N/24) / (N^3 log N)`!
  have hstep : (4989 / 10000 : ℝ) ≤ (s : ℝ) * ((N : ℝ) ^ 2 * Real.log (N : ℝ)) * B_eff := by
    have h1 : (s : ℝ) * ((2 / Real.pi) * Real.log (4 * (murogaWeightBound (N * (N + 1) / 2) : ℝ) + 1) + 3 / 2) * B_eff +
        ((s : ℝ) + 1) * (B_eff / K_dc) ≤
        (s : ℝ) * (((2 / Real.pi) * Real.log (4 * (murogaWeightBound (N * (N + 1) / 2) : ℝ) + 1) + 3 / 2) + 1) * B_eff +
          B_eff / K_dc := by
      have hmul_s := mul_le_mul_of_nonneg_left hdc_le_Beff (Nat.cast_nonneg (α := ℝ) s)
      linarith only [hmul_s]
    have h2 : (s : ℝ) * (((2 / Real.pi) * Real.log (4 * (murogaWeightBound (N * (N + 1) / 2) : ℝ) + 1) + 3 / 2) + 1) * B_eff ≤
        (s : ℝ) * ((N : ℝ) ^ 2 * Real.log (N : ℝ)) * B_eff :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCmur_le (Nat.cast_nonneg s)) hBeff_pos.le
    linarith only [hs, h1, h2, hdc_le_small]
  have hden_pos : (0 : ℝ) < (N : ℝ) ^ 3 * Real.log (N : ℝ) := by positivity
  have hinv_rpow : (2 : ℝ) ^ (-(N : ℝ) / 24) * (2 : ℝ) ^ ((N : ℝ) / 24) = 1 := by
    rw [← Real.rpow_add zero_lt_two, show -(N : ℝ) / 24 + (N : ℝ) / 24 = 0 by ring, Real.rpow_zero]
  rw [mul_div_assoc', div_le_iff₀ hden_pos]
  have hmul_pos := mul_le_mul_of_nonneg_right hstep (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) / 24))
  have hrhs_simp : (s : ℝ) * ((N : ℝ) ^ 2 * Real.log (N : ℝ)) * B_eff * (2 : ℝ) ^ ((N : ℝ) / 24) =
      2 * ((s : ℝ) * ((N : ℝ) ^ 3 * Real.log (N : ℝ))) := by
    dsimp only [B_eff]
    calc (s : ℝ) * ((N : ℝ) ^ 2 * Real.log (N : ℝ)) * (2 * (N : ℝ) * (2 : ℝ) ^ (-(N : ℝ) / 24)) *
            (2 : ℝ) ^ ((N : ℝ) / 24)
        = 2 * ((s : ℝ) * ((N : ℝ) ^ 3 * Real.log (N : ℝ))) *
            ((2 : ℝ) ^ (-(N : ℝ) / 24) * (2 : ℝ) ^ ((N : ℝ) / 24)) := by ring
      _ = 2 * ((s : ℝ) * ((N : ℝ) ^ 3 * Real.log (N : ℝ))) := by rw [hinv_rpow, mul_one]
  rw [hrhs_simp] at hmul_pos
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ ((N : ℝ) / 24) := by positivity
  linarith only [hmul_pos, h2pow_pos]

end Section5ConcreteMilestones

/-! ## Section 6: Paul's `n = p` Quadratic Loophole Test (`smartQuadMix`, `‖T_γ‖_{□³} = 1`, & Explicit `MAJ_{O(N²)} ∘ PTF₂` Upper Bound) -/

section Section6SmartQuadMixLoophole

/-- Quadratic polynomial map `Φ(x) = a x² + b x + c (mod p)` modeling degree-2 `n = p` Smart-like
discrete-log maps where the 3rd-order finite difference vanishes identically. -/
def smartQuadMix (p : ℕ) (a b c x : ZMod p) : ZMod p :=
  a * x ^ 2 + b * x + c

/-- **8-Point Fiber Collapse on Quadratic `n = p` Maps (`= p`, vs `≤ 32` on Prime-Order Curves!):**
For EVERY modulus `p ≥ 1`, EVERY `a, b, c ∈ ZMod p`, and EVERY shift pair `(h1, h2)`, ALL `p`
inputs `x : ZMod p` satisfy the 4-term finite-difference equation
`Φ(x) - Φ(x + h1) - Φ(x + h2) + Φ(x + h1 + h2) = 2 a h1 h2`! -/
theorem smart_quadmix_eight_point_fiber_eq_p (p : ℕ) [NeZero p] (a b c h1 h2 : ZMod p) :
    (Finset.univ.filter fun x : ZMod p =>
      smartQuadMix p a b c x - smartQuadMix p a b c (x + h1) -
        smartQuadMix p a b c (x + h2) + smartQuadMix p a b c (x + h1 + h2) =
      2 * a * h1 * h2).card = p := by
  have hall : ∀ x : ZMod p,
      smartQuadMix p a b c x - smartQuadMix p a b c (x + h1) -
        smartQuadMix p a b c (x + h2) + smartQuadMix p a b c (x + h1 + h2) =
      2 * a * h1 * h2 := fun x => by
    unfold smartQuadMix; ring
  rw [Finset.filter_true_of_mem fun x _ => hall x, Finset.card_univ, ZMod.card]

/-- 3-way additive character tensor `T_γ(u, v, w) = e_p(γ · smartQuadMix p a b c (split3Nat u v w))`. -/
noncomputable def smartQuadMixChar3Tensor (p : ℕ) [NeZero p] (a b c : ZMod p)
    (X1 X2 X3 : ℕ) (γ : ZMod p) (u : Fin X1) (v : Fin X2) (w : Fin X3) : ℂ :=
  (ZMod.stdAddChar (γ * smartQuadMix p a b c (split3Nat u v w : ZMod p)) : ℂ)

/-- **Complete `U³` Box-Norm Collapse on Quadratic `n = p` Maps (`box3Norm = 1` for EVERY `γ`!):**
Unlike prime-order short Weierstrass curves (where Bézout–Semaev crushes `‖T_γ‖_{□³}` exponentially),
for `smartQuadMix` the 3-way box norm equals `1` identically for EVERY `γ : ZMod p` and EVERY box
`X1, X2, X3 > 0`! -/
theorem smart_quadmix_char_box3_eq_one (p : ℕ) [NeZero p] (a b c γ : ZMod p)
    {X1 X2 X3 : ℕ} (h1 : 0 < X1) (h2 : 0 < X2) (h3 : 0 < X3) :
    box3Norm (smartQuadMixChar3Tensor p a b c X1 X2 X3 γ) = 1 := by
  have hX1_pos : (0 : ℝ) < X1 := Nat.cast_pos.mpr h1
  have hX2_pos : (0 : ℝ) < X2 := Nat.cast_pos.mpr h2
  have hX3_pos : (0 : ℝ) < X3 := Nat.cast_pos.mpr h3
  unfold box3Norm box3NormPow8
  have hinner : ∀ (v0 v1 : Fin X2) (w0 w1 : Fin X3),
      ‖∑ u : Fin X1,
        smartQuadMixChar3Tensor p a b c X1 X2 X3 γ u v0 w0 *
        starRingEnd ℂ (smartQuadMixChar3Tensor p a b c X1 X2 X3 γ u v1 w0) *
        starRingEnd ℂ (smartQuadMixChar3Tensor p a b c X1 X2 X3 γ u v0 w1) *
        smartQuadMixChar3Tensor p a b c X1 X2 X3 γ u v1 w1‖ ^ 2 = (X1 : ℝ) ^ 2 := by
    intro v0 v1 w0 w1
    set h1_z : ZMod p := (X1 : ZMod p) * ((v1.val : ZMod p) - (v0.val : ZMod p))
    set h2_z : ZMod p := (X1 : ZMod p) * (X2 : ZMod p) * ((w1.val : ZMod p) - (w0.val : ZMod p))
    have hconst : ∀ u : Fin X1,
        smartQuadMixChar3Tensor p a b c X1 X2 X3 γ u v0 w0 *
        starRingEnd ℂ (smartQuadMixChar3Tensor p a b c X1 X2 X3 γ u v1 w0) *
        starRingEnd ℂ (smartQuadMixChar3Tensor p a b c X1 X2 X3 γ u v0 w1) *
        smartQuadMixChar3Tensor p a b c X1 X2 X3 γ u v1 w1 =
        (ZMod.stdAddChar (γ * (2 * a * h1_z * h2_z)) : ℂ) := fun u => by
      dsimp only [smartQuadMixChar3Tensor]
      rw [stdAddChar_conj', stdAddChar_conj', ← AddChar.map_add_eq_mul,
        ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      set x0 : ZMod p := (split3Nat u v0 w0 : ZMod p)
      have hx1 : (split3Nat u v1 w0 : ZMod p) = x0 + h1_z := by
        dsimp only [x0, h1_z, split3Nat]; push_cast; ring
      have hx2 : (split3Nat u v0 w1 : ZMod p) = x0 + h2_z := by
        dsimp only [x0, h2_z, split3Nat]; push_cast; ring
      have hx3 : (split3Nat u v1 w1 : ZMod p) = x0 + h1_z + h2_z := by
        dsimp only [x0, h1_z, h2_z, split3Nat]; push_cast; ring
      rw [hx1, hx2, hx3]
      unfold smartQuadMix; ring
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      norm_mul, Complex.norm_natCast, stdAddChar_norm', mul_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1eq : ((X1 * X2 * X3 : ℝ) ^ 2)⁻¹ *
      ((X2 : ℝ) * ((X2 : ℝ) * ((X3 : ℝ) * ((X3 : ℝ) * (X1 : ℝ) ^ 2)))) = 1 := by
    field_simp [hX1_pos.ne', hX2_pos.ne', hX3_pos.ne']
  rw [h1eq, Real.one_rpow]

/-- Concrete Boolean LSB predicate of the quadratic modular map `a x² + b x + c (mod p)` on `Cube N`. -/
def smartQuadMixLSB (p a b c N : ℕ) (x : Cube N) : Bool :=
  decide (((a * (decodeNat x) ^ 2 + b * decodeNat x + c) % p) % 2 = 1)

private theorem decodeNat_sq_eq {N : ℕ} (x : Cube N) :
    (decodeNat x) ^ 2 =
      (∑ i : Fin N, if x i then 2 ^ (2 * i.val) else 0) +
      (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val ∧ x i ∧ x j then 2 ^ (i.val + j.val + 1) else 0) := by
  rw [sq, decodeNat, Finset.sum_mul_sum]
  have hpt : ∀ i j : Fin N,
      (if x i then 2 ^ i.val else 0) * (if x j then 2 ^ j.val else 0) =
      (if i = j ∧ x i then 2 ^ (2 * i.val) else 0) +
      (if i.val < j.val ∧ x i ∧ x j then 2 ^ (i.val + j.val) else 0) +
      (if j.val < i.val ∧ x j ∧ x i then 2 ^ (j.val + i.val) else 0) := fun i j => by
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hne : i ≠ j := fun h => by subst h; omega
      have hng : ¬ j.val < i.val := by omega
      by_cases hxi : x i <;> by_cases hxj : x j <;> simp [hlt, hne, hng, hxi, hxj, pow_add]
    · have hij : i = j := Fin.ext heq
      subst hij
      by_cases hxi : x i <;> simp [hxi, two_mul, pow_add]
    · have hne : i ≠ j := fun h => by subst h; omega
      have hnl : ¬ i.val < j.val := by omega
      by_cases hxi : x i <;> by_cases hxj : x j <;> simp [hgt, hne, hnl, hxi, hxj, pow_add, add_comm]
  simp_rw [hpt, Finset.sum_add_distrib]
  have hdiag : (∑ i : Fin N, ∑ j : Fin N, if i = j ∧ x i then 2 ^ (2 * i.val) else 0) =
      ∑ i : Fin N, if x i then 2 ^ (2 * i.val) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsym : (∑ i : Fin N, ∑ j : Fin N, if j.val < i.val ∧ x j ∧ x i then 2 ^ (j.val + i.val) else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i.val < j.val ∧ x i ∧ x j then 2 ^ (i.val + j.val) else 0 :=
    Finset.sum_comm
  rw [hdiag, hsym, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i.val < j.val ∧ x i = true ∧ x j = true
  · simp only [ite_eq_left h, pow_succ]; ring
  · simp only [ite_eq_right h, add_zero]

/-- **Constructive Polynomial `MAJ_{O(N²)} ∘ PTF₂` Upper Bound for Quadratic `n = p` Maps (`smart_quadmix_in_maj_O_N2_ptf2`):**
For EVERY odd modulus `p`, EVERY bit-width `N ≥ 1`, and EVERY quadratic coefficients `a, b, c : ℕ`,
`smartQuadMixLSB p a b c N` is computed IDENTICALLY on ALL `2^N` inputs `x : Cube N` by an explicit
polynomial-size `MajOfIntPTF2 N (N * (N + 1) / 2) ((N * (N + 1) / 2) * p)` circuit (with
`N * (N + 1) / 2 ≤ N ^ 2` gates!) — establishing the complete two-sided barrier separation between
prime-order curves (exponential `2^{Ω(N)} / (N³ log N)` floor) and `n = p` quadratic maps (`O(N²)` upper bound)! -/
theorem smart_quadmix_in_maj_O_N2_ptf2 {p N : ℕ} (hp : Odd p) (hN : 1 ≤ N) (a b c : ℕ) :
    N * (N + 1) / 2 ≤ N ^ 2 ∧
    ∃ C : MajOfIntPTF2 N (N * (N + 1) / 2) ((N * (N + 1) / 2) * p),
      ∀ x : Cube N, C.eval x = smartQuadMixLSB p a b c N x := by
  classical
  refine ⟨by
      have : N * (N + 1) ≤ 2 * N ^ 2 := by nlinarith
      omega, ?_⟩
  set M : ℕ := N * (N + 1) / 2
  have hcard : Fintype.card { q : Fin N × Fin N // q ∈ quadPairs N } = M := by
    rw [Fintype.card_coe]; exact card_quadPairs N
  let e : { q : Fin N × Fin N // q ∈ quadPairs N } ≃ Fin M := Fintype.equivFinOfCardEq hcard
  let feat : Cube N → Cube M := fun x k =>
    let q := (e.symm k).1
    x q.1 && x q.2
  let coeff : Fin M → ℕ := fun k =>
    let q := (e.symm k).1
    if q.1 = q.2 then a * 2 ^ (2 * q.1.val) + b * 2 ^ q.1.val
    else a * 2 ^ (q.1.val + q.2.val + 1)
  -- Partition identity on `quadPairs N` for any additive monoid `α`:
  have hpart_nat : ∀ (F : { q : Fin N × Fin N // q ∈ quadPairs N } → ℕ),
      (∑ i : Fin N, F ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩) +
      (∑ i : Fin N, ∑ j : Fin N, if h : i.val < j.val then
        F ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩ else 0) =
      ∑ q : { q : Fin N × Fin N // q ∈ quadPairs N }, F q := fun F => by
    have hsplit : (Finset.univ : Finset { q : Fin N × Fin N // q ∈ quadPairs N }) =
        ((Finset.univ : Finset (Fin N)).image fun i => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩) ∪
        ((Finset.univ : Finset { q : Fin N × Fin N // q ∈ quadPairs N }).filter fun q => q.1.1.val < q.1.2.val) := by
      ext ⟨⟨u, v⟩, huv⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_filter, true_and, true_iff]
      have hle : u.val ≤ v.val := (Finset.mem_filter.mp huv).2
      by_cases he : u = v
      · left; exact ⟨u, Subtype.ext (by ext <;> simp [he])⟩
      · right; have : u.val ≠ v.val := fun h => he (Fin.ext h); omega
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin N)).image fun i => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩)
        ((Finset.univ : Finset { q : Fin N × Fin N // q ∈ quadPairs N }).filter fun q => q.1.1.val < q.1.2.val) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      have hlt := (Finset.mem_filter.mp h2).2; dsimp only at hlt; omega
    have hinj : Set.InjOn (fun i : Fin N =>
        (⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ : { q : Fin N × Fin N // q ∈ quadPairs N }))
        ↑(Finset.univ : Finset (Fin N)) :=
      fun _ _ _ _ h => congrArg (fun r => r.1.1) h
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj]
    congr 1
    rw [show (∑ i : Fin N, ∑ j : Fin N, if h : i.val < j.val then
          F ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩ else 0) =
        ∑ q : Fin N × Fin N, if h : q.1.val < q.2.val then
          F ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩ else 0 from
      (Fintype.sum_prod_type (fun q : Fin N × Fin N => if h : q.1.val < q.2.val then
          F ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩ else 0)).symm]
    have hfilt : (∑ q : Fin N × Fin N, if h : q.1.val < q.2.val then
          F ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩ else 0) =
        ∑ q ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun q => q.1.val < q.2.val),
          if h : q.1.val < q.2.val then
            F ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩ else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq => ?_
      have hnot : ¬ q.1.val < q.2.val := fun h => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact dite_eq_right hnot
    rw [hfilt]
    refine Finset.sum_bij (fun q hq =>
        ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hq).2⟩⟩) ?_ ?_ ?_ ?_
    · intro q hq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
    · intro q₁ _ q₂ _ h; exact congrArg Subtype.val h
    · intro q hq; exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩
    · intro q hq; rw [dite_eq_left (Finset.mem_filter.mp hq).2]
  have hpart_int : ∀ (F : { q : Fin N × Fin N // q ∈ quadPairs N } → ℤ),
      (∑ i : Fin N, F ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩) +
      (∑ i : Fin N, ∑ j : Fin N, if h : i.val < j.val then
        F ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩ else 0) =
      ∑ q : { q : Fin N × Fin N // q ∈ quadPairs N }, F q := fun F => by
    have hsplit : (Finset.univ : Finset { q : Fin N × Fin N // q ∈ quadPairs N }) =
        ((Finset.univ : Finset (Fin N)).image fun i => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩) ∪
        ((Finset.univ : Finset { q : Fin N × Fin N // q ∈ quadPairs N }).filter fun q => q.1.1.val < q.1.2.val) := by
      ext ⟨⟨u, v⟩, huv⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_filter, true_and, true_iff]
      have hle : u.val ≤ v.val := (Finset.mem_filter.mp huv).2
      by_cases he : u = v
      · left; exact ⟨u, Subtype.ext (by ext <;> simp [he])⟩
      · right; have : u.val ≠ v.val := fun h => he (Fin.ext h); omega
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin N)).image fun i => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩)
        ((Finset.univ : Finset { q : Fin N × Fin N // q ∈ quadPairs N }).filter fun q => q.1.1.val < q.1.2.val) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      have hlt := (Finset.mem_filter.mp h2).2; dsimp only at hlt; omega
    have hinj : Set.InjOn (fun i : Fin N =>
        (⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ : { q : Fin N × Fin N // q ∈ quadPairs N }))
        ↑(Finset.univ : Finset (Fin N)) :=
      fun _ _ _ _ h => congrArg (fun r => r.1.1) h
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj]
    congr 1
    rw [show (∑ i : Fin N, ∑ j : Fin N, if h : i.val < j.val then
          F ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩ else 0) =
        ∑ q : Fin N × Fin N, if h : q.1.val < q.2.val then
          F ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩ else 0 from
      (Fintype.sum_prod_type (fun q : Fin N × Fin N => if h : q.1.val < q.2.val then
          F ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩ else 0)).symm]
    have hfilt : (∑ q : Fin N × Fin N, if h : q.1.val < q.2.val then
          F ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩ else 0) =
        ∑ q ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun q => q.1.val < q.2.val),
          if h : q.1.val < q.2.val then
            F ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩ else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq => ?_
      have hnot : ¬ q.1.val < q.2.val := fun h => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact dite_eq_right hnot
    rw [hfilt]
    refine Finset.sum_bij (fun q hq =>
        ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hq).2⟩⟩) ?_ ?_ ?_ ?_
    · intro q hq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
    · intro q₁ _ q₂ _ h; exact congrArg Subtype.val h
    · intro q hq; exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩
    · intro q hq; rw [dite_eq_left (Finset.mem_filter.mp hq).2]
  -- Show `modLinearLSB p coeff c (feat x) = smartQuadMixLSB p a b c N x`:
  have hmod_eq : ∀ x : Cube N, modLinearLSB p coeff c (feat x) = smartQuadMixLSB p a b c N x := fun x => by
    unfold modLinearLSB smartQuadMixLSB
    congr 4
    have hsum_eq : (∑ k : Fin M, if feat x k then coeff k else 0) =
        a * (decodeNat x) ^ 2 + b * decodeNat x := by
      have h1a : (∑ k : Fin M, if feat x k then coeff k else 0) =
          ∑ q : { q : Fin N × Fin N // q ∈ quadPairs N },
            if x q.1.1 ∧ x q.1.2 then
              (if q.1.1 = q.1.2 then a * 2 ^ (2 * q.1.1.val) + b * 2 ^ q.1.1.val
               else a * 2 ^ (q.1.1.val + q.1.2.val + 1))
            else 0 := by
        refine Fintype.sum_equiv e.symm _ _ fun k => by
          dsimp only [feat, coeff]; simp [Bool.and_eq_true]
      rw [h1a, ← hpart_nat]
      rw [decodeNat_sq_eq, mul_add, decodeNat, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hdiag : (∑ i : Fin N, if x i ∧ x i then
            (if i = i then a * 2 ^ (2 * i.val) + b * 2 ^ i.val else a * 2 ^ (i.val + i.val + 1)) else 0) =
          (∑ i : Fin N, a * (if x i then 2 ^ (2 * i.val) else 0)) +
          (∑ i : Fin N, b * (if x i then 2 ^ i.val else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by
          by_cases hxi : x i <;> simp [hxi]
      have hoff : (∑ i : Fin N, ∑ j : Fin N, if _h : i.val < j.val then
            (if x i ∧ x j then (if i = j then a * 2 ^ (2 * i.val) + b * 2 ^ i.val
              else a * 2 ^ (i.val + j.val + 1)) else 0) else 0) =
          ∑ i : Fin N, a * ∑ j : Fin N, if i.val < j.val ∧ x i ∧ x j then 2 ^ (i.val + j.val + 1) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i.val < j.val
        · have hne : i ≠ j := fun h => by subst h; omega
          by_cases hxi : x i <;> by_cases hxj : x j <;> simp [hij, hne, hxi, hxj]
        · simp [hij]
      dsimp only
      rw [hdiag, hoff]; ring
    rw [hsum_eq]; ring
  -- Apply `TC0FunnelFloor.modLinearLSB_evalLTF_maj` on `Cube M` and lift each LTF gate to `IntPTF2 N`!
  obtain ⟨hw_lt, hev_maj⟩ := modLinearLSB_evalLTF_maj hp coeff c
  let gates : Fin M → IntPTF2 N := fun m =>
    { wLin := fun i => evenResidueMajGateWeights p coeff c m
        (e ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩)
      wQuad := fun i j =>
        if h : i.val < j.val then
          evenResidueMajGateWeights p coeff c m
            (e ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h⟩⟩)
        else 0
      θ := evenResidueMajGateThreshold p coeff c m }
  have hgate_w : ∀ m : Fin M, (gates m).weightSum ≤ M * p := fun m => by
    have hweq : (gates m).weightSum = ∑ k : Fin M, (evenResidueMajGateWeights p coeff c m k).natAbs := by
      have h1a := hpart_nat (fun q => (evenResidueMajGateWeights p coeff c m (e q)).natAbs)
      have h1b : (∑ q : { q : Fin N × Fin N // q ∈ quadPairs N },
            (evenResidueMajGateWeights p coeff c m (e q)).natAbs) =
          ∑ k : Fin M, (evenResidueMajGateWeights p coeff c m k).natAbs :=
        Fintype.sum_equiv e _ _ fun _ => rfl
      rw [← h1b, ← h1a]
      unfold IntPTF2.weightSum; dsimp only [gates]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases hij : i.val < j.val <;> simp [hij]
    rw [hweq]
    calc ∑ k : Fin M, (evenResidueMajGateWeights p coeff c m k).natAbs
        ≤ ∑ _k : Fin M, p := Finset.sum_le_sum fun k _ => le_of_lt (hw_lt m k)
      _ = M * p := by simp
  have hgate_ev : ∀ (m : Fin M) (x : Cube N),
      (gates m).eval x =
        evalLTF (evenResidueMajGateWeights p coeff c m) (evenResidueMajGateThreshold p coeff c m) (feat x) := by
    intro m x
    unfold IntPTF2.eval evalLTF
    congr 2
    have h1a := hpart_int (fun q => if x q.1.1 ∧ x q.1.2 then evenResidueMajGateWeights p coeff c m (e q) else 0)
    have h1b : (∑ q : { q : Fin N × Fin N // q ∈ quadPairs N },
          if x q.1.1 ∧ x q.1.2 then evenResidueMajGateWeights p coeff c m (e q) else 0) =
        ∑ k : Fin M, if feat x k then evenResidueMajGateWeights p coeff c m k else 0 :=
      Fintype.sum_equiv e _ _ fun q => by dsimp only [feat]; simp [Bool.and_eq_true]
    rw [← h1b, ← h1a]
    unfold IntPTF2.poly; dsimp only [gates]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => by simp
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i.val < j.val <;> by_cases hxi : x i <;> by_cases hxj : x j <;> simp [hij, hxi, hxj]
  refine ⟨{ gates := gates, weight_le := hgate_w, θ := evenResidueMajTopThreshold p coeff c }, fun x => ?_⟩
  unfold MajOfIntPTF2.eval
  dsimp only
  simp_rw [hgate_ev]
  rw [hev_maj (feat x), hmod_eq x]

end Section6SmartQuadMixLoophole

end RhoFloor.SecpU3Ptf2Floor
